// Ported from legacy/src/probe.cpp

use crate::clause::{Clause, ClauseRef};
use crate::internal::{Internal, Mode};
use crate::level::Level;
use crate::var::Reason;

/*------------------------------------------------------------------------*/

// Failed literal probing uses its own propagation and assignment
// functions.  It further provides on-the-fly generation of hyper binary
// resolvents but only probes on roots of the binary implication graph.  The
// search for failed literals is limited, but untried roots are kept until
// the next time 'probe' is called.  Left over probes from the last attempt
// and new probes are tried until the limit is hit or all are tried.

/*------------------------------------------------------------------------*/

/// The 'probe_negated_noccs_rank' functor of legacy/src/probe.cpp:
/// rank a scheduled probe literal by the (binary-clause) occurrence count
/// of its negation.  As in C++ it holds a raw 'Internal' pointer, which
/// also allows the rank of the 'probes' vector to be computed while that
/// vector (a field of the same 'Internal') is being sorted.
pub struct ProbeNegatedNoccsRank {
    pub internal: *const Internal,
}

impl ProbeNegatedNoccsRank {
    pub fn new(internal: &Internal) -> Self {
        ProbeNegatedNoccsRank {
            internal: internal as *const Internal,
        }
    }

    /// ('operator()' in C++; the C++ 'Type' is 'size_t'.)
    pub fn rank(&self, a: i32) -> u64 {
        unsafe { (*self.internal).noccs_of(-a) as u64 }
    }
}

impl Internal {
    /*--------------------------------------------------------------------*/

    // The 'propfixed' accessor over 'ptab' (inlined in 'internal.hpp'
    // in C++) and the on-demand growth of 'ptab'/'parents' are
    // canonical 'Internal' methods in 'internal.rs'
    // ('propfixed'/'set_propfixed'/'ensure_ptab'/'ensure_parents');
    // 'new_hyper_binary_resolved_clause' is canonical in 'clause.rs'.
    // All were formerly private copies here / in 'lookahead.rs'.
    // The number of currently active variables ('active ()' in C++)
    // is read directly as 'stats.vars_active' at its call sites
    // (formerly the trivial private 'probe_active_count' wrapper).

    // Compute the effort limit of the probe phase.  This is the Rust
    // counterpart of the 'SET_EFFORT_LIMIT (limit, probe, true)' macro in
    // legacy/src/limit.hpp.  It returns 'None' if the phase has to be
    // delayed, which corresponds to the 'return false' inside the macro.

    fn probe_effort_limit(&mut self) -> Option<i64> {
        let old_limit = self.stats.ticks_probe;
        let ticks = self.stats.ticks_search_unstable + self.stats.ticks_search_stable;
        let last = self.last.probe.ticks;
        let mut reference = ticks - last;
        if reference == 0 || self.stats.conflicts == 0 {
            reference = self.opts.preprocessinit as i64;
        }
        let effort = (self.opts.probeeffort as f64) * 1e-3;
        let delta = (effort * reference as f64) as i64;
        let thresh = (self.opts.probethresh as i64) * (self.clauses.len() as i64);
        if delta < thresh {
            crate::VERBOSE!(
                2,
                "delaying probe with ticklimit {} and threshold {}",
                delta,
                thresh
            );
            return None;
        }
        self.last.probe.ticks = ticks;
        Some(old_limit + delta)
    }

    /*--------------------------------------------------------------------*/

    pub fn inprobing(&mut self) -> bool {
        if self.opts.inprobing == 0 {
            return false;
        }
        if !self.preprocessing && self.opts.inprocessing == 0 {
            return false;
        }
        if self.preprocessing {
            debug_assert!(self.lim.preprocessing != 0);
        }
        if self.stats.inprobingphases != 0
            && self.last.inprobe.reductions == self.stats.reductions
        {
            return false;
        }
        self.lim.inprobe <= self.stats.conflicts
    }

    /*--------------------------------------------------------------------*/

    pub fn get_parent_reason_literal(&mut self, lit: i32) -> i32 {
        self.ensure_parents();
        let idx = self.vidx(lit) as usize;
        let mut res = self.parents[idx];
        if lit < 0 {
            res = -res;
        }
        res
    }

    pub fn set_parent_reason_literal(&mut self, lit: i32, reason: i32) {
        self.ensure_parents();
        let idx = self.vidx(lit) as usize;
        let mut reason = reason;
        if lit < 0 {
            reason = -reason;
        }
        self.parents[idx] = reason;
    }

    /*-------------------------------------------------------------------*/

    // For 'opts.probehbr=false' we need to do a lot of extra work to
    // remember the correct 'lrat_chain's.  All corresponding functions are
    // guarded to only work with the right options so they can be called
    // without checking for options.

    // Call locally after 'failed_literal' or backtracking.
    pub fn clean_probehbr_lrat(&mut self) {
        if !self.lrat || self.opts.probehbr != 0 {
            return;
        }
        for field in self.probehbr_chains.iter_mut() {
            for chain in field.iter_mut() {
                chain.clear();
            }
        }
    }

    // Call globally before a probe round (or a lookahead round).
    pub fn init_probehbr_lrat(&mut self) {
        if !self.lrat || self.opts.probehbr != 0 {
            return;
        }
        let size = 2 * (1 + std::cmp::max(self.max_var, 0) as usize);
        self.probehbr_chains.resize(size, Vec::new());
        for i in 0..size {
            self.probehbr_chains[i].resize(size, Vec::new());
        }
    }

    // Sets 'lrat_chain' to the stored chain in 'probehbr_chains'.  This
    // leads to a conflict with the unit reason UIP.
    pub fn get_probehbr_lrat(&mut self, lit: i32, uip: i32) {
        if !self.lrat || self.opts.probehbr != 0 {
            return;
        }
        debug_assert!(lit != 0);
        debug_assert!(self.lrat_chain.is_empty());
        debug_assert!(self.val(uip) < 0);
        let li = self.vlit(lit);
        let ui = self.vlit(uip);
        self.lrat_chain = self.probehbr_chains[li][ui].clone();
        let id = self.unit_id(-uip);
        self.lrat_chain.push(id);
    }

    // Sets the corresponding 'probehbr_chain' to what is currently stored
    // in 'lrat_chain'.  Also clears 'lrat_chain'.
    pub fn set_probehbr_lrat(&mut self, lit: i32, uip: i32) {
        if !self.lrat || self.opts.probehbr != 0 {
            return;
        }
        debug_assert!(lit != 0);
        debug_assert!(!self.lrat_chain.is_empty());
        let li = self.vlit(lit);
        let ui = self.vlit(uip);
        debug_assert!(self.probehbr_chains[li][ui].is_empty());
        self.probehbr_chains[li][ui] = std::mem::take(&mut self.lrat_chain);
    }

    // Compute the 'lrat_chain' for the part of the tree from 'lit' to
    // 'dom' (recursively appending antecedent chains before the reason
    // clause id, exactly as in C++).
    pub fn probe_dominator_lrat(&mut self, dom: i32, reason: *mut Clause) {
        if !self.lrat || dom == 0 {
            return;
        }
        crate::LOG!(reason, "probe dominator LRAT for {} from", dom);
        debug_assert!(!reason.is_null());
        // SAFETY: 'reason' is a live reason clause owned by the solver;
        // only its literals and id are read.
        let reason = unsafe { ClauseRef::from_raw(reason) };
        for lit in reason.lits_iter() {
            if self.val(lit) >= 0 {
                continue;
            }
            let other = -lit;
            if other == dom {
                continue;
            }
            if self.flags(other).seen {
                continue;
            }
            self.flags_mut(other).seen = true;
            self.analyzed.push(other);
            let u = *self.var(other);
            if u.level != 0 {
                let Some(u_reason) = u.reason.clause() else {
                    crate::LOG!("this may be a problem {}", other);
                    continue;
                };
                self.probe_dominator_lrat(dom, u_reason.as_ptr());
                continue;
            }
            let id = self.unit_id(other);
            self.lrat_chain.push(id);
        }
        let id = reason.id();
        self.lrat_chain.push(id);
    }

    // There is no 'probe_post_dominator_lrat' in legacy/src/probe.cpp.
    // The stubbed Rust signature is retained for compatibility with the
    // previously generated skeleton (and has no caller); as a consequence
    // it intentionally does nothing.
    pub fn probe_post_dominator_lrat(
        &mut self,
        _clauses: &mut Vec<*mut Clause>,
        _a: i32,
        _b: i32,
    ) {
    }

    /*--------------------------------------------------------------------*/

    // On-the-fly (dynamic) hyper binary resolution on decision level one
    // can make use of the fact that the implication graph is actually a
    // tree.

    // Compute a dominator of two literals in the binary implication tree.
    pub fn probe_dominator(&mut self, a: i32, b: i32) -> i32 {
        self.require_mode(Mode::Probe);
        let mut l = a;
        let mut k = b;
        debug_assert!(self.val(l) > 0);
        debug_assert!(self.val(k) > 0);
        debug_assert!(self.var(l).level == 1);
        debug_assert!(self.var(k).level == 1);
        while l != k {
            if self.var(l).trail > self.var(k).trail {
                std::mem::swap(&mut l, &mut k);
            }
            if self.get_parent_reason_literal(l) == 0 {
                return l;
            }
            let parent = self.get_parent_reason_literal(k);
            debug_assert!(parent != 0);
            debug_assert!(self.val(parent) > 0);
            k = parent;
            debug_assert!(self.var(k).level == 1);
        }
        crate::LOG!("dominator {} of {} and {}", l, a, b);
        debug_assert!(self.val(l) > 0);
        l
    }

    // The hyper binary resolvent consists of the still unassigned literal
    // (the new unit) and the negation of the unique closest dominator of
    // the negation of all (false) literals in the reason clause.  See the
    // discussion in legacy/src/probe.cpp for the special cases (A) and
    // (B); they are handled exactly as there: in case (B) the new binary
    // resolvent is added and the subsumed original is marked garbage.
    //
    // If 'opts.probehbr' is false, no resolvent is added, but the dominator
    // is still returned as the new reason/parent for the new unit (and,
    // with LRAT, the chain is remembered in 'probehbr_chains').
    pub fn hyper_binary_resolve(&mut self, reason: *mut Clause) -> i32 {
        self.require_mode(Mode::Probe);
        debug_assert!(self.level == 1);
        // SAFETY: 'reason' is a live reason clause owned by the solver;
        // only its header and literals are read.
        let reason_ref = unsafe { ClauseRef::from_raw(reason) };
        let size = reason_ref.size();
        debug_assert!(size > 2);
        let lits: Vec<i32> = reason_ref.lits_iter().collect();
        debug_assert!(self.val(lits[0]) == 0);
        for k in 1..size as usize {
            debug_assert!(self.val(lits[k]) < 0);
        }
        debug_assert!(self.var(lits[1]).level == 1);

        crate::LOG!(reason, "hyper binary resolving");
        self.stats.hbrs += 1;
        self.stats.hbr_sizes += size as i64;

        let first = lits[0];
        let lit = lits[1];
        let mut dom = -lit;
        let mut non_root_level_literals = 0;
        for k in 2..size as usize {
            let other = -lits[k];
            debug_assert!(self.val(other) > 0);
            if self.var(other).level == 0 {
                continue;
            }
            dom = self.probe_dominator(dom, other);
            non_root_level_literals += 1;
        }

        self.probe_reason = reason;
        if non_root_level_literals != 0 && self.opts.probehbr != 0 {
            // !(A)
            let mut contained = false;
            for k in 1..size as usize {
                if lits[k] == -dom {
                    contained = true;
                    break;
                }
            }
            let redundant = reason_ref.redundant();
            let red = !contained || redundant;
            if red {
                self.stats.hbr_redundant += 1;
            }
            crate::LOG!(
                "new {} hyper binary resolvent {} {}",
                if red { "redundant" } else { "irredundant" },
                -dom,
                first
            );
            debug_assert!(self.clause.is_empty());
            self.clause.push(-dom);
            self.clause.push(first);
            self.probe_dominator_lrat(dom, reason);
            if self.lrat {
                self.clear_analyzed_literals();
            }
            let c = self.new_hyper_binary_resolved_clause(red, 2);
            self.probe_reason = c;
            if red {
                unsafe { (*c).set_hyper(true) };
            }
            self.clause.clear();
            self.lrat_chain.clear();
            if contained {
                self.stats.hbr_subsuming += 1;
                crate::LOG!(reason, "subsumed original");
                self.mark_garbage(reason);
            }
        } else if non_root_level_literals != 0 && self.lrat {
            // Still calculate LRAT and remember it for later.
            debug_assert!(self.opts.probehbr == 0);
            self.probe_dominator_lrat(dom, reason);
            self.clear_analyzed_literals();
            self.set_probehbr_lrat(dom, first);
        }
        dom
    }

    /*--------------------------------------------------------------------*/

    // The functions 'probe_assign', 'probe_assign_decision' and
    // 'probe_assign_unit' are used for propagating during failed literal
    // probing in simplification mode, as replacement of the generic
    // propagation routine 'propagate' and 'search_assign'.
    pub fn probe_assign(&mut self, lit: i32, parent: i32) {
        self.require_mode(Mode::Probe);
        let idx = self.vidx(lit);
        debug_assert!(self.val(idx) == 0);
        debug_assert!(!self.flags(idx).eliminated() || parent == 0);
        debug_assert!(parent == 0 || self.val(parent) > 0);

        let reason = if self.level != 0 {
            Reason::from_ptr(self.probe_reason)
        } else {
            Reason::UNIT
        };
        {
            let level = self.level;
            let trail_size = self.trail.len() as i32;
            let v = self.var_mut(idx);
            v.level = level;
            v.trail = trail_size;
            v.reason = reason;
        }
        debug_assert!((self.num_assigned as i64) < self.max_var as i64);
        self.num_assigned += 1;
        self.probe_reason = std::ptr::null_mut();
        self.set_parent_reason_literal(lit, parent);
        if self.level == 0 {
            self.learn_unit_clause(lit);
        } else {
            debug_assert!(self.level == 1);
        }
        let tmp = crate::util::sign(lit) as i8;
        self.set_val(idx, tmp);
        debug_assert!(self.val(lit) > 0);
        debug_assert!(self.val(-lit) < 0);
        self.trail.push(lit);

        // Do not save the current phase during inprocessing but remember
        // the number of units on the trail of the last time this literal
        // was assigned.  This allows us to avoid some redundant failed
        // literal probing attempts (see 'propfixed' in 'generate_probes').
        if self.level != 0 {
            let fixed = self.stats.vars_all_fixed as i32;
            self.set_propfixed(lit, fixed);
        }

        if crate::logging::LOGGING {
            if parent != 0 {
                crate::LOG!("probe assign {} parent {}", lit, parent);
            } else if self.level != 0 {
                crate::LOG!("probe assign {} probe", lit);
            } else {
                crate::LOG!("probe assign {} negated failed literal UIP", lit);
            }
        }
    }

    pub fn probe_assign_decision(&mut self, lit: i32) {
        self.require_mode(Mode::Probe);
        debug_assert!(self.level == 0);
        debug_assert!(self.propagated == self.trail.len());
        self.level += 1;
        let trail = self.trail.len() as i32;
        self.control.push(Level::new(lit, trail));
        self.probe_assign(lit, 0);
    }

    pub fn probe_assign_unit(&mut self, lit: i32) {
        self.require_mode(Mode::Probe);
        debug_assert!(self.level == 0);
        debug_assert!(self.active(lit));
        self.probe_assign(lit, 0);
    }

    /*--------------------------------------------------------------------*/

    // Same as in 'propagate' but specialized for probing units.
    pub fn probe_lrat_for_units(&mut self, lit: i32) {
        if !self.lrat {
            return;
        }
        if self.level != 0 {
            return;
        }
        crate::LOG!("building chain for units");
        debug_assert!(self.lrat_chain.is_empty());
        debug_assert!(!self.probe_reason.is_null());
        let reason = self.probe_reason;
        // SAFETY: 'probe_reason' is a live reason clause owned by the
        // solver; only its literals and id are read.
        let reason = unsafe { ClauseRef::from_raw(reason) };
        for reason_lit in reason.lits_iter() {
            if lit == reason_lit {
                continue;
            }
            debug_assert!(self.val(reason_lit) != 0);
            if self.val(reason_lit) == 0 {
                continue;
            }
            let signed_reason_lit = self.val(reason_lit) as i32 * reason_lit;
            let id = self.unit_id(signed_reason_lit);
            self.lrat_chain.push(id);
        }
        let id = reason.id();
        self.lrat_chain.push(id);
    }

    /*--------------------------------------------------------------------*/

    // Propagate only over binary clauses.  This is essentially the same
    // as 'propagate', except that binary clauses are prioritized and we
    // immediately continue (and remember a conflict) rather than stopping.
    pub fn probe_propagate2(&mut self) {
        self.require_mode(Mode::Probe);
        while self.propagated2 != self.trail.len() {
            let lit = -self.trail[self.propagated2];
            self.propagated2 += 1;
            crate::LOG!("probe propagating {} over binary clauses", -lit);
            let widx = self.vlit(lit);
            // Upstream charges 'sizeof (const_watch_iterator *)' here
            // (legacy/src/probe.cpp:391), i.e. pointer size, not
            // 'sizeof (Watch)' as in 'propagate.cpp'.
            self.stats.ticks_probe += 1
                + self.cache_lines_of(
                    self.wtab[widx].len(),
                    std::mem::size_of::<*const crate::watch::Watch>(),
                );
            // Index-based traversal of the live watch list, as in C++
            // (adding clauses may extend watch lists during probing).
            let mut i = 0usize;
            while i < self.wtab[widx].len() {
                let w = self.wtab[widx][i];
                i += 1;
                if !w.binary() {
                    continue;
                }
                let b = self.val(w.blit);
                if b > 0 {
                    continue;
                }
                self.stats.ticks_probe += 1;
                if b < 0 {
                    self.conflict = w.clause; // but continue
                } else {
                    debug_assert!(self.lrat_chain.is_empty());
                    debug_assert!(self.probe_reason.is_null());
                    self.probe_reason = w.clause;
                    self.probe_lrat_for_units(w.blit);
                    self.probe_assign(w.blit, -lit);
                    self.lrat_chain.clear();
                }
            }
        }
    }

    pub fn probe_propagate(&mut self) -> bool {
        self.require_mode(Mode::Probe);
        debug_assert!(!self.unsat);
        // START (propagate): time profiling is not ported yet.
        let before = self.propagated as i64;
        self.propagated2 = self.propagated;

        while self.conflict.is_null() {
            if self.propagated2 != self.trail.len() {
                self.probe_propagate2();
            } else if self.propagated != self.trail.len() {
                let lit = -self.trail[self.propagated];
                self.propagated += 1;
                crate::LOG!("probe propagating {} over large clauses", -lit);
                let widx = self.vlit(lit);
                // Upstream charges 'sizeof (const_watch_iterator *)'
                // here too (legacy/src/probe.cpp:427), not
                // 'sizeof (Watch)'.
                self.stats.ticks_probe += 1
                    + self.cache_lines_of(
                        self.wtab[widx].len(),
                        std::mem::size_of::<*const crate::watch::Watch>(),
                    );

                // Index-based in-place compaction of the live watch list.
                // Adding a hyper binary resolvent clause may append a new
                // (binary) watch to this very list, hence the length is
                // re-read on every iteration as in C++.
                let mut i = 0usize;
                let mut j = 0usize;
                while i < self.wtab[widx].len() {
                    let w = self.wtab[widx][i];
                    self.wtab[widx][j] = w;
                    i += 1;
                    j += 1;

                    if w.binary() {
                        continue;
                    }
                    let b = self.val(w.blit);
                    if b > 0 {
                        continue;
                    }
                    self.stats.ticks_probe += 1;

                    let clause = w.clause;
                    // SAFETY: 'clause' is a live watched clause owned by
                    // the solver; the reads below only inspect its header
                    // and literals, and 'set_pos' writes just the header
                    // field (no '&mut Clause' is held across them).
                    let clause_ref = unsafe { ClauseRef::from_raw(clause) };
                    if clause_ref.garbage() {
                        continue;
                    }
                    let lits: *mut i32 = unsafe { (*clause).lits_mut().as_mut_ptr() };
                    let other = unsafe { *lits } ^ unsafe { *lits.add(1) } ^ lit;
                    // lits[0] = other, lits[1] = lit (up to swapping);
                    let u = self.val(other);
                    if u > 0 {
                        self.wtab[widx][j - 1].blit = other;
                    } else {
                        let size = clause_ref.size() as usize;
                        let middle = clause_ref.pos() as usize;
                        let mut k = middle;
                        let mut r: i32 = 0;
                        let mut v: i8 = -1;
                        while k < size {
                            r = unsafe { *lits.add(k) };
                            v = self.val(r);
                            if v < 0 {
                                k += 1;
                            } else {
                                break;
                            }
                        }
                        if v < 0 {
                            k = 2;
                            debug_assert!((clause_ref.pos() as usize) <= size);
                            while k < middle {
                                r = unsafe { *lits.add(k) };
                                v = self.val(r);
                                if v < 0 {
                                    k += 1;
                                } else {
                                    break;
                                }
                            }
                        }
                        clause_ref.set_pos(k as i32);
                        debug_assert!(2 <= k);
                        debug_assert!(k <= size);

                        if v > 0 {
                            self.wtab[widx][j - 1].blit = r;
                        } else if v == 0 {
                            self.stats.ticks_probe += 1;
                            crate::LOG!(clause, "unwatch {} in", r);
                            unsafe {
                                *lits.add(k) = lit;
                                *lits.add(0) = other;
                                *lits.add(1) = r;
                            }
                            self.watch_literal(r, lit, clause);
                            j -= 1;
                        } else if u == 0 {
                            self.stats.ticks_probe += 1;
                            if self.level == 1 {
                                unsafe {
                                    *lits.add(0) = other;
                                    *lits.add(1) = lit;
                                }
                                debug_assert!(self.lrat_chain.is_empty());
                                debug_assert!(self.probe_reason.is_null());
                                let dom = self.hyper_binary_resolve(clause);
                                self.probe_assign(other, dom);
                            } else {
                                self.stats.ticks_probe += 1;
                                debug_assert!(self.lrat_chain.is_empty());
                                debug_assert!(self.probe_reason.is_null());
                                self.probe_reason = clause;
                                self.probe_lrat_for_units(other);
                                self.probe_assign_unit(other);
                                self.lrat_chain.clear();
                            }
                            self.probe_propagate2();
                        } else {
                            self.conflict = clause;
                        }
                    }
                }
                if j != i {
                    while i < self.wtab[widx].len() {
                        let w = self.wtab[widx][i];
                        self.wtab[widx][j] = w;
                        i += 1;
                        j += 1;
                    }
                    self.wtab[widx].truncate(j);
                }
            } else {
                break;
            }
        }

        let delta = self.propagated2 as i64 - before;
        self.stats.propagations_probe += delta;
        self.stats.propagations += delta;
        if !self.conflict.is_null() {
            crate::LOG!(self.conflict, "conflict");
        }
        // STOP (propagate): time profiling is not ported yet.
        self.conflict.is_null()
    }

    /*--------------------------------------------------------------------*/

    // This is a specialized instance of 'analyze'.
    pub fn failed_literal(&mut self, failed: i32) {
        crate::LOG!("analyzing failed literal probe {}", failed);
        self.stats.failed_literals += 1;
        self.stats.probe_failed_literals += 1;

        debug_assert!(!self.unsat);
        debug_assert!(!self.conflict.is_null());
        debug_assert!(self.level == 1);
        debug_assert!(self.analyzed.is_empty());
        debug_assert!(self.lrat_chain.is_empty());

        // START (analyze): time profiling is not ported yet.
        let conflict = self.conflict;
        crate::LOG!(conflict, "analyzing failed literal conflict");

        let mut uip = 0;
        // SAFETY: 'conflict' is a live conflict clause owned by the
        // solver; only its literals are read.
        let conflict_literals: Vec<i32> =
            unsafe { ClauseRef::from_raw(conflict) }.lits_iter().collect();
        for &lit in conflict_literals.iter() {
            let other = -lit;
            if self.var(other).level == 0 {
                debug_assert!(self.val(other) > 0);
                continue;
            }
            uip = if uip != 0 {
                self.probe_dominator(uip, other)
            } else {
                other
            };
        }
        self.probe_dominator_lrat(uip, conflict);
        if self.lrat {
            self.clear_analyzed_literals();
        }

        crate::LOG!("found probing UIP {}", uip);
        debug_assert!(uip != 0);

        let mut work: Vec<i32> = Vec::new();
        let mut parent = uip;
        while parent != failed {
            let next = self.get_parent_reason_literal(parent);
            parent = next;
            debug_assert!(parent != 0);
            work.push(parent);
        }

        self.backtrack(0);
        self.conflict = std::ptr::null_mut();

        debug_assert!(self.val(uip) == 0);
        self.probe_assign_unit(-uip);
        self.lrat_chain.clear();

        if !self.probe_propagate() {
            self.learn_empty_clause();
        }

        let mut j = 0usize;
        while !self.unsat && j < work.len() {
            let parent = work[j];
            j += 1;
            let tmp = self.val(parent);
            if tmp > 0 {
                debug_assert!(self.opts.probehbr == 0);
                crate::LOG!("clashing failed parent {}", parent);
                self.get_probehbr_lrat(parent, uip);
                self.learn_empty_clause();
            } else if tmp == 0 {
                debug_assert!(self.opts.probehbr == 0);
                crate::LOG!("found unassigned failed parent {}", parent);
                self.get_probehbr_lrat(parent, uip);
                self.probe_assign_unit(-parent);
                self.lrat_chain.clear();
                if !self.probe_propagate() {
                    self.learn_empty_clause();
                }
            }
            uip = parent;
        }
        work.clear();
        crate::util::erase_vector(&mut work);

        // STOP (analyze): time profiling is not ported yet.
        debug_assert!(self.unsat || self.val(failed) < 0);
    }

    /*--------------------------------------------------------------------*/

    pub fn is_binary_clause(&mut self, c: *mut Clause, a: &mut i32, b: &mut i32) -> bool {
        debug_assert!(self.level == 0);
        // SAFETY: 'c' is a live clause owned by the solver; only its
        // header and literals are read.
        let c = unsafe { ClauseRef::from_raw(c) };
        if c.garbage() {
            return false;
        }
        let mut first = 0;
        let mut second = 0;
        for lit in c.lits_iter() {
            let tmp = self.val(lit);
            if tmp > 0 {
                return false;
            }
            if tmp < 0 {
                continue;
            }
            if second != 0 {
                return false;
            }
            if first != 0 {
                second = lit;
            } else {
                first = lit;
            }
        }
        if second == 0 {
            return false;
        }
        *a = first;
        *b = second;
        true
    }

    // Fill the 'probes' schedule.  We probe on literals first which occur
    // more often negated, i.e. the stack is sorted by increasing number of
    // negated binary occurrences and taken from the back.
    pub fn generate_probes(&mut self) {
        debug_assert!(self.probes.is_empty());

        // First determine all the literals which occur in binary clauses.
        // It is way faster to go over the clauses once, instead of walking
        // the watch lists for each literal.
        self.init_noccs();
        self.stats.ticks_probe += 1
            + self.cache_lines_of(self.clauses.len(), std::mem::size_of::<*mut Clause>());
        let clauses = self.clauses.clone();
        for &c in clauses.iter() {
            let mut a = 0;
            let mut b = 0;
            self.stats.ticks_probe += 1;
            if !self.is_binary_clause(c, &mut a, &mut b) {
                continue;
            }
            *self.noccs(a) += 1;
            *self.noccs(b) += 1;
        }

        // The C++ loop is over the 'vars' range (1..=max_var).
        for idx in 1..=self.max_var {
            // Then focus on roots of the binary implication graph, which
            // are literals occurring negatively in a binary clause, but
            // not positively.
            self.stats.ticks_probe += 2;

            let have_pos_bin_occs = self.noccs_of(idx) > 0;
            let have_neg_bin_occs = self.noccs_of(-idx) > 0;

            if have_pos_bin_occs == have_neg_bin_occs {
                continue;
            }

            let probe = if have_neg_bin_occs { idx } else { -idx };

            if self.propfixed(probe) as i64 >= self.stats.vars_all_fixed {
                continue;
            }

            crate::LOG!(
                "scheduling probe {} negated occs {}",
                probe,
                self.noccs_of(-probe)
            );
            self.probes.push(probe);
        }

        let ranker = ProbeNegatedNoccsRank::new(self);
        crate::radix::rsort(&mut self.probes, |a| ranker.rank(*a));

        self.reset_noccs();
        crate::util::shrink_vector(&mut self.probes);

        crate::PHASE!(
            "probe-round",
            self.stats.probingrounds,
            "scheduled {} literals {:.0}%",
            self.probes.len(),
            crate::util::percent(self.probes.len() as f64, 2.0 * self.max_var as f64)
        );
    }

    // Follow the ideas in 'generate_probes' but flush non-root probes and
    // reorder the remaining probes.
    pub fn flush_probes(&mut self) {
        debug_assert!(!self.probes.is_empty());

        self.init_noccs();
        self.stats.ticks_probe += 1
            + self.cache_lines_of(self.clauses.len(), std::mem::size_of::<*mut Clause>());
        let clauses = self.clauses.clone();
        for &c in clauses.iter() {
            let mut a = 0;
            let mut b = 0;
            self.stats.ticks_probe += 1;
            if !self.is_binary_clause(c, &mut a, &mut b) {
                continue;
            }
            *self.noccs(a) += 1;
            *self.noccs(b) += 1;
        }

        let eop = self.probes.len();
        let mut j = 0usize;
        for i in 0..eop {
            let mut lit = self.probes[i];
            if !self.active(lit) {
                continue;
            }
            self.stats.ticks_probe += 2;
            let have_pos_bin_occs = self.noccs_of(lit) > 0;
            let have_neg_bin_occs = self.noccs_of(-lit) > 0;
            if have_pos_bin_occs == have_neg_bin_occs {
                continue;
            }
            if have_pos_bin_occs {
                lit = -lit;
            }
            debug_assert!(self.noccs_of(lit) == 0);
            debug_assert!(self.noccs_of(-lit) > 0);
            if self.propfixed(lit) as i64 >= self.stats.vars_all_fixed {
                continue;
            }
            crate::LOG!(
                "keeping probe {} negated occs {}",
                lit,
                self.noccs_of(-lit)
            );
            self.probes[j] = lit;
            j += 1;
        }
        let remain = j;
        let flushed = self.probes.len() - remain;
        self.probes.resize(remain, 0);

        let ranker = ProbeNegatedNoccsRank::new(self);
        crate::radix::rsort(&mut self.probes, |a| ranker.rank(*a));

        self.reset_noccs();
        crate::util::shrink_vector(&mut self.probes);

        crate::PHASE!(
            "probe-round",
            self.stats.probingrounds,
            "flushed {} literals {:.0}% remaining {}",
            flushed,
            crate::util::percent(flushed as f64, (remain + flushed) as f64),
            remain
        );
        let _ = flushed;
    }

    pub fn next_probe(&mut self) -> i32 {
        let mut generated = 0;
        loop {
            if self.probes.is_empty() {
                if generated != 0 {
                    return 0;
                }
                generated += 1;
                self.generate_probes();
            }

            while let Some(probe) = self.probes.pop() {
                // Eliminated or assigned.
                if !self.active(probe) {
                    continue;
                }

                // There is no new unit since the last time we propagated
                // this probe, thus we propagated it before without
                // obtaining a conflict and nothing changed since then.
                if self.propfixed(probe) as i64 >= self.stats.vars_all_fixed {
                    continue;
                }

                return probe;
            }
        }
    }

    pub fn probe(&mut self) -> bool {
        if self.opts.probe == 0 {
            return false;
        }
        if self.unsat {
            return false;
        }
        if self.terminated_asynchronously() {
            return false;
        }

        // SET_EFFORT_LIMIT (limit, probe, true);
        let limit = match self.probe_effort_limit() {
            Some(limit) => limit,
            None => return false,
        };

        // START_SIMPLIFIER (probe, PROBE): time profiling is not ported
        // yet; the mode bit which the macro sets is set (and restored at
        // the end) explicitly, mirroring 'cover.rs'.
        let had_probe_mode = self.in_mode(Mode::Probe);
        self.set_mode(Mode::Probe);

        self.stats.probingrounds += 1;

        // Probing is limited in terms of non-probing propagations.  We
        // allow a certain percentage 'opts.probeeffort' of probing
        // propagations in each probing round with the threshold
        // 'opts.probethresh' delaying it (see 'probe_effort_limit').
        crate::PHASE!(
            "probe-round",
            self.stats.probingrounds,
            "probing limit of {} propagations ",
            limit
        );

        let old_failed = self.stats.failed_literals;
        let old_probed = self.stats.probed;
        let old_hbrs = self.stats.hbrs;
        let before_ticks = self.stats.ticks_probe;

        if !self.probes.is_empty() {
            self.flush_probes();
        }

        // We reset 'propfixed' since there was at least another conflict
        // thus a new learned clause, which might produce new propagations
        // (and hyper binary resolvents).  During 'generate_probes' we keep
        // the old value.
        self.ensure_ptab();
        for idx in 1..=self.max_var {
            let pos = self.vlit(idx);
            let neg = self.vlit(-idx);
            self.ptab[pos] = -1;
            self.ptab[neg] = -1;
        }

        debug_assert!(self.unsat || self.propagated == self.trail.len());
        self.propagated = self.trail.len();
        self.propagated2 = self.trail.len();

        self.init_probehbr_lrat();
        loop {
            if self.unsat || self.terminated_asynchronously() {
                break;
            }
            if self.stats.ticks_probe >= limit {
                break;
            }
            let probe = self.next_probe();
            if probe == 0 {
                break;
            }
            self.stats.probed += 1;
            crate::LOG!("probing {}", probe);
            self.probe_assign_decision(probe);
            if self.probe_propagate() {
                self.backtrack_without_updating_phases(0);
            } else {
                self.failed_literal(probe);
            }
            self.clean_probehbr_lrat();
        }

        if self.unsat {
            crate::LOG!("probing derived empty clause");
        } else if self.propagated < self.trail.len() {
            crate::LOG!(
                "probing produced {} units",
                self.trail.len() - self.propagated
            );
            if !self.propagate() {
                crate::LOG!("propagating units after probing results in empty clause");
                self.learn_empty_clause();
            } else {
                self.sort_watches();
            }
        }

        let failed = self.stats.failed_literals - old_failed;
        let probed = self.stats.probed - old_probed;
        let hbrs = self.stats.hbrs - old_hbrs;
        self.stats.ticks += self.stats.ticks_probe - before_ticks;

        crate::PHASE!(
            "probe-round",
            self.stats.probingrounds,
            "probed {} and found {} failed literals",
            probed,
            failed
        );
        let _ = probed;

        if hbrs != 0 {
            crate::PHASE!(
                "probe-round",
                self.stats.probingrounds,
                "found {} hyper binary resolvents",
                hbrs
            );
        }

        // STOP_SIMPLIFIER (probe, PROBE).
        if !had_probe_mode {
            self.reset_mode(Mode::Probe);
        }

        let unsat_failed_hbrs = (self.unsat as i64) + failed + hbrs;
        self.report(
            'p',
            if self.opts.reportall == 0 && unsat_failed_hbrs == 0 {
                1
            } else {
                0
            },
        );

        !self.unsat && failed != 0
    }

    /*--------------------------------------------------------------------*/

    // This schedules a number of inprocessing techniques.  See the long
    // comment in legacy/src/probe.cpp for the scheduling rationale.
    pub fn inprobe(&mut self, update_limits: bool) {
        if self.unsat {
            return;
        }
        if self.terminated_asynchronously() {
            return;
        }
        if self.level != 0 {
            self.backtrack(0);
        }
        if !self.propagate() {
            self.learn_empty_clause();
            return;
        }

        self.stats.inprobingphases += 1;
        if self.external_prop {
            debug_assert!(self.level == 0);
            self.private_steps = true;
        }
        let before = self.stats.vars_active as i32;
        let before_extended = self.stats.variables_extension;

        // Schedule of inprobing techniques.
        {
            self.mark_duplicated_binary_clauses_as_garbage();
            self.decompose();
            if self.ternary() {
                self.decompose(); // If we derived a binary clause.
            }
            if self.probe() {
                self.decompose();
            }

            if self.extract_gates(self.preprocessing) {
                self.decompose();
            }
            self.binary_clauses_backbone();
            self.mark_duplicated_binary_clauses_as_garbage();
            if self.sweep() {
                // Full occurrence list ...
                self.decompose(); // ... and (ELS) afterwards.
            }
            let _ = self.vivify(); // resets watches
            self.transred(); // builds big
            self.binary_clauses_backbone();
            self.mark_duplicated_binary_clauses_as_garbage();
            let _ = self.factor(); // resets watches, partial occurrence list
        }

        if self.external_prop {
            debug_assert!(self.level == 0);
            self.private_steps = false;
        }

        if !update_limits {
            return;
        }

        let after = self.stats.vars_active as i32;
        let after_extended = self.stats.variables_extension;
        let diff_extended = (after_extended - before_extended) as i32;
        debug_assert!(diff_extended >= 0);
        let removed = before - after + diff_extended;
        debug_assert!(removed >= 0);

        if removed != 0 {
            self.stats.inprobingsuccess += 1;
            crate::PHASE!(
                "probe-phase",
                self.stats.inprobingphases,
                "successfully removed {} active variables {:.0}%",
                removed,
                crate::util::percent(removed as f64, before as f64)
            );
        } else {
            crate::PHASE!(
                "probe-phase",
                self.stats.inprobingphases,
                "could not remove any active variable"
            );
        }

        let delta =
            (25.0 * self.opts.inprobeint as f64 * (self.stats.inprobingphases as f64 + 9.0).log10())
                as i64;
        self.lim.inprobe = self.stats.conflicts + delta;

        crate::PHASE!(
            "probe-phase",
            self.stats.inprobingphases,
            "new limit at {} conflicts after {} conflicts",
            self.lim.inprobe,
            delta
        );

        self.last.inprobe.reductions = self.stats.reductions;
    }
}

/*========================================================================*/

#[cfg(test)]
mod tests {
    use super::*;
    use crate::internal::Vals;
    use crate::flags::Flags;
    use crate::var::Var;

    /// Minimal 'Internal' setup sufficient for probing (all variables
    /// active, empty watches initially, 'vals' offset at 0 as in
    /// 'decompose.rs' tests).
    fn new_internal(max_var: i32) -> Internal {
        let mut internal = Internal::default();
        let nvars = (max_var + 1) as usize;
        internal.max_var = max_var;
        internal.vals = Vals::new(nvars);
        internal.marks = vec![0i8; nvars];
        internal.ftab = vec![Flags::default(); nvars];
        for f in internal.ftab.iter_mut() {
            f.status = Flags::ACTIVE;
        }
        internal.vtab = vec![Var::default(); nvars];
        internal.parents = vec![0i32; nvars];
        internal.ptab = vec![-1i32; 2 * nvars];
        internal.btab = vec![0i64; nvars];
        internal.phases.saved = vec![-1i8; nvars];
        internal.phases.forced = vec![0i8; nvars];
        internal.phases.target = vec![0i8; nvars];
        internal.phases.best = vec![0i8; nvars];
        internal.phases.prev = vec![0i8; nvars];
        internal.stats.vars_active = max_var as i64;
        internal.init_watches();
        internal.opts.quiet = 1;
        internal
    }

    fn add_clause(internal: &mut Internal, redundant: bool, literals: Vec<i32>) -> *mut Clause {
        internal.clause_id += 1;
        let id = internal.clause_id;
        let c = Clause::new_alloc(id, redundant, 0, &literals);
        // SAFETY: 'c' was just allocated by 'new_alloc'.
        let size = unsafe { ClauseRef::from_raw(c) }.size();
        internal.clauses.push(c);
        internal.stats.clauses_now_total += 1;
        internal.stats.clauses += 1;
        if redundant {
            internal.stats.clauses_now_red += 1;
            internal.stats.clauses_redundant += 1;
        } else {
            internal.stats.irredundant_literals += size as i64;
            internal.stats.clauses_now_irr += 1;
            internal.stats.clauses_irredundant += 1;
        }
        internal.watch_clause(c);
        c
    }

    fn drop_clauses(internal: &Internal) {
        for &c in internal.clauses.iter() {
            unsafe { crate::clause::Clause::free_alloc(c) };
        }
    }

    #[test]
    fn test_inprobing_predicate() {
        let mut internal = new_internal(2);
        internal.opts.inprobing = 1;
        internal.opts.inprocessing = 1;
        internal.lim.inprobe = 10;
        internal.stats.conflicts = 9;
        assert!(!internal.inprobing());

        internal.stats.conflicts = 10;
        assert!(internal.inprobing());

        // No reduction since the last inprobing phase: suppress.
        internal.stats.inprobingphases = 1;
        internal.stats.reductions = 7;
        internal.last.inprobe.reductions = 7;
        assert!(!internal.inprobing());

        // Disabled inprobing wins over everything.
        internal.last.inprobe.reductions = 3;
        internal.opts.inprobing = 0;
        assert!(!internal.inprobing());
    }

    #[test]
    fn test_parent_reason_literal_roundtrip() {
        let mut internal = new_internal(3);
        internal.set_parent_reason_literal(2, 3);
        assert_eq!(internal.get_parent_reason_literal(2), 3);
        assert_eq!(internal.get_parent_reason_literal(-2), -3);
        internal.set_parent_reason_literal(-2, 1);
        // Stored negated in 'parents', read back with the sign of the lit.
        assert_eq!(internal.parents[2], -1);
        assert_eq!(internal.get_parent_reason_literal(-2), 1);
        assert_eq!(internal.get_parent_reason_literal(2), -1);
        internal.set_parent_reason_literal(-2, 0);
        assert_eq!(internal.get_parent_reason_literal(-2), 0);
    }

    #[test]
    fn test_is_binary_clause() {
        let mut internal = new_internal(3);
        let mut a = 0;
        let mut b = 0;

        let c1 = add_clause(&mut internal, false, vec![-1, 2]);
        assert!(internal.is_binary_clause(c1, &mut a, &mut b));
        assert_eq!((a, b), (-1, 2));

        // Three unassigned literals: not binary for probing purposes.
        let c2 = add_clause(&mut internal, false, vec![1, 2, 3]);
        assert!(!internal.is_binary_clause(c2, &mut a, &mut b));

        // A satisfied literal disqualifies the clause.
        internal.set_val(1, 1);
        let c3 = add_clause(&mut internal, false, vec![1, 2]);
        assert!(!internal.is_binary_clause(c3, &mut a, &mut b));

        // Only one unassigned literal (the other is false): not binary.
        let c4 = add_clause(&mut internal, false, vec![-1, -2]);
        // val(-1) < 0 (1 true), val(-2) == 0: only '-2' is unassigned.
        assert!(!internal.is_binary_clause(c4, &mut a, &mut b));

        drop_clauses(&internal);
    }

    #[test]
    fn test_generate_and_next_probe_order() {
        let mut internal = new_internal(3);
        add_clause(&mut internal, false, vec![-1, 2]);
        add_clause(&mut internal, false, vec![-1, 3]);

        internal.generate_probes();
        // Roots scheduled: 1 (negated occs 2), -2 (1), -3 (1).  Sorted by
        // increasing negated occurrences and taken from the back, so the
        // probe with the most negated occurrences comes first.
        assert_eq!(internal.probes.len(), 3);
        assert_eq!(internal.next_probe(), 1);
        assert_eq!(internal.next_probe(), -3);
        assert_eq!(internal.next_probe(), -2);
        // Schedule exhausted and regenerated empty on the second pass is
        // handled by 'next_probe' returning 0 only after a fruitless
        // regeneration; here all probes were 'propfixed' < fixed, so a
        // fresh generation would reschedule them.  Just check the stack
        // is drained (popping above took the scheduled ones).
        assert!(internal.probes.is_empty());

        drop_clauses(&internal);
    }

    #[test]
    fn test_probe_propagate2_ticks_use_pointer_size_cache_lines() {
        // Upstream charges 'cache_lines (ws.size (),
        // sizeof (const_watch_iterator *))' (legacy/src/probe.cpp:391),
        // i.e. 8 bytes per watch, not 'sizeof (Watch)' (16).  With nine
        // watches on the propagated literal the charges differ:
        // '1 + (9*8+127)/128 = 2' here vs '1 + (9*16+127)/128 = 3' with
        // the wrong size, which makes the probe effort limit fire one
        // probe earlier than upstream (the phpfunc9 divergence).
        let mut internal = new_internal(10);
        internal.set_mode(Mode::Probe);
        for k in 2..=10 {
            add_clause(&mut internal, false, vec![-1, k]);
            internal.set_val(k, 1); // blocking literal true: watch is skipped
        }
        internal.probe_assign_decision(1);
        internal.probe_propagate2();
        assert_eq!(internal.stats.ticks_probe, 2);
        drop_clauses(&internal);
    }

    #[test]
    fn test_probe_propagate_ticks_use_pointer_size_cache_lines() {
        // Both the binary drain in 'probe_propagate2'
        // (legacy/src/probe.cpp:391) and the long-clause drain in
        // 'probe_propagate' (legacy/src/probe.cpp:427) charge
        // pointer-size cache lines: '2 + 2 = 4' ticks for nine watches
        // (the 'sizeof (Watch)' charge would give '3 + 3 = 6').
        let mut internal = new_internal(10);
        internal.set_mode(Mode::Probe);
        internal.set_val(2, 1); // blocking literal true: watches are skipped
        for _ in 0..9 {
            add_clause(&mut internal, false, vec![-1, 2, 3]);
        }
        internal.probe_assign_decision(1);
        assert!(internal.probe_propagate());
        assert_eq!(internal.stats.ticks_probe, 4);
        drop_clauses(&internal);
    }

    #[test]
    fn test_probehbr_lrat_chains() {
        let mut internal = new_internal(3);
        internal.lrat = true;
        internal.opts.probehbr = 0;
        internal.unit_clauses_idx = vec![0; 2 * 4];

        internal.init_probehbr_lrat();
        let size = 2 * (1 + 3usize);
        assert_eq!(internal.probehbr_chains.len(), size);
        assert_eq!(internal.probehbr_chains[0].len(), size);

        // Store a chain for (lit=1, uip=-2), then read it back: the unit
        // id of '-uip' = 2 is appended.
        internal.lrat_chain = vec![7, 8];
        internal.set_probehbr_lrat(1, -2);
        assert!(internal.lrat_chain.is_empty());
        let li = internal.vlit(1);
        let ui = internal.vlit(-2);
        assert_eq!(internal.probehbr_chains[li][ui], vec![7, 8]);

        internal.set_val(2, 1); // val(-2) < 0
        let uidx = internal.vlit(2);
        internal.unit_clauses_idx[uidx] = 99;
        internal.get_probehbr_lrat(1, -2);
        assert_eq!(internal.lrat_chain, vec![7, 8, 99]);

        internal.clean_probehbr_lrat();
        assert!(internal.probehbr_chains[li][ui].is_empty());
    }

    #[test]
    fn test_hyper_binary_resolve_subsumes_reason() {
        let mut internal = new_internal(4);
        internal.set_mode(Mode::Probe);
        internal.opts.probehbr = 1;

        let c1 = add_clause(&mut internal, false, vec![-1, 2]);
        let c2 = add_clause(&mut internal, false, vec![-2, 3]);

        // Implication tree 1 -> 2 -> 3 on decision level 1.
        internal.probe_assign_decision(1);
        internal.probe_reason = c1;
        internal.probe_assign(2, 1);
        internal.probe_reason = c2;
        internal.probe_assign(3, 2);

        // Reason (4, -1, -2, -3) forces 4; its dominator is 1, and -1 is
        // contained in the reason, so the resolvent (-1, 4) subsumes it.
        let reason = add_clause(&mut internal, false, vec![4, -1, -2, -3]);
        let dom = internal.hyper_binary_resolve(reason);
        assert_eq!(dom, 1);
        assert_eq!(internal.stats.hbrs, 1);
        assert_eq!(internal.stats.hbr_subsuming, 1);
        assert_eq!(internal.stats.hbr_redundant, 0);
        assert!(unsafe { ClauseRef::from_raw(reason) }.garbage());

        let resolvent = internal.probe_reason;
        assert!(!resolvent.is_null());
        let resolvent = unsafe { ClauseRef::from_raw(resolvent) };
        assert_eq!(resolvent.lits_iter().collect::<Vec<_>>(), vec![-1, 4]);
        assert!(!resolvent.redundant());
        assert!(!resolvent.hyper());
        assert!(internal.clause.is_empty());

        drop_clauses(&internal);
    }

    #[test]
    fn test_probe_finds_failed_literal() {
        let mut internal = new_internal(3);
        internal.opts.probe = 1;
        internal.opts.probehbr = 1;
        internal.opts.probeeffort = 8;
        internal.opts.probethresh = 0;
        internal.opts.preprocessinit = 2_000_000;

        // 1 -> 2 -> 3 -> -1, so 1 is a failed literal.  Only 1 is a
        // scheduled root initially (2 and 3 occur in both phases in
        // binary clauses); after learning the unit -1 the schedule is
        // regenerated and -3 and 2 are probed unsuccessfully as well.
        add_clause(&mut internal, false, vec![-1, 2]);
        add_clause(&mut internal, false, vec![-2, 3]);
        add_clause(&mut internal, false, vec![-1, -3]);

        assert!(internal.probe());
        assert!(!internal.unsat);
        assert_eq!(internal.stats.probed, 3);
        assert_eq!(internal.stats.failed_literals, 1);
        assert_eq!(internal.stats.probe_failed_literals, 1);
        assert_eq!(internal.stats.probingrounds, 1);
        // The failed literal was learned as a unit at the root.
        assert!(internal.val(1) < 0);
        assert!(internal.val(-1) > 0);
        assert_eq!(internal.level, 0);
        assert_eq!(internal.trail, vec![-1]);
        assert!(!internal.in_mode(Mode::Probe));

        drop_clauses(&internal);
    }

    #[test]
    fn test_inprobe_unsat_early_return() {
        let mut internal = new_internal(2);
        internal.unsat = true;
        internal.inprobe(true);
        assert_eq!(internal.stats.inprobingphases, 0);
    }
}
