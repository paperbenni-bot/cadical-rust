// Ported from legacy/src/propagate.cpp and legacy/src/propagate.hpp

use crate::clause::Clause;
use crate::internal::{Internal, Mode};
use crate::watch::Watch;

/// `__builtin_prefetch (ptr, 0, 1)` hint (upstream propagate.cpp:158):
/// bring the cache line containing `ptr` in for writing.  Pure hint,
/// no architectural effect; a no-op off x86_64.  The asm is not marked
/// `pure`, so the compiler cannot drop or merge it; no memory clobber
/// is needed since a prefetch neither reads nor writes memory
/// architecturally (and never faults).
#[inline(always)]
fn prefetch_t0(ptr: usize) {
    #[cfg(target_arch = "x86_64")]
    unsafe {
        core::arch::asm!(
            "prefetcht0 [{ptr}]",
            ptr = in(reg) ptr,
            options(nostack),
        );
    }
    #[cfg(not(target_arch = "x86_64"))]
    let _ = ptr;
}

impl Internal {
    // If chronological backtracking is used the actual assignment level
    // might be lower than the current decision level. In this case the
    // assignment level is defined as the maximum level of the literals in
    // the reason clause except the literal for which the clause is a
    // reason.  This function determines this assignment level. For
    // non-chronological backtracking as in classical CDCL this function
    // always returns the current decision level, the concept of assignment
    // level does not make sense, and accordingly this function can be
    // skipped.
    //
    // In case of external propagation, it is implicitly assumed that the
    // assignment level is the level of the literal (since the reason
    // clause, i.e., the set of other literals, is unknown).
    pub fn assignment_level(&self, lit: i32, reason: *mut Clause) -> i32 {
        if reason.is_null() || reason == self.external_reason {
            return self.level;
        }

        let mut res = 0;

        for &other in unsafe { (*reason).lits().iter() } {
            if other == lit {
                continue;
            }
            debug_assert!(self.val(other) != 0);
            let tmp = self.var(other).level;
            if tmp > res {
                res = tmp;
            }
        }

        res
    }

    // calculate lrat_chain
    //
    pub fn build_chain_for_units(&mut self, lit: i32, reason: *mut Clause, forced: bool) {
        if !self.lrat {
            return;
        }
        if self.assignment_level(lit, reason) != 0 && !forced {
            return;
        }
        assert!(self.lrat_chain.is_empty());
        for &reason_lit in unsafe { (*reason).lits().iter() } {
            if lit == reason_lit {
                continue;
            }
            assert!(self.val(reason_lit) != 0);
            let signed_reason_lit = self.val(reason_lit) as i32 * reason_lit;
            let id = self.unit_id(signed_reason_lit);
            self.lrat_chain.push(id);
        }
        let id = unsafe { (*reason).id };
        self.lrat_chain.push(id);
    }

    // same code as above but reason is assumed to be conflict and lit is not
    // needed
    //
    pub fn build_chain_for_empty(&mut self) {
        if !self.lrat || !self.lrat_chain.is_empty() {
            return;
        }
        assert!(self.level == 0 || self.in_mode(Mode::Backbone));
        assert!(self.lrat_chain.is_empty());
        assert!(!self.conflict.is_null());
        let conflict = self.conflict;
        crate::LOG!(conflict, "lrat for global empty clause with conflict");
        for &lit in unsafe { (*conflict).lits().iter() } {
            debug_assert!(self.val(lit) < 0);
            let id = self.unit_id(-lit);
            self.lrat_chain.push(id);
        }
        let id = unsafe { (*conflict).id };
        self.lrat_chain.push(id);
    }

    /*------------------------------------------------------------------------*/

    #[inline(always)]
    pub fn search_assign(&mut self, lit: i32, reason: *mut Clause) {
        if self.level != 0 {
            self.require_mode(Mode::Search);
        }

        // Compute the variable index once and read the flag/variable
        // tables directly (instead of re-deriving it through
        // 'flags'/'var_mut' on every access) in this hot path.
        let idx = self.vidx(lit);
        let iu = idx as usize;
        // In-function asserts mirror upstream C++ 'assert's, which
        // vanish under 'NDEBUG'; hence 'debug_assert!' in this hot path.
        debug_assert!(!self.ftab[iu].unused());
        let from_external = reason == self.external_reason;
        debug_assert!(self.val(idx) == 0);
        debug_assert!(
            !self.ftab[iu].eliminated()
                || reason == self.decision_reason
                || reason == self.external_reason
        );
        debug_assert!(
            !self.lrat
                || self.level != 0
                || reason == self.external_reason
                || reason == self.decision_reason
                || !self.lrat_chain.is_empty()
        );
        // The following cases are explained in the two comments above before
        // 'decision_reason' and 'assignment_level'.
        //
        // External decision reason means that the propagation was done by
        // an external propagation and the reason clause not known (yet).
        // In that case it is assumed that the propagation is NOT out of
        // order (i.e. lit_level = level), because due to lazy explanation,
        // we can not calculate the real assignment level.
        // The function assignment_level () will also assign the current
        // level to literals with external reason.
        let mut reason = reason;
        let lit_level;
        if reason.is_null() {
            lit_level = 0; // unit
        } else if reason == self.decision_reason {
            lit_level = self.level;
            reason = std::ptr::null_mut();
        } else {
            lit_level = self.assignment_level(lit, reason);
        }
        if lit_level == 0 {
            reason = std::ptr::null_mut();
        }

        let trail_size = self.trail.len() as i32;
        {
            let v = &mut self.vtab[iu];
            v.level = lit_level;
            v.trail = trail_size;
            v.reason = reason as usize;
        }
        debug_assert!((self.num_assigned as i64) < self.max_var as i64);
        debug_assert!(self.num_assigned == self.trail.len());
        self.num_assigned += 1;
        if lit_level == 0 && !from_external {
            self.learn_unit_clause(lit); // increases 'stats.fixed'
        }
        debug_assert!(lit_level != 0 || !from_external);
        let tmp = crate::util::sign(lit) as i8;
        self.set_val(idx, tmp);
        debug_assert!(self.val(lit) > 0); // Just a bit paranoid but useful.
        debug_assert!(self.val(-lit) < 0); // Ditto.
        if !self.searching_lucky_phases {
            self.phases.saved[iu] = tmp; // phase saving during search
        }
        self.trail.push(lit);
        if crate::logging::LOGGING {
            if lit_level == 0 {
                crate::LOG!("root-level unit assign {} @ 0", lit);
            } else {
                crate::LOG!(reason, "search assign {} @ {}", lit, lit_level);
            }
        }

        // Restore the upstream first-watch prefetch
        // (legacy/src/propagate.cpp:154-160): 'propagate' is about to
        // scan 'watches (-lit)', so hint its first entry into cache.
        // (Next-clause pipelining in the watch loop was trialed and
        // reverted: +8% php9 / +3% rand3 spot medians.)
        if self.watching() {
            if let Some(ws) = self.wtab.get(self.vlit(-lit)) {
                if !ws.is_empty() {
                    prefetch_t0(ws.as_ptr() as usize);
                }
            }
        }

        self.lrat_chain.clear();
    }

    /*------------------------------------------------------------------------*/

    // External versions of 'search_assign' which are not inlined.  They
    // either are used to assign unit clauses on the root-level, in 'decide'
    // to assign a decision or in 'analyze' to assign the literal 'driven'
    // by a learned clause.  This happens far less frequently than the
    // 'search_assign' above, which is called directly in 'propagate' below
    // and thus is inlined.

    pub fn assign_unit(&mut self, lit: i32) {
        assert!(self.level == 0);
        self.search_assign(lit, std::ptr::null_mut());
    }

    // Just assume the given literal as decision (increase decision level
    // and assign it).  This is used below in 'decide'.

    pub fn search_assume_decision(&mut self, decision: i32) {
        self.require_mode(Mode::Search);
        assert!(self.propagated == self.trail.len());
        self.new_trail_level(decision);
        self.notify_decision();
        crate::LOG!("search decide {}", decision);
        let decision_reason = self.decision_reason;
        self.search_assign(decision, decision_reason);
    }

    pub fn search_assign_driving(&mut self, lit: i32, c: *mut Clause) {
        self.require_mode(Mode::Search);
        self.search_assign(lit, c);
        self.notify_assignments();
    }

    pub fn search_assign_external(&mut self, lit: i32) {
        self.require_mode(Mode::Search);
        let external_reason = self.external_reason;
        self.search_assign(lit, external_reason);
        self.notify_assignments();
    }

    /*------------------------------------------------------------------------*/

    // The 'propagate' function is usually the hot-spot of a CDCL SAT
    // solver. The 'trail' stack saves assigned variables and is used here
    // as BFS queue for checking clauses with the negation of assigned
    // variables for being in conflict or whether they produce additional
    // assignments.
    //
    // This version of 'propagate' uses lazy watches and keeps two watched
    // literals at the beginning of the clause.  We also use 'blocking
    // literals' to reduce the number of times clauses have to be visited
    // (2008 JSAT paper by Chu, Harwood and Stuckey).  The watches know if a
    // watched clause is binary, in which case it never has to be visited.
    // If a binary clause is falsified we continue propagating.
    //
    // Finally, for long clauses we save the position of the last watch
    // replacement in 'pos', which in turn reduces certain quadratic
    // accumulated propagation costs (2013 JAIR article by Ian Gent) at the
    // expense of four more bytes for each clause.

    pub fn propagate(&mut self) -> bool {
        if self.level != 0 {
            self.require_mode(Mode::Search);
        }
        assert!(!self.unsat);
        crate::LOG!("starting propagate");
        // START (propagate): time profiling is not ported yet.
        // IPASIR-UP: activate newly imported literals first.
        if !self.imports.is_empty() {
            self.activating_all_new_imported_literals();
        }

        // Updating statistics counter in the propagation loops is costly so
        // we delay until propagation ran to completion.
        //
        let before = self.propagated;
        let mut ticks: i64 = 0;

        while self.conflict.is_null() && self.propagated != self.trail.len() {
            // Invariant: `propagated < trail.len()` here (loop condition;
            // `propagated` only advances by one below), so the unchecked
            // read is safe. It is re-derived each iteration because
            // `search_assign` may push to `trail` (reallocating it); no
            // trail pointer is held across the inner loop.
            let lit = -unsafe { *self.trail.get_unchecked(self.propagated) };
            self.propagated += 1;
            crate::LOG!("propagating {}", -lit);
            let widx = self.vlit(lit);

            // Compact the watch list of `lit` in place through `base`.
            // Invariants keeping `base` valid for the whole compaction,
            // including across the `&mut self` calls below:
            //  - `wtab` itself never resizes during propagation (no new
            //    variables or watch tables are created here), and
            //    `widx < wtab.len()` for every internal literal (same
            //    invariant the previous checked `wtab[widx]` relied on).
            //  - This list never grows: `watch_literal` pushes to the
            //    replacement literal's list, and that literal differs
            //    from `lit` (see `r != lit` at the `v == 0` branch:
            //    `val(r) == 0` vs `val(lit) < 0`; `s != lit` in the chrono
            //    branch: `level(s) > level(lit)` singles out a different
            //    variable), so the push targets another list/allocation.
            //  - `search_assign` (binary/unit assignments) and
            //    `build_chain_for_units` touch values/`trail`/LRAT state
            //    only, never `wtab`.
            // `eow` is the list length at entry; slots are only read and
            // written within `[0, eow)`.
            // Raw slot pointer only: no `&mut` into `wtab` is held across
            // the `&mut self` calls in the loop below.
            let slot = unsafe { self.wtab.as_mut_ptr().add(widx) };
            let base = unsafe { (*slot).as_mut_ptr() };
            let eow = unsafe { (*slot).len() };
            let mut j: usize = 0;
            let mut i: usize = j;
            ticks += 1 + self.cache_lines(eow * std::mem::size_of::<Watch>());

            while i != eow {
                // `j <= i < eow`, so both accesses are in bounds. Copy
                // `w` out first: `&mut self` calls below may compact
                // other lists but never rewrite this slot while in use.
                // Skip the self-copy when `j == i` (no watch dropped yet).
                let w = unsafe { *base.add(i) };
                if j != i {
                    unsafe { *base.add(j) = w; }
                }
                i += 1;
                j += 1;
                let b = self.val(w.blit);
                crate::LOG!(w.clause, "checking");

                if b > 0 {
                    continue; // blocking literal satisfied
                }

                if w.binary() {
                    // Binary clauses are treated separately since they do not
                    // require to access the clause at all (only during
                    // conflict analysis, and there also only to simplify the
                    // code).
                    if b < 0 {
                        self.conflict = w.clause; // but continue ...
                    } else {
                        self.build_chain_for_units(w.blit, w.clause, false);
                        self.search_assign(w.blit, w.clause);
                        // lrat_chain.clear (); done in search_assign
                        ticks += 1;
                    }
                } else {
                    debug_assert!(unsafe { (*w.clause).size } > 2);

                    if !self.conflict.is_null() {
                        break; // Stop if there was a binary conflict already.
                    }

                    // The cache line with the clause data is forced to be
                    // loaded here and thus this first memory access below is
                    // the real hot-spot of the solver.  Note, that this check
                    // is positive very rarely and thus branch prediction
                    // should be almost perfect here.

                    ticks += 1;

                    let clause = w.clause;

                    if unsafe { (*clause).garbage() } {
                        j -= 1;
                        continue;
                    }

                    let lits: *mut i32 = unsafe { (*clause).lits_mut().as_mut_ptr() };
                    debug_assert!(unsafe { *lits == lit || *lits.add(1) == lit });

                    // Simplify code by forcing 'lit' to be the second literal
                    // in the clause.  This goes back to MiniSAT.  We use a
                    // branch-less version for conditionally swapping the
                    // first two literals, since it turned out to be
                    // substantially faster than
                    //
                    //  if (lits[0] == lit) swap (lits[0], lits[1]);
                    //
                    // which achieves the same effect, but needs a branch.
                    //
                    let other = unsafe { *lits } ^ unsafe { *lits.add(1) } ^ lit;
                    let u = self.val(other); // value of the other watch

                    if u > 0 {
                        // `j >= 1`: `j` was incremented for `w` above.
                        unsafe { (*base.add(j - 1)).blit = other; } // satisfied, just replace blit
                    } else {
                        // This follows Ian Gent's (JAIR'13) idea of saving the
                        // position of the last watch replacement.  In essence
                        // it needs two copies of the default search for a
                        // watch replacement (in essence the code in the
                        // 'if (v < 0) { ... }' block below), one starting at
                        // the saved position until the end of the clause and
                        // then if that one failed to find a replacement
                        // another one starting at the first non-watched
                        // literal until the saved position.

                        let size = unsafe { (*clause).size } as usize;
                        let middle = unsafe { (*clause).pos } as usize;
                        let mut k = middle;

                        // Find replacement watch 'r' at position 'k' with
                        // value 'v'.
                        debug_assert!(2 <= k);
                        crate::LOG!(clause, "search starting at {}", unsafe { (*clause).pos });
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
                            // need second search starting at the head?

                            k = 2;
                            debug_assert!((unsafe { (*clause).pos } as usize) <= size);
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

                        unsafe { (*clause).pos = k as i32 }; // always save position

                        debug_assert!(2 <= k);
                        debug_assert!(k <= size);

                        if v > 0 {
                            // Replacement satisfied, so just replace 'blit'.
                            // `j >= 1` as above; replacement `r` has
                            // `val(r) > 0` while `val(lit) < 0`, so
                            // `r != lit` (used by the `base` invariant).

                            unsafe { (*base.add(j - 1)).blit = r; }
                        } else if v == 0 {
                            // Found new unassigned replacement literal to be
                            // watched. Here `val(r) == 0` while `val(lit) < 0`,
                            // hence `r != lit`: `watch_literal` pushes to a
                            // different list than the one compacted via `base`.

                            crate::LOG!(clause, "unwatch {} in", lit);

                            unsafe {
                                *lits.add(0) = other;
                                *lits.add(1) = r;
                                *lits.add(k) = lit;
                            }

                            self.watch_literal(r, lit, clause);

                            j -= 1; // Drop this watch from the watch list of 'lit'.

                            ticks += 1;
                        } else if u == 0 {
                            debug_assert!(v < 0);

                            // The other watch is unassigned ('!u') and all
                            // other literals assigned to false (still
                            // 'v < 0'), thus we found a unit.
                            //
                            self.build_chain_for_units(other, clause, false);
                            self.search_assign(other, clause);
                            // lrat_chain.clear (); done in search_assign
                            ticks += 1;

                            // Similar code is in the implementation of the
                            // SAT'18 paper on chronological backtracking but
                            // in our experience, this code first does not
                            // really seem to be necessary for correctness,
                            // and further does not improve running time
                            // either.
                            //
                            if self.opts.chrono > 1 {
                                let other_level = self.var(other).level;
                                let lit_level = self.var(lit).level;

                                if other_level > lit_level {
                                    // The assignment level of the new unit
                                    // 'other' is larger than the assignment
                                    // level of 'lit'.  Thus we should find
                                    // another literal in the clause at that
                                    // higher assignment level and watch that
                                    // instead of 'lit'.

                                    debug_assert!(size > 2);

                                    let mut s: i32 = 0;
                                    let mut pos: usize = 2;

                                    while pos < size {
                                        s = unsafe { *lits.add(pos) };
                                        if self.var(s).level == other_level {
                                            break;
                                        }
                                        pos += 1;
                                    }

                                    debug_assert!(s != 0);
                                    debug_assert!(pos < size);

                                    // `level(s) == other_level > lit_level`
                                    // excludes `s == ±lit` (same variable
                                    // would share `lit_level`), so this push
                                    // targets a different list than `base`'s.
                                    crate::LOG!(clause, "unwatch {} in", lit);
                                    unsafe {
                                        *lits.add(pos) = lit;
                                        *lits.add(0) = other;
                                        *lits.add(1) = s;
                                    }
                                    self.watch_literal(s, lit, clause);

                                    j -= 1; // Drop this watch from the watch list of 'lit'.
                                }
                            }
                        } else {
                            debug_assert!(u < 0);
                            debug_assert!(v < 0);

                            // The other watch is assigned false ('u < 0') and
                            // all other literals as well (still 'v < 0'),
                            // thus we found a conflict.

                            self.conflict = clause;
                            break;
                        }
                    }
                }
            }

            // Truncate only inside this guard (watch-truncation bug fix):
            // on an early `break`, `j == i < eow` means the tail is
            // already in place at its final length and must be kept.
            if j != i {
                while i != eow {
                    unsafe { *base.add(j) = *base.add(i); }
                    j += 1;
                    i += 1;
                }
                unsafe { self.wtab.get_unchecked_mut(widx) }.truncate(j);
            }
        }

        if self.searching_lucky_phases {
            self.stats.ticks += ticks;
            if !self.conflict.is_null() {
                let _conflict = self.conflict;
                crate::LOG!(_conflict, "ignoring lucky conflict");
            }
        } else {
            // Avoid updating stats eagerly in the hot-spot of the solver.
            //
            self.stats.propagations_search += (self.propagated - before) as i64;
            self.stats.propagations += (self.propagated - before) as i64;
            if self.stable {
                self.stats.ticks_search_stable += ticks;
            } else {
                self.stats.ticks_search_unstable += ticks;
            }
            self.stats.ticks += ticks;

            if self.conflict.is_null() {
                self.no_conflict_until = self.propagated;
            } else {
                if self.stable {
                    self.stats.stable_conflicts += 1;
                }
                self.stats.conflicts += 1;

                let _conflict = self.conflict;
                crate::LOG!(_conflict, "conflict");

                // The trail before the current decision level was conflict
                // free.
                //
                self.no_conflict_until = self.control[self.level as usize].trail as usize;
            }
        }

        if !self.conflict.is_null() && self.randomized_deciding != 0 {
            self.randomized_deciding -= 1;
            if self.randomized_deciding == 0 {
                crate::VERBOSE!(3, "last random decision conflict");
            }
        }
        // STOP (propagate): time profiling is not ported yet.

        assert!(ticks >= 0);
        self.conflict.is_null()
    }

    /*------------------------------------------------------------------------*/

    // Repropagate without blocking literals ('propergate' in C++).
    pub fn propergate(&mut self) {
        assert!(self.conflict.is_null());
        assert!(self.propagated == self.trail.len());

        while self.propergated != self.trail.len() {
            // Invariant: `propergated < trail.len()` here (loop condition;
            // only advances by one below), so the unchecked read is safe.
            let lit = -unsafe { *self.trail.get_unchecked(self.propergated) };
            self.propergated += 1;
            crate::LOG!("propergating {}", -lit);
            let widx = self.vlit(lit);

            // Same `base` invariants as in `propagate` (see there): `wtab`
            // never resizes here, `widx` is in bounds, and this list never
            // grows -- the only push below is `watch_literal(r, ..)` with
            // `val(r) > 0` (asserted) vs `val(lit) < 0`, hence `r != lit`,
            // so it targets another list. This loop makes no assignments.
            let slot = unsafe { self.wtab.as_mut_ptr().add(widx) };
            let base = unsafe { (*slot).as_mut_ptr() };
            let eow = unsafe { (*slot).len() };
            let mut j: usize = 0;
            let mut i: usize = j;

            while i != eow {
                // `j <= i < eow`; skip the self-copy when `j == i`.
                let w = unsafe { *base.add(i) };
                if j != i {
                    unsafe { *base.add(j) = w; }
                }
                i += 1;
                j += 1;
                crate::LOG!(w.clause, "propergate");
                if w.binary() {
                    debug_assert!(self.val(w.blit) > 0);
                    continue;
                }
                let clause = w.clause;
                if unsafe { (*clause).garbage() } {
                    j -= 1;
                    continue;
                }

                let lits: *mut i32 = unsafe { (*clause).lits_mut().as_mut_ptr() };

                let other = unsafe { *lits } ^ unsafe { *lits.add(1) } ^ lit;
                let u = self.val(other);

                // TODO: check if u == 0 can happen.
                if u > 0 {
                    continue;
                }
                debug_assert!(u < 0);

                let size = unsafe { (*clause).size } as usize;
                let middle = unsafe { (*clause).pos } as usize;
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
                    debug_assert!((unsafe { (*clause).pos } as usize) <= size);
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

                debug_assert!(2 <= k);
                debug_assert!(k <= size);
                unsafe { (*clause).pos = k as i32; }

                debug_assert!(v > 0);

                crate::LOG!(clause, "unwatch {} in", lit);

                unsafe {
                    *lits.add(0) = other;
                    *lits.add(1) = r;
                    *lits.add(k) = lit;
                }

                self.watch_literal(r, lit, clause);

                j -= 1;
            }

            // Truncate only inside this guard, as in `propagate`.
            if j != i {
                while i != eow {
                    unsafe { *base.add(j) = *base.add(i); }
                    j += 1;
                    i += 1;
                }
                unsafe { self.wtab.get_unchecked_mut(widx) }.truncate(j);
            }
        }
    }
}
