// Ported from legacy/src/elim.cpp and legacy/src/elim.hpp

use crate::clause::{Clause, ClauseRef};
use crate::gates::GateType;
use crate::heap::{Heap, Less};
use crate::instantiate::Instantiator;
use crate::internal::Internal;
use std::cmp::Ordering;

/// The 'Eliminator' of 'elim.hpp' (shared by 'elim.cpp' and 'backward.cpp').
pub struct Eliminator {
    pub internal: *mut Internal,
    pub backward: Vec<*mut Clause>,
    pub gates: Vec<*mut Clause>,
    pub marked: Vec<i32>,
    pub definition_unit: i32,
    /// Tick accumulator ('ticks' in 'elim.hpp'), credited to
    /// 'stats.ticks_elim' (or 'stats.ticks_fastelim') and 'stats.ticks'
    /// at the end of an elimination round.
    pub ticks: i64,
    pub gatetype: i32,
    /// The schedule of the variables to eliminate ('ElimSchedule' in
    /// 'elim.hpp').
    ///
    /// This is a heap of the variables which are ordered by their elimination
    /// score (the 'elim_more' comparator of 'elim.cpp').  It is shared with
    /// the elimination code in 'elim.cpp' which updates the schedule whenever
    /// clauses are added or removed.
    pub schedule: Heap<ElimMore>,
}

/// The 'elim_more' heap comparator of 'elim.hpp'/'elim.cpp' as a
/// value functor capturing the 'Internal' pointer (like
/// 'ScoreSmaller'), so heap percolation compares scores by direct
/// inlinable calls instead of a boxed 'dyn Fn' virtual call.
pub struct ElimMore {
    pub internal: *mut Internal,
}

impl Less for ElimMore {
    #[inline]
    fn less(&self, a: u32, b: u32) -> bool {
        let s = elim_score(self.internal, a);
        let t = elim_score(self.internal, b);
        if s > t {
            return true;
        }
        if s < t {
            return false;
        }
        a > b
    }
}

/// The elimination score of a variable, which is used to order the variables
/// in the schedule of an elimination round ('compute_elim_score' and
/// 'elim_more' in 'elim.cpp').
///
/// The score is computed from the number of occurrences of the two literals of
/// the variable, which are stored in the 'noccs' table.  Since the number of
/// occurrences changes while an elimination round is running, the score is
/// always read from the current state of that table.
fn elim_score(internal: *mut Internal, lit: u32) -> f64 {
    unsafe {
        let vidx = lit as usize;
        if vidx > (*internal).max_var as usize {
            return 0.0;
        }
        let ntab = (*internal).ntab.as_ptr();
        if 2 * vidx + 1 >= (*internal).ntab.len() {
            return 0.0;
        }
        let pos = *ntab.add(2 * vidx) as f64;
        // Upstream 'compute_elim_score' (legacy/src/elim.cpp:24-27) sets
        // 'neg = noccs (-not_lit)' with 'not_lit = -alit', i.e. neg == pos;
        // replicate that (buggy) score: it determines elim schedule order.
        let neg = pos;
        if pos == 0.0 {
            return -neg;
        }
        if neg == 0.0 {
            return -pos;
        }
        let elimsum = (*internal).opts.elimsum as f64;
        let elimprod = (*internal).opts.elimprod as f64;
        let mut sum = 0.0;
        let mut prod = 0.0;
        if elimsum != 0.0 {
            sum = elimsum * (pos + neg);
        }
        if elimprod != 0.0 {
            prod = elimprod * (pos * neg);
        }
        prod + sum
    }
}

impl Eliminator {
    pub fn new(internal: *mut Internal) -> Self {
        // The comparator of the schedule is the 'elim_more' functor of
        // 'elim.cpp', which orders the variables by their elimination score.
        let schedule = Heap::new(ElimMore { internal });
        Eliminator {
            internal,
            backward: Vec::new(),
            gates: Vec::new(),
            marked: Vec::new(),
            definition_unit: 0,
            ticks: 0,
            gatetype: 0,
            schedule,
        }
    }

    /// Enqueue a clause for backward reasoning ('enqueue' in 'backward.cpp').
    pub fn enqueue(&mut self, c: *mut Clause) {
        if c.is_null() {
            return;
        }
        if !self.internal.is_null() && unsafe { (*self.internal).opts.elimbackward == 0 } {
            return;
        }
        unsafe {
            if (*c).enqueued() {
                return;
            }
            (*c).set_enqueued(true);
        }
        crate::LOG!(c, "backward enqueue");
        self.backward.push(c);
    }

    /// Dequeue the next clause for backward reasoning ('dequeue' in
    /// 'backward.cpp').
    pub fn dequeue(&mut self) -> *mut Clause {
        if self.backward.is_empty() {
            return std::ptr::null_mut();
        }
        let res = self.backward.remove(0);
        debug_assert!(!res.is_null());
        unsafe {
            debug_assert!((*res).enqueued());
            (*res).set_enqueued(false);
        }
        crate::LOG!(res, "backward dequeue");
        res
    }
}

impl Drop for Eliminator {
    fn drop(&mut self) {
        while !self.backward.is_empty() {
            self.dequeue();
        }
    }
}

impl Internal {
    /*------------------------------------------------------------------------*/

    // 'mark_eliminated' is canonical in 'flags.rs',
    // 'new_resolved_irredundant_clause' is canonical in 'clause.rs' and
    // 'scale' ('Internal::scale' of 'limit.cpp') is canonical in
    // 'internal.rs' (formerly the identical private 'elim_scale' copy
    // here).  'mark_redundant_clauses_with_eliminated_variables_as_garbage'
    // is 'elim.cpp'-internal upstream, so its single canonical copy
    // lives here and is shared with 'elimfast.rs' and 'block.rs'
    // (formerly identical private copies in those modules).

    /// Mark all redundant clauses with eliminated (or pure) variables as
    /// garbage ('mark_redundant_clauses_with_eliminated_variables_as_garbage'
    /// in 'elim.cpp'), charging 'ticks' as upstream does: one plus the
    /// cache lines of the clause-pointer array, plus one per clause.
    /// Callers in 'elim_round'/'elimfast_round' pass the eliminator
    /// ticks; the 'block' caller passes a discarded local, exactly as
    /// upstream 'block.cpp' leaves its local 'ticks' uncounted.
    pub(crate) fn mark_redundant_clauses_with_eliminated_variables_as_garbage(
        &mut self,
        ticks: &mut i64,
    ) {
        // Snapshot-length index loop: `mark_garbage` neither adds
        // clauses nor mutates literals; the inner scan only reads flags.
        let clauses_len = self.clauses.len();
        *ticks += 1
            + self.cache_lines_of(clauses_len, std::mem::size_of::<*mut Clause>());
        for ci in 0..clauses_len {
            *ticks += 1;
            let c = self.clauses[ci];
            // SAFETY: 'c' is a live clause owned by the solver; the
            // accesses below only read its header and literals.
            let c_ref = unsafe { ClauseRef::from_raw(c) };
            if c_ref.garbage() || !c_ref.redundant() {
                continue;
            }
            let mut clean = true;
            for lit in c_ref.lits_iter() {
                let f = self.flags(lit);
                if f.eliminated() {
                    clean = false;
                    break;
                }
                if f.pure() {
                    clean = false;
                    break;
                }
            }
            if !clean {
                self.mark_garbage(c);
            }
        }
    }

    /*------------------------------------------------------------------------*/

    // The elimination score of a variable ('compute_elim_score' in C++).
    // Used by the 'elim_more' comparator of the schedule heap (see the
    // free 'elim_score' function above, which duplicates this computation
    // for the comparator closure).

    pub fn compute_elim_score(&mut self, lit: u32) -> f64 {
        debug_assert!(1 <= lit);
        debug_assert!(lit <= self.max_var as u32);
        let pos = self.noccs_of(lit as i32) as f64;
        // Upstream bug emulation (see 'elim_score' above).
        let neg = pos;
        if pos == 0.0 {
            return -neg;
        }
        if neg == 0.0 {
            return -pos;
        }
        let mut sum = 0.0;
        let mut prod = 0.0;
        if self.opts.elimsum != 0 {
            sum = self.opts.elimsum as f64 * (pos + neg);
        }
        if self.opts.elimprod != 0 {
            prod = self.opts.elimprod as f64 * (pos * neg);
        }
        prod + sum
    }

    /*------------------------------------------------------------------------*/

    // Whether bounded variable elimination is scheduled right now
    // ('ineliminating' in C++).

    pub fn ineliminating(&mut self) -> bool {
        if self.opts.elim == 0 {
            return false;
        }
        if !self.preprocessing && self.opts.inprocessing == 0 {
            return false;
        }
        if self.preprocessing {
            debug_assert!(self.lim.preprocessing != 0);
        }

        // Respect (increasing) conflict limit.
        if self.lim.elim >= self.stats.conflicts {
            return false;
        }

        // Wait until there are new units or new removed variables.
        if self.last.elim.fixed < self.stats.vars_all_fixed {
            return true;
        }
        if self.last.elim.marked < self.stats.mark_elim {
            return true;
        }

        false
    }

    /*------------------------------------------------------------------------*/

    // Update the global elimination schedule after adding or removing a
    // clause ('elim_update_added_clause', 'elim_update_removed_lit' and
    // 'elim_update_removed_clause' in C++).

    pub fn elim_update_added_clause(&mut self, eliminator: &mut Eliminator, c: *mut Clause) {
        // SAFETY: 'c' is a live clause owned by the solver; the accesses
        // below only read its header and literals.
        let c_ref = unsafe { ClauseRef::from_raw(c) };
        debug_assert!(!c_ref.redundant());
        eliminator.ticks += 1;
        // Iterate the live literals directly: pushing to `occs(lit)`
        // reallocates that occurrence Vec, never this clause's literals.
        for lit in c_ref.lits_iter() {
            if !self.active(lit) {
                continue;
            }
            self.occs(lit).push(c);
            if self.frozen(lit) {
                continue;
            }
            *self.noccs(lit) += 1;
            let idx = lit.unsigned_abs();
            if eliminator.schedule.contains(idx) {
                eliminator.schedule.update(idx);
            }
        }
    }

    pub fn elim_update_removed_lit(&mut self, eliminator: &mut Eliminator, lit: i32) {
        if !self.active(lit) {
            return;
        }
        if self.frozen(lit) {
            return;
        }
        let score = self.noccs(lit);
        debug_assert!(*score > 0);
        *score -= 1;
        let idx = lit.unsigned_abs();
        if eliminator.schedule.contains(idx) {
            eliminator.schedule.update(idx);
        } else {
            crate::LOG!("rescheduling {} for elimination after removing clause", idx);
            eliminator.schedule.push_back(idx);
        }
    }

    pub fn elim_update_removed_clause(
        &mut self,
        eliminator: &mut Eliminator,
        c: *mut Clause,
        except: i32,
    ) {
        // SAFETY: 'c' is a live clause owned by the solver; the accesses
        // below only read its header and literals.
        let c_ref = unsafe { ClauseRef::from_raw(c) };
        debug_assert!(!c_ref.redundant());
        eliminator.ticks += 1;
        for lit in c_ref.lits_iter() {
            if lit == except {
                continue;
            }
            debug_assert!(lit != -except);
            self.elim_update_removed_lit(eliminator, lit);
        }
    }

    /*------------------------------------------------------------------------*/

    // Since we do not have watches we have to do our own unit propagation
    // during elimination as soon we find a unit clause
    // ('elim_propagate' in C++).

    pub fn elim_propagate(&mut self, eliminator: &mut Eliminator, root: i32) {
        debug_assert!(self.val(root) > 0);
        let mut work: Vec<i32> = Vec::new();
        let mut i = 0usize;
        work.push(root);
        while i < work.len() {
            let lit = work[i];
            i += 1;
            crate::LOG!("elimination propagation of {}", lit);
            debug_assert!(self.val(lit) > 0);
            // Snapshot-length index loops over the occurrence lists:
            // the bodies only mark garbage / update noccs / assign
            // units (`assign_unit` pushes no occurrence list) and
            // push to the local `work` Vec, never to `occs(±lit)`.
            let ns_len = self.occs(-lit).len();
            eliminator.ticks += 1
                + self.cache_lines_of(ns_len, std::mem::size_of::<*mut Clause>());
            for ni in 0..ns_len {
                let c = self.occs(-lit)[ni];
                // SAFETY: 'c' is a live clause in an occurrence list; the
                // accesses below only read its header and literals.
                let c_ref = unsafe { ClauseRef::from_raw(c) };
                if c_ref.garbage() {
                    continue;
                }
                eliminator.ticks += 1;
                let mut unit: i32 = 0;
                let mut satisfied: i32 = 0;
                for other in c_ref.lits_iter() {
                    let tmp = self.val(other);
                    if tmp < 0 {
                        continue;
                    }
                    if tmp > 0 {
                        satisfied = other;
                        break;
                    }
                    if unit != 0 {
                        unit = i32::MIN;
                    } else {
                        unit = other;
                    }
                }
                if satisfied != 0 {
                    crate::LOG!(
                        c,
                        "elimination propagation of {} finds {} satisfied",
                        lit,
                        satisfied
                    );
                    self.elim_update_removed_clause(eliminator, c, satisfied);
                    self.mark_garbage(c);
                } else if unit == 0 {
                    crate::LOG!("empty clause during elimination propagation of {}", lit);
                    self.conflict = c;
                    self.learn_empty_clause();
                    self.conflict = std::ptr::null_mut();
                    break;
                } else if unit != i32::MIN {
                    crate::LOG!(
                        "new unit {} during elimination propagation of {}",
                        unit,
                        lit
                    );
                    self.build_chain_for_units(unit, c, false);
                    self.assign_unit(unit);
                    work.push(unit);
                }
            }
            if self.unsat {
                break;
            }
            let ps_len = self.occs(lit).len();
            eliminator.ticks += 1
                + self.cache_lines_of(ps_len, std::mem::size_of::<*mut Clause>());
            for pi in 0..ps_len {
                let c = self.occs(lit)[pi];
                if unsafe { ClauseRef::from_raw(c) }.garbage() {
                    continue;
                }
                crate::LOG!(c, "elimination propagation of {} produces satisfied", lit);
                self.elim_update_removed_clause(eliminator, c, lit);
                self.mark_garbage(c);
            }
        }
    }

    /*------------------------------------------------------------------------*/

    // On-the-fly self-subsuming resolution during variable elimination
    // ('elim_on_the_fly_self_subsumption' in C++).

    pub fn elim_on_the_fly_self_subsumption(
        &mut self,
        eliminator: &mut Eliminator,
        c: *mut Clause,
        pivot: i32,
    ) {
        crate::LOG!(c, "pivot {} on-the-fly self-subsuming resolution", pivot);
        self.stats.eliminate_otf_str += 1;
        self.stats.strengthened += 1;
        debug_assert!(self.clause.is_empty());
        eliminator.ticks += 1;
        // SAFETY: 'c' is a live clause owned by the solver; only its
        // literals are read (the caller marks it garbage afterwards).
        for lit in unsafe { ClauseRef::from_raw(c) }.lits_iter() {
            if lit == pivot {
                continue;
            }
            let tmp = self.val(lit);
            debug_assert!(tmp <= 0);
            if tmp < 0 {
                continue;
            }
            self.clause.push(lit);
        }
        let r = self.new_resolved_irredundant_clause();
        self.elim_update_added_clause(eliminator, r);
        self.clause.clear();
        self.lrat_chain.clear();
        self.elim_update_removed_clause(eliminator, c, pivot);
        self.mark_garbage(c);
    }

    /*------------------------------------------------------------------------*/

    // Resolve two clauses on the pivot literal 'pivot'
    // ('resolve_clauses' in C++).  See the C++ comment for details: the
    // resolvent is built in the global 'clause' buffer and 'true' is
    // returned iff it is a non-trivial resolvent which still has to be
    // added (and is not tautological, satisfied, empty, a unit, or an
    // on-the-fly self-subsuming resolution).

    pub fn resolve_clauses(
        &mut self,
        eliminator: &mut Eliminator,
        c_in: *mut Clause,
        pivot_in: i32,
        d_in: *mut Clause,
        propagate_eagerly: bool,
    ) -> bool {
        debug_assert!(!unsafe { ClauseRef::from_raw(c_in) }.redundant());
        debug_assert!(!unsafe { ClauseRef::from_raw(d_in) }.redundant());
        eliminator.ticks += 2; // access of the 2 clauses

        self.stats.eliminate_resolved += 1;

        if unsafe { ClauseRef::from_raw(c_in) }.garbage()
            || unsafe { ClauseRef::from_raw(d_in) }.garbage()
        {
            return false;
        }

        let mut c = c_in;
        let mut d = d_in;
        let mut pivot = pivot_in;
        // SAFETY: 'c' and 'd' are live clauses owned by the solver; the
        // accesses below only read their headers and literals (the two
        // clauses are marked garbage later but never freed here).
        let (mut c_ref, mut d_ref) =
            unsafe { (ClauseRef::from_raw(c), ClauseRef::from_raw(d)) };
        if c_ref.size() > d_ref.size() {
            pivot = -pivot;
            std::mem::swap(&mut c, &mut d);
            std::mem::swap(&mut c_ref, &mut d_ref);
        }

        debug_assert!(self.level == 0);
        debug_assert!(self.clause.is_empty());

        let mut satisfied: i32 = 0;
        let mut tautological: i32 = 0;

        let mut s: i64 = 0;
        let mut t: i64 = 0;

        // First determine whether the first antecedent is satisfied, add
        // its literals to 'clause' and mark them (except for 'pivot').
        // The body pushes to `clause`/`analyzed` (separate Vecs) and
        // reads `val`; it never mutates this antecedent.
        for lit in c_ref.lits_iter() {
            if lit == pivot {
                s += 1;
                continue;
            }
            debug_assert!(lit != -pivot);
            let tmp = self.val(lit);
            if tmp > 0 {
                satisfied = lit;
                break;
            } else if tmp < 0 {
                if !self.lrat {
                    continue;
                }
                if self.flags(lit).seen {
                    continue;
                }
                self.analyzed.push(lit);
                self.flags_mut(lit).seen = true;
                let id = self.unit_id(-lit);
                self.lrat_chain.push(id);
                continue;
            } else {
                self.mark_lit(lit);
                self.clause.push(lit);
                s += 1;
            }
        }
        if satisfied != 0 {
            crate::LOG!(c, "satisfied by {} antecedent", satisfied);
            self.elim_update_removed_clause(eliminator, c, satisfied);
            self.mark_garbage(c);
            self.clause.clear();
            self.lrat_chain.clear();
            self.clear_analyzed_literals();
            self.unmark_clause_literals(c);
            return false;
        }

        // Then determine whether the second antecedent is satisfied, add
        // its literals to 'clause' and check for a clashing literal such
        // that the resolvent would be tautological.
        for lit in d_ref.lits_iter() {
            if lit == -pivot {
                t += 1;
                continue;
            }
            debug_assert!(lit != pivot);
            let tmp = self.val(lit);
            if tmp > 0 {
                satisfied = lit;
                break;
            } else if tmp < 0 {
                if !self.lrat {
                    continue;
                }
                if self.flags(lit).seen {
                    continue;
                }
                self.analyzed.push(lit);
                self.flags_mut(lit).seen = true;
                let id = self.unit_id(-lit);
                self.lrat_chain.push(id);
                continue;
            } else {
                // Upstream evaluates 'marked (lit)' once into 'tmp'
                // ('elim.cpp:364-370'); do the same instead of
                // re-reading the mark per branch.
                let m = self.marked_lit(lit);
                if m < 0 {
                    tautological = lit;
                    break;
                } else if m == 0 {
                    self.clause.push(lit);
                    t += 1;
                } else {
                    t += 1;
                }
            }
        }

        self.clear_analyzed_literals();
        self.unmark_clause_literals(c);
        let size = self.clause.len() as i64;

        if self.lrat {
            self.lrat_chain.push(d_ref.id());
            self.lrat_chain.push(c_ref.id());
        }

        if satisfied != 0 {
            crate::LOG!(d, "satisfied by {} antecedent", satisfied);
            self.elim_update_removed_clause(eliminator, d, satisfied);
            self.mark_garbage(d);
            self.clause.clear();
            self.lrat_chain.clear();
            return false;
        }

        crate::LOG!(c, "first antecedent");
        crate::LOG!(d, "second antecedent");

        if tautological != 0 {
            self.clause.clear();
            crate::LOG!("resolvent tautological on {}", tautological);
            self.lrat_chain.clear();
            return false;
        }

        if size == 0 {
            self.clause.clear();
            crate::LOG!("empty resolvent");
            self.learn_empty_clause(); // already clears lrat_chain
            return false;
        }

        if size == 1 {
            let unit = self.clause[0];
            crate::LOG!("unit resolvent {}", unit);
            self.clause.clear();
            self.assign_unit(unit); // already clears lrat_chain
            if propagate_eagerly {
                self.elim_propagate(eliminator, unit);
            }
            return false;
        }

        crate::LOG!("resolvent");
        debug_assert!(!self.lrat || !self.lrat_chain.is_empty());

        // Double self-subsuming resolution: the resolvent subsumes both
        // antecedents.
        if s > size && t > size {
            debug_assert!(s == size + 1);
            debug_assert!(t == size + 1);
            self.clause.clear();
            self.elim_on_the_fly_self_subsumption(eliminator, c, pivot);
            crate::LOG!(
                d,
                "double pivot {} on-the-fly self-subsuming resolution",
                -pivot
            );
            self.stats.eliminate_otf_sub += 1;
            self.stats.subsumed += 1;
            self.elim_update_removed_clause(eliminator, d, -pivot);
            self.mark_garbage(d);
            return false;
        }

        // Single self-subsuming resolution on 'c'.
        if s > size {
            debug_assert!(s == size + 1);
            self.clause.clear();
            self.elim_on_the_fly_self_subsumption(eliminator, c, pivot);
            return false;
        }

        // Single self-subsuming resolution on 'd'.
        if t > size {
            debug_assert!(t == size + 1);
            self.clause.clear();
            self.elim_on_the_fly_self_subsumption(eliminator, d, -pivot);
            return false;
        }

        if propagate_eagerly {
            self.lrat_chain.clear();
        }
        true
    }

    /*------------------------------------------------------------------------*/

    // Check whether the number of non-tautological resolvents on 'pivot'
    // is smaller or equal to the number of clauses with 'pivot' or
    // '-pivot' ('elim_resolvents_are_bounded' in C++).

    pub fn elim_resolvents_are_bounded(
        &mut self,
        eliminator: &mut Eliminator,
        pivot: i32,
    ) -> bool {
        let substitute = !eliminator.gates.is_empty();
        let resolve_gates = eliminator.definition_unit != 0;
        if substitute {
            crate::LOG!("trying to substitute {}", pivot);
        }

        self.stats.eliminate_tried += 1;

        debug_assert!(!self.unsat);
        debug_assert!(self.active(pivot));

        // Snapshot-length index loops over the occurrence lists,
        // re-fetching each element per iteration: resolving may push
        // to occurrence lists through 'elim_update_added_clause', but
        // resolvents (and on-the-fly self-subsuming resolvents) never
        // contain the pivot, so `occs(±pivot)` are never appended to
        // (and the snapshot lengths bound the iteration exactly as
        // the former clones did).
        let ps_len = self.occs(pivot).len();
        let ns_len = self.occs(-pivot).len();
        let pos = ps_len as i64;
        let neg = ns_len as i64;
        if pos == 0 || neg == 0 {
            return self.lim.elimbound >= 0;
        }
        let bound = pos + neg + self.lim.elimbound;

        crate::LOG!(
            "checking number resolvents on {} bounded by {} = {} + {} + {}",
            pivot,
            bound,
            pos,
            neg,
            self.lim.elimbound
        );

        let mut resolvents: i64 = 0;

        // loose assumption: stays in cache
        eliminator.ticks += 1
            + self.cache_lines_of(ps_len, std::mem::size_of::<*mut Clause>());
        eliminator.ticks += 1
            + self.cache_lines_of(ns_len, std::mem::size_of::<*mut Clause>());

        for pi in 0..ps_len {
            let c = self.occs(pivot)[pi];
            eliminator.ticks += 1;
            // SAFETY: 'c' is a live clause in an occurrence list; the
            // accesses below only read its header.
            let c_ref = unsafe { ClauseRef::from_raw(c) };
            debug_assert!(!c_ref.redundant());
            if c_ref.garbage() {
                continue;
            }
            // Upstream 'elim.cpp:514-515': an oversized antecedent makes
            // the pivot unbounded without resolving against it.  Without
            // this check 'resolve_clauses' below can produce an oversized
            // on-the-fly self-subsuming clause from such an antecedent,
            // whose later addition/removal churns the schedule/noccs of
            // all its literals (the adder-equivalence blowup).
            if c_ref.size() > self.opts.elimclslim {
                return false;
            }
            for di in 0..ns_len {
                let d = self.occs(-pivot)[di];
                eliminator.ticks += 1;
                // SAFETY: as for 'c' above.
                let d_ref = unsafe { ClauseRef::from_raw(d) };
                debug_assert!(!d_ref.redundant());
                if d_ref.garbage() {
                    continue;
                }
                if !resolve_gates && substitute && c_ref.gate() == d_ref.gate() {
                    continue;
                }
                // Upstream 'elim.cpp:523-524' (see above).
                if d_ref.size() > self.opts.elimclslim {
                    return false;
                }
                self.stats.eliminate_tried_res += 1;
                if self.resolve_clauses(eliminator, c, pivot, d, true) {
                    resolvents += 1;
                    let size = self.clause.len() as i64;
                    self.clause.clear();
                    crate::LOG!(
                        "now at least {} non-tautological resolvents on pivot {}",
                        resolvents,
                        pivot
                    );
                    if size > self.opts.elimclslim as i64 {
                        crate::LOG!(
                            "resolvent size {} too big after {} resolvents on {}",
                            size,
                            resolvents,
                            pivot
                        );
                        return false;
                    }
                    if resolvents > bound {
                        crate::LOG!("too many non-tautological resolvents on {}", pivot);
                        return false;
                    }
                } else if self.unsat {
                    return false;
                } else if self.val(pivot) != 0 {
                    return false;
                }
            }
        }

        crate::LOG!(
            "need {} <= {} non-tautological resolvents",
            resolvents,
            bound
        );

        true
    }

    /*------------------------------------------------------------------------*/

    // Add all resolvents on 'pivot' and connect them
    // ('elim_add_resolvents' in C++).

    pub fn elim_add_resolvents(&mut self, eliminator: &mut Eliminator, pivot: i32) {
        let substitute = !eliminator.gates.is_empty();
        let resolve_gates = eliminator.definition_unit != 0;
        if substitute {
            crate::LOG!(
                "substituting pivot {} by resolving with {} gate clauses",
                pivot,
                eliminator.gates.len()
            );
            self.stats.eliminate_substituted += 1;
        }
        match eliminator.gatetype {
            g if g == GateType::Equi as i32 => self.stats.eliminated_equivalent += 1,
            g if g == GateType::And as i32 => self.stats.eliminated_and += 1,
            g if g == GateType::Ite as i32 => self.stats.eliminated_ite += 1,
            g if g == GateType::Xor as i32 => self.stats.eliminated_xor += 1,
            g if g == GateType::Def as i32 => self.stats.eliminated_defs += 1,
            _ => {}
        }

        crate::LOG!("adding all resolvents on {}", pivot);

        debug_assert!(self.val(pivot) == 0);
        debug_assert!(!self.flags(pivot).eliminated());

        // Snapshot-length index loops (re-fetching each element):
        // resolvents never contain the pivot, so adding them pushes
        // only to `occs` lists of other literals, never to these two.
        let ps_len = self.occs(pivot).len();
        let ns_len = self.occs(-pivot).len();
        eliminator.ticks += 1
            + self.cache_lines_of(ps_len, std::mem::size_of::<*mut Clause>());
        eliminator.ticks += 1
            + self.cache_lines_of(ns_len, std::mem::size_of::<*mut Clause>());
        let mut resolvents: i64 = 0;
        for pi in 0..ps_len {
            let c = self.occs(pivot)[pi];
            eliminator.ticks += 1;
            if self.unsat {
                break;
            }
            // SAFETY: 'c' is a live clause in an occurrence list; the
            // accesses below only read its header.
            let c_ref = unsafe { ClauseRef::from_raw(c) };
            if c_ref.garbage() {
                continue;
            }
            for di in 0..ns_len {
                let d = self.occs(-pivot)[di];
                if self.unsat {
                    break;
                }
                // SAFETY: as for 'c' above.
                let d_ref = unsafe { ClauseRef::from_raw(d) };
                if d_ref.garbage() {
                    continue;
                }
                if !resolve_gates && substitute && c_ref.gate() == d_ref.gate() {
                    continue;
                }
                if !self.resolve_clauses(eliminator, c, pivot, d, false) {
                    continue;
                }
                debug_assert!(!self.lrat || !self.lrat_chain.is_empty());
                let r = self.new_resolved_irredundant_clause();
                self.elim_update_added_clause(eliminator, r);
                eliminator.enqueue(r);
                self.lrat_chain.clear();
                self.clause.clear();
                resolvents += 1;
            }
        }

        crate::LOG!("added {} resolvents to eliminate {}", resolvents, pivot);
        let _ = resolvents;
    }

    /*------------------------------------------------------------------------*/

    // Remove clauses with 'pivot' and '-pivot' by marking them as garbage
    // and push them on the extension stack
    // ('mark_eliminated_clauses_as_garbage' in C++).

    pub fn mark_eliminated_clauses_as_garbage(
        &mut self,
        eliminator: &mut Eliminator,
        pivot: i32,
        deleted_binary_clause: &mut bool,
    ) {
        debug_assert!(!self.unsat);

        crate::LOG!("marking irredundant clauses with {} as garbage", pivot);

        let substitute = eliminator.gates.len() as i64;
        if substitute != 0 {
            crate::LOG!("pushing {} gate clauses on extension stack", substitute);
        }
        let mut pushed: i64 = 0;

        // Snapshot-length index loop: the body marks garbage and
        // updates noccs/schedule, then the list is erased below.
        let ps_len = self.occs(pivot).len();
        eliminator.ticks += 1
            + self.cache_lines_of(ps_len, std::mem::size_of::<*mut Clause>());
        for pi in 0..ps_len {
            let c = self.occs(pivot)[pi];
            eliminator.ticks += 1;
            // SAFETY: 'c' is a live clause in an occurrence list; the
            // accesses below only read its header.
            let c_ref = unsafe { ClauseRef::from_raw(c) };
            if c_ref.garbage() {
                continue;
            }
            debug_assert!(!c_ref.redundant());
            if substitute == 0 || c_ref.gate() {
                if self.proof != 0 {
                    let proof = self.proof as *mut crate::proof::Proof;
                    unsafe { (*proof).weaken_minus_clause(c) };
                }
                if c_ref.size() == 2 {
                    *deleted_binary_clause = true;
                }
                if self.external != 0 {
                    self.push_clause_on_extension(pivot, c);
                }
                pushed += 1;
            }
            self.mark_garbage(c);
            self.elim_update_removed_clause(eliminator, c, pivot);
        }
        crate::occs::erase_occs(self.occs(pivot));

        crate::LOG!("marking irredundant clauses with {} as garbage", -pivot);

        let ns_len = self.occs(-pivot).len();
        eliminator.ticks += 1
            + self.cache_lines_of(ns_len, std::mem::size_of::<*mut Clause>());
        for di in 0..ns_len {
            let d = self.occs(-pivot)[di];
            eliminator.ticks += 1;
            // SAFETY: 'd' is a live clause in an occurrence list; the
            // accesses below only read its header.
            let d_ref = unsafe { ClauseRef::from_raw(d) };
            if d_ref.garbage() {
                continue;
            }
            debug_assert!(!d_ref.redundant());
            if substitute == 0 || d_ref.gate() {
                if self.proof != 0 {
                    let proof = self.proof as *mut crate::proof::Proof;
                    unsafe { (*proof).weaken_minus_clause(d) };
                }
                if d_ref.size() == 2 {
                    *deleted_binary_clause = true;
                }
                if self.external != 0 {
                    self.push_clause_on_extension(-pivot, d);
                }
                pushed += 1;
            }
            self.mark_garbage(d);
            self.elim_update_removed_clause(eliminator, d, -pivot);
        }
        crate::occs::erase_occs(self.occs(-pivot));

        if substitute != 0 {
            debug_assert!(pushed <= substitute);
        }
    }

    /*------------------------------------------------------------------------*/

    // Try to eliminate 'pivot' by bounded variable elimination
    // ('try_to_eliminate_variable' in C++).

    pub fn try_to_eliminate_variable(
        &mut self,
        eliminator: &mut Eliminator,
        pivot_in: i32,
        deleted_binary_clause: &mut bool,
    ) {
        let mut pivot = pivot_in;
        if !self.active(pivot) {
            return;
        }
        debug_assert!(!self.frozen(pivot));

        // First flush garbage clauses.
        let mut pos = self.flush_occs(pivot) as i64;
        let mut neg = self.flush_occs(-pivot) as i64;

        if pos > neg {
            pivot = -pivot;
            std::mem::swap(&mut pos, &mut neg);
        }
        crate::LOG!(
            "pivot {} occurs positively {} times and negatively {} times",
            pivot,
            pos,
            neg
        );
        debug_assert!(!eliminator.schedule.contains(pivot.unsigned_abs()));
        debug_assert!(pos <= neg);

        if pos != 0 && neg > self.opts.elimocclim as i64 {
            crate::LOG!("too many occurrences thus not eliminated {}", pivot);
            debug_assert!(!eliminator.schedule.contains(pivot.unsigned_abs()));
            return;
        }

        crate::LOG!("trying to eliminate {}", pivot);
        debug_assert!(!self.flags(pivot).eliminated());

        // Sort occurrence lists, such that shorter clauses come first.
        {
            let ps = self.occs(pivot);
            ps.sort_by(|a, b| {
                // SAFETY: occurrence lists hold live clauses; only their
                // sizes are read here.
                let (a, b) = unsafe { (ClauseRef::from_raw(*a), ClauseRef::from_raw(*b)) };
                if a.size() < b.size() {
                    Ordering::Less
                } else if b.size() < a.size() {
                    Ordering::Greater
                } else {
                    Ordering::Equal
                }
            });
        }
        {
            let ns = self.occs(-pivot);
            ns.sort_by(|a, b| {
                // SAFETY: occurrence lists hold live clauses; only their
                // sizes are read here.
                let (a, b) = unsafe { (ClauseRef::from_raw(*a), ClauseRef::from_raw(*b)) };
                if a.size() < b.size() {
                    Ordering::Less
                } else if b.size() < a.size() {
                    Ordering::Greater
                } else {
                    Ordering::Equal
                }
            });
        }

        // loose approximation of ticks for sorting
        let ps_len = self.occs(pivot).len();
        let ns_len = self.occs(-pivot).len();
        eliminator.ticks += 1
            + self.cache_lines_of(ps_len, std::mem::size_of::<*mut Clause>());
        eliminator.ticks += 1
            + self.cache_lines_of(ns_len, std::mem::size_of::<*mut Clause>());

        if pos != 0 {
            self.find_gate_clauses(eliminator, pivot);
        }

        if !self.unsat && self.val(pivot) == 0 {
            if self.elim_resolvents_are_bounded(eliminator, pivot) {
                crate::LOG!("number of resolvents on {} are bounded", pivot);
                self.elim_add_resolvents(eliminator, pivot);
                if !self.unsat {
                    self.mark_eliminated_clauses_as_garbage(
                        eliminator,
                        pivot,
                        deleted_binary_clause,
                    );
                }
                if self.active(pivot) {
                    self.mark_eliminated(pivot);
                }
            } else {
                crate::LOG!("too many resolvents on {} so not eliminated", pivot);
            }
        }

        self.unmark_gate_clauses(eliminator);
        self.elim_backward_clauses(eliminator);
    }

    /*------------------------------------------------------------------------*/

    // This function performs one round of bounded variable elimination and
    // returns the number of eliminated variables ('elim_round' in C++).

    pub fn elim_round(
        &mut self,
        completed: &mut bool,
        deleted_binary_clause: &mut bool,
    ) -> i32 {
        debug_assert!(self.opts.elim != 0);
        debug_assert!(!self.unsat);

        // START_SIMPLIFIER (elim, ELIM);
        self.stats.eliminations += 1;

        let marked_before = self.last.elim.marked;
        self.last.elim.marked = self.stats.mark_elim;
        debug_assert!(self.level == 0);

        let resolution_limit: i64;
        if self.opts.elimlimited != 0 {
            let mut delta = self.stats.propagations_search;
            delta = (delta as f64 * (1e-3 * self.opts.elimeffort as f64)) as i64;
            if delta < self.opts.elimmineff as i64 {
                delta = self.opts.elimmineff as i64;
            }
            if delta > self.opts.elimmaxeff as i64 {
                delta = self.opts.elimmaxeff as i64;
            }
            delta = std::cmp::max(delta, 2 * self.stats.vars_active);

            crate::PHASE!(
                "elim-round",
                self.stats.eliminations,
                "limit of {} resolutions",
                delta
            );

            resolution_limit = self.stats.eliminate_resolved + delta;
        } else {
            crate::PHASE!(
                "elim-round",
                self.stats.eliminations,
                "resolutions unlimited"
            );
            resolution_limit = i64::MAX;
        }

        self.init_noccs();

        // First compute the number of occurrences of each literal and at
        // the same time mark satisfied clauses and update 'elim' flags of
        // variables in clauses with root level assigned literals.
        // Snapshot-length index loop over `self.clauses` (the body
        // only marks garbage / `elim` flags / noccs) with one slice
        // snapshot of each clause's literals reused for both scans.
        let clauses_len = self.clauses.len();
        for ci in 0..clauses_len {
            let c = self.clauses[ci];
            // SAFETY: 'c' is a live clause owned by the solver; the
            // accesses below only read its header and literals.
            let c_ref = unsafe { ClauseRef::from_raw(c) };
            if c_ref.garbage() || c_ref.redundant() {
                continue;
            }
            let mut satisfied = false;
            let mut falsified = false;
            for lit in c_ref.lits_iter() {
                let tmp = self.val(lit);
                if tmp > 0 {
                    satisfied = true;
                } else if tmp < 0 {
                    falsified = true;
                } else {
                    debug_assert!(self.active(lit));
                }
            }
            if satisfied {
                self.mark_garbage(c); // forces more precise counts
            } else {
                for lit in c_ref.lits_iter() {
                    if !self.active(lit) {
                        continue;
                    }
                    if falsified {
                        self.mark_elim(lit); // simulate unit propagation
                    }
                    *self.noccs(lit) += 1;
                }
            }
        }

        self.init_occs();

        let mut eliminator = Eliminator::new(&mut *self as *mut Internal);
        debug_assert!(eliminator.schedule.empty());

        // Now find elimination candidates which occurred in clauses
        // removed since the last time we ran bounded variable elimination.
        for idx in 1..=self.max_var {
            if !self.active(idx) {
                continue;
            }
            if self.frozen(idx) {
                continue;
            }
            if !self.flags(idx).elim {
                continue;
            }
            crate::LOG!("scheduling {} for elimination initially", idx);
            eliminator.schedule.push_back(idx as u32);
        }

        eliminator.schedule.shrink();

        let scheduled = eliminator.schedule.size() as i64;

        crate::PHASE!(
            "elim-round",
            self.stats.eliminations,
            "scheduled {} variables {:.0}% for elimination",
            scheduled,
            crate::util::percent(scheduled as f64, self.stats.vars_active as f64)
        );

        // Connect irredundant clauses. Fresh snapshot length here
        // (matching the former second clone): the body pushes only
        // to occurrence lists, never to `self.clauses`.
        let clauses_len = self.clauses.len();
        for ci in 0..clauses_len {
            let c = self.clauses[ci];
            if self.terminated_asynchronously() {
                break;
            }
            // SAFETY: 'c' is a live clause owned by the solver; the
            // accesses below only read its header and literals.
            let c_ref = unsafe { ClauseRef::from_raw(c) };
            if !c_ref.garbage() && !c_ref.redundant() {
                for lit in c_ref.lits_iter() {
                    if self.active(lit) {
                        self.occs(lit).push(c);
                    }
                }
            }
        }

        let old_resolutions = self.stats.eliminate_resolved;
        let old_eliminated = self.stats.vars_all_elim;
        let old_fixed = self.stats.vars_all_fixed;

        // Limit on garbage literals during variable elimination.  If the
        // limit is hit a garbage collection is performed.
        let garbage_limit = (2 * self.stats.irredundant_literals / 3) + (1 << 20);

        // Main loop tries to eliminate variables according to the
        // schedule, which is updated dynamically.
        let mut tried: i64 = 0;
        while !self.unsat
            && !self.terminated_asynchronously()
            && self.stats.eliminate_resolved <= resolution_limit
            && !eliminator.schedule.empty()
        {
            let idx = eliminator.schedule.front() as i32;
            eliminator.schedule.pop_front();
            self.flags_mut(idx).elim = false;
            self.try_to_eliminate_variable(&mut eliminator, idx, deleted_binary_clause);
            tried += 1;
            if self.stats.garbage_literals <= garbage_limit {
                continue;
            }
            self.mark_redundant_clauses_with_eliminated_variables_as_garbage(
                &mut eliminator.ticks,
            );
            self.garbage_collection();
        }

        *completed = eliminator.schedule.size() == 0;

        if !*completed {
            self.last.elim.marked = marked_before;
        }

        crate::PHASE!(
            "elim-round",
            self.stats.eliminations,
            "tried to eliminate {} variables {:.0}% ({} remain)",
            tried,
            crate::util::percent(tried as f64, scheduled as f64),
            eliminator.schedule.size()
        );

        eliminator.schedule.erase();

        // Collect potential literal clause instantiation pairs, which
        // needs full occurrence lists and thus we have it here before
        // resetting them.
        let mut instantiator = Instantiator::new();
        if !self.unsat && !self.terminated_asynchronously() && self.opts.instantiate != 0 {
            self.collect_instantiation_candidates(&mut instantiator);
        }

        self.reset_occs();
        self.reset_noccs();

        // Mark all redundant clauses with eliminated variables as garbage.
        if !self.unsat {
            self.mark_redundant_clauses_with_eliminated_variables_as_garbage(
                &mut eliminator.ticks,
            );
        }

        self.stats.ticks_elim += eliminator.ticks;
        self.stats.ticks += eliminator.ticks;

        let eliminated = self.stats.vars_all_elim - old_eliminated;

        let resolutions = self.stats.eliminate_resolved - old_resolutions;
        crate::PHASE!(
            "elim-round",
            self.stats.eliminations,
            "eliminated {} variables {:.0}% in {} resolutions",
            eliminated,
            crate::util::percent(eliminated as f64, scheduled as f64),
            resolutions
        );

        self.last.elim.subsumephases = self.stats.subsume_phases;
        let units = self.stats.vars_all_fixed - old_fixed;
        self.report(
            'e',
            if self.opts.reportall == 0 && (eliminated + units) == 0 {
                1
            } else {
                0
            },
        );

        // STOP_SIMPLIFIER (elim, ELIM);

        if !self.unsat && !self.terminated_asynchronously() && !instantiator.is_empty() {
            self.instantiate(&mut instantiator);
        }

        // The values above are only used in the phase messages, which are
        // currently not printed.
        let _ = (tried, resolutions, scheduled);

        eliminated as i32 // non-zero if successful
    }

    /*------------------------------------------------------------------------*/

    // Increase elimination bound (additional clauses allowed during
    // variable elimination) ('increase_elimination_bound' in C++).

    pub fn increase_elimination_bound(&mut self) {
        if self.lim.elimbound >= self.opts.elimboundmax as i64 {
            return;
        }

        if self.lim.elimbound < 0 {
            self.lim.elimbound = 0;
        } else if self.lim.elimbound == 0 {
            self.lim.elimbound = 1;
        } else {
            self.lim.elimbound *= 2;
        }

        if self.lim.elimbound > self.opts.elimboundmax as i64 {
            self.lim.elimbound = self.opts.elimboundmax as i64;
        }

        crate::PHASE!(
            "elim-phase",
            self.stats.eliminate_phases,
            "new elimination bound {}",
            self.lim.elimbound
        );

        // Now reschedule all active variables for elimination again.
        for idx in 1..=self.max_var {
            if !self.active(idx) {
                continue;
            }
            if self.flags(idx).elim {
                continue;
            }
            self.mark_elim(idx);
        }

        self.report('^', 0);
    }

    pub fn init_citten(&mut self) {
        if self.opts.elimdef == 0 {
            return;
        }
        debug_assert!(self.cittent == 0);
        self.cittent = unsafe { crate::kitten::kitten_init() as usize };
    }

    pub fn reset_citten(&mut self) {
        if self.cittent != 0 {
            unsafe { crate::kitten::kitten_release(self.cittent as *mut crate::kitten::Kitten) };
            self.cittent = 0;
        }
    }

    /*------------------------------------------------------------------------*/

    pub fn elim(&mut self, update_limits: bool) {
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

        self.stats.eliminate_phases += 1;
        crate::PHASE!(
            "elim-phase",
            self.stats.eliminate_phases,
            "starting at most {} elimination rounds",
            self.opts.elimrounds
        );

        if self.external_prop {
            debug_assert!(self.level == 0);
            self.private_steps = true;
        }

        let old_active_variables = self.stats.vars_active;
        let old_eliminated = self.stats.vars_all_elim;

        // Make sure there was a complete subsumption phase since last
        // elimination.
        if self.last.elim.subsumephases == self.stats.subsume_phases {
            self.subsume();
        }

        self.reset_watches(); // saves lots of memory

        self.init_citten();

        // Alternate one round of bounded variable elimination
        // ('elim_round') and subsumption ('subsume_round'), blocked
        // ('block') and covered clause elimination ('cover') until
        // nothing changes, or the round limit is hit.
        let mut phase_complete = false;
        let mut deleted_binary_clause = false;

        let mut round = 1;
        let mut round_complete = false;
        while !self.unsat && !phase_complete && !self.terminated_asynchronously() {
            let eliminated = self.elim_round(&mut round_complete, &mut deleted_binary_clause);
            let _ = eliminated;

            if !round_complete {
                crate::PHASE!(
                    "elim-phase",
                    self.stats.eliminate_phases,
                    "last round {} incomplete {}",
                    round,
                    if eliminated != 0 {
                        "but successful"
                    } else {
                        "and unsuccessful"
                    }
                );
                debug_assert!(!phase_complete);
                break;
            }

            // C++: 'if (round++ >= opts.elimrounds)'.
            let hit_round_limit = round >= self.opts.elimrounds;
            round += 1;
            if hit_round_limit {
                crate::PHASE!(
                    "elim-phase",
                    self.stats.eliminate_phases,
                    "round limit {} hit ({})",
                    round - 1,
                    if eliminated != 0 {
                        "though last round successful"
                    } else {
                        "last round unsuccessful anyhow"
                    }
                );
                debug_assert!(!phase_complete);
                break;
            }

            // Prioritize 'subsumption' over blocked and covered clause
            // elimination.
            if self.subsume_round() {
                continue;
            }
            if self.block() {
                continue;
            }
            if self.cover() {
                continue;
            }

            crate::PHASE!(
                "elim-phase",
                self.stats.eliminate_phases,
                "no new variable elimination candidates"
            );

            debug_assert!(round_complete);
            phase_complete = true;
        }

        if phase_complete {
            self.stats.eliminate_complete += 1;
            crate::PHASE!(
                "elim-phase",
                self.stats.eliminate_phases,
                "fully completed elimination {} at elimination bound {}",
                self.stats.eliminate_complete,
                self.lim.elimbound
            );
        } else {
            crate::PHASE!(
                "elim-phase",
                self.stats.eliminate_phases,
                "incomplete elimination {} at elimination bound {}",
                self.stats.eliminate_complete + 1,
                self.lim.elimbound
            );
        }

        self.reset_citten();
        if deleted_binary_clause {
            self.delete_garbage_clauses();
        }
        self.init_watches();
        self.connect_watches(false);

        if self.unsat {
            crate::LOG!("elimination derived empty clause");
        } else if self.propagated < self.trail.len() {
            crate::LOG!(
                "elimination produced {} units",
                self.trail.len() - self.propagated
            );
            if !self.propagate() {
                crate::LOG!("propagating units after elimination results in empty clause");
                self.learn_empty_clause();
            }
        }

        // If we ran variable elimination until completion we increase the
        // variable elimination bound and reschedule elimination of all
        // variables.
        if phase_complete {
            self.increase_elimination_bound();
        }

        let eliminated = self.stats.vars_all_elim - old_eliminated;
        crate::PHASE!(
            "elim-phase",
            self.stats.eliminate_phases,
            "eliminated {} variables {:.2}%",
            eliminated,
            crate::util::percent(eliminated as f64, old_active_variables as f64)
        );
        let _ = (eliminated, old_active_variables);

        if self.external_prop {
            debug_assert!(self.level == 0);
            self.private_steps = false;
        }

        if !update_limits {
            return;
        }

        let delta = self.scale(
            self.opts.elimint as f64 * (self.stats.eliminate_phases + 1) as f64,
        ) as i64;
        self.lim.elim = self.stats.conflicts + delta;

        crate::PHASE!(
            "elim-phase",
            self.stats.eliminate_phases,
            "new limit at {} conflicts after {} conflicts",
            self.lim.elim,
            delta
        );

        self.last.elim.fixed = self.stats.vars_all_fixed;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::internal::Vals;
    use crate::flags::Flags;
    use crate::var::Var;

    /// Minimal 'Internal' setup which is sufficient for testing bounded
    /// variable elimination (no assignments, all variables active).
    fn new_internal(max_var: i32) -> Internal {
        let mut internal = Internal::default();
        let nvars = (max_var + 1) as usize;
        internal.max_var = max_var;
        // As in the C++ version the 'vals' array is accessed with negative
        // indices as well, thus it is allocated with an offset into the
        // middle of the allocated block.
        internal.vals = Vals::new(nvars);
        internal.marks = vec![0i8; nvars];
        internal.ftab = vec![Flags::default(); nvars];
        for f in internal.ftab.iter_mut() {
            f.status = Flags::ACTIVE;
        }
        internal.vtab = vec![Var::default(); nvars];
        internal.phases.saved = vec![0i8; nvars];
        internal.phases.best = vec![0i8; nvars];
        internal.phases.forced = vec![0i8; nvars];
        internal.phases.prev = vec![0i8; nvars];
        internal.phases.target = vec![0i8; nvars];
        internal.stats.vars_active = max_var as i64;
        internal.opts.quiet = 1;
        internal
    }

    fn add_clause(internal: &mut Internal, literals: Vec<i32>) -> *mut Clause {
        internal.clause_id += 1;
        let id = internal.clause_id;
        let c = Clause::new_alloc(id, false, 0, &literals);
        // SAFETY: 'c' was just allocated by 'new_alloc'.
        let size = unsafe { ClauseRef::from_raw(c) }.size();
        internal.clauses.push(c);
        internal.stats.clauses_now_total += 1;
        internal.stats.clauses += 1;
        internal.stats.irredundant_literals += size as i64;
        internal.stats.clauses_now_irr += 1;
        internal.stats.clauses_irredundant += 1;
        c
    }

    fn literals_of(c: *mut Clause) -> Vec<i32> {
        // SAFETY: 'c' is a live clause owned by the caller.
        unsafe { ClauseRef::from_raw(c) }.lits_iter().collect()
    }

    #[test]
    fn test_compute_elim_score() {
        let mut internal = new_internal(3);
        internal.init_noccs();
        // Default weights are 'elimsum == elimprod == 1'.
        *internal.noccs(1) = 2;
        *internal.noccs(-1) = 3;
        // Upstream score uses neg == pos (see 'elim_score'): 2*2 + (2+2) = 8.
        assert_eq!(internal.compute_elim_score(1), 8.0);
        // Pure positive count of zero gives -neg == -pos == 0.
        *internal.noccs(2) = 0;
        *internal.noccs(-2) = 4;
        assert_eq!(internal.compute_elim_score(2), 0.0);
        *internal.noccs(3) = 5;
        *internal.noccs(-3) = 0;
        assert_eq!(internal.compute_elim_score(3), 35.0);
    }

    #[test]
    fn test_ineliminating() {
        let mut internal = new_internal(2);
        // The default conflict limit of zero blocks scheduling.
        assert!(!internal.ineliminating());
        internal.lim.elim = 10;
        internal.stats.conflicts = 20;
        // Neither new fixed variables nor new elim marks yet.
        assert!(!internal.ineliminating());
        internal.stats.mark_elim = 1;
        assert!(internal.ineliminating());
        internal.opts.elim = 0;
        assert!(!internal.ineliminating());
    }

    #[test]
    fn test_elim_update_added_and_removed_clause() {
        let mut internal = new_internal(2);
        internal.init_occs();
        internal.init_noccs();
        let c = add_clause(&mut internal, vec![1, -2]);

        let mut eliminator = Eliminator::new(&mut internal as *mut Internal);
        internal.elim_update_added_clause(&mut eliminator, c);
        assert_eq!(internal.noccs_of(1), 1);
        assert_eq!(internal.noccs_of(-2), 1);
        assert_eq!(internal.occs(1).len(), 1);
        assert_eq!(internal.occs(-2).len(), 1);

        internal.elim_update_removed_clause(&mut eliminator, c, 1);
        // The pivot '1' is excluded, '-2' is decremented and rescheduled.
        assert_eq!(internal.noccs_of(1), 1);
        assert_eq!(internal.noccs_of(-2), 0);
        assert!(eliminator.schedule.contains(2));

        unsafe { crate::clause::Clause::free_alloc(c) };
    }

    #[test]
    fn test_resolve_clauses_tautological() {
        let mut internal = new_internal(2);
        let c = add_clause(&mut internal, vec![1, 2]);
        let d = add_clause(&mut internal, vec![-1, -2]);
        let mut eliminator = Eliminator::new(&mut internal as *mut Internal);
        // The resolvent [2, -2] is tautological and thus rejected.
        assert!(!internal.resolve_clauses(&mut eliminator, c, 1, d, true));
        assert!(internal.clause.is_empty());
        assert_eq!(internal.stats.eliminate_resolved, 1);
        // All marks on the first antecedent have been cleaned up.
        assert_eq!(internal.marked_lit(2), 0);
        unsafe {
            crate::clause::Clause::free_alloc(c);
            crate::clause::Clause::free_alloc(d);
        }
    }

    #[test]
    fn test_resolve_clauses_double_self_subsuming() {
        let mut internal = new_internal(3);
        internal.init_occs();
        internal.init_noccs();
        let c = add_clause(&mut internal, vec![1, 2, 3]);
        let d = add_clause(&mut internal, vec![-1, 2, 3]);

        let mut eliminator = Eliminator::new(&mut internal as *mut Internal);
        internal.elim_update_added_clause(&mut eliminator, c);
        internal.elim_update_added_clause(&mut eliminator, d);

        // The resolvent [2, 3] subsumes both antecedents, so the pivot is
        // resolved away on-the-fly and no resolvent is returned.
        assert!(!internal.resolve_clauses(&mut eliminator, c, 1, d, true));
        assert!(unsafe { ClauseRef::from_raw(c) }.garbage());
        assert!(unsafe { ClauseRef::from_raw(d) }.garbage());
        assert_eq!(internal.stats.eliminate_otf_str, 1);
        assert_eq!(internal.stats.eliminate_otf_sub, 1);
        assert_eq!(internal.stats.subsumed, 1);
        assert_eq!(internal.stats.strengthened, 1);

        // Exactly one new clause [2, 3] (from the first antecedent) remains.
        assert_eq!(internal.clauses.len(), 3);
        let r = internal.clauses[2];
        assert_eq!(literals_of(r), vec![2, 3]);
        assert_eq!(internal.noccs_of(2), 1);
        assert_eq!(internal.noccs_of(3), 1);

        for clause in internal.clauses.clone() {
            unsafe { crate::clause::Clause::free_alloc(clause) };
        }
    }

    #[test]
    fn test_try_to_eliminate_variable_adds_resolvent() {
        let mut internal = new_internal(3);
        internal.init_occs();
        internal.init_noccs();
        let c = add_clause(&mut internal, vec![1, 2, 3]);
        let d = add_clause(&mut internal, vec![-1, 2, 3]);

        let mut eliminator = Eliminator::new(&mut internal as *mut Internal);
        internal.elim_update_added_clause(&mut eliminator, c);
        internal.elim_update_added_clause(&mut eliminator, d);

        let mut deleted_binary_clause = false;
        internal.try_to_eliminate_variable(&mut eliminator, 1, &mut deleted_binary_clause);

        assert!(internal.flags(1).eliminated());
        assert!(!internal.active(1));
        assert_eq!(internal.stats.vars_all_elim, 1);
        // Wait: resolving [1,2,3] and [-1,2,3] on '1' is a double
        // self-subsuming resolution, so both antecedents are garbage and
        // the strengthened clause [2,3] is the only resolvent added.
        assert!(unsafe { ClauseRef::from_raw(c) }.garbage());
        assert!(unsafe { ClauseRef::from_raw(d) }.garbage());
        assert_eq!(internal.clauses.len(), 3);
        assert_eq!(literals_of(internal.clauses[2]), vec![2, 3]);
        assert!(!deleted_binary_clause);

        for clause in internal.clauses.clone() {
            unsafe { crate::clause::Clause::free_alloc(clause) };
        }
    }

    #[test]
    fn test_increase_elimination_bound() {
        let mut internal = new_internal(2);
        for f in internal.ftab.iter_mut() {
            f.elim = false;
        }
        internal.lim.elimbound = 0;
        internal.increase_elimination_bound();
        assert_eq!(internal.lim.elimbound, 1);
        // All active variables are rescheduled.
        assert!(internal.flags(1).elim);
        assert!(internal.flags(2).elim);

        internal.lim.elimbound = 1;
        internal.increase_elimination_bound();
        assert_eq!(internal.lim.elimbound, 2);

        // The bound is capped at 'opts.elimboundmax' (default 16).
        internal.lim.elimbound = 16;
        internal.increase_elimination_bound();
        assert_eq!(internal.lim.elimbound, 16);

        // A negative bound is reset to zero first.
        internal.lim.elimbound = -3;
        internal.increase_elimination_bound();
        assert_eq!(internal.lim.elimbound, 0);
    }

    #[test]
    fn test_elim_round_eliminates_pure_variables() {
        let mut internal = new_internal(3);
        let c = add_clause(&mut internal, vec![1, 2, 3]);
        let d = add_clause(&mut internal, vec![-1, 2, 3]);

        let mut completed = false;
        let mut deleted_binary_clause = false;
        let eliminated = internal.elim_round(&mut completed, &mut deleted_binary_clause);

        assert!(completed);
        assert!(eliminated > 0);
        assert!(internal.flags(1).eliminated());
        assert!(unsafe { ClauseRef::from_raw(c) }.garbage());
        assert!(unsafe { ClauseRef::from_raw(d) }.garbage());
        assert_eq!(internal.stats.eliminations, 1);
        // Occurrence lists and counters are reset at the end of the round.
        assert!(!internal.occurring());
        assert!(internal.ntab.is_empty());

        for clause in internal.clauses.clone() {
            unsafe { crate::clause::Clause::free_alloc(clause) };
        }
    }

    #[test]
    fn test_eliminator_ticks_charged_at_upstream_sites() {
        // Upstream 'elim.cpp': 'elim_update_added_clause' and
        // 'elim_update_removed_clause' charge one tick each, and
        // 'resolve_clauses' charges two ('access of the 2 clauses').
        let mut internal = new_internal(2);
        internal.init_occs();
        internal.init_noccs();
        let c = add_clause(&mut internal, vec![1, 2]);
        let d = add_clause(&mut internal, vec![-1, 2]);
        let mut eliminator = Eliminator::new(&mut internal as *mut Internal);
        assert_eq!(eliminator.ticks, 0);
        internal.elim_update_added_clause(&mut eliminator, c);
        assert_eq!(eliminator.ticks, 1);
        internal.elim_update_removed_clause(&mut eliminator, c, 1);
        assert_eq!(eliminator.ticks, 2);
        // Resolving [1,2] with [-1,2] is a single self-subsuming
        // resolution; the two-tick clause-access charge is made at entry.
        assert!(!internal.resolve_clauses(&mut eliminator, c, 1, d, true));
        assert!(eliminator.ticks > 2);
        for clause in internal.clauses.clone() {
            unsafe { crate::clause::Clause::free_alloc(clause) };
        }
    }

    #[test]
    fn test_mark_redundant_ticks_charge() {
        // Upstream 'mark_redundant_clauses_with_eliminated_variables_
        // as_garbage' ('elim.cpp:771-773'): '1 + cache_lines(clauses,
        // sizeof(Clause*))' plus one per clause.  For two clauses that
        // is '1 + 1 + 2 = 4'.
        let mut internal = new_internal(2);
        let _c = add_clause(&mut internal, vec![1, 2]);
        let _d = add_clause(&mut internal, vec![-1, 2]);
        let mut ticks: i64 = 0;
        internal.mark_redundant_clauses_with_eliminated_variables_as_garbage(&mut ticks);
        assert_eq!(ticks, 4);
        for clause in internal.clauses.clone() {
            unsafe { crate::clause::Clause::free_alloc(clause) };
        }
    }

    #[test]
    fn test_elim_round_credits_ticks_elim_and_total() {
        // Upstream 'elim_round' ends with 'stats.ticks_elim +=
        // eliminator.ticks; stats.ticks += eliminator.ticks;'.
        let mut internal = new_internal(3);
        let c = add_clause(&mut internal, vec![1, 2, 3]);
        let d = add_clause(&mut internal, vec![-1, 2, 3]);
        let mut completed = false;
        let mut deleted_binary_clause = false;
        internal.elim_round(&mut completed, &mut deleted_binary_clause);
        assert!(internal.stats.ticks_elim > 0);
        assert_eq!(internal.stats.ticks, internal.stats.ticks_elim);
        for clause in internal.clauses.clone() {
            unsafe { crate::clause::Clause::free_alloc(clause) };
        }
        let _ = (c, d);
    }

    #[test]
    fn test_elim_resolvents_are_bounded_oversized_antecedent() {
        // Upstream 'elim_resolvents_are_bounded' ('elim.cpp:514-515' and
        // 'elim.cpp:523-524') returns 'false' as soon as an antecedent
        // clause exceeds 'elimclslim', without resolving against it.
        // Resolving against such an antecedent can create an oversized
        // on-the-fly self-subsuming clause (the antecedent minus the
        // pivot), whose later addition/removal churns the schedule and
        // occurrence counts of all its literals.
        //
        // Oversized clause on the negative side ('d' in upstream): the
        // pair ([1,2], [-1,2,3,4]) on pivot '1' would be a single
        // self-subsuming resolution on 'd' if resolved.
        let mut internal = new_internal(4);
        internal.opts.elimclslim = 3;
        internal.init_occs();
        internal.init_noccs();
        let c = add_clause(&mut internal, vec![1, 2]);
        let d = add_clause(&mut internal, vec![-1, 2, 3, 4]);
        let mut eliminator = Eliminator::new(&mut internal as *mut Internal);
        internal.elim_update_added_clause(&mut eliminator, c);
        internal.elim_update_added_clause(&mut eliminator, d);
        eliminator.ticks = 0;

        assert!(!internal.elim_resolvents_are_bounded(&mut eliminator, 1));
        // No resolution was attempted, no clause was added or marked.
        assert_eq!(internal.stats.eliminate_tried_res, 0);
        assert_eq!(internal.stats.eliminate_otf_str, 0);
        assert_eq!(internal.clauses.len(), 2);
        assert!(!unsafe { ClauseRef::from_raw(d) }.garbage());
        // Ticks: '1 + cache_lines' per occurrence list (one clause each:
        // '1 + 1'), plus one per outer and inner loop iteration.
        assert_eq!(eliminator.ticks, 6);
        for clause in internal.clauses.clone() {
            unsafe { crate::clause::Clause::free_alloc(clause) };
        }

        // Oversized clause on the positive side ('c' in upstream): the
        // outer loop returns before the inner loop is entered.
        let mut internal = new_internal(4);
        internal.opts.elimclslim = 3;
        internal.init_occs();
        internal.init_noccs();
        let c = add_clause(&mut internal, vec![1, 2, 3, 4]);
        let d = add_clause(&mut internal, vec![-1, 2]);
        let mut eliminator = Eliminator::new(&mut internal as *mut Internal);
        internal.elim_update_added_clause(&mut eliminator, c);
        internal.elim_update_added_clause(&mut eliminator, d);
        eliminator.ticks = 0;

        assert!(!internal.elim_resolvents_are_bounded(&mut eliminator, 1));
        assert_eq!(internal.stats.eliminate_tried_res, 0);
        assert_eq!(internal.stats.eliminate_otf_str, 0);
        assert_eq!(internal.clauses.len(), 2);
        assert!(!unsafe { ClauseRef::from_raw(c) }.garbage());
        assert_eq!(eliminator.ticks, 5);
        for clause in internal.clauses.clone() {
            unsafe { crate::clause::Clause::free_alloc(clause) };
        }
    }
}
