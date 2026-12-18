// Ported from legacy/src/elimfast.cpp

use crate::clause::{Clause, ClauseRef};
use crate::elim::Eliminator;
use crate::internal::Internal;
use std::cmp::Ordering;

impl Internal {
    /*------------------------------------------------------------------------*/

    // Flush garbage clause, check fast elimination limits and return number of
    // remaining occurrences (or 'fastelimbound + 1' if some limit was hit).

    pub fn flush_elimfast_occs(&mut self, lit: i32) -> i64 {
        let occslim = self.opts.fastelimocclim as i64;
        let clslim = self.opts.fastelimclslim as i64;
        let fastelimbound = self.opts.fastelimbound;
        let failed = occslim + 1;

        let os = self.occs(lit);
        let len = os.len();
        let mut i = 0usize;
        let mut j = 0usize;
        let mut res: i64 = 0;

        while i < len {
            let c = os[i];
            i += 1;
            // SAFETY: 'c' is a live clause in an occurrence list; the
            // accesses below only read its header.
            let c = unsafe { ClauseRef::from_raw(c) };
            if c.collect() {
                continue;
            }
            os[j] = c.as_ptr();
            j += 1;
            if c.size() as i64 > clslim {
                res = failed;
                break;
            }
            res += 1;
            if res > occslim {
                debug_assert!(fastelimbound < 0 || res == failed);
                break;
            }
        }

        if i != j {
            while i < len {
                os[j] = os[i];
                j += 1;
                i += 1;
            }
            os.truncate(j);
            crate::occs::shrink_occs(os);
        }

        res
    }

    /*------------------------------------------------------------------------*/

    // Check whether the number of non-tautological resolvents on 'pivot' is
    // smaller or equal to the number of clauses with 'pivot' or '-pivot'.  This
    // is the main criteria of bounded variable elimination.  As a side effect
    // it flushes garbage clauses with that variable, sorts its occurrence lists
    // (smallest clauses first) and also negates pivot if it has more positive
    // than negative occurrences.

    pub fn elimfast_resolvents_are_bounded(
        &mut self,
        eliminator: &mut Eliminator,
        pivot: i32,
    ) -> bool {
        debug_assert!(eliminator.gates.is_empty());
        debug_assert!(eliminator.definition_unit == 0);

        self.stats.eliminate_tried += 1;

        debug_assert!(!self.unsat);
        debug_assert!(self.active(pivot));

        // Snapshot-length index loops (re-fetching each element):
        // resolvents never contain the pivot, so resolving pushes
        // only to occurrence lists of other literals.
        let ps_len = self.occs(pivot).len();
        let ns_len = self.occs(-pivot).len();

        // loose assumption: stays in cache (charged before the
        // zero-occurrence return, as upstream 'elimfast.cpp:68-69')
        eliminator.ticks += 1
            + self.cache_lines_of(ps_len, std::mem::size_of::<*mut Clause>());
        eliminator.ticks += 1
            + self.cache_lines_of(ns_len, std::mem::size_of::<*mut Clause>());

        let pos = ps_len as i64;
        let neg = ns_len as i64;

        let mut bound = self.opts.fastelimbound as i64;

        if pos == 0 || neg == 0 {
            return bound >= 0;
        }

        let sum = pos + neg;
        let product = pos * neg;
        if bound > sum {
            bound = sum;
        }

        crate::LOG!(
            "checking number resolvents on {} bounded by {} = {} + {} + {}",
            pivot,
            bound,
            pos,
            neg,
            self.opts.fastelimbound
        );

        if product <= bound {
            crate::LOG!("fast elimination occurrence limits sufficiently small enough");
            return true;
        }

        // Try all resolutions between a positive occurrence (outer loop) of
        // 'pivot' and a negative occurrence of 'pivot' (inner loop) as long the
        // bound on non-tautological resolvents is not hit and the size of the
        // generated resolvents does not exceed the resolvent clause size limit.

        let mut resolvents: i64 = 0; // Non-tautological resolvents.

        for pi in 0..ps_len {
            let c = self.occs(pivot)[pi];
            if self.terminated_asynchronously() {
                return false;
            }
            eliminator.ticks += 1;
            // SAFETY: 'c' is a live clause in an occurrence list; the
            // accesses below only read its header.
            let c_ref = unsafe { ClauseRef::from_raw(c) };
            debug_assert!(!c_ref.redundant());
            if c_ref.garbage() {
                continue;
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
                if self.resolve_clauses(eliminator, c, pivot, d, true) {
                    resolvents += 1;
                    let size = self.clause.len();
                    self.clause.clear();
                    crate::LOG!(
                        "now at least {} non-tautological resolvents on pivot {}",
                        resolvents,
                        pivot
                    );
                    if size as i64 > self.opts.fastelimclslim as i64 {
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
                } else if self.terminated_asynchronously() {
                    return false;
                }
            }
        }

        crate::LOG!(
            "need {} <= {} non-tautological resolvents",
            resolvents,
            bound
        );

        // The number of resolvents is only used in the log message above.
        //
        let _ = resolvents;

        true
    }

    /*------------------------------------------------------------------------*/

    // Add all resolvents on 'pivot' and connect them.

    pub fn elimfast_add_resolvents(&mut self, eliminator: &mut Eliminator, pivot: i32) {
        debug_assert!(eliminator.gates.is_empty());
        debug_assert!(eliminator.definition_unit == 0);

        crate::LOG!("adding all resolvents on {}", pivot);

        debug_assert!(self.val(pivot) == 0);
        debug_assert!(!self.flags(pivot).eliminated());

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
            if unsafe { ClauseRef::from_raw(c) }.garbage() {
                continue;
            }
            for di in 0..ns_len {
                let d = self.occs(-pivot)[di];
                eliminator.ticks += 1;
                if self.unsat {
                    break;
                }
                // SAFETY: as for 'c' above.
                if unsafe { ClauseRef::from_raw(d) }.garbage() {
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

        // The number of resolvents is only used in the log message above.
        //
        let _ = resolvents;
    }

    /*------------------------------------------------------------------------*/

    // 'new_resolved_irredundant_clause' (canonical in 'clause.rs'),
    // 'mark_eliminated' (canonical in 'flags.rs') and
    // 'mark_redundant_clauses_with_eliminated_variables_as_garbage'
    // (canonical in 'elim.rs') were formerly identical private
    // 'elimfast_' copies here; the callers below use the canonical
    // 'Internal' methods directly.

    // Try to eliminate 'pivot' by bounded variable elimination.

    pub fn try_to_fasteliminate_variable(
        &mut self,
        eliminator: &mut Eliminator,
        pivot: i32,
        deleted_binary_clause: &mut bool,
    ) {
        let mut pivot = pivot;

        if !self.active(pivot) {
            return;
        }
        debug_assert!(!self.frozen(pivot));

        // First flush garbage clauses and check limits.

        let occ_bound = self.opts.fastelimocclim as i64;
        let mut bound = self.opts.fastelimbound as i64;

        let mut pos = self.flush_elimfast_occs(pivot);
        let mut neg = self.flush_elimfast_occs(-pivot);

        if neg != 0 && pos > occ_bound {
            crate::LOG!("too many occurrences thus not eliminated {}", pivot);
            debug_assert!(!eliminator.schedule.contains(pivot.unsigned_abs()));
            return;
        }

        if pos != 0 && neg > occ_bound {
            crate::LOG!("too many occurrences thus not eliminated {}", -pivot);
            debug_assert!(!eliminator.schedule.contains(pivot.unsigned_abs()));
            return;
        }

        let product = pos * neg;
        let sum = pos + neg;
        if bound > sum {
            bound = sum;
        }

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

        if !self.unsat && self.val(pivot) == 0 {
            if product <= bound || self.elimfast_resolvents_are_bounded(eliminator, pivot) {
                crate::LOG!("number of resolvents on {} are bounded", pivot);
                self.elimfast_add_resolvents(eliminator, pivot);
                if !self.unsat {
                    self.mark_eliminated_clauses_as_garbage(eliminator, pivot, deleted_binary_clause);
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
    // returns the number of eliminated variables. The additional result
    // 'completed' is true if this elimination round ran to completion (all
    // variables have been tried).  Otherwise it was asynchronously terminated
    // or the resolution limit was hit.

    pub fn elimfast_round(&mut self, completed: &mut bool, deleted_binary_clause: &mut bool) -> i32 {
        debug_assert!(self.opts.fastelim != 0);
        debug_assert!(!self.unsat);
        if self.terminated_asynchronously() {
            return 0;
        }

        // START_SIMPLIFIER (fastelim, ELIM);

        self.stats.eliminate_fast_rounds += 1;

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

            crate::PHASE!(
                "fastelim-round",
                self.stats.eliminate_fast_rounds,
                "limit of {} resolutions",
                delta
            );

            resolution_limit = self.stats.eliminate_resolved + delta;
        } else {
            crate::PHASE!(
                "fastelim-round",
                self.stats.eliminate_fast_rounds,
                "resolutions unlimited"
            );
            resolution_limit = i64::MAX;
        }

        self.init_noccs();

        // First compute the number of occurrences of each literal and at the same
        // time mark satisfied clauses and update 'elim' flags of variables in
        // clauses with root level assigned literals (both false and true).

        // Snapshot length captured once and reused for the connect
        // pass below, exactly as the former single clone was: neither
        // pass adds clauses (`mark_garbage`/`mark_elim`/`noccs` and
        // occurrence-list pushes only).
        let clauses_len = self.clauses.len();

        for ci in 0..clauses_len {
            let c = self.clauses[ci];
            if self.terminated_asynchronously() {
                break;
            }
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

        // The 'ElimSchedule' of 'elim.hpp' is a heap which is ordered by the
        // elimination score of the variables (the 'elim_more' comparator of
        // 'elim.cpp').  It is shared with the elimination code in 'elim.cpp'
        // which updates the schedule when clauses are added or removed.

        // Now find elimination candidates which occurred in clauses removed since
        // the last time we ran bounded variable elimination, which in turned
        // triggered their 'elim' bit to be set.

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
            "fastelim-round",
            self.stats.eliminate_fast_rounds,
            "scheduled {} variables {:.0}% for elimination",
            scheduled,
            crate::util::percent(scheduled as f64, self.stats.vars_active as f64)
        );

        // Connect irredundant clauses.

        for ci in 0..clauses_len {
            let c = self.clauses[ci];
            if self.terminated_asynchronously() {
                break;
            }
            // SAFETY: 'c' is a live clause owned by the solver; the
            // accesses below only read its header and literals.
            let c = unsafe { ClauseRef::from_raw(c) };
            if !c.garbage() && !c.redundant() {
                for lit in c.lits_iter() {
                    if self.active(lit) {
                        self.occs(lit).push(c.as_ptr());
                    }
                }
            }
        }

        let old_resolutions = self.stats.eliminate_resolved;
        let old_eliminated = self.stats.vars_all_elim;
        let old_fixed = self.stats.vars_all_fixed;

        // Limit on garbage literals during variable elimination. If the limit is
        // hit a garbage collection is performed.

        let garbage_limit = (2 * self.stats.irredundant_literals / 3) + (1 << 20);

        // Main loops tries to eliminate variables according to the schedule. The
        // schedule is updated dynamically and variables are potentially
        // rescheduled to be tried again if they occur in a removed clause.

        let mut tried: i64 = 0;

        while !self.unsat
            && !self.terminated_asynchronously()
            && self.stats.eliminate_resolved <= resolution_limit
            && !eliminator.schedule.empty()
        {
            let idx = eliminator.schedule.front() as i32;
            eliminator.schedule.pop_front();
            self.flags_mut(idx).elim = false;
            self.try_to_fasteliminate_variable(&mut eliminator, idx, deleted_binary_clause);
            tried += 1;
            if self.stats.garbage_literals <= garbage_limit {
                continue;
            }
            self.mark_redundant_clauses_with_eliminated_variables_as_garbage(
                &mut eliminator.ticks,
            );
            self.garbage_collection();
        }

        // If the schedule is empty all variables have been tried (even
        // rescheduled ones).  Otherwise asynchronous termination happened or we
        // ran into the resolution limit (or derived unsatisfiability).

        *completed = eliminator.schedule.size() == 0;

        crate::PHASE!(
            "fastelim-round",
            self.stats.eliminate_fast_rounds,
            "tried to eliminate {} variables {:.0}% ({} remain)",
            tried,
            crate::util::percent(tried as f64, scheduled as f64),
            eliminator.schedule.size()
        );

        eliminator.schedule.erase();

        self.reset_occs();
        self.reset_noccs();

        // Mark all redundant clauses with eliminated variables as garbage.

        if !self.unsat {
            self.mark_redundant_clauses_with_eliminated_variables_as_garbage(
                &mut eliminator.ticks,
            );
        }

        let eliminated = self.stats.vars_all_elim - old_eliminated;
        self.stats.vars_all_elim_fast += eliminated;
        self.stats.ticks_fastelim += eliminator.ticks;
        self.stats.ticks += eliminator.ticks;

        let resolutions = self.stats.eliminate_resolved - old_resolutions;

        crate::PHASE!(
            "fastelim-round",
            self.stats.eliminate_fast_rounds,
            "eliminated {} variables {:.0}% in {} resolutions",
            eliminated,
            crate::util::percent(eliminated as f64, scheduled as f64),
            resolutions
        );

        let units = self.stats.vars_all_fixed - old_fixed;

        self.report(
            'e',
            if self.opts.reportall == 0 && (eliminated + units) == 0 {
                1
            } else {
                0
            },
        );

        // STOP_SIMPLIFIER (fastelim, ELIM);

        // The values above are only used in the phase messages, which are
        // currently not printed.
        //
        let _ = (eliminated, units, tried, scheduled, resolutions);

        eliminated as i32 // non-zero if successful
    }

    /*------------------------------------------------------------------------*/

    pub fn elimfast(&mut self) {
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

        self.stats.eliminate_fast_phases += 1;

        crate::PHASE!(
            "fastelim-phase",
            self.stats.eliminate_fast_phases,
            "starting at most {} elimination rounds",
            self.opts.fastelimrounds
        );

        if self.external_prop {
            debug_assert!(self.level == 0);
            self.private_steps = true;
        }

        let old_active_variables = self.stats.vars_active;
        let old_eliminated = self.stats.vars_all_elim;

        self.reset_watches(); // saves lots of memory

        // Alternate one round of bounded variable elimination ('elim_round') and
        // subsumption ('subsume_round'), blocked ('block') and covered clause
        // elimination ('cover') until nothing changes, or the round limit is hit.
        // The loop also aborts early if no variable could be eliminated, the
        // empty clause is resolved, it is asynchronously terminated or a
        // resolution limit is hit.

        // This variable determines whether the whole loop of this bounded
        // variable elimination phase ('elim') ran until completion.  This
        // potentially triggers an incremental increase of the elimination bound.

        let mut phase_complete = false;
        let mut deleted_binary_clause = false;

        let mut round = 1;

        let mut round_complete = false;

        while !self.unsat && !phase_complete && !self.terminated_asynchronously() {
            let eliminated = self.elimfast_round(&mut round_complete, &mut deleted_binary_clause) as i64;

            // The number of eliminated variables is only used in the phase
            // messages below, which are currently not printed.
            //
            let _ = eliminated;

            if !round_complete {
                crate::PHASE!(
                    "fastelim-phase",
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

            if round >= self.opts.fastelimrounds {
                crate::PHASE!(
                    "fastelim-phase",
                    self.stats.eliminate_phases,
                    "round limit {} hit ({})",
                    round,
                    if eliminated != 0 {
                        "though last round successful"
                    } else {
                        "last round unsuccessful anyhow"
                    }
                );
                debug_assert!(!phase_complete);
                break;
            }
            round += 1;

            // Prioritize 'subsumption' over blocked and covered clause elimination.

            if self.subsume_round() {
                continue;
            }

            // Was not able to generate new variable elimination candidates after
            // variable elimination round, neither through subsumption, nor blocked,
            // nor covered clause elimination.

            crate::PHASE!(
                "fastelim-phase",
                self.stats.eliminate_phases,
                "no new variable elimination candidates"
            );

            debug_assert!(round_complete);
            phase_complete = true;
        }

        for idx in 1..=self.max_var {
            if self.active(idx) {
                self.flags_mut(idx).elim = true;
            }
        }

        if phase_complete {
            self.stats.eliminate_complete += 1;
            crate::PHASE!(
                "fastelim-phase",
                self.stats.eliminate_phases,
                "fully completed elimination {} at elimination bound {}",
                self.stats.eliminate_complete,
                self.lim.elimbound
            );
        } else {
            crate::PHASE!(
                "fastelim-phase",
                self.stats.eliminate_phases,
                "incomplete elimination {} at elimination bound {}",
                self.stats.eliminate_complete + 1,
                self.lim.elimbound
            );
        }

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

        let eliminated = self.stats.vars_all_elim - old_eliminated;

        crate::PHASE!(
            "fastelim-phase",
            self.stats.eliminate_phases,
            "eliminated {} variables {:.2}%",
            eliminated,
            crate::util::percent(eliminated as f64, old_active_variables as f64)
        );

        // The values above are only used in the phase messages, which are
        // currently not printed.
        //
        let _ = (eliminated, old_active_variables);

        if self.external_prop {
            debug_assert!(self.level == 0);
            self.private_steps = false;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::internal::Vals;
    use crate::flags::Flags;
    use crate::var::Var;

    /// Minimal 'Internal' setup which is sufficient for testing the
    /// occurrence list handling of the fast elimination (no assignments, all
    /// variables active).
    fn new_internal(max_var: i32) -> Internal {
        let mut internal = Internal::default();
        let nvars = (max_var + 1) as usize;
        internal.max_var = max_var;
        internal.vals = Vals::new(nvars);
        internal.marks = vec![0i8; nvars];
        internal.ftab = vec![Flags::default(); nvars];
        internal.vtab = vec![Var::default(); nvars];
        internal.stats.vars_active = max_var as i64;
        internal
    }

    fn new_clause(literals: Vec<i32>) -> *mut Clause {
        Clause::new_alloc(0, false, 0, &literals)
    }

    #[test]
    fn test_flush_elimfast_occs_flushed_garbage_clauses() {
        let mut internal = new_internal(3);
        internal.init_occs();

        let c1 = new_clause(vec![1, 2]);
        let c2 = new_clause(vec![1, 3]);
        let c3 = new_clause(vec![1, 2, 3]);

        internal.occs(1).push(c1);
        internal.occs(1).push(c2);
        internal.occs(1).push(c3);

        // The second clause is garbage and thus flushed from the list.
        unsafe { (*c2).set_garbage(true) };

        assert_eq!(internal.flush_elimfast_occs(1), 2);
        assert_eq!(internal.occs(1).len(), 2);
        assert_eq!(internal.occs(1)[0], c1);
        assert_eq!(internal.occs(1)[1], c3);

        unsafe {
            crate::clause::Clause::free_alloc(c1);
            crate::clause::Clause::free_alloc(c2);
            crate::clause::Clause::free_alloc(c3);
        }
    }

    #[test]
    fn test_flush_elimfast_occs_hits_occurrence_limit() {
        let mut internal = new_internal(3);
        internal.init_occs();
        internal.opts.fastelimocclim = 2;

        let c1 = new_clause(vec![1, 2]);
        let c2 = new_clause(vec![1, 3]);
        let c3 = new_clause(vec![1, 2]);

        internal.occs(1).push(c1);
        internal.occs(1).push(c2);
        internal.occs(1).push(c3);

        // The third occurrence exceeds the limit and thus the limit plus one
        // is returned.
        assert_eq!(internal.flush_elimfast_occs(1), 3);
        assert_eq!(internal.occs(1).len(), 3);

        unsafe {
            crate::clause::Clause::free_alloc(c1);
            crate::clause::Clause::free_alloc(c2);
            crate::clause::Clause::free_alloc(c3);
        }
    }

    #[test]
    fn test_flush_elimfast_occs_hits_clause_size_limit() {
        let mut internal = new_internal(3);
        internal.init_occs();
        internal.opts.fastelimclslim = 2;

        let c1 = new_clause(vec![1, 2]);
        let c2 = new_clause(vec![1, 2, 3]);

        internal.occs(1).push(c1);
        internal.occs(1).push(c2);

        // The second clause is too large and thus the occurrence limit plus
        // one is returned.
        assert_eq!(internal.flush_elimfast_occs(1), internal.opts.fastelimocclim as i64 + 1);

        unsafe {
            crate::clause::Clause::free_alloc(c1);
            crate::clause::Clause::free_alloc(c2);
        }
    }

    #[test]
    fn test_elim_schedule_is_ordered_by_elimination_score() {
        let mut internal = new_internal(3);
        internal.init_noccs();

        // Upstream 'compute_elim_score' (legacy/src/elim.cpp:24-27)
        // computes 'neg = noccs (-not_lit)' with 'not_lit = -alit', so
        // neg == pos.  Hence variable '1' (pos 1) scores 1*1 + (1+1) = 3
        // and variable '2' (pos 2, no negative occurrences) scores
        // 2*2 + (2+2) = 8 under the upstream (buggy) formula replicated
        // in 'elim_score'.
        *internal.noccs(1) = 1;
        *internal.noccs(-1) = 1;
        *internal.noccs(2) = 2;

        let mut eliminator = Eliminator::new(&mut internal as *mut Internal);
        eliminator.schedule.push_back(1);
        eliminator.schedule.push_back(2);

        // The schedule is a heap which is ordered by the 'elim_more'
        // comparator of 'elim.cpp'.  As this comparator is inverted with
        // respect to the elimination score, the variable with the *lowest*
        // score is popped first.
        assert_eq!(eliminator.schedule.front(), 1);
        assert_eq!(eliminator.schedule.pop_front(), 1);
        assert_eq!(eliminator.schedule.front(), 2);
        assert_eq!(eliminator.schedule.pop_front(), 2);
        assert!(eliminator.schedule.empty());
    }

    #[test]
    fn test_elim_schedule_breaks_ties_with_smaller_variable_first() {
        let mut internal = new_internal(3);
        internal.init_noccs();

        *internal.noccs(1) = 1;
        *internal.noccs(-1) = 1;
        *internal.noccs(2) = 1;
        *internal.noccs(-2) = 1;

        let mut eliminator = Eliminator::new(&mut internal as *mut Internal);
        eliminator.schedule.push_back(1);
        eliminator.schedule.push_back(2);

        // Both variables have the same score and thus the smaller one is
        // eliminated first.
        assert_eq!(eliminator.schedule.front(), 1);
        assert_eq!(eliminator.schedule.pop_front(), 1);
        assert_eq!(eliminator.schedule.front(), 2);
    }

    #[test]
    fn test_elimfast_ticks_charged_at_upstream_sites() {
        // Upstream 'elimfast.cpp:68-69' charges the occurrence-list
        // cache lines in 'elimfast_resolvents_are_bounded' before the
        // zero-occurrence early return: empty lists charge
        // '(1 + 0) + (1 + 0) = 2' ticks.
        let mut internal = new_internal(2);
        for f in internal.ftab.iter_mut() {
            f.status = Flags::ACTIVE;
        }
        internal.init_occs();
        let mut eliminator = Eliminator::new(&mut internal as *mut Internal);
        let _ = internal.elimfast_resolvents_are_bounded(&mut eliminator, 1);
        assert_eq!(eliminator.ticks, 2);

        // 'elimfast_add_resolvents' ('elimfast.cpp:160-173') charges
        // both cache lines, then one tick for the (garbage) outer
        // clause before continuing: '(1 + 1) + (1 + 1) + 1 = 5'.
        let c = new_clause(vec![1, 2]);
        unsafe { (*c).set_garbage(true) };
        let d = new_clause(vec![-1, 2]);
        internal.occs(1).push(c);
        internal.occs(-1).push(d);
        let mut eliminator2 = Eliminator::new(&mut internal as *mut Internal);
        internal.elimfast_add_resolvents(&mut eliminator2, 1);
        assert_eq!(eliminator2.ticks, 5);
        unsafe {
            crate::clause::Clause::free_alloc(c);
            crate::clause::Clause::free_alloc(d);
        }
    }
}
