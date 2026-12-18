// Ported from legacy/src/external_propagate.cpp and legacy/src/external_propagate.hpp

use crate::clause::Clause;
use crate::internal::Internal;
use crate::solver::ExternalPropagator;
use crate::var::Reason;

/// A callback notification which could not be delivered immediately
/// because the propagator was taken out for an enclosing callback.
/// Delivered in FIFO order once the callback returns, matching the
/// order in which C++ delivers them re-entrantly.
#[derive(Clone, Debug)]
pub enum PendingExternalNotification {
    Assignment(Vec<i32>),
    NewDecisionLevel,
    Backtrack(usize),
}

impl Internal {
    /*------------------------------------------------------------------*/
    // Callback plumbing for the connected external propagator
    // ('external->propagator' in C++): the boxed trait object is
    // taken out while one of its methods is invoked (so the
    // '&mut self' of the propagator does not alias the '&mut
    // Internal' borrow) and put back afterwards.  The 'propagator'
    // flag stays set throughout, so presence checks and re-entrant
    // 'Solver' calls from inside a callback still see a connected
    // propagator.  Invocations are guarded by the caller the way
    // upstream guards the dereference of 'external->propagator'.
    //
    // C++ keeps 'external->propagator' as a raw member pointer which
    // stays valid during a callback, so a solver call made from
    // inside a callback can deliver nested notifications (for
    // example 'notify_backtrack' from 'force_backtrack') to the same
    // propagator object re-entrantly.  Rust can not soundly hold two
    // '&mut' borrows of the same trait object, so nested
    // notifications are queued in 'pending_external_notifications'
    // and delivered right after the enclosing callback returns
    // (still before the solver continues), with the same levels and
    // in the same order as C++.

    fn take_external_propagator(&mut self) -> Option<Box<dyn ExternalPropagator>> {
        let propagator = self.external_propagator.take();
        if propagator.is_some() {
            self.external_callback_depth += 1;
        }
        propagator
    }

    fn put_external_propagator(
        &mut self,
        propagator: Option<Box<dyn ExternalPropagator>>,
    ) {
        if let Some(propagator) = propagator {
            if self.external_propagator.is_none() {
                self.external_propagator = Some(propagator);
            }
            debug_assert!(self.external_callback_depth > 0);
            if self.external_callback_depth > 0 {
                self.external_callback_depth -= 1;
            }
            self.process_pending_external_notifications();
        }
    }

    /// Deliver one queued notification directly to the propagator.
    fn deliver_external_notification(&mut self, notification: PendingExternalNotification) {
        let Some(mut propagator) = self.external_propagator.take() else {
            return;
        };
        self.external_callback_depth += 1;
        match notification {
            PendingExternalNotification::Assignment(lits) => {
                propagator.notify_assignment(&lits)
            }
            PendingExternalNotification::NewDecisionLevel => {
                propagator.notify_new_decision_level()
            }
            PendingExternalNotification::Backtrack(level) => {
                propagator.notify_backtrack(level)
            }
        }
        self.external_callback_depth -= 1;
        if self.external_propagator.is_none() {
            self.external_propagator = Some(propagator);
        }
    }

    /// Deliver all notifications queued while a callback was active.
    /// Only runs when no callback is active; notifications generated
    /// by the delivery itself are appended and handled in order.
    fn process_pending_external_notifications(&mut self) {
        while self.external_callback_depth == 0 {
            if self.pending_external_notifications.is_empty() {
                break;
            }
            let notification = self.pending_external_notifications.remove(0);
            self.deliver_external_notification(notification);
        }
    }

    pub(crate) fn notify_external_assignment(&mut self, lits: &[i32]) {
        if self.external_callback_depth > 0 {
            self.pending_external_notifications
                .push(PendingExternalNotification::Assignment(lits.to_vec()));
            return;
        }
        if let Some(mut propagator) = self.take_external_propagator() {
            propagator.notify_assignment(lits);
            self.put_external_propagator(Some(propagator));
        }
    }

    fn notify_external_new_decision_level(&mut self) {
        if self.external_callback_depth > 0 {
            self.pending_external_notifications
                .push(PendingExternalNotification::NewDecisionLevel);
            return;
        }
        if let Some(mut propagator) = self.take_external_propagator() {
            propagator.notify_new_decision_level();
            self.put_external_propagator(Some(propagator));
        }
    }

    fn notify_external_backtrack(&mut self, new_level: usize) {
        if self.external_callback_depth > 0 {
            self.pending_external_notifications
                .push(PendingExternalNotification::Backtrack(new_level));
            return;
        }
        if let Some(mut propagator) = self.take_external_propagator() {
            propagator.notify_backtrack(new_level);
            self.put_external_propagator(Some(propagator));
        }
    }

    /// Whether 'elit' is currently an observed external variable
    /// ('External::observed' in C++, on the merged 'is_observed').
    fn external_observed_elit(&self, elit: i32) -> bool {
        let eidx = elit.unsigned_abs() as i32;
        eidx <= self.ext_max_var
            && (eidx as usize) < self.is_observed.len()
            && self.is_observed[eidx as usize]
    }

    /// The internal literal of an external literal via the 'e2i'
    /// mapping (0 if there is no mapping yet).
    fn internal_lit_of_elit(&self, elit: i32) -> i32 {
        let eidx = elit.unsigned_abs() as usize;
        if eidx == 0 || eidx >= self.e2i.len() {
            return 0;
        }
        let ilit = self.e2i[eidx];
        if elit < 0 {
            -ilit
        } else {
            ilit
        }
    }

    /// The current value of an external literal
    /// ('External::current_val' in C++).
    fn external_current_val(&self, elit: i32) -> i8 {
        let ilit = self.internal_lit_of_elit(elit);
        if ilit == 0 {
            return 0;
        }
        self.val(ilit)
    }
    pub fn add_observed_var(&mut self, ilit: i32) {
        let idx = self.vidx(ilit) as usize;
        if idx >= self.relevanttab.len() {
            self.relevanttab.resize(idx + 1, 0);
        }
        let r = &mut self.relevanttab[idx];
        if *r < u32::MAX {
            *r += 1;
        }
        if self.val(ilit) != 0 && self.level != 0 && self.fixed(ilit) == 0 {
            let assignment_level = self.var(ilit).level;
            self.backtrack(assignment_level - 1);
        } else if self.level != 0 && self.fixed(ilit) != 0 {
            self.backtrack(0);
        }
    }

    pub fn remove_observed_var(&mut self, ilit: i32) {
        if self.fixed(ilit) == 0 && self.level != 0 && self.val(ilit) != 0 {
            let assignment_level = self.var(ilit).level;
            self.backtrack(assignment_level - 1);
        }
        let idx = self.vidx(ilit) as usize;
        if idx >= self.relevanttab.len() {
            return;
        }
        let is_fixed = self.fixed(ilit) != 0;
        let r = &mut self.relevanttab[idx];
        if is_fixed {
            *r = 0;
        } else if *r < u32::MAX {
            if *r > 0 {
                *r -= 1;
            }
        }
    }

    pub fn observed(&self, ilit: i32) -> bool {
        let idx = self.vidx(ilit) as usize;
        if idx >= self.relevanttab.len() {
            return false;
        }
        self.relevanttab[idx] > 0
    }

    pub fn set_changed_val(&mut self) {
        if self.opts.ilb == 0 {
            return;
        }
        let mut changed: i32 = 0;
        for idx in 1..=self.max_var {
            let lit = idx;
            if self.val(lit) == 0 {
                continue;
            }
            if !self.var(lit).reason.is_external() {
                continue;
            }
            if changed == 0 {
                changed = lit;
                continue;
            }
            if self.var(lit).level < self.var(changed).level {
                changed = lit;
            }
        }
        self.changed_val = changed;
    }

    pub fn renotify_trail_after_ilb(&mut self) {
        if !self.external_prop || self.external_prop_is_lazy || self.trail.is_empty() || self.opts.ilb == 0 {
            return;
        }
        self.renotify_full_trail();
    }

    pub fn renotify_trail_after_local_search(&mut self) {
        if !self.external_prop || self.external_prop_is_lazy || self.trail.is_empty() {
            return;
        }
        self.renotify_full_trail();
    }

    pub fn renotify_full_trail_between_trail_pos(
        &mut self,
        start_level: i32,
        end_level: i32,
        _propagator_level: i32,
        assigned: &mut Vec<i32>,
        start_new_level: bool,
    ) {
        if start_new_level {
            if !assigned.is_empty() {
                let batch = std::mem::take(assigned);
                self.notify_external_assignment(&batch);
            }
            assigned.clear();
            self.notified_level += 1;
            self.notify_external_new_decision_level();
        }
        let mut j = start_level as usize;
        while j < end_level as usize && j < self.trail.len() {
            let ilit = self.trail[j];
            if ilit != 0 && self.observed(ilit) {
                let elit = self.externalize(ilit);
                if elit != 0 {
                    let eidx = elit.unsigned_abs() as usize;
                    let is_evar = if eidx < self.ervars.len() { self.ervars[eidx] } else { false };
                    if !is_evar && self.external_observed_elit(elit) {
                        assigned.push(elit);
                    }
                }
            }
            j += 1;
        }
        if !assigned.is_empty() {
            let batch = std::mem::take(assigned);
            self.notify_external_assignment(&batch);
        }
        assigned.clear();
    }

    pub fn renotify_full_trail(&mut self) {
        let end_of_trail = self.trail.len();
        if self.level != 0 {
            self.notified = 0;
            if self.notified_level != 0 {
                self.notify_backtrack(0);
            }
        }
        let mut assigned: Vec<i32> = Vec::new();
        {
            let start_level = 0;
            let end_level = if self.control.len() > 1 {
                self.control[1].trail as i32
            } else {
                end_of_trail as i32
            };
            self.renotify_full_trail_between_trail_pos(start_level, end_level, 0, &mut assigned, false);
        }
        let c_size = self.control.len() as i32;
        for i in 2..c_size {
            let start_level = self.control[(i - 1) as usize].trail as i32;
            let end_level = self.control[i as usize].trail as i32;
            self.renotify_full_trail_between_trail_pos(start_level, end_level, i - 1, &mut assigned, true);
        }
        if self.level != 0 {
            let start_level = if !self.control.is_empty() {
                self.control[self.control.len() - 1].trail as i32
            } else {
                0
            };
            let end_level = end_of_trail as i32;
            self.renotify_full_trail_between_trail_pos(start_level, end_level, self.level, &mut assigned, true);
        }
        self.notified = self.trail.len();
    }

    pub fn is_decision(&self, ilit: i32) -> bool {
        if self.level == 0 || self.fixed(ilit) != 0 || self.val(ilit) == 0 {
            return false;
        }
        let idx = self.vidx(ilit);
        let v = &self.vtab[idx as usize];
        if v.level == 0 || !v.reason.is_unit() {
            return false;
        }
        true
    }

    pub fn force_backtrack(&mut self, new_level: i32) {
        self.backtrack(new_level);
    }

    /// ('Internal::external_propagate' in legacy/src/extprop.cpp.)
    pub fn external_propagate(&mut self) -> bool {
        if self.unsat {
            return self.conflict.is_null();
        }
        let before = self.num_assigned;
        let mut cb_repropagate_needed = true;
        while cb_repropagate_needed
            && self.conflict.is_null()
            && self.external_prop
            && !self.external_prop_is_lazy
            && !self.private_steps
        {
            cb_repropagate_needed = false;
            self.notify_assignments();

            // Ask for external propagations (possibly several).
            let mut elit = match self.take_external_propagator() {
                Some(mut propagator) => {
                    let elit = propagator.cb_propagate();
                    self.put_external_propagator(Some(propagator));
                    elit
                }
                None => 0,
            };
            self.stats.up_cb += 1;
            self.stats.up_cb_prop += 1;
            while elit != 0 {
                debug_assert!(
                    self.external_observed_elit(elit),
                    "external propagations are only allowed over observed variables."
                );
                let ilit = self.internal_lit_of_elit(elit);
                debug_assert!(ilit != 0);
                let tmp = self.val(ilit);
                if tmp == 0 {
                    // Not assigned yet: it can be propagated.
                    if self.level == 0 {
                        self.learn_external_reason_clause(ilit, elit, false);
                    } else {
                        self.search_assign_external(ilit);
                    }
                    self.stats.up_cb_prop_assign += 1;
                    if self.unsat || !self.conflict.is_null() {
                        break;
                    }
                    self.propagate();
                    if self.unsat || !self.conflict.is_null() {
                        break;
                    }
                    self.notify_assignments();
                } else if tmp < 0 {
                    // Falsified under the current assignment: learn
                    // the reason clause (which conflicts).
                    self.stats.up_cb_prop_clash += 1;
                    let level_before = self.level;
                    let assigned = self.num_assigned;
                    self.learn_external_reason_clause(ilit, elit, false);
                    let trail_changed = self.num_assigned != assigned
                        || self.level != level_before
                        || self.propagated < self.trail.len();
                    if self.unsat || !self.conflict.is_null() {
                        break;
                    }
                    if trail_changed {
                        self.propagate();
                        if self.unsat || !self.conflict.is_null() {
                            break;
                        }
                        self.notify_assignments();
                    }
                }
                // else (tmp > 0): satisfied, nothing happens.
                elit = match self.take_external_propagator() {
                    Some(mut propagator) => {
                        let elit = propagator.cb_propagate();
                        self.put_external_propagator(Some(propagator));
                        elit
                    }
                    None => 0,
                };
                self.stats.up_cb += 1;
                self.stats.up_cb_prop += 1;
            }

            if !self.unsat && self.conflict.is_null() {
                let mut level_before = self.level;
                let mut assigned = self.num_assigned;
                let mut has_external_clause = self.ask_external_clause();
                self.stats.up_cb += 1;
                self.stats.up_cb_add += 1;

                // A new observed variable may have triggered a
                // backtrack during the ask, so propagate first.
                let trail_changed = self.num_assigned != assigned
                    || self.level != level_before
                    || self.propagated < self.trail.len();
                if trail_changed {
                    self.propagate();
                    // Upstream: `if (!unsat || !conflict) notify...`.
                    if !self.unsat || self.conflict.is_null() {
                        self.notify_assignments();
                    }
                }

                while has_external_clause {
                    level_before = self.level;
                    assigned = self.num_assigned;
                    self.add_external_clause(0, false);
                    let trail_changed = self.num_assigned != assigned
                        || self.level != level_before
                        || self.propagated < self.trail.len();
                    cb_repropagate_needed = true;
                    if self.unsat || !self.conflict.is_null() {
                        cb_repropagate_needed = false;
                        break;
                    }
                    if trail_changed {
                        self.propagate();
                        if self.unsat || !self.conflict.is_null() {
                            cb_repropagate_needed = false;
                            break;
                        }
                        self.notify_assignments();
                    }
                    has_external_clause = self.ask_external_clause();
                    self.stats.up_cb += 1;
                    self.stats.up_cb_add += 1;
                }
            }
        }
        if before < self.num_assigned {
            self.did_external_prop = true;
        }
        self.conflict.is_null()
    }

    /// ('Internal::ask_external_clause' in legacy/src/extprop.cpp.)
    pub fn ask_external_clause(&mut self) -> bool {
        self.ext_clause_forgettable = false;
        let mut forgettable = false;
        let res = match self.take_external_propagator() {
            Some(mut propagator) => {
                let res = propagator.cb_has_external_clause(&mut forgettable);
                self.put_external_propagator(Some(propagator));
                res
            }
            None => false,
        };
        self.ext_clause_forgettable = forgettable;
        res
    }

    pub fn best_literal_to_watch(&mut self, ignore: i32, trail_over_level: bool) -> usize {
        let mut lit_position = 0usize;
        let mut lit = 0i32;
        let mut lit_level = 0i32;
        let mut lit_value: i8 = 0;
        let mut lit_trail = 0i32;
        for i in 0..self.clause.len() {
            let other = self.clause[i];
            if other == ignore {
                continue;
            }
            debug_assert!(other != 0);
            let other_level = self.var(other).level;
            let other_value = self.val(other);
            let other_trail = self.var(other).trail;
            let mut take = false;
            if lit == 0 {
                take = true;
            } else if lit_value < other_value {
                take = true;
            } else if lit_value == other_value {
                if lit_value < 0 {
                    if !trail_over_level {
                        if lit_level < other_level || (lit_level == other_level && lit_trail < other_trail) {
                            take = true;
                        }
                    } else if lit_trail < other_trail {
                        take = true;
                    }
                } else if lit_value > 0 && lit_level > other_level {
                    take = true;
                }
            }
            if take {
                lit = other;
                lit_position = i;
                lit_value = other_value;
                lit_level = other_level;
                lit_trail = other_trail;
            }
        }
        debug_assert!(lit != 0);
        lit_position
    }

    pub fn move_literals_to_watch(&mut self) {
        if self.clause.len() < 2 {
            return;
        }
        if self.level == 0 {
            return;
        }
        let best1 = self.best_literal_to_watch(0, false);
        let lit = self.clause[best1];
        if best1 != 0 {
            self.clause.swap(0, best1);
        }
        let best2 = self.best_literal_to_watch(lit, false);
        if best2 != 1 {
            self.clause.swap(1, best2);
        }
    }

    /// ('Internal::add_external_clause' in legacy/src/extprop.cpp:
    /// read the clause literal by literal from the propagator --
    /// 'cb_add_reason_clause_lit' if 'propagated_elit' is non-zero,
    /// else 'cb_add_external_clause_lit' -- then replay it through
    /// the clause-adding machinery of 'solver.rs', with the
    /// clause/original/eclause/lrat state swapped out and restored,
    /// exactly as upstream.)
    pub fn add_external_clause(&mut self, propagated_elit: i32, no_backtrack: bool) {
        debug_assert!(!self.force_no_backtrack);
        debug_assert!(!self.from_propagator);
        if self.propagator == 0 && self.external_propagator.is_none() {
            // No propagator connected (can only be reached from
            // explanation paths after a disconnect in this port):
            // keep the previous stub behavior of this function.
            let lrat_tmp = std::mem::take(&mut self.lrat_chain);
            self.lrat_chain.clear();
            self.clause.clear();
            self.original.clear();
            self.force_no_backtrack = no_backtrack;
            self.from_propagator = true;
            self.force_no_backtrack = false;
            self.from_propagator = false;
            self.lrat_chain = lrat_tmp;
            return;
        }

        // Read out the external literals.
        let mut tmp_elits: Vec<i32> = Vec::new();
        let mut propagated_lit_found = false;
        {
            let mut propagator = match self.take_external_propagator() {
                Some(propagator) => propagator,
                None => return,
            };
            loop {
                let elit = if propagated_elit != 0 {
                    propagator.cb_add_reason_clause_lit(propagated_elit)
                } else {
                    propagator.cb_add_external_clause_lit()
                };
                tmp_elits.push(elit);
                if elit == 0 {
                    break;
                }
                debug_assert!(
                    self.external_observed_elit(elit),
                    "external clause must contain only observed variables."
                );
                if elit == propagated_elit {
                    propagated_lit_found = true;
                }
                if propagated_elit != 0 {
                    debug_assert!(
                        elit == propagated_elit
                            || self.external_current_val(elit) < 0,
                        "external reason clause must only contain falsified literals"
                    );
                    let propagated_ilit =
                        self.internal_lit_of_elit(propagated_elit);
                    let other_ilit = self.internal_lit_of_elit(elit);
                    debug_assert!(
                        elit == propagated_elit
                            || self.external_current_val(propagated_elit) < 0
                            || self.level == 0
                            || (propagated_ilit != 0
                                && other_ilit != 0
                                && self.var(other_ilit).trail
                                    < self.var(propagated_ilit).trail),
                        "external reason clause must respect the trail order"
                    );
                }
            }
            self.put_external_propagator(Some(propagator));
        }
        debug_assert!(
            propagated_elit == 0 || propagated_lit_found,
            "external reason clause must contain the propagated literal."
        );

        // Copy the state from adding clauses to enable adding
        // external clauses everywhere (as upstream).
        let tmp_lrat_chain = std::mem::take(&mut self.lrat_chain);
        let tmp_clause = std::mem::take(&mut self.clause);
        let tmp_original = std::mem::take(&mut self.original);
        let tmp_eclause = std::mem::take(&mut self.eclause);
        debug_assert!(self.lrat_chain.is_empty());
        debug_assert!(self.clause.is_empty());
        debug_assert!(self.original.is_empty());
        debug_assert!(self.eclause.is_empty());

        self.force_no_backtrack = no_backtrack;
        self.from_propagator = true;

        // Replay 'External::add' for every literal: observed
        // variables are already internalized and frozen, so this is
        // the 'e2i' lookup plus collecting into 'original'/'eclause'
        // (the 'Solver' layer's 'solver_add_original_lit' path,
        // finished by 'solver_add_new_original_clause' below).
        for &elit in &tmp_elits {
            if elit == 0 {
                continue;
            }
            self.eclause.push(elit);
            let ilit = self.internal_lit_of_elit(elit);
            debug_assert!(ilit != 0, "external clause over unmapped variable");
            // ('External::add' in legacy/src/external.cpp): remember the
            // unit clause of '-elit' in the LRAT chain of the clause we
            // are about to add.  'solver_add_new_original_clause' later
            // relies on this and skips pushing the same unit id again
            // when 'ext_units' caches it.
            if self.lrat {
                let eidx = ((elit > 0) as usize) + 2 * elit.unsigned_abs() as usize;
                if eidx >= self.ext_units.len() {
                    self.ext_units.resize(eidx + 1, 0);
                }
                let id = self.ext_units[eidx];
                let idx = elit.unsigned_abs() as usize;
                let added = if idx < self.ext_flags.len() {
                    self.ext_flags[idx]
                } else {
                    false
                };
                if id != 0 && !added {
                    if idx >= self.ext_flags.len() {
                        self.ext_flags.resize(idx + 1, false);
                    }
                    self.ext_flags[idx] = true;
                    self.lrat_chain.push(id);
                }
            }
            self.original.push(ilit);
        }
        // Reset the duplicate-unit markers of this clause (upstream does
        // this when the terminating zero is added).
        if self.lrat {
            for &elit in &tmp_elits {
                if elit == 0 {
                    continue;
                }
                let idx = elit.unsigned_abs() as usize;
                if idx < self.ext_flags.len() {
                    self.ext_flags[idx] = false;
                }
            }
        }

        let id = if self.original_id < self.reserved_ids {
            self.original_id += 1;
            self.original_id
        } else {
            self.clause_id += 1;
            self.clause_id
        };
        if self.proof != 0 {
            let proof = self.proof as *mut crate::proof::Proof;
            let eclause = self.eclause.clone();
            unsafe {
                (*proof).add_external_original_clause(id, false, &eclause, false);
            }
        }
        if self.opts.check != 0
            && (self.opts.checkwitness != 0 || self.opts.checkfailed != 0)
            && self.ext_clause_forgettable
        {
            debug_assert!(!self.original.is_empty() || !self.eclause.is_empty());
            let mut saved: Vec<i32> = vec![1];
            saved.extend(self.eclause.iter().copied());
            self.forgettable_original.insert(id, saved);
        }
        crate::solver::solver_add_new_original_clause(self, id);
        self.original.clear();
        self.eclause.clear();
        debug_assert!(self.lrat_chain.is_empty());
        debug_assert!(self.clause.is_empty());
        debug_assert!(self.original.is_empty());
        debug_assert!(self.eclause.is_empty());

        // Copy the old state back.
        self.lrat_chain = tmp_lrat_chain;
        self.clause = tmp_clause;
        self.original = tmp_original;
        self.eclause = tmp_eclause;

        self.force_no_backtrack = false;
        self.from_propagator = false;
    }

    pub fn explain_reason(&mut self, ilit: i32, reason: *mut Clause, open: &mut i32) {
        if self.opts.exteagerreasons == 0 {
            return;
        }
        if reason.is_null() {
            return;
        }
        let lits: Vec<i32> = unsafe { std::slice::from_raw_parts((*reason).lits().as_ptr(), (*reason).size as usize).to_vec() };
        for &other in &lits {
            if other == ilit {
                continue;
            }
            if self.flags(other).seen {
                continue;
            }
            let vlevel = self.var(other).level;
            if vlevel == 0 {
                continue;
            }
            debug_assert!(self.val(other) < 0);
            debug_assert!(vlevel <= self.level);
            if self.var(other).reason.is_external() {
                let r = self.learn_external_reason_clause(-other, 0, true);
                self.var_mut(other).reason = Reason::from_ptr(r);
            }
            if self.var(other).level != 0 && !self.var(other).reason.is_unit() {
                self.flags_mut(other).seen = true;
                *open += 1;
            }
        }
    }

    pub fn explain_external_propagations(&mut self) {
        debug_assert!(!self.conflict.is_null());
        debug_assert!(self.clause.is_empty());
        let reason = self.conflict;
        let mut seen_lits: Vec<i32> = Vec::new();
        let mut open = 0i32;
        self.explain_reason(0, reason, &mut open);
        let mut i = self.trail.len() as i32;
        while i > 0 {
            i -= 1;
            let lit = self.trail[i as usize];
            if !self.flags(lit).seen {
                continue;
            }
            seen_lits.push(lit);
            let vlevel = self.var(lit).level;
            if vlevel == 0 {
                continue;
            }
            if !self.var(lit).reason.is_unit() {
                open -= 1;
                self.explain_reason(lit, self.var(lit).reason.as_ptr(), &mut open);
            }
            if open == 0 {
                break;
            }
        }
        debug_assert!(open == 0);
        if self.opts.exteagerrecalc == 0 {
            for &lit in &seen_lits {
                self.flags_mut(lit).seen = false;
            }
            seen_lits.clear();
        } else {
            for lit in seen_lits.iter().rev() {
                let lit = *lit;
                if !self.var(lit).reason.is_unit() {
                    let mut real_level = 0i32;
                    let reason_ptr = self.var(lit).reason.as_ptr();
                    if !reason_ptr.is_null() {
                        let lits = unsafe { std::slice::from_raw_parts((*reason_ptr).lits().as_ptr(), (*reason_ptr).size as usize) };
                        for &other in lits {
                            if other == lit { continue; }
                            let tmp = self.var(other).level;
                            if tmp > real_level { real_level = tmp; }
                        }
                    }
                    if self.var(lit).level != 0 && real_level == 0 {
                        self.build_chain_for_units(lit, reason_ptr, true);
                        self.learn_unit_clause(lit);
                        self.lrat_chain.clear();
                        self.var_mut(lit).reason = Reason::UNIT;
                    }
                    if self.var(lit).level > real_level {
                        self.var_mut(lit).level = real_level;
                    }
                }
                self.flags_mut(lit).seen = false;
            }
        }
    }

    pub fn handle_external_clause(&mut self, res: *mut Clause, new_id: i64) {
        if res.is_null() && (self.force_no_backtrack || (self.val(self.clause[0]) > 0 && self.opts.elevate > 0 && (self.opts.elevate > 1 || !self.var(self.clause[0]).reason.is_unit()))) {
            if self.force_no_backtrack {
                self.did_external_prop = true;
            }
            debug_assert!(self.level != 0);
            debug_assert!(new_id != 0);
            let idx = self.vidx(self.clause[0]);
            debug_assert!(self.val(self.clause[0]) >= 0);
            debug_assert!(self.val(self.clause[0]) != 0);
            let v = &mut self.vtab[idx as usize];
            v.level = 0;
            v.reason = Reason::UNIT;
            let uidx = self.vlit(self.clause[0]);
            if self.lrat || self.frat {
                *self.unit_clauses(uidx) = new_id;
            }
            self.mark_fixed(self.clause[0]);
            return;
        }
        if res.is_null() {
            let lit = self.clause[0];
            debug_assert!(self.val(lit) == 0 || self.var(lit).level != 0);
            if self.val(lit) != 0 {
                self.backtrack_without_updating_phases(self.var(lit).level - 1);
            }
            if self.opts.elevate == -1 && self.val(lit) != 0 {
                self.backtrack_without_updating_phases(0);
            }
            debug_assert!(self.val(lit) == 0);
            self.assign_original_unit(new_id, lit);
            return;
        }
        if self.level == 0 {
            return;
        }
        debug_assert!(!res.is_null());
        debug_assert!(unsafe { (*res).size >= 2 });
        let pos0 = unsafe { (*res).lits()[0] };
        let pos1 = unsafe { (*res).lits()[1] };
        let l1 = self.var(pos1).level;
        let l0 = self.var(pos0).level;
        if self.force_no_backtrack {
            debug_assert!(self.from_propagator);
            debug_assert!(self.val(pos1) < 0);
            debug_assert!(self.val(pos0) >= 0);
            let idx = self.vidx(pos0) as usize;
            let v = &mut self.vtab[idx];
            if v.level != l1 {
            }
            v.level = l1;
            return;
        }
        if self.val(pos1) >= 0 {
            return;
        }
        if self.val(pos0) < 0 {
            debug_assert!(self.val(pos1) < 0);
            if self.opts.elevate == -1 {
                self.backtrack_without_updating_phases(l1);
            }
            if self.val(pos0) != 0 && !self.from_propagator {
                self.backtrack_without_updating_phases(l0 - 1);
            } else if self.val(pos0) != 0 && self.from_propagator {
                self.conflict = res;
            }
            if self.val(pos1) < 0 && self.val(pos0) == 0 {
                self.search_assign_driving(pos0, res);
            }
            return;
        }
        if self.val(pos0) == 0 {
            debug_assert!(self.val(pos1) < 0);
            if self.opts.elevate == -1 {
                self.backtrack_without_updating_phases(l1);
            }
            if self.val(pos1) < 0 && self.val(pos0) == 0 {
                self.search_assign_driving(pos0, res);
            }
            return;
        }
        if l0 <= l1 {
            return;
        }
        debug_assert!(self.val(pos0) > 0);
        debug_assert!(self.val(pos1) < 0);
        let highest_idx = self.best_literal_to_watch(pos0, true);
        debug_assert!(highest_idx != 0);
        let highest_literal = self.clause[highest_idx];
        let m_trail = self.var(highest_literal).trail;
        let idx = self.vidx(pos0) as usize;
        let v = &mut self.vtab[idx];
        if v.trail < m_trail && self.opts.elevate > 0 {
            if highest_idx != 1 {
                unsafe {
                    (*res).lits_mut()[1] = highest_literal;
                    (*res).lits_mut()[highest_idx] = pos1;
                }
            }
            return;
        }
        if v.trail > m_trail && self.opts.elevate > 0 && (self.opts.elevate > 1 || !v.reason.is_unit()) {
            v.level = l1;
            v.reason = Reason::from_clause(res);
            if self.out_of_order_level == -1 || l1 < self.out_of_order_level {
                self.out_of_order_level = l1;
            }
            if v.trail > self.out_of_order_trail {
                self.out_of_order_trail = v.trail;
            }
            return;
        }
        if self.opts.elevate == -1 {
            self.backtrack_without_updating_phases(l1);
        } else {
            self.backtrack_without_updating_phases(l0 - 1);
        }
        debug_assert!(self.val(pos0) == 0 && self.val(pos1) < 0);
        self.search_assign_driving(pos0, res);
    }

    /// ('Internal::external_check_solution' in
    /// legacy/src/extprop.cpp.)
    pub fn external_check_solution(&mut self) -> bool {
        if !self.external_prop {
            return true;
        }
        let mut trail_changed = true;
        let mut added_new_clauses = false;
        let mut notify_model_trail: Vec<i32> = Vec::new();
        while trail_changed || added_new_clauses {
            self.notify_assignments();
            if !self.satisfied() {
                break;
            }
            self.stats.up_cb_check_model += 1;
            self.extended = false;
            self.extend();
            debug_assert!(notify_model_trail.is_empty());
            if trail_changed {
                self.extended = false;
                self.extend();
                let upper = std::cmp::min(
                    self.is_observed.len().saturating_sub(1) as i32,
                    self.ext_max_var,
                );
                for idx in 1..=upper {
                    if self.is_observed[idx as usize] {
                        notify_model_trail.push(self.ext_ival(idx));
                    }
                }
            }
            trail_changed = false;
            added_new_clauses = false;
            self.forced_backt_allowed = true;
            let assigned_before = self.num_assigned;
            let level_before = self.level;
            let is_consistent = match self.take_external_propagator() {
                Some(mut propagator) => {
                    let res = propagator.cb_check_found_model(&notify_model_trail);
                    self.put_external_propagator(Some(propagator));
                    res
                }
                None => true,
            };
            notify_model_trail.clear();
            self.stats.up_cb += 1;
            self.forced_backt_allowed = false;
            if self.num_assigned != assigned_before
                || self.level != level_before
                || self.propagated < self.trail.len()
            {
                // Forced backtrack: continue in the CDCL loop
                // without further model checks.
                trail_changed = true;
                return self.conflict.is_null();
            }
            if is_consistent {
                return true;
            }
            let mut has_external_clause = self.ask_external_clause();
            self.stats.up_cb += 1;
            self.stats.up_cb_add += 1;
            while has_external_clause {
                let level_before = self.level;
                let assigned = self.num_assigned;
                self.add_external_clause(0, false);
                let clause_trail_changed = self.num_assigned != assigned
                    || self.level != level_before
                    || self.propagated < self.trail.len();
                added_new_clauses = true;
                if self.unsat || !self.conflict.is_null() || clause_trail_changed {
                    break;
                }
                has_external_clause = self.ask_external_clause();
                self.stats.up_cb += 1;
                self.stats.up_cb_add += 1;
            }
            if self.unsat || !self.conflict.is_null() {
                break;
            }
        }
        if !self.unsat && !self.conflict.is_null() {
            let conflict_lits =
                unsafe { (*self.conflict).lits().to_vec() };
            if !conflict_lits.is_empty() {
                let conflict_level = self.var(conflict_lits[0]).level;
                if conflict_level != self.level {
                    self.backtrack_without_updating_phases(conflict_level);
                }
            }
        }
        self.conflict.is_null()
    }

    /// ('Internal::notify_assignments' in legacy/src/extprop.cpp.)
    pub fn notify_assignments(&mut self) {
        if !self.external_prop || self.external_prop_is_lazy || self.private_steps {
            return;
        }
        let end_of_trail = self.trail.len();
        if self.notified >= end_of_trail {
            return;
        }
        let mut assigned: Vec<i32> = Vec::new();
        while self.notified < end_of_trail {
            let ilit = self.trail[self.notified];
            self.notified += 1;
            if ilit == 0 || !self.observed(ilit) {
                continue;
            }
            let elit = self.externalize(ilit);
            if elit == 0 {
                continue;
            }
            let eidx = elit.unsigned_abs() as usize;
            let is_evar = if eidx < self.ervars.len() { self.ervars[eidx] } else { false };
            if is_evar || !self.external_observed_elit(elit) {
                continue;
            }
            assigned.push(elit);
        }
        if !assigned.is_empty() {
            self.notify_external_assignment(&assigned);
        }
    }

    pub fn connect_propagator(&mut self) {
        if self.level != 0 {
            self.backtrack(0);
        }
    }

    /// ('Internal::notify_decision' in legacy/src/extprop.cpp.)
    pub fn notify_decision(&mut self) {
        if !self.external_prop || self.external_prop_is_lazy || self.private_steps {
            return;
        }
        self.notify_assignments();
        self.notified_level = self.level;
        self.notify_external_new_decision_level();
    }

    /// ('Internal::notify_backtrack' in legacy/src/extprop.cpp.)
    pub fn notify_backtrack(&mut self, new_level: usize) {
        if !self.external_prop || self.external_prop_is_lazy || self.private_steps {
            return;
        }
        debug_assert!(self.notified_level as usize > new_level);
        // 'notified_level' is updated even if the notification is
        // queued, exactly as the solver-side state would advance in
        // C++ right after the (possibly re-entrant) callback returns.
        self.notify_external_backtrack(new_level);
        self.notified_level = new_level as i32;
    }

    /// ('Internal::ask_decision' in legacy/src/extprop.cpp.)
    pub fn ask_decision(&mut self) -> i32 {
        if !self.external_prop || self.external_prop_is_lazy || self.private_steps {
            return 0;
        }
        if self.unsat || !self.conflict.is_null() {
            return 0;
        }
        self.notify_assignments();
        let level_before = self.level;
        self.forced_backt_allowed = true;
        let elit = match self.take_external_propagator() {
            Some(mut propagator) => {
                let elit = propagator.cb_decide();
                self.put_external_propagator(Some(propagator));
                elit
            }
            None => 0,
        };
        self.forced_backt_allowed = false;
        self.stats.up_cb += 1;
        self.stats.up_cb_decide += 1;
        if elit != 0 {
            self.stats.up_cb_decided += 1;
        }
        if level_before != self.level {
            self.stats.up_cb_decide_force_bt += 1;
            self.propagate();
            debug_assert!(!self.unsat);
            debug_assert!(self.conflict.is_null());
            self.notify_assignments();
            // Forced backtrack below the pseudo decision levels:
            // let 'decide' handle it.
            if (self.level as usize) < self.assumptions.len()
                || ((self.level as usize) == self.assumptions.len()
                    && !self.constraint.is_empty())
            {
                return 0;
            }
            return self.ask_decision();
        }
        if elit == 0 {
            return 0;
        }
        debug_assert!(
            self.external_observed_elit(elit),
            "external decisions are only allowed over observed variables."
        );
        let ilit = self.internal_lit_of_elit(elit);
        debug_assert!(ilit != 0 && self.observed(ilit));
        debug_assert!(
            self.fixed(ilit) == 0 && self.val(ilit) == 0,
            "external decisions are only allowed over unassigned variables."
        );
        ilit
    }

    pub fn is_external_forgettable(&mut self, id: i64) -> bool {
        self.forgettable_original.contains_key(&id)
    }

    pub fn mark_garbage_external_forgettable(&mut self, id: i64) {
        if let Some(v) = self.forgettable_original.get_mut(&id) {
            if !v.is_empty() {
                v[0] = 0;
            }
        }
    }

    pub fn check_watched_literal_invariants(&mut self) {
    }

    pub fn get_merged_literals(&mut self, eq_class: &mut Vec<i32>) -> bool {
        eq_class.clear();
        if self.trail.is_empty() {
            return false;
        }
        let ilit = self.trail[0];
        let lit_level = self.var(ilit).level;
        if lit_level == 0 {
            let e2i_size = self.e2i.len();
            let ivar = ilit.abs();
            for i in 0..e2i_size {
                let other = self.e2i[i].abs();
                if other == ivar {
                    if self.e2i[i] == ilit {
                        eq_class.push(i as i32);
                    } else {
                        eq_class.push(-(i as i32));
                    }
                }
            }
            return true;
        }
        false
    }

    pub fn get_all_fixed_literals(&mut self, fixed_lits: &mut Vec<i32>) {
        fixed_lits.clear();
        if self.trail.is_empty() {
            return;
        }
        let e2i_size = self.e2i.len();
        for eidx in 1..e2i_size {
            let ilit = self.e2i[eidx];
            if ilit != 0 {
                let is_evar = if eidx < self.ervars.len() { self.ervars[eidx] } else { false };
                if !is_evar {
                    let f = self.flags(ilit);
                    if f.status == crate::flags::Flags::FIXED {
                        fixed_lits.push(self.val(ilit) as i32 * eidx as i32);
                    }
                }
            }
        }
    }

    pub fn learn_external_reason_clause(&mut self, lit: i32, falsified_elit: i32, no_backtrack: bool) -> *mut Clause {
        let clause_tmp = std::mem::take(&mut self.clause);
        debug_assert!(self.clause.is_empty());
        debug_assert!(self.original.is_empty());
        self.stats.up_cb_prop_explain += 1;
        let elit = if falsified_elit == 0 {
            debug_assert!(self.fixed(lit) == 0);
            self.externalize(lit)
        } else {
            falsified_elit
        };
        // Reason clauses are by default forgettable iff the
        // propagator says so ('are_reasons_forgettable').
        let forgettable = match &self.external_propagator {
            Some(propagator) => propagator.are_reasons_forgettable(),
            None => false,
        };
        self.ext_clause_forgettable = forgettable;
        self.add_external_clause(elit, no_backtrack);
        self.clause = clause_tmp;
        self.newest_clause
    }

    pub fn wrapped_learn_external_reason_clause(&mut self, ilit: i32) -> *mut Clause {
        let chain_tmp = std::mem::take(&mut self.lrat_chain);
        self.lrat_chain.clear();
        let res = if self.clause.is_empty() {
            self.learn_external_reason_clause(ilit, 0, true)
        } else {
            let clause_tmp = std::mem::take(&mut self.clause);
            self.clause.clear();
            let r = self.learn_external_reason_clause(ilit, 0, true);
            debug_assert!(self.clause.is_empty());
            self.clause = clause_tmp;
            r
        };
        debug_assert!(self.lrat_chain.is_empty());
        self.lrat_chain = chain_tmp;
        res
    }

    pub fn assign_original_unit(&mut self, id: i64, lit: i32) {
        debug_assert!(!self.unsat);
        let idx = self.vidx(lit);
        debug_assert!(self.val(lit) == 0);
        debug_assert!(!self.flags(idx).eliminated());
        let v = &mut self.vtab[idx as usize];
        v.level = 0;
        v.trail = self.trail.len() as i32;
        v.reason = Reason::UNIT;
        let tmp = if lit > 0 { 1i8 } else { -1i8 };
        self.set_val(idx, tmp);
        self.trail.push(lit);
        self.num_assigned += 1;
        let uidx = self.vlit(lit);
        if self.lrat || self.frat {
            *self.unit_clauses(uidx) = id;
        }
        self.mark_fixed(lit);
        if self.level != 0 {
            return;
        }
        if self.propagate() {
            return;
        }
        debug_assert!(!self.conflict.is_null());
        self.learn_empty_clause();
    }
}
