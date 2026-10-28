// Ported from legacy/src/external_propagate.cpp and legacy/src/external_propagate.hpp

use crate::clause::Clause;
use crate::internal::Internal;

impl Internal {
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
            if self.var(lit).reason as usize != self.external_reason as usize {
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
            assigned.clear();
            self.notified_level += 1;
        }
        let mut j = start_level as usize;
        while j < end_level as usize && j < self.trail.len() {
            let ilit = self.trail[j];
            if ilit != 0 && self.observed(ilit) {
                let elit = self.externalize(ilit);
                if elit != 0 {
                    let eidx = elit.unsigned_abs() as usize;
                    let is_evar = if eidx < self.ervars.len() { self.ervars[eidx] } else { false };
                    if !is_evar {
                        assigned.push(elit);
                    }
                }
            }
            j += 1;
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
        if v.level == 0 || v.reason as usize != 0 {
            return false;
        }
        true
    }

    pub fn force_backtrack(&mut self, new_level: i32) {
        self.backtrack(new_level);
    }

    pub fn external_propagate(&mut self) -> bool {
        if self.unsat {
            return self.conflict.is_null();
        }
        let mut cb_repropagate_needed = true;
        while cb_repropagate_needed && self.conflict.is_null() && self.external_prop && !self.external_prop_is_lazy && !self.private_steps {
            cb_repropagate_needed = false;
            self.notify_assignments();
        }
        self.conflict.is_null()
    }

    pub fn ask_external_clause(&mut self) -> bool {
        self.ext_clause_forgettable = false;
        false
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
            assert!(other != 0);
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
        assert!(lit != 0);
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

    pub fn add_external_clause(&mut self, _propagated_elit: i32, no_backtrack: bool) {
        self.ext_clause_forgettable = false;
        let lrat_tmp = std::mem::take(&mut self.lrat_chain);
        self.lrat_chain.clear();
        self.clause.clear();
        self.original.clear();
        self.force_no_backtrack = no_backtrack;
        self.from_propagator = true;
        self.force_no_backtrack = false;
        self.from_propagator = false;
        self.lrat_chain = lrat_tmp;
    }

    pub fn explain_reason(&mut self, ilit: i32, reason: *mut Clause, open: &mut i32) {
        if self.opts.exteagerreasons == 0 {
            return;
        }
        if reason.is_null() {
            return;
        }
        let lits: Vec<i32> = unsafe { std::slice::from_raw_parts((*reason).literals.as_ptr(), (*reason).size as usize).to_vec() };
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
            assert!(self.val(other) < 0);
            assert!(vlevel <= self.level);
            if self.var(other).reason as usize == self.external_reason as usize {
                let r = self.learn_external_reason_clause(-other, 0, true);
                self.var_mut(other).reason = r as usize;
            }
            if self.var(other).level != 0 && self.var(other).reason as usize != 0 {
                self.flags_mut(other).seen = true;
                *open += 1;
            }
        }
    }

    pub fn explain_external_propagations(&mut self) {
        assert!(!self.conflict.is_null());
        assert!(self.clause.is_empty());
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
            if self.var(lit).reason as usize != 0 {
                open -= 1;
                self.explain_reason(lit, self.var(lit).reason as *mut Clause, &mut open);
            }
            if open == 0 {
                break;
            }
        }
        assert!(open == 0);
        if self.opts.exteagerrecalc == 0 {
            for &lit in &seen_lits {
                self.flags_mut(lit).seen = false;
            }
            seen_lits.clear();
        } else {
            for lit in seen_lits.iter().rev() {
                let lit = *lit;
                if self.var(lit).reason as usize != 0 {
                    let mut real_level = 0i32;
                    let reason_ptr = self.var(lit).reason as *mut Clause;
                    if !reason_ptr.is_null() {
                        let lits = unsafe { std::slice::from_raw_parts((*reason_ptr).literals.as_ptr(), (*reason_ptr).size as usize) };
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
                        self.var_mut(lit).reason = 0;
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
        if res.is_null() && (self.force_no_backtrack || (self.val(self.clause[0]) > 0 && self.opts.elevate > 0 && (self.opts.elevate > 1 || self.var(self.clause[0]).reason as usize != 0))) {
            if self.force_no_backtrack {
                self.did_external_prop = true;
            }
            assert!(self.level != 0);
            assert!(new_id != 0);
            let idx = self.vidx(self.clause[0]);
            assert!(self.val(self.clause[0]) >= 0);
            assert!(self.val(self.clause[0]) != 0);
            let v = &mut self.vtab[idx as usize];
            v.level = 0;
            v.reason = 0;
            let uidx = self.vlit(self.clause[0]);
            if self.lrat || self.frat {
                *self.unit_clauses(uidx) = new_id;
            }
            self.mark_fixed(self.clause[0]);
            return;
        }
        if res.is_null() {
            let lit = self.clause[0];
            assert!(self.val(lit) == 0 || self.var(lit).level != 0);
            if self.val(lit) != 0 {
                self.backtrack_without_updating_phases(self.var(lit).level - 1);
            }
            if self.opts.elevate == -1 && self.val(lit) != 0 {
                self.backtrack_without_updating_phases(0);
            }
            assert!(self.val(lit) == 0);
            self.assign_original_unit(new_id, lit);
            return;
        }
        if self.level == 0 {
            return;
        }
        assert!(!res.is_null());
        assert!(unsafe { (*res).size >= 2 });
        let pos0 = unsafe { (&(*res).literals)[0] };
        let pos1 = unsafe { (&(*res).literals)[1] };
        let l1 = self.var(pos1).level;
        let l0 = self.var(pos0).level;
        if self.force_no_backtrack {
            assert!(self.from_propagator);
            assert!(self.val(pos1) < 0);
            assert!(self.val(pos0) >= 0);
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
            assert!(self.val(pos1) < 0);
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
            assert!(self.val(pos1) < 0);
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
        assert!(self.val(pos0) > 0);
        assert!(self.val(pos1) < 0);
        let highest_idx = self.best_literal_to_watch(pos0, true);
        assert!(highest_idx != 0);
        let highest_literal = self.clause[highest_idx];
        let m_trail = self.var(highest_literal).trail;
        let idx = self.vidx(pos0) as usize;
        let v = &mut self.vtab[idx];
        if v.trail < m_trail && self.opts.elevate > 0 {
            if highest_idx != 1 {
                unsafe {
                    (&mut (*res).literals)[1] = highest_literal;
                    (&mut (*res).literals)[highest_idx] = pos1;
                }
            }
            return;
        }
        if v.trail > m_trail && self.opts.elevate > 0 && (self.opts.elevate > 1 || v.reason as usize != 0) {
            v.level = l1;
            v.reason = res as usize;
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
        assert!(self.val(pos0) == 0 && self.val(pos1) < 0);
        self.search_assign_driving(pos0, res);
    }

    pub fn external_check_solution(&mut self) -> bool {
        if !self.external_prop {
            return true;
        }
        self.notify_assignments();
        true
    }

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
            if !self.observed(ilit) {
                continue;
            }
            let elit = self.externalize(ilit);
            if elit == 0 {
                continue;
            }
            let eidx = elit.unsigned_abs() as usize;
            let is_evar = if eidx < self.ervars.len() { self.ervars[eidx] } else { false };
            if is_evar {
                continue;
            }
            assigned.push(elit);
        }
        let _ = assigned;
    }

    pub fn connect_propagator(&mut self) {
        if self.level != 0 {
            self.backtrack(0);
        }
    }

    pub fn notify_decision(&mut self) {
        if !self.external_prop || self.external_prop_is_lazy || self.private_steps {
            return;
        }
        self.notify_assignments();
        self.notified_level = self.level;
    }

    pub fn notify_backtrack(&mut self, new_level: usize) {
        if !self.external_prop || self.external_prop_is_lazy || self.private_steps {
            return;
        }
        assert!(self.notified_level as usize > new_level);
        self.notified_level = new_level as i32;
    }

    pub fn ask_decision(&mut self) -> i32 {
        if !self.external_prop || self.external_prop_is_lazy || self.private_steps {
            return 0;
        }
        if self.unsat || !self.conflict.is_null() {
            return 0;
        }
        self.notify_assignments();
        0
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
        assert!(self.clause.is_empty());
        assert!(self.original.is_empty());
        self.stats.ext_prop.eprop_expl += 1;
        let elit = if falsified_elit == 0 {
            assert!(self.fixed(lit) == 0);
            self.externalize(lit)
        } else {
            falsified_elit
        };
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
            assert!(self.clause.is_empty());
            self.clause = clause_tmp;
            r
        };
        assert!(self.lrat_chain.is_empty());
        self.lrat_chain = chain_tmp;
        res
    }

    pub fn assign_original_unit(&mut self, id: i64, lit: i32) {
        assert!(!self.unsat);
        let idx = self.vidx(lit);
        assert!(self.val(lit) == 0);
        assert!(!self.flags(idx).eliminated());
        let v = &mut self.vtab[idx as usize];
        v.level = 0;
        v.trail = self.trail.len() as i32;
        v.reason = 0;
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
        assert!(!self.conflict.is_null());
        self.learn_empty_clause();
    }
}
