// Ported from legacy/src/warmup.cpp

use crate::internal::{Internal, Mode};
use crate::util;
use crate::var::Reason;

impl Internal {
    pub fn warmup_assign(&mut self, lit: i32, reason: Reason) {
        debug_assert!(self.level != 0);
        self.require_mode(Mode::Search);
        let idx = self.vidx(lit);
        debug_assert!(!reason.is_external());
        debug_assert!(self.val(idx) == 0);
        debug_assert!(!self.flags(idx).eliminated() || reason.is_decision());
        debug_assert!(!self.searching_lucky_phases);
        debug_assert!(self.lrat_chain.is_empty());
        let lit_level = self.level;
        let trail_len = self.trail.len() as i32;
        {
            let v = self.var_mut(idx);
            v.level = lit_level;
            v.trail = trail_len;
            v.reason = reason;
        }
        debug_assert!((self.num_assigned as i64) < self.max_var as i64);
        debug_assert!(self.num_assigned == self.trail.len());
        self.num_assigned += 1;
        let tmp = util::sign(lit) as i8;
        self.phases.saved[idx as usize] = tmp;
        self.set_val(idx, tmp);
        debug_assert!(self.val(lit) > 0);
        debug_assert!(self.val(-lit) < 0);
        self.trail.push(lit);
    }

    pub fn warmup_propagate_beyond_conflict(&mut self) {
        debug_assert!(!self.unsat);
        debug_assert!(self.ignore.is_null());
        let before = self.propagated;
        while self.propagated != self.trail.len() {
            let lit = -self.trail[self.propagated];
            self.propagated += 1;
            let widx = self.vlit(lit);
            let mut ws = std::mem::take(&mut self.wtab[widx]);
            let eow = ws.len();
            let mut j: usize = 0;
            let mut i: usize = 0;
            while i != eow {
                let w = ws[i];
                i += 1;
                ws[j] = w;
                j += 1;
                let b = self.val(w.blit);
                if b > 0 {
                    continue;
                }
                if w.binary() {
                    if b < 0 {
                        self.stats.walk_warmup_conflicts += 1;
                    } else {
                        self.warmup_assign(w.blit, Reason::from_ptr(w.clause));
                    }
                    continue;
                }
                let clause = w.clause;
                if unsafe { (*clause).garbage() } {
                    j -= 1;
                    continue;
                }
                let lits = unsafe { (*clause).lits_mut().as_mut_ptr() };
                let other = unsafe { *lits } ^ unsafe { *lits.add(1) } ^ lit;
                let u = self.val(other);
                if u > 0 {
                    ws[j - 1].blit = other;
                } else {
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
                    // Upstream warmup.cpp deliberately does not update
                    // 'clause->pos' here (the update is inside an
                    // '#if 0' block there); only propagate.cpp does.
                    if v > 0 {
                        ws[j - 1].blit = r;
                    } else if v == 0 {
                        unsafe {
                            *lits.add(0) = other;
                            *lits.add(1) = r;
                            *lits.add(k) = lit;
                        }
                        self.watch_literal(r, lit, clause);
                        j -= 1;
                    } else if u == 0 {
                        self.build_chain_for_units(other, clause, false);
                        self.warmup_assign(other, Reason::from_ptr(clause));
                    } else {
                        self.stats.walk_warmup_conflicts += 1;
                    }
                }
            }
            if j != i {
                ws.truncate(j);
            }
            self.wtab[widx] = ws;
        }
        debug_assert!(self.propagated == self.trail.len());
        self.stats.walk_warmup_propagate += (self.trail.len() - before) as i64;
    }

    pub fn warmup_decide(&mut self) -> i32 {
        debug_assert!(!self.satisfied());
        let mut res = 0i32;
        if (self.level as usize) < self.assumptions.len() {
            let lit = self.assumptions[self.level as usize];
            debug_assert!(self.assumed(lit));
            let tmp = self.val(lit);
            if tmp < 0 {
                res = 20;
            } else if tmp > 0 {
                self.new_trail_level(0);
                self.notify_decision();
            } else {
                self.search_assume_decision(lit);
            }
        } else if (self.level as usize) == self.assumptions.len() && !self.constraint.is_empty() {
            let mut satisfied_lit = 0;
            let mut unassigned_lit = 0;
            let mut previous_lit = 0;
            let size_constraint = self.constraint.len();
            for i in 0..size_constraint {
                let lit = self.constraint[i];
                self.constraint[i] = previous_lit;
                previous_lit = lit;
                let tmp = self.val(lit);
                if tmp < 0 {
                    continue;
                }
                if tmp > 0 {
                    satisfied_lit = lit;
                    break;
                }
                debug_assert!(tmp == 0);
                if unassigned_lit == 0 || self.better_decision(lit, unassigned_lit) {
                    unassigned_lit = lit;
                }
            }
            if satisfied_lit != 0 {
                self.constraint[0] = satisfied_lit;
                self.new_trail_level(0);
                self.notify_decision();
            } else {
                if size_constraint > 0 {
                    for i in 0..size_constraint - 1 {
                        self.constraint[i] = self.constraint[i + 1];
                    }
                    self.constraint[size_constraint - 1] = previous_lit;
                }
                if unassigned_lit != 0 {
                    self.search_assume_decision(unassigned_lit);
                } else {
                    self.unsat_constraint = true;
                    res = 20;
                }
            }
        } else {
            let target = self.stable || self.opts.target == 2;
            self.stats.walk_warmup_decision += 1;
            let idx = self.next_decision_variable();
            if self.flags(idx).eliminated() {
                self.stats.walk_warmup_dummy += 1;
            }
            let decision = self.decide_phase(idx, target);
            self.new_trail_level(decision);
            self.warmup_assign(decision, Reason::DECISION);
            self.notify_decision();
        }
        if res != 0 {
            self.marked_failed = false;
        }
        res
    }

    pub fn warmup(&mut self) -> i32 {
        debug_assert!(!self.unsat);
        debug_assert!(self.level == 0);
        if self.opts.warmup == 0 {
            return 0;
        }
        self.require_mode(Mode::Walk);
        self.stats.walk_warmup += 1;
        let mut res = 0i32;
        let assms_constraint_level =
            self.assumptions.len() + if self.constraint.is_empty() { 0 } else { 1 };
        while res == 0
            && (self.level as usize) < assms_constraint_level
            && self.num_assigned < self.max_var as usize
        {
            debug_assert!(self.num_assigned < self.max_var as usize);
            res = self.warmup_decide();
            if !self.propagate() {
                res = 20;
                self.marked_failed = false;
                break;
            }
        }
        let no_backtrack_notification = self.level == 0;
        debug_assert!(res != 0 || self.propagated == self.trail.len());
        debug_assert!(!self.private_steps);
        self.private_steps = true;
        while res == 0 && self.num_assigned < self.max_var as usize {
            debug_assert!(self.propagated == self.trail.len());
            res = self.warmup_decide();
            self.warmup_propagate_beyond_conflict();
        }
        debug_assert!(res != 0 || self.num_assigned == self.max_var as usize);
        self.private_steps = no_backtrack_notification;
        if res == 0 {
            self.backtrack_without_updating_phases(0);
        }
        self.private_steps = false;
        self.require_mode(Mode::Walk);
        res
    }
}
