// Ported from legacy/src/backward.cpp and backward.hpp

use crate::clause::Clause;
use crate::elim::Eliminator;
use crate::internal::Internal;
use crate::occs;

impl Internal {
    pub fn elim_backward_clause(&mut self, eliminator: &mut Eliminator, c: *mut Clause) {
        debug_assert!(self.opts.elimbackward != 0);
        debug_assert!(!unsafe { (*c).redundant() });
        if unsafe { (*c).garbage() } {
            return;
        }
        let mut len: usize = usize::MAX;
        let mut size: usize = 0;
        let mut best: i32 = 0;
        let mut satisfied: bool = false;
        debug_assert!(self.mini_chain.is_empty());
        let c_lits: Vec<i32> = unsafe { (*c).lits().to_vec() };
        for &lit in &c_lits {
            let tmp = self.val(lit);
            if tmp > 0 {
                satisfied = true;
                break;
            }
            if tmp < 0 {
                continue;
            }
            let l = self.occs(lit).len();
            if l < len {
                best = lit;
                len = l;
            }
            self.mark_lit(lit);
            size += 1;
        }
        if satisfied {
            self.elim_update_removed_clause(eliminator, c, 0);
            self.mark_garbage(c);
        } else if len > self.opts.elimocclim as usize {
            // skip
        } else {
            debug_assert!(len != 0);
            let occs_best: Vec<*mut Clause> = self.occs(best).clone();
            'outer: for &d in &occs_best {
                if d == c {
                    continue;
                }
                if unsafe { (*d).garbage() } {
                    continue;
                }
                if (unsafe { (*d).size } as usize) < size {
                    continue;
                }
                let mut negated: i32 = 0;
                let mut found: usize = 0;
                let mut satisfied_d: bool = false;
                let d_lits: Vec<i32> = unsafe { (*d).lits().to_vec() };
                for &lit in &d_lits {
                    let tmp = self.val(lit);
                    if tmp > 0 {
                        satisfied_d = true;
                        break;
                    }
                    if tmp < 0 {
                        continue;
                    }
                    let m = self.marked_lit(lit);
                    if m == 0 {
                        continue;
                    }
                    if m < 0 {
                        if negated != 0 {
                            size = usize::MAX;
                            break;
                        } else {
                            negated = lit;
                        }
                    }
                    found += 1;
                    if found == size {
                        break;
                    }
                }
                if satisfied_d {
                    self.elim_update_removed_clause(eliminator, d, 0);
                    self.mark_garbage(d);
                } else if found == size {
                    if negated == 0 {
                        self.elim_update_removed_clause(eliminator, d, 0);
                        self.mark_garbage(d);
                        self.stats.subsumed += 1;
                        self.stats.eliminate_subsumed_bw += 1;
                    } else {
                        let mut unit: i32 = 0;
                        debug_assert!(self.minimize_chain.is_empty());
                        debug_assert!(self.analyzed.is_empty());
                        debug_assert!(self.lrat_chain.is_empty());
                        eliminator.ticks += 1;
                        let mut satisfied2: bool = false;
                        for &lit in &d_lits {
                            let tmp = self.val(lit);
                            if tmp < 0 {
                                if !self.lrat {
                                    continue;
                                }
                                let f_seen = self.flags(lit).seen;
                                debug_assert!(!f_seen);
                                if f_seen {
                                    continue;
                                }
                                self.flags_mut(lit).seen = true;
                                self.analyzed.push(lit);
                                continue;
                            }
                            if tmp > 0 {
                                satisfied2 = true;
                                break;
                            }
                            if lit == negated {
                                continue;
                            }
                            if unit != 0 {
                                unit = i32::MIN;
                                continue;
                            } else {
                                unit = lit;
                            }
                        }
                        if self.lrat && !satisfied2 {
                            for &lit in &c_lits {
                                let tmp = self.val(lit);
                                debug_assert!(tmp <= 0);
                                if tmp >= 0 {
                                    continue;
                                }
                                let f_seen = self.flags(lit).seen;
                                if f_seen && unit != 0 && unit == i32::MIN {
                                    self.flags_mut(lit).seen = false;
                                    continue;
                                } else if !f_seen {
                                    self.flags_mut(lit).seen = true;
                                    self.analyzed.push(lit);
                                }
                            }
                            if unit == i32::MIN {
                                for &lit in &d_lits {
                                    self.flags_mut(lit).seen = false;
                                }
                            }
                            let analyzed = self.analyzed.clone();
                            for &lit in &analyzed {
                                let f_seen = self.flags(lit).seen;
                                if !f_seen {
                                    self.flags_mut(lit).seen = true;
                                    continue;
                                }
                                let id = self.unit_id(-lit);
                                self.lrat_chain.push(id);
                            }
                            self.clear_analyzed_literals();
                            self.lrat_chain.push(unsafe { (*d).id });
                            self.lrat_chain.push(unsafe { (*c).id });
                        } else if self.lrat {
                            self.clear_analyzed_literals();
                        }
                        if satisfied2 {
                            debug_assert!(self.lrat_chain.is_empty());
                            self.mark_garbage(d);
                            self.elim_update_removed_clause(eliminator, d, 0);
                        } else if unit != 0 && unit != i32::MIN {
                            debug_assert!(unit != 0);
                            self.assign_unit(unit);
                            self.elim_propagate(eliminator, unit);
                            self.lrat_chain.clear();
                            break 'outer;
                        } else if self.occs(negated).len() <= self.opts.elimocclim as usize {
                            self.strengthen_clause(d, negated);
                            occs::remove_occs(self.occs(negated), d);
                            self.elim_update_removed_lit(eliminator, negated);
                            self.stats.eliminate_strength_bw += 1;
                            debug_assert!(negated != best);
                            eliminator.enqueue(d);
                        }
                        self.lrat_chain.clear();
                    }
                }
            }
        }
        self.mini_chain.clear();
        self.unmark_clause_literals(c);
    }

    pub fn elim_backward_clauses(&mut self, eliminator: &mut Eliminator) {
        if self.opts.elimbackward == 0 {
            debug_assert!(eliminator.backward.is_empty());
            return;
        }
        while !self.unsat {
            let c = eliminator.dequeue();
            if c.is_null() {
                break;
            }
            self.elim_backward_clause(eliminator, c);
        }
    }
}