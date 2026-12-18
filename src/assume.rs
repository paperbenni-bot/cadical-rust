// Ported from legacy/src/assume.cpp and legacy/src/assume.hpp

use crate::clause::Clause;
use crate::internal::Internal;
use crate::tracer::ConclusionType;
use crate::var::Reason;

impl Internal {
    pub fn assume(&mut self, lit: i32) {
        if self.level != 0 && self.opts.ilb == 0 {
            self.backtrack(0);
        } else if self.val(lit) < 0 {
            self.backtrack(std::cmp::max(0, self.var(lit).level - 1));
        }
        let bit = crate::util::bign(lit);
        {
            let f = self.flags(lit);
            if (f.assumed as u32 & bit) != 0 {
                crate::LOG!("ignoring already assumed {}", lit);
                return;
            }
        }
        crate::LOG!("assume {}", lit);
        self.flags_mut(lit).assumed |= bit as u8;
        self.assumptions.push(lit);

        // freeze (lit)
        let idx = self.vidx(lit) as usize;
        if idx >= self.frozentab.len() {
            let mut new_vsize = if self.vsize != 0 {
                2 * self.vsize
            } else {
                1 + self.max_var as usize
            };
            while new_vsize <= self.max_var as usize {
                new_vsize *= 2;
            }
            self.frozentab.resize(new_vsize, 0);
        }
        let r = &mut self.frozentab[idx];
        if *r < u32::MAX {
            *r += 1;
        }
    }

    pub fn assume_analyze_literal(&mut self, lit: i32) {
        debug_assert!(lit != 0);
        {
            let f = self.flags_mut(lit);
            if f.seen {
                return;
            }
            f.seen = true;
        }
        self.analyzed.push(lit);
        let v = self.var(lit);
        debug_assert!(self.val(lit) < 0);
        if v.reason.is_external() {
            let r = self.wrapped_learn_external_reason_clause(-lit);
            self.var_mut(lit).reason = Reason::from_ptr(r);
            debug_assert!(r != std::ptr::null_mut() || self.var(lit).level == 0);
        }
        debug_assert!(!self.var(lit).reason.is_external());
        if self.var(lit).level == 0 {
            let id = self.unit_id(-lit);
            self.lrat_chain.push(id);
            return;
        }
        if let Some(reason) = self.var(lit).reason.clause() {
            let reason = reason.as_ptr();
            let r_lits = unsafe { (*reason).lits().to_vec() };
            for &other in &r_lits {
                self.assume_analyze_literal(other);
            }
            self.lrat_chain.push(unsafe { (*reason).id });
            return;
        }
        if self.var(lit).reason.is_decision() {
            // Upstream's empty decision pseudo clause has id 0 and no
            // literals: nothing to analyze (nor to justify).
            return;
        }
        debug_assert!(self.assumed(-lit));
        crate::LOG!("failed assumption {}", -lit);
        self.clause.push(lit);
    }

    pub fn assume_analyze_reason(&mut self, lit: i32, reason: *mut Clause) {
        debug_assert!(!reason.is_null());
        debug_assert!(!self.var(lit).reason.is_external());
        debug_assert!(self.lrat);
        debug_assert!(self.lrat_chain.is_empty());
        let r_lits = unsafe { (*reason).lits().to_vec() };
        for &other in &r_lits {
            if other != lit {
                self.assume_analyze_literal(other);
            }
        }
        self.lrat_chain.push(unsafe { (*reason).id });
    }

    pub fn failing(&mut self) {
        // START (analyze) profiling not ported.

        crate::LOG!("analyzing failing assumptions");

        debug_assert!(self.analyzed.is_empty());
        debug_assert!(self.clause.is_empty());
        debug_assert!(self.lrat_chain.is_empty());
        debug_assert!(!self.marked_failed);
        debug_assert!(self.conflict_id == 0);

        if !self.unsat_constraint {
            // Search for failing assumptions in the (internal) assumption stack.
            let mut failed_unit: i32 = 0;
            let mut failed_clashing: i32 = 0;
            let mut first_failed: i32 = 0;
            let mut failed_level: i32 = i32::MAX;
            let mut efailed: i32 = 0;

            for &lit in &self.assumptions.clone() {
                if self.val(lit) >= 0 {
                    continue;
                }
                let vlevel = self.var(lit).level;
                if vlevel == 0 {
                    failed_unit = lit;
                    efailed = self.externalize(lit);
                    break;
                }
                if failed_clashing != 0 {
                    continue;
                }
                if self.var(lit).reason.is_external() {
                    let ev_var_level = self.var(lit).level;
                    let r = self.learn_external_reason_clause(-lit, 0, false);
                    self.var_mut(lit).reason = Reason::from_ptr(r);
                    if r.is_null() {
                        self.var_mut(lit).level = 0;
                        failed_unit = lit;
                        efailed = self.externalize(lit);
                        break;
                    }
                    self.var_mut(lit).level = 0;
                    let r_lits = unsafe { (*r).lits().to_vec() };
                    for &other in &r_lits {
                        if other == -lit {
                            continue;
                        }
                        debug_assert!(self.val(other) != 0);
                        let tmp = self.var(other).level;
                        if tmp > self.var(lit).level {
                            self.var_mut(lit).level = tmp;
                        }
                    }
                    if self.var(lit).level == 0 {
                        failed_unit = lit;
                        efailed = self.externalize(lit);
                        break;
                    }
                    let _ = ev_var_level;
                }
                debug_assert!(!self.var(lit).reason.is_external());
                if self.var(lit).reason.is_unit() {
                    failed_clashing = lit;
                    efailed = self.externalize(lit);
                } else if first_failed == 0 || self.var(lit).level < failed_level {
                    first_failed = lit;
                    efailed = self.externalize(lit);
                    failed_level = self.var(lit).level;
                }
            }

            debug_assert!(self.clause.is_empty());

            // Get the 'failed' assumption.
            let failed: i32 = if failed_unit != 0 {
                failed_unit
            } else if failed_clashing != 0 {
                failed_clashing
            } else {
                first_failed
            };
            debug_assert!(failed != 0);
            debug_assert!(efailed != 0);

            // Mark literal 'failed' as failed assumption.
            {
                let bit = crate::util::bign(failed);
                let f = self.flags_mut(failed);
                debug_assert!((f.failed as u32 & bit) == 0);
                f.failed |= bit as u8;
            }

            // First case (1).
            if failed_unit != 0 {
                debug_assert!(failed == failed_unit);
                crate::LOG!("root-level falsified assumption {}", failed);
                if self.proof != 0 {
                    if self.lrat {
                        let eidx = ((efailed > 0) as usize) + 2usize * efailed.unsigned_abs() as usize;
                        debug_assert!(eidx < self.ext_units.len());
                        let id = self.ext_units[eidx];
                        if id != 0 {
                            self.lrat_chain.push(id);
                        } else {
                            let id = self.unit_id(-failed_unit);
                            self.lrat_chain.push(id);
                        }
                    }
                    self.clause_id += 1;
                    let proof = self.proof as *mut crate::proof::Proof;
                    let lrat = self.lrat_chain.clone();
                    unsafe {
                        (*proof).add_assumption_clause_unit(self.clause_id, -efailed, &lrat);
                    }
                    self.conclusion.push(self.clause_id);
                    self.lrat_chain.clear();
                }
                // goto DONE
                // STOP (analyze)
                return;
            }

            // Second case (2).
            if failed_clashing != 0 {
                debug_assert!(failed == failed_clashing);
                crate::LOG!("clashing assumptions {} and {}", failed, -failed);
                let bit = crate::util::bign(-failed);
                let f = self.flags_mut(-failed);
                debug_assert!((f.failed as u32 & bit) == 0);
                f.failed |= bit as u8;
                if self.proof != 0 {
                    let mut clash = vec![self.externalize(failed), self.externalize(-failed)];
                    self.clause_id += 1;
                    let proof = self.proof as *mut crate::proof::Proof;
                    let lrat = self.lrat_chain.clone();
                    unsafe {
                        (*proof).add_assumption_clause_literals(self.clause_id, &clash, &lrat);
                    }
                    self.conclusion.push(self.clause_id);
                }
                // goto DONE
                return;
            }

            // Fall through to third case (3).
            crate::LOG!(
                "starting with assumption {} falsified on minimum decision level {}",
                first_failed,
                failed_level
            );

            debug_assert!(first_failed != 0);
            debug_assert!(failed_level > 0);

            {
                crate::LOG!("failed assumption {}", first_failed);
                let f = self.flags_mut(first_failed);
                debug_assert!(!f.seen);
                f.seen = true;
                debug_assert!((f.failed & crate::util::bign(first_failed) as u8) != 0);
                self.analyzed.push(-first_failed);
                self.clause.push(-first_failed);
            }
        } else {
            // unsat_constraint
            for &lit in &self.constraint.clone() {
                let lit = -lit;
                debug_assert!(lit != i32::MIN);
                self.flags_mut(lit).seen = true;
                self.analyzed.push(lit);
            }
        }

        // constraint proof helpers
        let mut constraint_chains: Vec<Vec<i64>> = Vec::new();
        let mut constraint_clauses: Vec<Vec<i32>> = Vec::new();
        let mut sum_constraints: Vec<i32> = Vec::new();
        let mut econstraints: Vec<i32> = Vec::new();

        // dedup econstraints from constraint (external-ish)
        for &ilit in &self.constraint.clone() {
            let elit = self.externalize(ilit);
            if elit == 0 {
                continue;
            }
            let f = self.flags(ilit);
            if f.seen {
                continue;
            }
            if econstraints.contains(&elit) {
                continue;
            }
            econstraints.push(elit);
        }

        if !self.lrat {
            let mut next = 0usize;
            while next < self.analyzed.len() {
                let lit = self.analyzed[next];
                next += 1;
                debug_assert!(self.val(lit) > 0);
                let vlevel = self.var(lit).level;
                if vlevel == 0 {
                    continue;
                }
                if self.var(lit).reason.is_external() {
                    let r = self.wrapped_learn_external_reason_clause(lit);
                    self.var_mut(lit).reason = Reason::from_ptr(r);
                    if r.is_null() {
                        self.var_mut(lit).level = 0;
                        continue;
                    }
                }
                debug_assert!(!self.var(lit).reason.is_external());
                if let Some(reason) = self.var(lit).reason.clause() {
                    let reason = reason.as_ptr();
                    debug_assert!(vlevel != 0);
                    crate::LOG!(reason, "analyze reason");
                    let r_lits = unsafe { (*reason).lits().to_vec() };
                    for &other in &r_lits {
                        let f = self.flags(other);
                        if f.seen {
                            continue;
                        }
                        self.flags_mut(other).seen = true;
                        debug_assert!(self.val(other) < 0);
                        self.analyzed.push(-other);
                    }
                } else if self.var(lit).reason.is_decision() {
                    // Empty decision pseudo reason: nothing to expand.
                } else {
                    debug_assert!(self.assumed(lit));
                    crate::LOG!("failed assumption {}", lit);
                    self.clause.push(-lit);
                    let bit = crate::util::bign(lit);
                    let f = self.flags_mut(lit);
                    debug_assert!((f.failed as u32 & bit) == 0);
                    f.failed |= bit as u8;
                }
            }
            self.clear_analyzed_literals();
        } else if !self.unsat_constraint {
            debug_assert!(self.clause.len() == 1);
            let lit = self.clause[0];
            let mut reason = self.var(lit).reason;
            if reason.is_external() {
                let r = self.wrapped_learn_external_reason_clause(lit);
                self.var_mut(lit).reason = Reason::from_ptr(r);
                reason = Reason::from_ptr(r);
            }
            debug_assert!(!reason.is_external());
            if let Some(reason) = reason.clause() {
                self.assume_analyze_reason(lit, reason.as_ptr());
            } else if !reason.is_decision() {
                let id = self.unit_id(lit);
                self.lrat_chain.push(id);
            }
            for &l in &self.clause.clone() {
                let bit = crate::util::bign(-l);
                let f = self.flags_mut(l);
                if (f.failed as u32 & bit) == 0 {
                    f.failed |= bit as u8;
                }
            }
            self.clear_analyzed_literals();
        } else {
            // LRAT for unsat_constraint
            debug_assert!(self.clause.is_empty());
            self.clear_analyzed_literals();
            for &lit in &self.constraint.clone() {
                debug_assert!(lit != i32::MIN);
                self.assume_analyze_literal(lit);
                let mut empty_chain: Vec<i64> = Vec::new();
                let mut empty_clause: Vec<i32> = Vec::new();
                constraint_chains.push(empty_chain);
                constraint_clauses.push(empty_clause);
                for &ign in &self.clause.clone() {
                    constraint_clauses.last_mut().unwrap().push(ign);
                    let bit = crate::util::bign(-ign);
                    let f = self.flags(ign);
                    if (f.failed as u32 & bit) == 0 {
                        sum_constraints.push(ign);
                        debug_assert!((self.flags(ign).failed as u32 & bit) == 0);
                        self.flags_mut(ign).failed |= bit as u8;
                    }
                }
                self.clause.clear();
                self.clear_analyzed_literals();
                let mut chain_copy: Vec<i64> = self.lrat_chain.clone();
                for p in &mut chain_copy {
                    // already values
                }
                if let Some(last) = constraint_chains.last_mut() {
                    for p in self.lrat_chain.clone() {
                        last.push(p);
                    }
                }
                self.lrat_chain.clear();
            }
            for &lit in &sum_constraints {
                self.clause.push(lit);
            }
        }
        self.clear_analyzed_literals();

        crate::LOG!(
            "found {} failed assumptions {:.0}%",
            self.clause.len(),
            crate::util::percent(self.clause.len() as f64, self.assumptions.len() as f64)
        );

        if !self.unsat_constraint {
            // external->check_learned_clause (); (not ported)
            if self.proof != 0 {
                let mut eclause: Vec<i32> = Vec::new();
                for &lit in &self.clause {
                    eclause.push(self.externalize(lit));
                }
                self.clause_id += 1;
                let proof = self.proof as *mut crate::proof::Proof;
                let lrat = self.lrat_chain.clone();
                unsafe {
                    (*proof).add_assumption_clause_literals(self.clause_id, &eclause, &lrat);
                }
                self.conclusion.push(self.clause_id);
                self.lrat_chain.clear();
            }
        } else {
            debug_assert!(!self.lrat || (self.constraint.len() == constraint_clauses.len() && self.constraint.len() == constraint_chains.len()));
            // iterate constraint reversed
            let constraint_copy = self.constraint.clone();
            for lit in constraint_copy.iter().rev() {
                let lit = *lit;
                if self.lrat {
                    self.clause.clear();
                    if let Some(last) = constraint_clauses.last_mut() {
                        let c = last.clone();
                        for &ign in &c {
                            self.clause.push(ign);
                        }
                        constraint_clauses.pop();
                    }
                }
                self.clause.push(-lit);
                // external->check_learned_clause (); (not ported)
                if self.proof != 0 {
                    if self.lrat {
                        if let Some(last) = constraint_chains.last_mut() {
                            let c = last.clone();
                            for p in c {
                                self.lrat_chain.push(p);
                            }
                            constraint_chains.pop();
                        }
                        crate::LOG!(self.lrat_chain.as_slice(), "assume proof chain with constraints");
                    }
                    let mut eclause: Vec<i32> = Vec::new();
                    for &l in &self.clause {
                        eclause.push(self.externalize(l));
                    }
                    self.clause_id += 1;
                    let proof = self.proof as *mut crate::proof::Proof;
                    let lrat = self.lrat_chain.clone();
                    unsafe {
                        (*proof).add_assumption_clause_literals(self.clause_id, &eclause, &lrat);
                    }
                    self.conclusion.push(self.clause_id);
                    self.lrat_chain.clear();
                }
                self.clause.pop();
            }
            if self.proof != 0 {
                for &elit in &econstraints {
                    if self.lrat {
                        let eidx = ((elit > 0) as usize) + 2usize * elit.unsigned_abs() as usize;
                        debug_assert!(eidx < self.ext_units.len());
                        let id = self.ext_units[eidx];
                        if id != 0 {
                            self.lrat_chain.push(id);
                        } else {
                            let mut ilit = self.e2i[elit.unsigned_abs() as usize];
                            if elit < 0 {
                                ilit = -ilit;
                            }
                            let id = self.unit_id(-ilit);
                            self.lrat_chain.push(id);
                        }
                    }
                    self.clause_id += 1;
                    let proof = self.proof as *mut crate::proof::Proof;
                    let lrat = self.lrat_chain.clone();
                    unsafe {
                        (*proof).add_assumption_clause_unit(self.clause_id, -elit, &lrat);
                    }
                    self.conclusion.push(self.clause_id);
                    self.lrat_chain.clear();
                }
            }
        }
        self.lrat_chain.clear();
        self.clause.clear();

        // STOP (analyze)
    }

    pub fn failed(&mut self, lit: i32) -> bool {
        if !self.marked_failed {
            if self.conflict_id == 0 {
                self.failing();
            }
            self.marked_failed = true;
        }
        self.conclude_unsat();
        let f = self.flags(lit);
        let bit = crate::util::bign(lit);
        (f.failed as u32 & bit) != 0
    }

    pub fn conclude_unsat(&mut self) {
        if self.proof == 0 || self.concluded {
            return;
        }
        self.concluded = true;
        if !self.marked_failed {
            debug_assert!(self.conclusion.is_empty());
            if self.conflict_id == 0 {
                self.failing();
            }
            self.marked_failed = true;
        }
        let con = if self.conflict_id != 0 {
            ConclusionType::Conflict
        } else if self.unsat_constraint {
            ConclusionType::Constraint
        } else {
            ConclusionType::Assumptions
        };
        if self.proof != 0 {
            let proof = self.proof as *mut crate::proof::Proof;
            let conclusion = self.conclusion.clone();
            unsafe {
                (*proof).conclude_unsat(con, &conclusion);
            }
        }
    }

    pub fn reset_concluded(&mut self) {
        if self.proof != 0 {
            let proof = self.proof as *mut crate::proof::Proof;
            unsafe {
                (*proof).reset_assumptions();
            }
        }
        if self.concluded {
            crate::LOG!("reset concluded");
            self.concluded = false;
        }
        if self.conflict_id != 0 {
            debug_assert!(self.conclusion.len() == 1);
            return;
        }
        self.conclusion.clear();
    }

    pub fn reset_assumptions(&mut self) {
        for &lit in &self.assumptions.clone() {
            let bit = crate::util::bign(lit);
            let f = self.flags_mut(lit);
            f.assumed &= !(bit as u8);
            f.failed &= !(bit as u8);

            // melt (lit)
            let idx = self.vidx(lit) as usize;
            if idx < self.frozentab.len() {
                let r = &mut self.frozentab[idx];
                if *r < u32::MAX {
                    if *r > 0 {
                        *r -= 1;
                        if *r == 0 {
                            let relevant = if idx < self.relevanttab.len() {
                                self.relevanttab[idx]
                            } else {
                                0
                            };
                            if relevant > 0 {
                                *r += 1;
                            }
                        }
                    }
                }
            }
        }
        crate::LOG!("cleared {} assumptions", self.assumptions.len());
        self.assumptions.clear();
        self.marked_failed = true;
    }

    pub fn sort_and_reuse_assumptions(&mut self) {
        debug_assert!(self.opts.ilb >= 1);
        if self.assumptions.is_empty() {
            if self.opts.ilb == 1 {
                crate::LOG!("no assumptions, reusing nothing (ilb == 1)");
                self.backtrack(0);
            } else {
                crate::LOG!("no assumptions, reusing everything (ilb == 2)");
                return;
            }
        }

        // Sort assumptions by rank.
        let max_level = self.level as u64 + 1;
        let mut pairs: Vec<(u64, i32)> = self
            .assumptions
            .iter()
            .map(|&a| {
                let val = self.val(a);
                let assigned = val != 0;
                let v = self.var(a);
                let mut res = if assigned {
                    v.level as u64
                } else {
                    max_level
                };
                res <<= 32;
                res |= if assigned {
                    v.trail as u64
                } else {
                    a.unsigned_abs() as u64
                };
                (res, a)
            })
            .collect();
        pairs.sort_by_key(|p| p.0);
        for (i, p) in pairs.into_iter().enumerate() {
            self.assumptions[i] = p.1;
        }

        let mut max_level_assigned: u32 = 0;
        for &lit in &self.assumptions.clone() {
            if self.val(lit) != 0 {
                max_level_assigned = self.var(lit).level as u32;
            } else {
                break;
            }
        }

        let size = std::cmp::min(self.level as u32 + 1, max_level_assigned + 1) as usize;
        debug_assert!(self.level as usize == self.control.len() - 1);
        crate::LOG!(self.assumptions.as_slice(), "sorted assumptions");

        let assumptions = self.assumptions.clone();
        let mut target: i32 = 0;
        let mut i = 1usize;
        let mut j = 0usize;
        while i < size {
            let l = &self.control[i];
            let lit = l.decision;
            let alit = assumptions[j];
            let lev = i as i32;
            target = lev;
            let val_alit = self.val(alit);
            if val_alit > 0 && self.var(alit).level < lev {
                crate::LOG!("ILB skipping propagation {}", alit);
                j += 1;
                continue;
            }
            if lit == 0 {
                target = lev - 1;
                break;
            }
            i += 1;
            j += 1;
            if l.decision == alit {
                continue;
            }
            target = lev - 1;
            crate::LOG!(
                "first different literal {} on the trail and {} from the assumptions",
                lit,
                alit
            );
            break;
        }
        if self.opts.ilb == 1 && target as usize > self.assumptions.len() {
            target = self.assumptions.len() as i32;
        }
        if target < self.level {
            self.backtrack_without_updating_phases(target);
        }
        crate::LOG!("assumptions allow for reuse of trail up to level {}", self.level);
        if self.level as usize > self.assumptions.len() {
            self.stats.ilb_reuse_assumptions += self.assumptions.len() as i64;
        } else {
            self.stats.ilb_reuse_assumptions += self.level as i64;
        }
    }
}
