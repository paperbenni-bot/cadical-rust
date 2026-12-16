// Ported from legacy/src/constrain.cpp

#![forbid(unsafe_code)]

use crate::internal::Internal;

impl Internal {
    pub fn constrain(&mut self, lit: i32) {
        if lit != 0 {
            self.constraint.push(lit);
            return;
        }

        if self.level != 0 {
            self.backtrack(0);
        }

        crate::LOG!("shrinking constraint");
        let mut satisfied_constraint = false;
        let end = self.constraint.len();
        let mut i: usize = 0;
        let mut j: usize = 0;
        while j < end {
            let l = self.constraint[j];
            let tmp = self.marked_lit(l);
            if tmp > 0 {
                crate::LOG!("removing duplicated literal {} from constraint", l);
            } else if tmp < 0 {
                crate::LOG!(
                    "tautological since both {} and {} occur in constraint",
                    -l,
                    l
                );
                satisfied_constraint = true;
                break;
            } else {
                let tmp = self.val(l);
                if tmp < 0 {
                    crate::LOG!("removing falsified literal {} from constraint clause", l);
                } else if tmp > 0 {
                    crate::LOG!("satisfied constraint with literal {}", l);
                    satisfied_constraint = true;
                    break;
                } else {
                    self.constraint[i] = l;
                    i += 1;
                    self.mark_lit(l);
                }
            }
            j += 1;
        }

        self.constraint.resize(i, 0);
        for l in self.constraint.clone() {
            self.unmark_lit(l);
        }

        if satisfied_constraint {
            self.constraint.clear();
        } else if self.constraint.is_empty() {
            self.unsat_constraint = true;
            if self.conflict_id == 0 {
                self.marked_failed = false; // allow to trigger failing ()
            }
        } else {
            for l in self.constraint.clone() {
                self.freeze(l);
            }
        }
    }

    pub fn failed_constraint(&self) -> bool {
        self.unsat_constraint
    }

    pub fn reset_constraint(&mut self) {
        for l in self.constraint.clone() {
            self.melt(l);
        }
        crate::LOG!("cleared {} constraint literals", self.constraint.len());
        self.constraint.clear();
        self.unsat_constraint = false;
        self.marked_failed = true;
    }

    // Explicit freezing and melting of variables (ported from internal.hpp).
    // NOTE: this is the INTERNAL freeze counter only.  The API-visible
    // external counter ('External::frozentab') lives in
    // 'Internal::ext_frozentab' and is maintained by 'solver.rs'
    // ('solver_ext_freeze'/'solver_ext_melt'); freezes from 'assume'
    // and from finishing a 'constrain' here affect only this table.
    pub fn freeze(&mut self, lit: i32) {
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
            crate::LOG!("variable {} frozen {} times", idx, *r);
        } else {
            crate::LOG!("variable {} remains frozen forever", idx);
        }
    }

    pub fn melt(&mut self, lit: i32) {
        let idx = self.vidx(lit) as usize;
        if idx >= self.frozentab.len() {
            return;
        }
        let r = &mut self.frozentab[idx];
        if *r < u32::MAX {
            // The C++ code decrements unconditionally, which underflows for
            // '0' (but 'melt' is only called on frozen variables).  We keep
            // the counter at zero instead to avoid a panic in debug mode.
            if *r > 0 {
                *r -= 1;
            }
            if *r == 0 {
                let observed = idx < self.relevanttab.len() && self.relevanttab[idx] > 0;
                if observed {
                    crate::LOG!("variable {} is observed, can not be completely molten", idx);
                    *r += 1;
                } else {
                    crate::LOG!("variable {} completely molten", idx);
                }
            } else {
                crate::LOG!("variable {} melted once but remains frozen {} times", lit, *r);
            }
        } else {
            crate::LOG!("variable {} remains frozen forever", idx);
        }
    }

    /// Whether the variable of the given (internal) literal is
    /// INTERNALLY frozen ('frozen' in C++ 'internal.hpp').  This is
    /// not the API 'Solver::frozen' query, which consults the
    /// separate external counter ('ext_frozentab').
    pub fn frozen(&self, lit: i32) -> bool {
        let idx = self.vidx(lit) as usize;
        idx < self.frozentab.len() && self.frozentab[idx] > 0
    }
}
