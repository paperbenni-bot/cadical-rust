// Ported from legacy/src/restore.cpp and legacy/src/restore.hpp

use crate::internal::Internal;
use crate::util;

fn marked_ext(map: &Vec<bool>, elit: i32) -> bool {
    let a = elit.unsigned_abs() as usize;
    if a == 0 {
        return false;
    }
    let ulit = 2 * (a - 1) + (elit < 0) as usize;
    ulit < map.len() && map[ulit]
}

fn mark_ext(map: &mut Vec<bool>, elit: i32) {
    let a = elit.unsigned_abs() as usize;
    if a == 0 {
        return;
    }
    let ulit = 2 * (a - 1) + (elit < 0) as usize;
    if ulit >= map.len() {
        map.resize(ulit + 1, false);
    }
    map[ulit] = true;
}

fn unmark_ext(map: &mut Vec<bool>, elit: i32) {
    let a = elit.unsigned_abs() as usize;
    if a == 0 {
        return;
    }
    let ulit = 2 * (a - 1) + (elit < 0) as usize;
    if ulit < map.len() {
        map[ulit] = false;
    }
}

impl Internal {
    // Helper to test whether an external literal is marked in a boolean map.
    pub fn marked_ext(&self, map: &Vec<bool>, elit: i32) -> bool {
        let a = elit.unsigned_abs() as usize;
        if a == 0 {
            return false;
        }
        let ulit = 2 * (a - 1) + (elit < 0) as usize;
        ulit < map.len() && map[ulit]
    }

    pub fn mark_ext(&mut self, map: &mut Vec<bool>, elit: i32) {
        let a = elit.unsigned_abs() as usize;
        if a == 0 {
            return;
        }
        let ulit = 2 * (a - 1) + (elit < 0) as usize;
        if ulit >= map.len() {
            map.resize(ulit + 1, false);
        }
        map[ulit] = true;
    }

    pub fn unmark_ext(&mut self, map: &mut Vec<bool>, elit: i32) {
        let a = elit.unsigned_abs() as usize;
        if a == 0 {
            return;
        }
        let ulit = 2 * (a - 1) + (elit < 0) as usize;
        if ulit < map.len() {
            map[ulit] = false;
        }
    }

    pub fn internalize(&mut self, elit: i32) -> i32 {
        if elit == 0 {
            return 0;
        }
        let eidx = elit.unsigned_abs() as usize;
        if eidx >= self.e2i.len() {
            self.e2i.resize(eidx + 1, 0);
        }
        if eidx >= self.ext_flags.len() {
            self.ext_flags.resize(eidx + 1, false);
        }
        if eidx >= self.ervars.len() {
            self.ervars.resize(eidx + 1, false);
        }
        // ext_units indexed by (elit > 0) + 2*abs(elit)
        let eunit_idx = (elit > 0) as usize + 2 * eidx;
        if eunit_idx >= self.ext_units.len() {
            self.ext_units.resize(eunit_idx + 1, 0);
        }
        if eidx >= self.i2e.len() {
            self.i2e.resize(eidx + 1, 0);
        }

        let mut ilit = self.e2i[eidx];
        if elit < 0 {
            ilit = -ilit;
        }
        if ilit == 0 {
            // Allocate a new internal variable (best effort).
            self.max_var += 1;
            let new_var = self.max_var;
            if self.i2e.len() <= new_var as usize {
                self.i2e.resize(new_var as usize + 1, 0);
            }
            self.i2e[new_var as usize] = eidx as i32;
            self.e2i[eidx] = new_var;
            ilit = new_var;
            if elit < 0 {
                ilit = -ilit;
            }
        }

        // Taint if the negation is a witness literal (as in C++ internalize).
        let tainted_marked = marked_ext(&self.tainted, elit);
        let witness_marked = marked_ext(&self.witness, -elit);
        if !tainted_marked && witness_marked {
            mark_ext(&mut self.tainted, elit);
        }

        ilit
    }

    pub fn add_original_lit(&mut self, lit: i32) {
        if lit != 0 {
            self.original.push(lit);
        }
    }

    pub fn finish_added_clause_with_id(&mut self, _id: i64, _restore: bool) {
        self.original.clear();
    }

    pub fn restore_clause(&mut self, clause: &[i32], id: i64) {
        crate::LOG!(clause, "restoring external clause[{}]", id);
        assert!(self.eclause.is_empty());
        assert!(id != 0);
        for &elit in clause {
            self.eclause.push(elit);
            if self.proof != 0 && self.lrat {
                let eidx = (elit > 0) as usize + 2 * elit.unsigned_abs() as usize;
                assert!(eidx < self.ext_units.len());
                let unit_id = self.ext_units[eidx];
                let a = elit.unsigned_abs() as usize;
                let added = if a < self.ext_flags.len() {
                    self.ext_flags[a]
                } else {
                    false
                };
                if unit_id != 0 && !added {
                    if a >= self.ext_flags.len() {
                        self.ext_flags.resize(a + 1, false);
                    }
                    self.ext_flags[a] = true;
                    self.lrat_chain.push(unit_id);
                }
            }
            let ilit = self.internalize(elit);
            self.add_original_lit(ilit);
            self.stats.restored_literals += 1;
        }
        if self.proof != 0 && self.lrat {
            for elit in self.eclause.clone() {
                let a = elit.unsigned_abs() as usize;
                if a < self.ext_flags.len() {
                    self.ext_flags[a] = false;
                }
            }
        }
        self.finish_added_clause_with_id(id, true);
        self.eclause.clear();
        self.stats.restored_clauses += 1;
    }

    pub fn restore_clauses(&mut self) -> i32 {
        assert!(self.opts.restoreall != 0 || !self.tainted.is_empty());

        // START (restore) omitted (profiling not ported).
        self.stats.restorations += 1;

        if self.opts.restoreall != 0 && self.tainted.is_empty() {
            crate::PHASE!("restore", self.stats.restorations, "forced to restore all clauses");
        }

        let initial_len = self.extension.len();
        let mut p = 0usize;
        let mut q = 0usize;

        let mut clauses_weakened: i64 = 0;
        let mut clauses_satisfied: i64 = 0;
        let mut clauses_restored: i64 = 0;
        let mut clauses_removed: i64 = 0;

        while p < initial_len {
            clauses_weakened += 1;

            assert!(self.extension[p] == 0);
            let saved = q;
            self.extension[q] = self.extension[p];
            q += 1;
            p += 1;

            // Copy witness part and find a tainted witness literal.
            let mut tlit: i32 = 0;
            loop {
                assert!(p < initial_len);
                let elit = self.extension[p];
                self.extension[q] = elit;
                q += 1;
                p += 1;
                if elit == 0 {
                    break;
                }
                if marked_ext(&self.tainted, -elit) {
                    tlit = elit;
                }
            }

            // id
            assert!(p + 1 < initial_len);
            let id = ((self.extension[p] as i64) << 32) + (self.extension[p + 1] as i64);
            self.extension[q] = self.extension[p];
            q += 1;
            p += 1;
            self.extension[q] = self.extension[p];
            q += 1;
            p += 1;
            assert!(id != 0);
            assert!(p < initial_len && self.extension[p] == 0);
            self.extension[q] = self.extension[p];
            q += 1;
            p += 1;

            // Find end of clause and whether root-level satisfied.
            let mut satisfied: i32 = 0;
            let mut end_of_clause = p;
            while end_of_clause < initial_len {
                let elit = self.extension[end_of_clause];
                if elit == 0 {
                    break;
                }
                if satisfied == 0 && self.fixed(elit) > 0 {
                    satisfied = elit;
                }
                end_of_clause += 1;
            }
            assert!(id != 0);

            // Upstream removed the 'restoreflush' option (default 0):
            // satisfied clauses are not flushed here.
            if satisfied != 0 {
                satisfied = 0;
            }

            if satisfied != 0 || tlit != 0 || self.opts.restoreall != 0 {
                if satisfied != 0 {
                    clauses_satisfied += 1;
                } else {
                    let clause: Vec<i32> = self.extension[p..end_of_clause].to_vec();
                    self.restore_clause(&clause, id);
                    clauses_restored += 1;
                }
                clauses_removed += 1;
                p = end_of_clause;
                q = saved;
            } else {
                while p < end_of_clause {
                    self.extension[q] = self.extension[p];
                    q += 1;
                    p += 1;
                }
            }
        }

        self.extension.resize(q, 0);
        util::shrink_vector(&mut self.extension);

        self.tainted.clear();
        util::shrink_vector(&mut self.tainted);

        // Recompute witness bits.
        self.witness.clear();
        let ext_len = self.extension.len();
        let mut p = ext_len;
        while p != 0 {
            // skip clause literals backward until zero
            loop {
                assert!(p != 0);
                p -= 1;
                if self.extension[p] == 0 {
                    break;
                }
            }
            assert!(p != 0);
            p -= 1;
            assert!(p != 0);
            // assert *p || *(p-1)
            assert!(self.extension[p] != 0 || (p > 0 && self.extension[p - 1] != 0));
            p -= 1;
            assert!(p != 0);
            assert!(self.extension[p] == 0);
            p -= 1;
            assert!(p != 0);
            // witness literals backward
            loop {
                assert!(p != 0);
                p -= 1;
                let elit = self.extension[p];
                if elit == 0 {
                    break;
                }
                mark_ext(&mut self.witness, elit);
                assert!(p != 0);
            }
        }

        // STOP (restore) omitted.
        0
    }
}