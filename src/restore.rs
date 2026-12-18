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

    pub fn finish_added_clause_with_id(&mut self, id: i64, restore: bool) {
        // 'Internal::finish_added_clause_with_id' in legacy: print the
        // external clause to the proof (if any), add the clause from
        // 'original' to the clause database, and clear 'original'.
        // The clause-adding part is the solver layer's
        // 'solver_add_new_original_clause' (see 'solver.rs'), which
        // threads 'id' through to 'new_clause_with_id' (upstream
        // 'new_clause(red, glue, new_id)' with an explicit id): a
        // non-shortened restored clause therefore carries its
        // restored id as internal clause id, matching the proof id,
        // while a shortened clause gets the fresh '++clause_id' its
        // derived proof line was emitted with.  The id must not be
        // recovered from the 'original'/'clause' buffers in the
        // two-argument 'new_clause' (see 'clause.rs').
        if self.proof != 0 {
            let eclause = self.eclause.clone();
            let proof = self.proof as *mut crate::proof::Proof;
            unsafe {
                (*proof).add_external_original_clause(id, false, &eclause, restore);
            }
        }
        crate::solver::solver_add_new_original_clause(self, id);
        self.original.clear();
    }

    pub fn restore_clause(&mut self, clause: &[i32], id: i64) {
        crate::LOG!(clause, "restoring external clause[{}]", id);
        debug_assert!(self.eclause.is_empty());
        debug_assert!(id != 0);
        for &elit in clause {
            self.eclause.push(elit);
            if self.proof != 0 && self.lrat {
                let eidx = (elit > 0) as usize + 2 * elit.unsigned_abs() as usize;
                debug_assert!(eidx < self.ext_units.len());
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
            // 'External::internalize' in legacy reactivates eliminated
            // (or substituted/pure) variables and declares unused ones
            // eagerly; mirror that here so restored clauses can be
            // propagated on reactivated variables.  Guarded by the
            // flags-table size for the best-effort allocation branch
            // of 'internalize' above (used by factor's new variables,
            // which are enlarged separately there).
            {
                let idx = ilit.unsigned_abs() as i32;
                if (idx as usize) < self.ftab.len() {
                    let status = self.flags(ilit).status;
                    if status == crate::flags::Flags::UNUSED {
                        crate::solver::solver_declare_variable(self, idx);
                    } else if status != crate::flags::Flags::DECLARED
                        && status != crate::flags::Flags::ACTIVE
                        && status != crate::flags::Flags::FIXED
                    {
                        crate::solver::solver_reactivate(self, ilit);
                    }
                }
            }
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

    /// Restore clauses recorded on the new-format extension stacks
    /// ('External::restore' / 'restore_cube_stack' in legacy
    /// 'restore.cpp'): entries whose witness literal is tainted
    /// (or all entries under 'restoreall') are restored as original
    /// clauses and removed from the stacks; the kept records are
    /// compacted into fresh stacks (instead of the legacy
    /// fragmentation/defragmentation scheme).  The 'tainted' marks
    /// are left in place for the flat-stack processing in
    /// 'restore_clauses' below and cleared there.
    fn restore_new_format_stacks(&mut self) {
        if self.external == 0 {
            return;
        }
        let entries = self.ext_witness_data().clone();
        if entries.is_empty() {
            return;
        }
        let clause_data = self.ext_clause_data().clone();
        let mut new_clause_data: Vec<i32> = Vec::new();
        let mut new_entries: Vec<crate::extend::WitnessEntry> = Vec::new();
        for entry in entries.iter() {
            let idx = entry.idx as usize;
            if entry.ewit == 0 {
                // Witness cube stack.
                debug_assert!(entry.blit == 0);
                let mut q = idx;
                let mut cube: Vec<i32> = Vec::new();
                while clause_data[q] != 0 {
                    cube.push(clause_data[q]);
                    q += 1;
                }
                q += 1; // Skip the cube terminator.
                let mut records: Vec<(i64, Vec<i32>)> = Vec::new();
                while clause_data[q] != 0 {
                    let (_embedded, id_long, other_size) =
                        crate::extend::decode_size_field(clause_data[q]);
                    let id = crate::extend::decode_id(&clause_data, q, id_long);
                    let lit_start = q + if id_long { 3 } else { 2 };
                    let lit_end = lit_start + other_size as usize;
                    records.push((id, clause_data[lit_start..lit_end].to_vec()));
                    q = lit_end;
                }
                q += 1; // Include the final terminator.
                let restore_needed = self.opts.restoreall != 0
                    || cube.iter().any(|&ewit| marked_ext(&self.tainted, -ewit));
                if restore_needed {
                    for (id, lits) in records.iter() {
                        self.restore_clause(lits, *id);
                    }
                } else {
                    let new_idx = new_clause_data.len() as u64;
                    new_clause_data.extend_from_slice(&clause_data[idx..q]);
                    new_entries.push(crate::extend::WitnessEntry {
                        ewit: 0,
                        blit: 0,
                        idx: new_idx,
                    });
                }
                continue;
            }
            let ewit = entry.ewit;
            let blit = entry.blit;
            let (_embedded, id_long, other_size) =
                crate::extend::decode_size_field(clause_data[idx]);
            let id = crate::extend::decode_id(&clause_data, idx, id_long);
            let lit_start = idx + if id_long { 3 } else { 2 };
            let lit_end = lit_start + other_size as usize;
            let record_size = lit_end - idx;
            if self.opts.restoreall != 0 || marked_ext(&self.tainted, -ewit) {
                let mut clause: Vec<i32> = clause_data[lit_start..lit_end].to_vec();
                if blit != 0 {
                    clause.push(blit);
                }
                clause.push(ewit);
                self.restore_clause(&clause, id);
            } else {
                let new_idx = new_clause_data.len() as u64;
                new_clause_data.extend_from_slice(&clause_data[idx..idx + record_size]);
                new_entries.push(crate::extend::WitnessEntry {
                    ewit,
                    blit,
                    idx: new_idx,
                });
            }
        }
        self.ext_replace_stacks(new_clause_data, new_entries);
    }

    pub fn restore_clauses(&mut self) -> i32 {
        debug_assert!(self.opts.restoreall != 0 || !self.tainted.is_empty());

        // START (restore) omitted (profiling not ported).
        self.stats.restorations += 1;

        if self.opts.restoreall != 0 && self.tainted.is_empty() {
            crate::PHASE!("restore", self.stats.restorations, "forced to restore all clauses");
        }

        // New-format extension stacks first (legacy 'External::restore');
        // the flat 'extension' stack below is retained for the
        // cover/condition pushers in this port (see 'extend.rs').
        self.restore_new_format_stacks();

        let initial_len = self.extension.len();
        let mut p = 0usize;
        let mut q = 0usize;

        let mut clauses_weakened: i64 = 0;
        let mut clauses_satisfied: i64 = 0;
        let mut clauses_restored: i64 = 0;
        let mut clauses_removed: i64 = 0;

        while p < initial_len {
            clauses_weakened += 1;

            debug_assert!(self.extension[p] == 0);
            let saved = q;
            self.extension[q] = self.extension[p];
            q += 1;
            p += 1;

            // Copy witness part and find a tainted witness literal.
            let mut tlit: i32 = 0;
            loop {
                debug_assert!(p < initial_len);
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
            debug_assert!(p + 1 < initial_len);
            let id = ((self.extension[p] as i64) << 32) + (self.extension[p + 1] as i64);
            self.extension[q] = self.extension[p];
            q += 1;
            p += 1;
            self.extension[q] = self.extension[p];
            q += 1;
            p += 1;
            debug_assert!(id != 0);
            debug_assert!(p < initial_len && self.extension[p] == 0);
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
            debug_assert!(id != 0);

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

        // Recompute witness bits from the kept records on both the
        // new-format stacks and the flat 'extension' stack.
        self.witness.clear();
        if self.external != 0 {
            let entries = self.ext_witness_data().clone();
            let clause_data = self.ext_clause_data().clone();
            for entry in entries.iter() {
                if entry.ewit != 0 {
                    mark_ext(&mut self.witness, entry.ewit);
                } else {
                    let mut q = entry.idx as usize;
                    while q < clause_data.len() && clause_data[q] != 0 {
                        mark_ext(&mut self.witness, clause_data[q]);
                        q += 1;
                    }
                }
            }
        }
        let ext_len = self.extension.len();
        let mut p = ext_len;
        while p != 0 {
            // skip clause literals backward until zero
            loop {
                debug_assert!(p != 0);
                p -= 1;
                if self.extension[p] == 0 {
                    break;
                }
            }
            debug_assert!(p != 0);
            p -= 1;
            debug_assert!(p != 0);
            // assert *p || *(p-1)
            debug_assert!(self.extension[p] != 0 || (p > 0 && self.extension[p - 1] != 0));
            p -= 1;
            debug_assert!(p != 0);
            debug_assert!(self.extension[p] == 0);
            p -= 1;
            debug_assert!(p != 0);
            // witness literals backward
            loop {
                debug_assert!(p != 0);
                p -= 1;
                let elit = self.extension[p];
                if elit == 0 {
                    break;
                }
                mark_ext(&mut self.witness, elit);
                debug_assert!(p != 0);
            }
        }

        // STOP (restore) omitted.
        0
    }
}