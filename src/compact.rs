// Ported from legacy/src/compact.cpp

use crate::clause::Clause;
use crate::ema::EMA;
use crate::internal::Internal;
use crate::util;
use crate::watch::Watch;

// Provide a Default for Watch (needed by the generic mapper below).
impl Default for Watch {
    fn default() -> Self {
        Watch::new_empty()
    }
}

struct Mapper {
    internal: *mut Internal,
    table: Vec<i32>,
    new_max_var: i32,
    first_fixed: i32,
    map_first_fixed: i32,
    first_fixed_val: i8,
    new_vsize: usize,
}

impl Mapper {
    fn new(internal: &mut Internal) -> Self {
        let ip = internal as *mut Internal;
        let max_var = unsafe { (*ip).max_var };
        let mut table = vec![0i32; max_var as usize + 1];
        let mut new_max_var = 0i32;
        let mut first_fixed = 0i32;

        for src in 1..=max_var {
            let active = unsafe { (*ip).flags(src).active() };
            let fixed = unsafe { (*ip).flags(src).fixed() };
            if active {
                new_max_var += 1;
                table[src as usize] = new_max_var;
            } else if fixed && first_fixed == 0 {
                first_fixed = src;
                new_max_var += 1;
                table[src as usize] = new_max_var;
            }
        }

        let map_first_fixed = if first_fixed != 0 {
            table[first_fixed as usize]
        } else {
            0
        };
        let first_fixed_val = if first_fixed != 0 {
            unsafe { (*ip).val(first_fixed) }
        } else {
            0
        };
        let new_vsize = new_max_var as usize + 1;

        Mapper {
            internal: ip,
            table,
            new_max_var,
            first_fixed,
            map_first_fixed,
            first_fixed_val,
            new_vsize,
        }
    }

    fn map_idx(&self, src: i32) -> i32 {
        self.table[src as usize]
    }

    fn map_lit(&self, src: i32) -> i32 {
        let abs_src = src.unsigned_abs() as i32;
        let mut res = self.map_idx(abs_src);
        if res == 0 {
            let tmp = unsafe { (*self.internal).val(src) };
            if tmp != 0 {
                assert!(self.first_fixed != 0);
                res = self.map_first_fixed;
                if tmp != self.first_fixed_val {
                    res = -res;
                }
            }
        } else if src < 0 {
            res = -res;
        }
        res
    }

    fn map_flush_and_shrink_lits(&self, v: &mut Vec<i32>) {
        let n = v.len();
        let mut j = 0usize;
        for i in 0..n {
            let src = v[i];
            let mut dst = self.map_idx(src.unsigned_abs() as i32);
            if dst == 0 {
                continue;
            }
            if src < 0 {
                dst = -dst;
            }
            v[j] = dst;
            j += 1;
        }
        v.truncate(j);
        util::shrink_vector(v);
    }

    fn map_vector<T: Clone + Default>(&self, v: &mut Vec<T>) {
        let old_max_var = self.table.len() as i32 - 1;
        if v.len() < old_max_var as usize + 1 {
            v.resize(old_max_var as usize + 1, T::default());
        }
        for src in 1..=old_max_var {
            let dst = self.map_idx(src);
            if dst == 0 {
                continue;
            }
            assert!(dst <= src);
            v[dst as usize] = v[src as usize].clone();
        }
        v.resize(self.new_vsize, T::default());
        util::shrink_vector(v);
    }

    fn map2_vector<T: Clone + Default>(&self, v: &mut Vec<T>) {
        let old_max_var = self.table.len() as i32 - 1;
        if v.len() < 2 * (old_max_var as usize + 1) {
            v.resize(2 * (old_max_var as usize + 1), T::default());
        }
        for src in 1..=old_max_var {
            let dst = self.map_idx(src);
            if dst == 0 {
                continue;
            }
            assert!(dst <= src);
            v[2 * dst as usize] = v[2 * src as usize].clone();
            v[2 * dst as usize + 1] = v[2 * src as usize + 1].clone();
        }
        v.resize(2 * self.new_vsize, T::default());
        util::shrink_vector(v);
    }
}

impl Internal {
    pub fn compacting(&mut self) -> bool {
        if self.level != 0 {
            return false;
        }
        if self.opts.compact == 0 {
            return false;
        }
        if self.stats.conflicts < self.lim.compact {
            return false;
        }
        let inactive = self.max_var as i64 - self.stats.vars_active;
        assert!(inactive >= 0);
        if inactive == 0 {
            return false;
        }
        if inactive < self.opts.compactmin as i64 {
            return false;
        }
        inactive as f64 >= (1e-3 * self.opts.compactlim as f64) * self.max_var as f64
    }

    pub fn compact(&mut self) {
        // START (compact): time profiling is not ported yet.

        assert!(self.stats.vars_active < self.max_var as i64);

        self.stats.compacts += 1;

        assert!(!self.unsat);
        assert!(self.control.len() == 1);
        assert!(self.propagated == self.trail.len());

        let old_max_var = self.max_var;

        self.garbage_collection();

        let mut mapper = Mapper::new(self);

        if mapper.first_fixed != 0 {
            crate::LOG!(
                "found first fixed {}",
                (mapper.first_fixed_val as i32) * mapper.first_fixed
            );
        } else {
            crate::LOG!("no variable fixed");
        }

        let saved_assumptions = self.assumptions.clone();
        let has_assumptions = !self.assumptions.is_empty();
        if has_assumptions {
            assert!(!self.assumptions.is_empty());
            self.reset_assumptions();
        }

        let saved_constraint = self.constraint.clone();
        let is_constraint = !self.constraint.is_empty();
        if is_constraint {
            self.reset_constraint();
        }

        /*======================================================================*/
        // Flush external indices.
        /*======================================================================*/

        let ext_max_var = self.ext_max_var;
        for eidx in 1..=ext_max_var {
            let src = if (eidx as usize) < self.e2i.len() {
                self.e2i[eidx as usize]
            } else {
                0
            };
            if src == 0 {
                continue;
            }
            if self.lrat || self.frat {
                let i1 = 2 * eidx as usize;
                let i2 = i1 + 1;
                if i2 >= self.ext_units.len() {
                    self.ext_units.resize(i2 + 1, 0);
                }
                let id1 = self.ext_units[i1];
                let id2 = self.ext_units[i2];
                if id1 == 0 && id2 == 0 {
                    let new_id1 = *self.unit_clauses(2 * src as usize);
                    let new_id2 = *self.unit_clauses(2 * src as usize + 1);
                    self.ext_units[i1] = new_id1;
                    self.ext_units[i2] = new_id2;
                }
            }
            let dst = mapper.map_lit(src);
            crate::LOG!(
                "compact {} maps external {} to internal {} from internal {}",
                self.stats.compacts,
                eidx,
                dst,
                src
            );
            if (eidx as usize) >= self.e2i.len() {
                self.e2i.resize(eidx as usize + 1, 0);
            }
            self.e2i[eidx as usize] = dst;
        }

        // Delete garbage units.
        if self.lrat || self.frat {
            for src in 1..=old_max_var {
                let dst = mapper.map_idx(src);
                assert!(dst <= src);
                let tmp = self.val(src);
                if dst == 0 && tmp == 0 {
                    *self.unit_clauses(2 * src as usize) = 0;
                    *self.unit_clauses(2 * src as usize + 1) = 0;
                    continue;
                }
                if tmp == 0 || src == mapper.first_fixed {
                    assert!(dst > 0);
                    if dst == src {
                        continue;
                    }
                    assert!(
                        *self.unit_clauses(2 * dst as usize) == 0
                            && *self.unit_clauses(2 * dst as usize + 1) == 0
                    );
                    *self.unit_clauses(2 * dst as usize) =
                        *self.unit_clauses(2 * src as usize);
                    *self.unit_clauses(2 * dst as usize + 1) =
                        *self.unit_clauses(2 * src as usize + 1);
                    *self.unit_clauses(2 * src as usize) = 0;
                    *self.unit_clauses(2 * src as usize + 1) = 0;
                    continue;
                }
                let mut id = *self.unit_clauses(2 * src as usize);
                let mut _lit = src;
                if id == 0 {
                    id = *self.unit_clauses(2 * src as usize + 1);
                    _lit = -src;
                }
                *self.unit_clauses(2 * src as usize) = 0;
                *self.unit_clauses(2 * src as usize + 1) = 0;
                assert!(id != 0);
                let _ = _lit;
            }
            self.unit_clauses_idx.resize(2 * mapper.new_vsize, 0);
            util::shrink_vector(&mut self.unit_clauses_idx);
        }

        // Map literals in clauses.
        for i in 0..self.clauses.len() {
            let c = self.clauses[i];
            assert!(!unsafe { (*c).garbage });
            let size = unsafe { (*c).size } as usize;
            for j in 0..size {
                let src = unsafe { (&(*c).literals)[j] };
                assert!(self.val(src) == 0);
                let dst = mapper.map_lit(src);
                assert!(dst != 0 || unsafe { (*c).garbage });
                unsafe {
                    (&mut (*c).literals)[j] = dst;
                }
            }
        }

        // Map blocking literals in watches.
        if !self.wtab.is_empty() {
            for v in 1..=old_max_var {
                for &lit in &[-v, v] {
                    let idx = self.vlit(lit);
                    if idx >= self.wtab.len() {
                        continue;
                    }
                    for w in &mut self.wtab[idx] {
                        w.blit = mapper.map_lit(w.blit);
                    }
                }
            }
        }

        // Queue mapping.
        {
            let mut prev = 0i32;
            let mut mapped_prev = 0i32;
            let mut idx = self.queue.first;
            while idx != 0 {
                let next = self.links[idx as usize].next;
                if idx == mapper.first_fixed {
                    idx = next;
                    continue;
                }
                let dst = mapper.map_idx(idx);
                if dst == 0 {
                    idx = next;
                    continue;
                }
                assert!(self.active(idx));
                if prev != 0 {
                    self.links[prev as usize].next = dst;
                } else {
                    self.queue.first = dst;
                }
                self.links[idx as usize].prev = mapped_prev;
                mapped_prev = dst;
                prev = idx;
                idx = next;
            }
            if prev != 0 {
                self.links[prev as usize].next = 0;
            } else {
                self.queue.first = 0;
            }
            self.queue.unassigned = mapped_prev;
            self.queue.last = mapped_prev;
        }

        /*======================================================================*/
        // Second part: map/flush/shrink arrays.
        /*======================================================================*/

        mapper.map_flush_and_shrink_lits(&mut self.trail);
        self.propagated = self.trail.len();
        self.num_assigned = self.trail.len();
        if mapper.first_fixed != 0 {
            assert!(self.trail.len() == 1);
            self.var_mut(mapper.first_fixed).trail = 0;
        } else {
            assert!(self.trail.is_empty());
        }

        if !self.probes.is_empty() {
            mapper.map_flush_and_shrink_lits(&mut self.probes);
        }

        if !self.sweep_schedule.is_empty() {
            mapper.map_flush_and_shrink_lits(&mut self.sweep_schedule);
        }

        /*======================================================================*/
        // Third part: map and reallocate.
        /*======================================================================*/

        mapper.map_vector(&mut self.ftab);
        mapper.map_vector(&mut self.parents);
        mapper.map_vector(&mut self.marks);
        mapper.map_vector(&mut self.phases.saved);
        mapper.map_vector(&mut self.phases.forced);
        mapper.map_vector(&mut self.phases.target);
        mapper.map_vector(&mut self.phases.best);
        mapper.map_vector(&mut self.phases.prev);

        // frozentab special
        if self.frozentab.len() < old_max_var as usize + 1 {
            self.frozentab.resize(old_max_var as usize + 1, 0);
        }
        for src in 1..=old_max_var {
            let dst = mapper.map_lit(src).unsigned_abs() as i32;
            if dst == 0 {
                continue;
            }
            if src == dst {
                continue;
            }
            assert!(dst < src);
            if src as usize >= self.frozentab.len() {
                break;
            }
            if dst as usize >= self.frozentab.len() {
                break;
            }
            self.frozentab[dst as usize] += self.frozentab[src as usize];
            self.frozentab[src as usize] = 0;
        }
        let fz_new = self.frozentab.len().min(mapper.new_vsize as usize);
        self.frozentab.resize(fz_new, 0);
        util::shrink_vector(&mut self.frozentab);

        // relevanttab special
        if !self.relevanttab.is_empty() {
            if self.relevanttab.len() < old_max_var as usize + 1 {
                self.relevanttab.resize(old_max_var as usize + 1, 0);
            }
            for src in 1..=old_max_var {
                let dst = mapper.map_lit(src).unsigned_abs() as i32;
                if dst == 0 {
                    continue;
                }
                if src == dst {
                    continue;
                }
                assert!(dst < src);
                self.relevanttab[dst as usize] += self.relevanttab[src as usize];
                self.relevanttab[src as usize] = 0;
            }
            self.relevanttab.resize(mapper.new_vsize as usize, 0);
            util::shrink_vector(&mut self.relevanttab);
        }

        // Re-add assumptions (before val remapping).
        if has_assumptions {
            for &lit in &saved_assumptions {
                let ilit = mapper.map_lit(lit);
                self.assume(ilit);
            }
            crate::PHASE!(
                "compact",
                self.stats.compacts,
                "reassumed {} internal assumptions",
                saved_assumptions.len()
            );
        }

        // val remapping.
        {
            let mut new_vals_box = vec![0i8; 2 * mapper.new_vsize].into_boxed_slice();
            let new_vals = unsafe {
                (Box::into_raw(new_vals_box) as *mut i8).add(mapper.new_vsize)
            };
            for src in 1..=old_max_var {
                let dst = mapper.map_idx(src);
                if dst == 0 {
                    continue;
                }
                unsafe {
                    *new_vals.offset(-dst as isize) = *self.vals.offset(-src as isize);
                    *new_vals.offset(dst as isize) = *self.vals.offset(src as isize);
                }
            }
            unsafe {
                *new_vals = 0;
            }
            if !self.vals.is_null() && self.vsize > 0 {
                unsafe {
                    let base = self.vals.sub(self.vsize);
                    let _ = Box::from_raw(std::slice::from_raw_parts_mut(
                        base,
                        2 * self.vsize,
                    ));
                }
            }
            self.vals = new_vals;
            self.vsize = mapper.new_vsize;
        }

        // constrain re-add (uses val).
        if is_constraint {
            assert!(self.level == 0);
            for &lit in &saved_constraint {
                let ilit = mapper.map_lit(lit);
                crate::LOG!("re adding lit internal {} to constraint", ilit);
                self.constrain(ilit);
            }
            crate::PHASE!(
                "compact",
                self.stats.compacts,
                "added {} internal literals to constraint",
                saved_constraint.len()
            );
        }

        mapper.map_vector(&mut self.i2e);
        mapper.map2_vector(&mut self.ptab);
        mapper.map_vector(&mut self.btab);
        mapper.map_vector(&mut self.gtab);
        mapper.map_vector(&mut self.links);
        mapper.map_vector(&mut self.vtab);
        if !self.ntab.is_empty() {
            mapper.map2_vector(&mut self.ntab);
        }
        if !self.wtab.is_empty() {
            mapper.map2_vector(&mut self.wtab);
        }
        if !self.otab.is_empty() {
            mapper.map2_vector(&mut self.otab);
        }
        if !self.rtab.is_empty() {
            mapper.map2_vector(&mut self.rtab);
        }
        if !self.big.is_empty() {
            mapper.map2_vector(&mut self.big);
        }

        /*======================================================================*/
        // Fourth part: binary heap for scores.
        /*======================================================================*/

        let mut saved_scores: Vec<i32> = Vec::new();
        if !self.scores.empty() {
            while !self.scores.empty() {
                let src = self.scores.pop_front() as i32;
                let dst = mapper.map_idx(src);
                if dst == 0 {
                    continue;
                }
                if src == mapper.first_fixed {
                    continue;
                }
                saved_scores.push(dst);
            }
            self.scores.erase();
        }
        mapper.map_vector(&mut self.stab);
        if !saved_scores.is_empty() {
            for &idx in &saved_scores {
                self.scores.push_back(idx as u32);
            }
            self.scores.shrink();
        }

        /*----------------------------------------------------------------------*/

        crate::PHASE!(
            "compact",
            self.stats.compacts,
            "reducing internal variables from {} to {}",
            old_max_var,
            mapper.new_max_var
        );

        /*----------------------------------------------------------------------*/

        let mut new_target_assigned = 0usize;
        let mut new_best_assigned = 0usize;
        for idx in 1..=mapper.new_max_var {
            if self.phases.target[idx as usize] != 0 {
                new_target_assigned += 1;
            }
            if self.phases.best[idx as usize] != 0 {
                new_best_assigned += 1;
            }
        }
        crate::LOG!(
            "reset target assigned from {} to {}",
            self.target_assigned,
            new_target_assigned
        );
        crate::LOG!(
            "reset best assigned from {} to {}",
            self.best_assigned,
            new_best_assigned
        );
        self.target_assigned = new_target_assigned;
        self.best_assigned = new_best_assigned;
        self.no_conflict_until = 0;
        self.notified = 0;

        self.averages.current.trail.fast =
            EMA::with_alpha(1.0 / self.opts.ematrailfast as f64);
        self.averages.current.trail.slow =
            EMA::with_alpha(1.0 / self.opts.ematrailslow as f64);

        /*----------------------------------------------------------------------*/

        self.max_var = mapper.new_max_var;

        self.stats.vars_unused = 0;
        if mapper.first_fixed != 0 {
            self.stats.vars_now_fixed = 1;
        } else {
            self.stats.vars_now_fixed = 0;
        }
        self.stats.vars_inactive = self.stats.vars_now_fixed;
        self.stats.vars_now_substituted = 0;
        self.stats.vars_now_eliminated = 0;
        self.stats.vars_now_pure = 0;

        self.check_var_stats();

        let delta = self.opts.compactint as i64 * (self.stats.compacts + 1);
        self.lim.compact = self.stats.conflicts + delta;

        crate::PHASE!(
            "compact",
            self.stats.compacts,
            "new compact limit {} after {} conflicts",
            self.lim.compact,
            delta
        );

        // STOP (compact): time profiling is not ported yet.
    }
}