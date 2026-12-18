// Ported from legacy/src/backbone.cpp
//
// Binary-clause backbone extraction: repeatedly decide a candidate
// literal, propagate over binary clauses only ('backbone_propagate2'),
// and if a binary conflict occurs resolve it to a 1-UIP which is then
// learned as a root-level unit.  At the end a full propagation
// ('backbone_propagate', binary clauses first and then large clauses)
// re-establishes propagation over all clauses.
//
// Deviations from C++, following other ported modules:
//  * 'MODE_SCOPE_SIMPLIFY (BACKBONE)'/profiling are not macros here:
//    'binary_clauses_backbone' saves the mode bits it replaces
//    (pause 'Search', enter 'Backbone' and 'Simplify') and restores
//    them afterwards, like the C++ RAII mode contexts.
//  * The total 'stats.propagations'/'stats.ticks' counters are
//    updated alongside the per-phase fields.
//  * 'external->learner/export_learned_unit_clause' is not ported
//    ('external' is an opaque 'usize', 0 = none); see TODO below.
//  * Watch lists under processing are taken out of 'wtab' with
//    'mem::take' and put back (as in 'propagate.rs') instead of being
//    iterated in place in C++.
//  * 'SET_EFFORT_LIMIT (totalticks, backbone, false)' is inlined as
//    'backbone_effort_limit'; with threshold 'false' it never delays.

use crate::clause::{Clause, ClauseRef};
use crate::internal::{Internal, Mode};
use crate::var::Reason;
use crate::watch::Watch;

impl Internal {
    pub fn backbone_lrat_for_units(&mut self, lit: i32, reason: *mut Clause) {
        if !self.lrat {
            return;
        }
        if self.level != 0 {
            return;
        }
        crate::LOG!("backbone building chain for units");
        debug_assert!(self.lrat_chain.is_empty());
        debug_assert!(!reason.is_null());
        // SAFETY: 'reason' is a live clause owned by the solver; only its
        // header and literals are read here.
        let reason = unsafe { ClauseRef::from_raw(reason) };
        for reason_lit in reason.lits_iter() {
            if lit == reason_lit {
                continue;
            }
            debug_assert!(self.val(reason_lit) != 0);
            if self.val(reason_lit) == 0 {
                continue;
            }
            let signed_reason_lit = self.val(reason_lit) as i32 * reason_lit;
            let id = self.unit_id(signed_reason_lit);
            self.lrat_chain.push(id);
        }
        let id = reason.id();
        self.lrat_chain.push(id);
    }

    pub fn backbone_propagate(&mut self, ticks: &mut i64) -> bool {
        self.require_mode(Mode::Backbone);
        debug_assert!(!self.unsat);
        // START (propagate): profiling not ported yet.
        self.propagated2 = self.propagated;
        let before = self.propagated2 as i64;
        loop {
            if self.propagated2 != self.trail.len() {
                let lit = -self.trail[self.propagated2];
                self.propagated2 += 1;
                crate::LOG!("backbone propagating {} over binary clauses", -lit);
                let widx = self.vlit(lit);
                *ticks += 1 + self.cache_lines_of(self.wtab[widx].len(), std::mem::size_of::<*const Watch>());
                let ws = std::mem::take(&mut self.wtab[widx]);
                for w in ws.iter() {
                    let w = *w;
                    if !w.binary() {
                        continue;
                    }
                    let b = self.val(w.blit);
                    if b > 0 {
                        continue;
                    }
                    if b < 0 {
                        self.conflict = w.clause;
                    } else {
                        *ticks += 1;
                        self.build_chain_for_units(w.blit, w.clause, false);
                        self.backbone_assign(w.blit, Reason::from_ptr(w.clause));
                        self.lrat_chain.clear();
                    }
                }
                self.wtab[widx] = ws;
            } else if self.conflict.is_null() && self.propagated != self.trail.len() {
                let lit = -self.trail[self.propagated];
                self.propagated += 1;
                crate::LOG!("backbone propagating {} over large clauses", -lit);
                let widx = self.vlit(lit);
                *ticks += 1 + self.cache_lines_of(self.wtab[widx].len(), std::mem::size_of::<Watch>());
                let mut ws = std::mem::take(&mut self.wtab[widx]);
                let eow = ws.len();
                let mut j: usize = 0;
                let mut i: usize = j;
                while i != eow {
                    let w = ws[i];
                    i += 1;
                    ws[j] = w;
                    j += 1;
                    if w.binary() {
                        continue;
                    }
                    if self.val(w.blit) > 0 {
                        continue;
                    }
                    *ticks += 1;
                    let clause = w.clause;
                    // SAFETY: 'clause' is a live watched clause owned by
                    // the solver; the reads below only inspect its header
                    // and literals, and 'set_pos' writes just the header
                    // field (no '&mut Clause' is held across them).
                    let clause_ref = unsafe { ClauseRef::from_raw(clause) };
                    if clause_ref.garbage() {
                        j -= 1;
                        continue;
                    }
                    let lits: *mut i32 = unsafe { (*clause).lits_mut().as_mut_ptr() };
                    let other = unsafe { *lits } ^ unsafe { *lits.add(1) } ^ lit;
                    let u = self.val(other);
                    if u > 0 {
                        ws[j - 1].blit = other;
                    } else {
                        let size = clause_ref.size() as usize;
                        let middle = clause_ref.pos() as usize;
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
                            debug_assert!((clause_ref.pos() as usize) <= size);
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
                        clause_ref.set_pos(k as i32);
                        debug_assert!(2 <= k);
                        debug_assert!(k <= size);
                        if v > 0 {
                            ws[j - 1].blit = r;
                        } else if v == 0 {
                            crate::LOG!(clause, "unwatch {} in", r);
                            unsafe {
                                *lits.add(0) = other;
                                *lits.add(1) = r;
                                *lits.add(k) = lit;
                            }
                            *ticks += 1;
                            self.watch_literal(r, lit, clause);
                            j -= 1;
                        } else if u == 0 {
                            *ticks += 1;
                            debug_assert!(v < 0);
                            self.build_chain_for_units(other, clause, false);
                            self.backbone_assign_any(other, Reason::from_ptr(clause));
                            self.lrat_chain.clear();
                        } else {
                            if clause == self.ignore {
                                crate::LOG!("ignoring conflict due to clause to vivify");
                                continue;
                            }
                            debug_assert!(u < 0);
                            debug_assert!(v < 0);
                            self.conflict = clause;
                            break;
                        }
                    }
                }
                if j != i {
                    while i != eow {
                        ws[j] = ws[i];
                        j += 1;
                        i += 1;
                    }
                    ws.truncate(j);
                }
                self.wtab[widx] = ws;
            } else {
                break;
            }
        }
        let delta = self.propagated2 as i64 - before;
        self.stats.propagations_backbone += delta;
        self.stats.propagations += delta;
        if !self.conflict.is_null() {
            let _conflict = self.conflict;
            crate::LOG!(_conflict, "conflict");
        }
        self.conflict.is_null()
    }

    pub fn backbone_propagate2(&mut self, ticks: &mut i64) {
        self.require_mode(Mode::Backbone);
        debug_assert!(self.propagated2 <= self.trail.len());
        let before = self.propagated2 as i64;
        while self.propagated2 != self.trail.len() {
            let lit = -self.trail[self.propagated2];
            self.propagated2 += 1;
            crate::LOG!("probe propagating {} over binary clauses", -lit);
            let widx = self.vlit(lit);
            *ticks += 1 + self.cache_lines_of(self.wtab[widx].len(), std::mem::size_of::<*const Watch>());
            let ws = std::mem::take(&mut self.wtab[widx]);
            for w in ws.iter() {
                let w = *w;
                if !w.binary() {
                    break;
                }
                let b = self.val(w.blit);
                if b > 0 {
                    continue;
                }
                *ticks += 1;
                if b < 0 {
                    self.conflict = w.clause;
                    break;
                } else {
                    debug_assert!(self.lrat_chain.is_empty());
                    self.backbone_lrat_for_units(w.blit, w.clause);
                    self.backbone_assign(w.blit, Reason::from_ptr(w.clause));
                    self.lrat_chain.clear();
                }
            }
            self.wtab[widx] = ws;
        }
        let delta = self.propagated2 as i64 - before;
        self.stats.propagations_backbone += delta;
        self.stats.propagations += delta;
    }

    pub fn schedule_backbone_cands(&mut self, candidates: &mut Vec<i32>) {
        let mut not_rescheduled: u32 = 0;
        for v in 1..=self.max_var {
            let f = *self.flags(v);
            if !f.active() || self.val(v) != 0 {
                continue;
            }
            if f.backbone0 {
                candidates.push(v);
            } else {
                not_rescheduled += 1;
            }
            if f.backbone1 {
                candidates.push(-v);
            } else {
                not_rescheduled += 1;
            }
        }
        if not_rescheduled != 0 {
            for v in 1..=self.max_var {
                let f = *self.flags(v);
                if !f.active() || self.val(v) != 0 {
                    continue;
                }
                if !f.backbone0 {
                    candidates.push(v);
                }
                if !f.backbone1 {
                    candidates.push(-v);
                }
            }
        }
        debug_assert!(candidates.len() <= 2 * self.max_var.max(0) as usize);
        crate::VERBOSE!(3, "backbone schedule {} candidates {} rescheduled {}%",
            candidates.len(),
            crate::util::percent(candidates.len() as f64, 2.0 * self.max_var as f64),
            crate::util::percent(not_rescheduled as f64, 2.0 * self.max_var as f64));
    }

    pub fn backbone_analyze(&mut self, _c: *mut Clause, ticks: &mut i64) -> i32 {
        debug_assert!(!self.conflict.is_null());
        // SAFETY: 'conflict' is a live clause owned by the solver; only
        // its header and literals are read here.
        let conflict_ref = unsafe { ClauseRef::from_raw(self.conflict) };
        debug_assert!(conflict_ref.size() == 2);
        let conflict = self.conflict;
        let (lit0, lit1) = (conflict_ref.lit(0), conflict_ref.lit(1));
        self.analyzed.push(lit0.abs());
        self.flags_mut(lit0).seen = true;
        self.analyzed.push(lit1.abs());
        self.flags_mut(lit1).seen = true;
        crate::LOG!(conflict, "analyzing conflict");
        if self.lrat {
            self.lrat_chain.push(conflict_ref.id());
        }
        self.conflict = std::ptr::null_mut();
        let mut t_idx = self.trail.len();
        loop {
            debug_assert!(t_idx > 0);
            t_idx -= 1;
            let lit = self.trail[t_idx];
            if !self.flags(lit).seen {
                continue;
            }
            let reason = self.var(lit).reason;
            debug_assert!(!reason.is_unit());
            debug_assert!(!reason.is_decision());
            *ticks += 1;
            // SAFETY: 'reason' is a live reason clause of an assigned
            // literal; only its header and first two literals are read.
            let reason_ref = unsafe { ClauseRef::from_raw(reason.as_ptr()) };
            let other = reason_ref.lit(0) ^ reason_ref.lit(1) ^ lit;
            if self.lrat {
                self.lrat_chain.push(reason_ref.id());
            }
            if !self.flags(other).seen {
                self.flags_mut(other).seen = true;
                self.analyzed.push(other);
            } else {
                for i in 0..self.analyzed.len() {
                    let lit = self.analyzed[i];
                    self.flags_mut(lit).seen = false;
                }
                self.analyzed.clear();
                if self.lrat {
                    self.lrat_chain.reverse();
                }
                return other;
            }
        }
    }

    pub fn backbone_unit_reassign(&mut self, lit: i32) {
        // C++: no-op except logging/asserts under LOGGING.
        let _ = lit;
    }

    pub fn backbone_unit_assign(&mut self, lit: i32) {
        crate::LOG!("assigning {} to level 0", lit);
        self.require_mode(Mode::Backbone);
        let idx = self.vidx(lit);
        debug_assert!(self.val(idx) == 0);
        let trail_size = self.trail.len() as i32;
        {
            let v = self.var_mut(idx);
            v.level = 0;
            v.trail = trail_size;
        }
        debug_assert!((self.num_assigned as i64) < self.max_var as i64);
        self.num_assigned += 1;
        self.var_mut(idx).reason = Reason::UNIT;
        self.learn_unit_clause(lit);
        self.lrat_chain.clear();
        let tmp = crate::util::sign(lit) as i8;
        self.set_val(idx, tmp);
        debug_assert!(self.val(lit) > 0);
        debug_assert!(self.val(-lit) < 0);
        self.trail.push(lit);
    }

    pub fn backbone_assign_any(&mut self, lit: i32, reason: Reason) {
        self.require_mode(Mode::Backbone);
        let idx = self.vidx(lit);
        debug_assert!(self.val(idx) == 0);
        debug_assert!(!self.flags(idx).eliminated() || reason.is_unit());
        debug_assert!(reason.is_decision() || reason.is_unit() || unsafe { ClauseRef::from_raw(reason.as_ptr()) }.size() >= 2);
        let level = self.level;
        let trail_size = self.trail.len() as i32;
        {
            let v = self.var_mut(idx);
            v.level = level;
            v.trail = trail_size;
        }
        debug_assert!((self.num_assigned as i64) < self.max_var as i64);
        self.num_assigned += 1;
        self.var_mut(idx).reason = if self.level != 0 { reason } else { Reason::UNIT };
        if self.level == 0 {
            self.learn_unit_clause(lit);
        }
        let tmp = crate::util::sign(lit) as i8;
        self.set_val(idx, tmp);
        debug_assert!(self.val(lit) > 0);
        debug_assert!(self.val(-lit) < 0);
        self.trail.push(lit);
        crate::LOG!(reason.as_ptr(), "backbone assign {}", lit);
    }

    pub fn backbone_assign(&mut self, lit: i32, reason: Reason) {
        self.require_mode(Mode::Backbone);
        let idx = self.vidx(lit);
        debug_assert!(self.val(idx) == 0);
        debug_assert!(!self.flags(idx).eliminated() || reason.is_unit());
        debug_assert!(reason.is_decision() || reason.is_unit() || unsafe { ClauseRef::from_raw(reason.as_ptr()) }.size() == 2);
        let level = self.level;
        let trail_size = self.trail.len() as i32;
        {
            let v = self.var_mut(idx);
            v.level = level;
            v.trail = trail_size;
        }
        debug_assert!((self.num_assigned as i64) < self.max_var as i64);
        self.num_assigned += 1;
        self.var_mut(idx).reason = if self.level != 0 { reason } else { Reason::UNIT };
        if self.level == 0 {
            self.learn_unit_clause(lit);
        }
        let tmp = crate::util::sign(lit) as i8;
        self.set_val(idx, tmp);
        debug_assert!(self.val(lit) > 0);
        debug_assert!(self.val(-lit) < 0);
        self.trail.push(lit);
        crate::LOG!(reason.as_ptr(), "backbone assign {}", lit);
    }

    pub fn backbone_decision(&mut self, lit: i32) {
        self.require_mode(Mode::Backbone);
        debug_assert!(self.propagated2 == self.trail.len());
        self.new_trail_level(lit);
        self.notify_decision();
        self.backbone_assign(lit, Reason::DECISION);
    }

    pub fn compute_backbone_round(&mut self, candidates: &mut Vec<i32>, units: &mut Vec<i32>, ticks_limit: i64, ticks: &mut i64, mut inconsistent: u32) -> u32 {
        debug_assert!(self.conflict.is_null());
        let end = candidates.len();
        let mut p: usize = 0;
        let mut q: usize = 0;
        let mut failed: usize = 0;
        self.stats.backbone_rounds += 1;
        *ticks += 1 + self.cache_lines_of(candidates.len(), std::mem::size_of::<*mut i32>());
        while p != end {
            debug_assert!(p < end);
            debug_assert!(q <= p);
            debug_assert!(self.conflict.is_null());
            let probe = candidates[p];
            candidates[q] = probe;
            self.stats.backbone_probes += 1;
            p += 1;
            q += 1;
            let v = self.val(probe);
            if v > 0 {
                q -= 1;
                if probe < 0 {
                    self.flags_mut(probe).backbone1 = false;
                } else {
                    self.flags_mut(probe).backbone0 = false;
                }
                continue;
            }
            if v < 0 {
                if self.var(probe).level == 0 {
                    q -= 1;
                }
                continue;
            }
            if *ticks >= ticks_limit {
                break;
            }
            self.backbone_decision(probe);
            self.backbone_propagate2(ticks);
            if self.conflict.is_null() {
                continue;
            }
            failed += 1;
            self.stats.backbone_units += 1;
            let conflict = self.conflict;
            let uip = self.backbone_analyze(conflict, ticks);
            self.backtrack_without_updating_phases(self.level - 1);
            self.backbone_unit_assign(uip);
            self.stats.learned_units += 1;
            debug_assert!(self.conflict.is_null());
            if self.external != 0 {
                // TODO: external->export_learned_unit_clause(uip) if
                // external->learner; not ported (opaque usize).
            }
            self.backbone_propagate2(ticks);
            if !self.conflict.is_null() {
                inconsistent = uip as u32;
                self.conflict = std::ptr::null_mut();
                break;
            }
            units.push(uip);
        }
        while p != end {
            candidates[q] = candidates[p];
            q += 1;
            p += 1;
        }
        debug_assert!(q <= end);
        candidates.truncate(q);
        if inconsistent == 0 {
            let end = candidates.len();
            let mut p: usize = 0;
            let mut q: usize = 0;
            while p != end {
                let probe = candidates[p];
                candidates[q] = probe;
                q += 1;
                p += 1;
                let v = self.val(probe);
                if v > 0 {
                    q -= 1;
                    if probe < 0 {
                        self.flags_mut(probe).backbone1 = false;
                    } else {
                        self.flags_mut(probe).backbone0 = false;
                    }
                    continue;
                }
                if v < 0 {
                    continue;
                }
                debug_assert!(v == 0);
            }
            candidates.truncate(q);
        }
        if self.level != 0 {
            self.backtrack_without_updating_phases(0);
        }
        if inconsistent == 0 && !units.is_empty() {
            for i in 0..units.len() {
                let l = units[i];
                self.backbone_unit_reassign(l);
            }
            units.clear();
            if !self.backbone_propagate(ticks) {
                self.learn_empty_clause();
            }
        } else if !self.backbone_propagate(ticks) {
            self.learn_empty_clause();
        }
        failed as u32
    }

    pub fn keep_backbone_candidates(&mut self, candidates: &Vec<i32>) {
        let mut remain: usize = 0;
        let mut prioritized: usize = 0;
        for &v in candidates.iter() {
            let f = self.flags(v);
            if !f.active() {
                continue;
            }
            remain += 1;
            if v < 0 {
                if f.backbone1 {
                    prioritized += 1;
                }
            } else if f.backbone0 {
                prioritized += 1;
            }
        }
        debug_assert!(prioritized <= remain);
        if remain == 0 {
            #[cfg(debug_assertions)]
            {
                for &v in candidates.iter() {
                    let f = self.flags(v);
                    if !f.active() {
                        continue;
                    }
                    debug_assert!(!f.backbone0);
                    debug_assert!(!f.backbone1);
                }
            }
            return;
        }
        if prioritized == remain {
            crate::LOG!("keeping all remaining backbones");
        } else if prioritized == 0 {
            for &v in candidates.iter() {
                if !self.flags(v).active() {
                    continue;
                }
                remain += 1; // preserved from C++ (unused afterwards)
                if v < 0 {
                    debug_assert!(!self.flags(v).backbone1);
                    self.flags_mut(v).backbone1 = true;
                } else {
                    debug_assert!(!self.flags(v).backbone0);
                    self.flags_mut(v).backbone0 = true;
                }
            }
            let _ = remain;
        }
    }

    // 'SET_EFFORT_LIMIT (totalticks, backbone, false)' from limit.hpp,
    // inlined.  Threshold 'false' means it never delays/returns.
    fn backbone_effort_limit(&mut self) -> i64 {
        let old_limit = self.stats.ticks_backbone;
        let ticks = self.stats.ticks_search_unstable + self.stats.ticks_search_stable;
        let last = self.last.backbone.ticks;
        let mut reference = ticks - last;
        if reference == 0 || self.stats.conflicts == 0 {
            reference = self.opts.preprocessinit as i64;
        }
        let effort = self.opts.backboneeffort as f64 * 1e-3;
        let mut delta = (effort * reference as f64) as i64;
        if delta == 0 {
            delta = 1;
        }
        let _thresh = self.opts.backbonethresh as i64 * self.clauses.len() as i64;
        self.last.backbone.ticks = ticks;
        let new_limit = old_limit + delta;
        crate::VERBOSE!(2, "new ticks limit {} = {} + {} * {}", new_limit, old_limit, effort, reference);
        new_limit
    }

    pub fn compute_backbone(&mut self) -> usize {
        let mut failed: usize = 0;
        if self.terminated_asynchronously() {
            return failed;
        }
        let mut ticks: i64 = 0;
        self.backbone_propagate2(&mut ticks);
        debug_assert!(self.conflict.is_null());
        let mut candidates: Vec<i32> = Vec::new();
        let mut units: Vec<i32> = Vec::new();
        let inconsistent: u32 = 0;
        debug_assert!(self.conflict.is_null());
        self.stats.backbone_phases += 1;
        self.schedule_backbone_cands(&mut candidates);
        let max_rounds = self.opts.backbonemaxrounds.max(0) as usize;
        let mut round_limit = (self.opts.backbonerounds.max(0) as usize).saturating_mul(self.stats.backbone_phases.max(0) as usize);
        if round_limit > max_rounds {
            round_limit = max_rounds;
        }
        let totalticks = self.backbone_effort_limit();
        let ticks_limit = totalticks - self.stats.ticks_backbone;
        crate::PHASE!("backbone", self.stats.backbone_phases, "backbone limit of {} ticks", ticks_limit);
        let mut rounds: usize = 0;
        loop {
            rounds += 1;
            if rounds >= round_limit {
                break;
            }
            if ticks >= ticks_limit {
                break;
            }
            // 'inconsistent' is by-value in C++ and here, so a value
            // set inside the round does not update this copy.
            let new_failed = self.compute_backbone_round(&mut candidates, &mut units, ticks_limit, &mut ticks, inconsistent);
            failed += new_failed as usize;
            if inconsistent != 0 || candidates.is_empty() || self.unsat {
                break;
            }
        }
        if inconsistent != 0 && !self.unsat {
            self.backtrack_without_updating_phases(0);
            self.propagate();
            self.learn_empty_clause();
        }
        if self.unsat {
            crate::PHASE!("backbone", self.stats.backbone_phases, "inconsistent binary clauses");
        } else {
            crate::PHASE!("backbone", self.stats.backbone_phases, "found {} backbone literals {} round in {} ticks", failed, rounds, ticks);
        }
        self.keep_backbone_candidates(&candidates);
        if self.level != 0 {
            self.backtrack_without_updating_phases(0);
            if !self.backbone_propagate(&mut ticks) {
                self.learn_empty_clause();
            }
        }
        self.stats.ticks_backbone += ticks;
        self.stats.ticks += ticks;
        failed
    }

    pub fn binary_clauses_backbone(&mut self) {
        if self.unsat || self.opts.backbone == 0 {
            return;
        }
        if self.terminated_asynchronously() {
            return;
        }
        if self.level != 0 {
            self.backtrack_without_updating_phases(0);
        }
        self.propagated = 0;
        self.propagated2 = 0;
        if !self.propagate() {
            self.learn_empty_clause();
            return;
        }
        // Stable-partition watches so binary watches come first.
        for idx in 1..=self.max_var {
            for &lit in &[-idx, idx] {
                let widx = self.vlit(lit);
                if widx >= self.wtab.len() {
                    continue;
                }
                let ws = std::mem::take(&mut self.wtab[widx]);
                let mut partitioned: Vec<Watch> = Vec::with_capacity(ws.len());
                for w in ws.iter() {
                    if w.binary() {
                        partitioned.push(*w);
                    }
                }
                for w in ws.iter() {
                    if !w.binary() {
                        partitioned.push(*w);
                    }
                }
                self.wtab[widx] = partitioned;
            }
        }
        debug_assert!(self.propagated2 <= self.trail.len());
        self.private_steps = true;
        debug_assert!(self.watching());
        // MODE_SCOPE_SIMPLIFY (BACKBONE): pause Search, enter
        // Backbone and Simplify; restore saved bits afterwards.
        let saved_mode = self.mode;
        self.reset_mode(Mode::Search);
        self.set_mode(Mode::Backbone);
        self.set_mode(Mode::Simplify);
        let failed = self.compute_backbone();
        debug_assert_eq!(self.level, 0);
        self.private_steps = false;
        self.report('k', if failed == 0 { 1 } else { 0 });
        self.mode = saved_mode;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::internal::Vals;
    use crate::flags::Flags;
    use crate::var::Var;

    fn new_internal(max_var: i32) -> Internal {
        let mut internal = Internal::default();
        let nvars = (max_var + 1) as usize;
        internal.max_var = max_var;
        internal.vals = Vals::new(nvars);
        internal.marks = vec![0i8; nvars];
        internal.ftab = vec![Flags::default(); nvars];
        internal.vtab = vec![Var::default(); nvars];
        internal.btab = vec![0; nvars];
        internal.stab = vec![0.0; nvars];
        internal.phases.saved = vec![-1i8; nvars];
        internal.phases.forced = vec![0i8; nvars];
        internal.phases.target = vec![0i8; nvars];
        internal.phases.best = vec![0i8; nvars];
        internal.phases.prev = vec![0i8; nvars];
        for f in internal.ftab.iter_mut() {
            f.status = Flags::ACTIVE;
        }
        internal.stats.vars_active = max_var as i64;
        internal.init_watches();
        internal.opts.quiet = 1;
        internal.set_mode(Mode::Backbone);
        internal
    }

    fn add_clause(internal: &mut Internal, literals: Vec<i32>) -> *mut Clause {
        internal.clause_id += 1;
        let id = internal.clause_id;
        let c = Clause::new_alloc(id, false, 0, &literals);
        // SAFETY: 'c' was just allocated by 'new_alloc'.
        let size = unsafe { ClauseRef::from_raw(c) }.size();
        internal.clauses.push(c);
        internal.stats.clauses_now_total += 1;
        internal.stats.clauses += 1;
        internal.stats.irredundant_literals += size as i64;
        internal.stats.clauses_now_irr += 1;
        internal.stats.clauses_irredundant += 1;
        internal.watch_clause(c);
        c
    }

    fn drop_clauses(internal: &mut Internal) {
        for &c in internal.clauses.iter() {
            unsafe { crate::clause::Clause::free_alloc(c) };
        }
        internal.clauses.clear();
    }

    #[test]
    fn test_schedule_backbone_cands_prioritized_first() {
        let mut internal = new_internal(2);
        internal.flags_mut(2).backbone0 = true;
        internal.flags_mut(2).backbone1 = true;
        let mut candidates: Vec<i32> = Vec::new();
        internal.schedule_backbone_cands(&mut candidates);
        assert_eq!(candidates, vec![2, -2, 1, -1]);
    }

    #[test]
    fn test_schedule_backbone_cands_skips_assigned() {
        let mut internal = new_internal(2);
        internal.backbone_assign(1, Reason::UNIT);
        assert!(internal.flags(1).fixed());
        internal.flags_mut(1).status = Flags::ACTIVE;
        let mut candidates: Vec<i32> = Vec::new();
        internal.schedule_backbone_cands(&mut candidates);
        assert_eq!(candidates, vec![2, -2]);
    }

    #[test]
    fn test_keep_backbone_candidates_marks_all() {
        let mut internal = new_internal(2);
        let candidates = vec![1, -1, 2];
        internal.keep_backbone_candidates(&candidates);
        assert!(internal.flags(1).backbone0);
        assert!(internal.flags(1).backbone1);
        assert!(internal.flags(2).backbone0);
        assert!(!internal.flags(2).backbone1);
    }

    #[test]
    fn test_backbone_assign_at_level_zero() {
        let mut internal = new_internal(3);
        let c = add_clause(&mut internal, vec![2, 3]);
        internal.backbone_assign(2, Reason::from_ptr(c));
        assert_eq!(internal.trail, vec![2]);
        assert!(internal.val(2) > 0);
        assert!(internal.flags(2).fixed());
        assert_eq!(internal.var(2).level, 0);
        assert_eq!(internal.var(2).reason, Reason::UNIT);
        internal.backbone_unit_assign(-1);
        assert_eq!(internal.trail, vec![2, -1]);
        assert!(internal.val(-1) > 0);
        assert!(internal.flags(1).fixed());
        drop_clauses(&mut internal);
    }

    #[test]
    fn test_backbone_propagate_large_clause() {
        let mut internal = new_internal(3);
        add_clause(&mut internal, vec![1, 2, 3]);
        internal.backbone_unit_assign(-1);
        internal.backbone_unit_assign(-2);
        let mut ticks: i64 = 0;
        assert!(internal.backbone_propagate(&mut ticks));
        assert!(internal.val(3) > 0);
        assert!(internal.flags(3).fixed());
        assert_eq!(internal.trail, vec![-1, -2, 3]);
        assert!(internal.conflict.is_null());
        assert!(internal.stats.propagations_backbone > 0);
        drop_clauses(&mut internal);
    }

    #[test]
    fn test_binary_clauses_backbone_finds_unit() {
        // (-1 2) and (-1 -2) imply backbone unit -1: probing 1
        // assigns 2 and -2, and the binary conflict resolves to UIP -1.
        let mut internal = new_internal(2);
        add_clause(&mut internal, vec![-1, 2]);
        add_clause(&mut internal, vec![-1, -2]);
        internal.binary_clauses_backbone();
        assert!(!internal.unsat);
        assert_eq!(internal.level, 0);
        assert!(!internal.private_steps);
        assert!(internal.conflict.is_null());
        assert_eq!(internal.trail, vec![-1]);
        assert!(internal.val(-1) > 0);
        assert!(internal.flags(1).fixed());
        assert_eq!(internal.stats.backbone_phases, 1);
        assert_eq!(internal.stats.backbone_units, 1);
        assert_eq!(internal.stats.learned_units, 1);
        assert_eq!(internal.stats.backbone_rounds, 2);
        // Round 1 probes 1, -1, 2, -2 (retaining 1, 2, -2, then
        // flushing the satisfied 2); round 2 probes 1 (root-level
        // falsified, removed) and -2 (satisfied by its decision and
        // flushed), leaving no candidates.
        assert_eq!(internal.stats.backbone_probes, 6);
        assert_eq!(internal.val(2), 0);
        assert!(internal.flags(2).active());
        drop_clauses(&mut internal);
    }

    #[test]
    fn test_binary_clauses_backbone_inconsistent() {
        // With root unit 1 already assigned, propagating over
        // (-1 2) and (-1 -2) is inconsistent.
        let mut internal = new_internal(2);
        add_clause(&mut internal, vec![-1, 2]);
        add_clause(&mut internal, vec![-1, -2]);
        internal.backbone_unit_assign(1);
        internal.propagated = 0;
        internal.propagated2 = 0;
        internal.binary_clauses_backbone();
        assert!(internal.unsat);
        drop_clauses(&mut internal);
    }
}
