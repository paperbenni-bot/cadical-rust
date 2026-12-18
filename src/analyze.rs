// Ported from legacy/src/analyze.cpp and legacy/src/analyze.hpp

use crate::clause::{Clause, ClauseRef, MAX_USED};
use crate::internal::Internal;
use crate::var::Reason;
use crate::watch::{remove_watch, update_watch_size};

impl Internal {
    /*------------------------------------------------------------------*/

    pub fn learn_empty_clause(&mut self) {
        debug_assert!(!self.unsat);
        self.build_chain_for_empty();
        crate::LOG!("learned empty clause");
        if self.external != 0 {
            // TODO: external->check_learned_empty_clause ();
        }
        self.clause_id += 1;
        let id = self.clause_id;
        if self.proof != 0 {
            let proof = self.proof as *mut crate::proof::Proof;
            let chain = self.lrat_chain.clone();
            unsafe { (*proof).add_derived_empty_clause(id, &chain) };
        }
        self.unsat = true;
        self.conflict_id = id;
        self.marked_failed = true;
        self.conclusion.push(id);
        self.lrat_chain.clear();
    }

    pub fn learn_unit_clause(&mut self, lit: i32) {
        debug_assert!(!self.unsat);
        crate::LOG!(
            "learned unit clause {}, stored at position {}",
            lit,
            self.vlit(lit)
        );
        if self.external != 0 {
            // TODO: external->check_learned_unit_clause (lit);
        }
        self.clause_id += 1;
        let id = self.clause_id;
        if self.lrat || self.frat {
            let uidx = self.vlit(lit);
            *self.unit_clauses(uidx) = id;
        }
        if self.proof != 0 {
            let proof = self.proof as *mut crate::proof::Proof;
            let chain = self.lrat_chain.clone();
            unsafe { (*proof).add_derived_unit_clause(id, lit, &chain) };
        }
        self.mark_fixed(lit);
    }

    /*------------------------------------------------------------------*/

    // Move bumped variables to the front of the (VMTF) decision queue.  The
    // 'bumped' time stamp is updated accordingly.  It is used to determine
    // whether the 'queue.assigned' pointer has to be moved in 'unassign'.
    pub fn bump_queue(&mut self, lit: i32) {
        debug_assert!(self.opts.bump != 0);
        let idx = self.vidx(lit);
        let iu = idx as usize;
        debug_assert!(iu < self.links.len());
        // SAFETY: 'vidx' guarantees 'iu <= max_var' and the queue tables
        // are kept sized past 'max_var'.
        if unsafe { self.links.get_unchecked(iu) }.next == 0 {
            return;
        }
        let mut links = std::mem::take(&mut self.links);
        self.queue.dequeue(&mut links, idx);
        self.queue.enqueue(&mut links, idx);
        self.links = links;
        debug_assert!(self.stats.vars_bumped != i64::MAX);
        self.stats.vars_bumped += 1;
        // SAFETY: as above.
        unsafe { *self.btab.get_unchecked_mut(iu) = self.stats.vars_bumped };
        crate::LOG!(
            "moved to front variable {} and bumped to {}",
            idx,
            self.btab[idx as usize]
        );
        let val = self.vals.get(idx);
        if val == 0 {
            self.update_queue_unassigned(idx);
        }
    }

    /*------------------------------------------------------------------*/

    // It would be better to use 'isinf' but there are some historical
    // issues with this function.  We simply put a hard limit here.  It is
    // less elegant but easy to port.
    fn evsids_limit_hit(score: f64) -> bool {
        debug_assert!(std::mem::size_of::<f64>() == 8); // assume IEEE 754 64-bit
        score > 1e150 // MAX_DOUBLE is around 1.8e308
    }

    /*------------------------------------------------------------------*/

    // Classical exponential VSIDS as pioneered by MiniSAT.
    pub fn rescale_variable_scores(&mut self) {
        self.stats.scores_rescored += 1;
        let mut divider = self.score_inc;
        for idx in 1..=self.max_var {
            let tmp = self.stab[idx as usize];
            if tmp > divider {
                divider = tmp;
            }
        }
        // PHASE ("rescore", ...): not ported (logging only).
        debug_assert!(divider > 0.0);
        let factor = 1.0 / divider;
        for idx in 1..=self.max_var {
            self.stab[idx as usize] *= factor;
        }
        self.score_inc *= factor;
    }

    pub fn bump_variable_score(&mut self, lit: i32) {
        debug_assert!(self.opts.bump != 0);
        // Cache the index once and read 'stab' directly instead of
        // re-deriving it through 'score'/'set_score' on each access.
        let idx = self.vidx(lit);
        let iu = idx as usize;
        debug_assert!(iu < self.stab.len());
        // SAFETY: 'vidx' guarantees 'iu <= max_var' and 'stab' is kept
        // sized past 'max_var'; 'rescale_variable_scores' below only
        // rescales in place (no reallocation).
        let mut old_score = unsafe { *self.stab.get_unchecked(iu) };
        debug_assert!(!Self::evsids_limit_hit(old_score));
        let mut new_score = old_score + self.score_inc;
        if Self::evsids_limit_hit(new_score) {
            crate::LOG!(
                "bumping {} score of {} hits EVSIDS score limit",
                old_score,
                idx
            );
            self.rescale_variable_scores();
            old_score = self.stab[iu];
            debug_assert!(!Self::evsids_limit_hit(old_score));
            new_score = old_score + self.score_inc;
        }
        debug_assert!(!Self::evsids_limit_hit(new_score));
        crate::LOG!("new {} score of {}", new_score, idx);
        // SAFETY: as above.
        unsafe { *self.stab.get_unchecked_mut(iu) = new_score };
        let hidx = idx as u32;
        if self.scores.contains(hidx) {
            self.scores.update(hidx);
        }
    }

    // Important variables recently used in conflict analysis are 'bumped'.
    pub fn bump_variable(&mut self, lit: i32) {
        if self.use_scores() {
            self.bump_variable_score(lit);
        } else {
            self.bump_queue(lit);
        }
    }

    // After every conflict the variable score increment is increased by a
    // factor (if we are currently using scores).
    pub fn bump_variable_score_inc(&mut self) {
        debug_assert!(self.use_scores());
        debug_assert!(!Self::evsids_limit_hit(self.score_inc));
        let f = 1e3 / self.opts.scorefactor as f64;
        let mut new_score_inc = self.score_inc * f;
        if Self::evsids_limit_hit(new_score_inc) {
            crate::LOG!(
                "bumping {} increment by {} hits EVSIDS score limit",
                self.score_inc,
                f
            );
            self.rescale_variable_scores();
            new_score_inc = self.score_inc * f;
        }
        debug_assert!(!Self::evsids_limit_hit(new_score_inc));
        crate::LOG!(
            "bumped score increment from {} to {} with factor {}",
            self.score_inc,
            new_score_inc,
            f
        );
        self.score_inc = new_score_inc;
    }

    /*------------------------------------------------------------------*/

    pub fn bump_variables(&mut self) {
        debug_assert!(self.opts.bump != 0);

        // START (bump): time profiling is not ported yet.

        if !self.use_scores() {
            // Variables are bumped in the order they are in the current
            // decision queue.  This maintains relative order between bumped
            // variables in the queue and seems to work best.  We also
            // experimented with focusing on variables of the last decision
            // level, but results were mixed.

            // Pair specialization: rank is already in '.0'; the
            // stable radix sort keeps the relative order of bumped
            // timestamps that tie.  Reuse the 'sort_pairs' scratch
            // buffer (taken out so 'analyzed'/'btab' can be read
            // through 'self' while filling it, and the sorted
            // literals written back); capacity is retained across
            // conflicts.  Building the pairs directly eliminates
            // the separate 'bumped' collect: nothing mutates
            // 'btab' or 'analyzed' while building, so the ranks
            // snapshotted here are exactly those of the two-pass
            // version.
            let mut pairs = std::mem::take(&mut self.sort_pairs);
            pairs.clear();
            for &l in &self.analyzed {
                let idx = self.vidx(l) as usize;
                debug_assert!(idx < self.btab.len());
                // SAFETY: 'vidx' guarantees 'idx <= max_var' and 'btab' is
                // kept sized past 'max_var'.
                pairs.push((unsafe { *self.btab.get_unchecked(idx) } as u64, l));
            }
            crate::radix::msort_pairs(self.opts.radixsortlim as usize, &mut pairs);
            for (slot, &(_, l)) in self.analyzed.iter_mut().zip(pairs.iter()) {
                *slot = l;
            }
            pairs.clear();
            self.sort_pairs = pairs;
        }

        let analyzed_len = self.analyzed.len();
        for i in 0..analyzed_len {
            // SAFETY: 'i < analyzed_len' and 'bump_variable' does not
            // modify 'analyzed'.
            let lit = unsafe { *self.analyzed.get_unchecked(i) };
            self.bump_variable(lit);
        }

        if self.use_scores() {
            self.bump_variable_score_inc();
        }

        // STOP (bump): time profiling is not ported yet.
    }

    /*------------------------------------------------------------------*/

    // We use the glue time stamp table 'gtab' for fast glue computation.
    pub fn recompute_glue(&mut self, c: *mut Clause) -> i32 {
        let mut res = 0;
        self.stats.clause_recompute_glue += 1;
        let stamp = self.stats.clause_recompute_glue;
        // SAFETY: 'c' is a live clause; this loop makes no call that
        // mutates (or shrinks) the clause, it only reads variable levels
        // and writes 'gtab'.
        let c = unsafe { ClauseRef::from_raw(c) };
        for lit in c.lits_iter() {
            debug_assert!(self.val(lit) != 0);
            let level = self.var(lit).level;
            debug_assert!(self.gtab[level as usize] <= stamp);
            if self.gtab[level as usize] == stamp {
                continue;
            }
            self.gtab[level as usize] = stamp;
            res += 1;
        }
        res
    }

    // Clauses resolved since the last reduction are marked as 'used', their
    // glue is recomputed and they are promoted if the glue shrinks.  Note
    // that promotion from 'tier3' to 'tier2' will set 'used' to 'max_used'.
    //
    // In order to limit the recomputations of the glue, we don't recompute
    // the glue if the clause is already tier1.  However, if we recompute the
    // tier, we still have to do it for the tier limit to be correct.  Since
    // the tier limit is slowly moving down, we actually use the limit
    // '(tier_limit + 1) / 2' (glues are >= 1, so this is the upper-half
    // midpoint) which skips enough recomputation but should allow the solver
    // to find the proper tier-1 limit.
    pub fn bump_clause(&mut self, c: *mut Clause) {
        crate::LOG!(c, "bumping");
        // SAFETY: 'c' is a live clause exclusively accessed here.
        unsafe { (*c).used = MAX_USED };
        // SAFETY: 'c' is a live clause; the reads below do not mutate it.
        let clause = unsafe { ClauseRef::from_raw(c) };
        let (hyper, redundant) = (clause.hyper(), clause.redundant());
        if hyper {
            return;
        }
        if !redundant {
            return;
        }
        let tier_limit = std::cmp::min(self.tier1[0], self.tier1[1]);
        let c_glue = clause.glue();
        let recompute = self.opts.recomputetier > 1
            || (self.opts.recomputetier == 1 && c_glue > (tier_limit + 1) / 2)
            || (self.opts.recomputetier == 0 && c_glue > tier_limit);
        if recompute {
            let new_glue = self.recompute_glue(c);
            if new_glue < c_glue {
                self.promote_clause(c, new_glue);
            }
        }

        let stable = self.stable as usize;
        let glue_idx = std::cmp::min(
            clause.glue() as usize,
            self.stats.used[stable].len() - 1,
        );
        self.stats.used[stable][glue_idx] += 1;
        self.stats.bump_used[stable] += 1;
    }

    /*------------------------------------------------------------------*/

    // During conflict analysis literals not seen yet either become part of
    // the first unique implication point (UIP) clause (if on lower decision
    // level), are dropped (if fixed), or are resolved away (if on the
    // current decision level and different from the first UIP).  At the
    // same time we update the number of seen literals on a decision level.
    // This helps conflict clause minimization.  The number of seen levels
    // is the glucose level (also called 'glue', or 'LBD').
    pub fn analyze_literal(
        &mut self,
        lit: i32,
        open: &mut i32,
        resolvent_size: &mut i32,
        antecedent_size: &mut i32,
    ) {
        debug_assert!(lit != 0);
        let idx = self.vidx(lit) as usize;
        debug_assert!(idx < self.vtab.len());
        debug_assert!(idx < self.ftab.len());
        // Cache the variable entry and the 'seen' flag once.  Upstream
        // holds 'Var &v' and 'Flags &f'; here every 'self.var (lit)' /
        // 'self.flags (lit)' would re-derive 'vidx (lit)' (and the
        // 21-byte flags offset) again.
        // SAFETY: 'vidx' guarantees 'idx <= max_var' and both tables are
        // kept sized past 'max_var' (see 'resize_var_tables'); nothing in
        // this function reallocates them.
        let v = unsafe { *self.vtab.get_unchecked(idx) };
        let seen = unsafe { self.ftab.get_unchecked(idx) }.seen;
        let mut vlevel = v.level;

        if vlevel == 0 {
            if seen || !self.lrat {
                return;
            }
            // SAFETY: as above.
            unsafe { self.ftab.get_unchecked_mut(idx) }.seen = true;
            self.unit_analyzed.push(lit);
            debug_assert!(self.val(lit) < 0);
            let id = self.unit_id(-lit);
            self.unit_chain.push(id);
            return;
        }
        *antecedent_size += 1;
        if seen {
            return;
        }

        // before marking as seen, get reason and check for missed unit

        debug_assert!(self.val(lit) < 0);
        debug_assert!(vlevel <= self.level);
        let mut reason = v.reason;
        if reason.is_external() {
            debug_assert!(self.opts.exteagerreasons == 0);
            let r = self.learn_external_reason_clause(-lit, 0, true);
            self.var_mut(lit).reason = Reason::from_ptr(r);
            if r.is_null() {
                // actually a unit
                *antecedent_size -= 1;
                crate::LOG!("{} unit after explanation", -lit);
                if !self.lrat {
                    return;
                }
                self.flags_mut(lit).seen = true;
                self.unit_analyzed.push(lit);
                debug_assert!(self.val(lit) < 0);
                let uidx = self.vlit(-lit);
                let id = *self.unit_clauses(uidx);
                debug_assert!(id != 0);
                self.unit_chain.push(id);
                return;
            }
            reason = Reason::from_ptr(r);

            // Upstream holds 'Var &v' and thus re-reads 'v.level' after
            // 'learn_external_reason_clause', whose 'handle_external_clause'
            // can elevate this literal's level (or fix it at level 0).
            // Using the level captured before the explanation would leave
            // 'open' inconsistent with the trail scan in 'analyze'.
            vlevel = self.var(lit).level;
        }

        // SAFETY: as at entry.  The trail is re-read here (instead of being
        // cached above) since the external explanation can also assign the
        // literal as a root unit.
        let vtrail = unsafe { self.vtab.get_unchecked(idx) }.trail;

        // SAFETY: as at entry.
        unsafe { self.ftab.get_unchecked_mut(idx) }.seen = true;
        self.analyzed.push(lit);

        debug_assert!(!reason.is_external());
        if vlevel < self.level {
            self.clause.push(lit);
        }
        debug_assert!(vlevel >= 0);
        debug_assert!((vlevel as usize) < self.control.len());
        // Single bounds-checked borrow of the level frame (upstream keeps
        // 'Level &l'): both counters are updated through it, and the
        // 'levels' push (which needs '&mut self' again) is moved after it
        // since it does not read the frame.
        let new_level = {
            let l = &mut self.control[vlevel as usize];
            let count = l.seen.count;
            l.seen.count = count + 1;
            if vtrail < l.seen.trail {
                l.seen.trail = vtrail;
            }
            count == 0
        };
        if new_level {
            crate::LOG!("found new level {} contributing to conflict", vlevel);
            self.levels.push(vlevel);
        }
        *resolvent_size += 1;
        crate::LOG!("analyzed literal {} assigned at level {}", lit, vlevel);
        if vlevel == self.level {
            *open += 1;
        }
    }

    pub fn analyze_reason(
        &mut self,
        lit: i32,
        reason: *mut Clause,
        open: &mut i32,
        resolvent_size: &mut i32,
        antecedent_size: &mut i32,
    ) {
        debug_assert!(!reason.is_null());
        self.bump_clause(reason);
        // SAFETY: 'reason' is a live reason clause.  'analyze_literal'
        // on the other literals cannot shrink this clause: it only marks
        // literals seen, pushes to 'clause'/'analyzed', or (for a literal
        // whose reason is the external reason) learns that literal's
        // external reason -- a clause different from this one, since a
        // clause is the reason of exactly its one implied literal
        // ('lit', which is skipped).
        let reason = unsafe { ClauseRef::from_raw(reason) };
        if self.lrat {
            self.lrat_chain.push(reason.id());
        }
        for other in reason.lits_iter() {
            if other != lit {
                self.analyze_literal(other, open, resolvent_size, antecedent_size);
            }
        }
    }

    /*------------------------------------------------------------------*/

    // This is an idea which was implicit in MapleCOMSPS 2016 for
    // 'limit = 1'.  See also the paragraph on 'bumping reason side literals'
    // in their SAT'16 paper [LiangGaneshPoupartCzarnecki-SAT'16].
    pub fn bump_also_reason_literal(&mut self, lit: i32) -> bool {
        debug_assert!(lit != 0);
        debug_assert!(self.val(lit) < 0);
        let idx = self.vidx(lit) as usize;
        debug_assert!(idx < self.ftab.len());
        debug_assert!(idx < self.vtab.len());
        // SAFETY: 'vidx' guarantees 'idx <= max_var' and both tables are
        // kept sized past 'max_var'.
        if unsafe { self.ftab.get_unchecked(idx) }.seen {
            return false;
        }
        let vlevel = unsafe { self.vtab.get_unchecked(idx) }.level;
        if vlevel == 0 {
            return false;
        }
        // SAFETY: as above.
        unsafe { self.ftab.get_unchecked_mut(idx) }.seen = true;
        self.analyzed.push(lit);
        crate::LOG!(
            "bumping also reason literal {} assigned at level {}",
            lit,
            vlevel
        );
        true
    }

    // We experimented with deeper reason bumping without much success
    // though.
    pub fn bump_also_reason_literals(&mut self, lit: i32, depth_limit: i32, analyzed_limit: usize) {
        debug_assert!(lit != 0);
        debug_assert!(depth_limit > 0);
        let idx = self.vidx(lit) as usize;
        debug_assert!(idx < self.vtab.len());
        // SAFETY: 'vidx' guarantees 'idx <= max_var' and 'vtab' is kept
        // sized past 'max_var'.  One index derivation serves both fields.
        let v = unsafe { *self.vtab.get_unchecked(idx) };
        let vlevel = v.level;
        debug_assert!(self.val(lit) != 0);
        if vlevel == 0 {
            return;
        }
        let reason = v.reason;
        if reason.is_unit() || reason.is_decision() || reason.is_external() {
            return;
        }
        if self.stable {
            self.stats.ticks_search_stable += 1;
        } else {
            self.stats.ticks_search_unstable += 1;
        }
        self.stats.ticks += 1;
        // SAFETY: 'reason' is a live reason clause.  The nested calls
        // below ('bump_also_reason_literal' and the recursion on
        // '-other') only mark literals seen and push to 'analyzed'; they
        // never shrink any clause, and the recursion walks the reason of
        // 'other' (a different implied literal), not this clause.
        let reason = unsafe { ClauseRef::from_raw(reason.as_ptr()) };
        for other in reason.lits_iter() {
            if other == lit {
                continue;
            }
            if !self.bump_also_reason_literal(other) {
                continue;
            }
            if depth_limit < 2 {
                continue;
            }
            self.bump_also_reason_literals(-other, depth_limit - 1, analyzed_limit);
            if self.analyzed.len() > analyzed_limit {
                break;
            }
        }
    }

    pub fn bump_also_all_reason_literals(&mut self) {
        debug_assert!(self.opts.bump != 0);
        if self.opts.bumpreason == 0 {
            return;
        }
        if self.averages.current.decisions.value > self.opts.bumpreasonrate as f64 {
            crate::LOG!(
                "decisions per conflict rate {} > limit {}",
                self.averages.current.decisions.value,
                self.opts.bumpreasonrate
            );
            return;
        }
        let stable = self.stable as usize;
        if self.delay[stable].bumpreasons.limit != 0 {
            crate::LOG!(
                "delaying reason bumping {} more times",
                self.delay[stable].bumpreasons.limit
            );
            self.delay[stable].bumpreasons.limit -= 1;
            return;
        }
        debug_assert!(self.opts.bumpreasondepth > 0);
        let depth_limit = self.opts.bumpreasondepth + self.stable as i32;
        let saved_analyzed = self.analyzed.len();
        let analyzed_limit = saved_analyzed * self.opts.bumpreasonlimit as usize;
        // 'bump_also_reason_literals' only marks literals seen and
        // pushes to 'analyzed'; it never pushes to, truncates or
        // reallocates 'clause', so indexing it by position here iterates
        // exactly the literals present at entry.
        let clause_len = self.clause.len();
        for i in 0..clause_len {
            let lit = self.clause[i];
            if self.analyzed.len() <= analyzed_limit {
                self.bump_also_reason_literals(-lit, depth_limit, analyzed_limit);
            } else {
                break;
            }
        }
        if self.analyzed.len() > analyzed_limit {
            crate::LOG!("not bumping reason side literals as limit exhausted");
            for i in saved_analyzed..self.analyzed.len() {
                let lit = self.analyzed[i];
                debug_assert!(self.flags(lit).seen);
                self.flags_mut(lit).seen = false;
            }
            self.delay[stable].bumpreasons.interval += 1;
            self.analyzed.truncate(saved_analyzed);
        } else {
            crate::LOG!("bumping reasons up to depth {}", self.opts.bumpreasondepth);
            self.delay[stable].bumpreasons.interval /= 2;
        }
        crate::LOG!("delay internal {}", self.delay[stable].bumpreasons.interval);
        self.delay[stable].bumpreasons.limit = self.delay[stable].bumpreasons.interval;
    }

    /*------------------------------------------------------------------*/

    pub fn clear_unit_analyzed_literals(&mut self) {
        crate::LOG!("clearing {} unit analyzed literals", self.unit_analyzed.len());
        // 'mem::take' the vec (zero alloc, capacity retained on
        // put-back) instead of cloning: the loop only clears flags
        // and pushes nothing onto 'unit_analyzed'.
        let mut unit_analyzed = std::mem::take(&mut self.unit_analyzed);
        for &lit in &unit_analyzed {
            debug_assert!(self.flags(lit).seen);
            debug_assert!(self.var(lit).level == 0);
            self.flags_mut(lit).seen = false;
            let f = self.flags(lit);
            debug_assert!(!f.keep);
            debug_assert!(!f.poison);
            debug_assert!(!f.removable);
        }
        unit_analyzed.clear();
        self.unit_analyzed = unit_analyzed;
    }

    pub fn clear_analyzed_literals(&mut self) {
        crate::LOG!("clearing {} analyzed literals", self.analyzed.len());
        // 'mem::take' instead of cloning (see above): the loop only
        // clears flags and pushes nothing onto 'analyzed'.
        let mut analyzed = std::mem::take(&mut self.analyzed);
        for &lit in &analyzed {
            let idx = self.vidx(lit) as usize;
            debug_assert!(idx < self.ftab.len());
            // SAFETY: 'vidx' guarantees 'idx <= max_var' and 'ftab' is
            // kept sized past 'max_var'.
            debug_assert!(unsafe { self.ftab.get_unchecked(idx) }.seen);
            let f = unsafe { self.ftab.get_unchecked_mut(idx) };
            f.seen = false;
            debug_assert!(!f.keep);
            debug_assert!(!f.poison);
            debug_assert!(!f.removable);
        }
        analyzed.clear();
        self.analyzed = analyzed;
    }

    pub fn clear_analyzed_levels(&mut self) {
        crate::LOG!("clearing {} analyzed levels", self.levels.len());
        // 'mem::take' instead of cloning (see above): the loop only
        // resets control frames and pushes nothing onto 'levels'.
        let mut levels = std::mem::take(&mut self.levels);
        for &l in &levels {
            if let Some(frame) = self.control.get_mut(l as usize) {
                frame.reset();
            }
        }
        levels.clear();
        self.levels = levels;
    }

    /*------------------------------------------------------------------*/

    // Generate new driving clause and compute jump level.
    pub fn new_driving_clause(&mut self, glue: i32, jump: &mut i32, driving_level: &mut i32) -> *mut Clause {
        let size = self.clause.len();
        let res: *mut Clause;

        if size == 0 {
            *jump = 0;
            res = std::ptr::null_mut();
        } else if size == 1 {
            self.iterating = true;
            *jump = 0;
            res = std::ptr::null_mut();
        } else {
            debug_assert!(size > 1);

            // We have to get the last assigned literals into the watch
            // position.  Sorting all literals with respect to reverse
            // assignment order is overkill but seems to get slightly faster
            // run-time.  For 'minimize' we sort the literals too
            // heuristically along the trail order (so in the opposite
            // order) with the hope to hit the recursion limit less
            // frequently.  Thus sorting effort is doubled here.
            //
            // Reuse the 'sort_pairs' scratch buffer (see
            // 'bump_variables'): ranks are snapshotted from
            // 'self.clause'/'vtab' into the taken-out pairs, sorted
            // detached from 'self', written back to 'self.clause',
            // and the cleared buffer is restored (capacity retained).
            let mut pairs = std::mem::take(&mut self.sort_pairs);
            pairs.clear();
            for &lit in &self.clause {
                let v = self.var(lit);
                let rank = !(((v.level as u64) << 32) | (v.trail as u64));
                pairs.push((rank, lit));
            }
            crate::radix::msort_pairs(self.opts.radixsortlim as usize, &mut pairs);
            for (i, &(_, l)) in pairs.iter().enumerate() {
                self.clause[i] = l;
            }
            pairs.clear();
            self.sort_pairs = pairs;

            *jump = self.var(self.clause[1]).level;
            *driving_level = self.var(self.clause[0]).level;
            res = self.new_learned_redundant_clause(glue);
            unsafe { (*res).used = MAX_USED };
        }

        crate::LOG!("jump level {}", jump);

        res
    }

    /*------------------------------------------------------------------*/

    // determine the OTFS level for OTFS. Unlike the find_conflict_level, we
    // do not have to fix the clause
    pub fn otfs_find_backtrack_level(&mut self, forced: &mut i32) -> i32 {
        debug_assert!(self.opts.otfs != 0 || self.external_prop);
        let mut res = 0;

        // SAFETY: 'conflict' is a live conflict clause.  The loop only
        // reads variable levels, so the conflict cannot be shrunk here.
        let conflict = unsafe { ClauseRef::from_raw(self.conflict) };
        for lit in conflict.lits_iter() {
            let tmp = self.var(lit).level;
            if tmp == self.level {
                *forced = lit;
            } else if tmp > res {
                res = tmp;
                crate::LOG!("bt level is now {} due to {}", res, lit);
            }
        }
        res
    }

    /*------------------------------------------------------------------*/

    // If chronological backtracking is enabled we need to find the actual
    // conflict level and then potentially can also reuse the conflict
    // clause as driving clause instead of deriving a redundant new driving
    // clause (forcing 'forced') if the number 'count' of literals in
    // conflict assigned at the conflict level is exactly one.
    pub fn find_conflict_level(&mut self, forced: &mut i32) -> i32 {
        let conflict = self.conflict;
        debug_assert!(!conflict.is_null());

        let mut res = 0;
        let mut count = 0;

        *forced = 0;

        // SAFETY: 'conflict' is a live conflict clause.  This counting
        // loop only reads levels; the literal reordering below (which
        // mutates the conflict in place) starts only after it ends, and
        // re-reads the literals through its own raw pointer.
        let conflict_ref = unsafe { ClauseRef::from_raw(conflict) };
        for lit in conflict_ref.lits_iter() {
            let tmp = self.var(lit).level;
            if tmp > res {
                res = tmp;
                *forced = lit;
                count = 1;
            } else if tmp == res {
                count += 1;
                if res == self.level && count > 1 {
                    break;
                }
            }
        }

        crate::LOG!(conflict, "{} literals on actual conflict level {}", count, res);

        let size = conflict_ref.size() as usize;
        let lits: *mut i32 = unsafe { (*conflict).lits_mut().as_mut_ptr() };

        // Move the two highest level literals to the front.
        //
        for i in 0..2usize {
            let lit = conflict_ref.lit(i);
            debug_assert!(self.val(lit) < 0);
            let mut highest_position = i;
            let mut highest_literal = lit;
            let mut highest_level = self.var(highest_literal).level;

            let mut j = i + 1;
            while j < size {
                let other = conflict_ref.lit(j);
                let tmp = self.var(other).level;
                if highest_level >= tmp {
                    j += 1;
                    continue;
                }
                highest_literal = other;
                highest_position = j;
                highest_level = tmp;
                if highest_level == res {
                    break;
                }
                j += 1;
            }

            // No unwatched higher assignment level literal.
            //
            if highest_position == i {
                continue;
            }

            if highest_position > 1 {
                crate::LOG!(conflict, "unwatch {} in", lit);
                let ws = self.watches(lit);
                remove_watch(ws, conflict);
            }

            unsafe {
                *lits.add(highest_position) = lit;
                *lits.add(i) = highest_literal;
            }

            if highest_position > 1 {
                let blit = conflict_ref.lit(1 - i);
                self.watch_literal(highest_literal, blit, conflict);
            }
        }

        // Only if the number of highest level literals in the conflict is
        // one then we can reuse the conflict clause as driving clause for
        // 'forced'.
        //
        if count != 1 {
            *forced = 0;
        }

        res
    }

    /*------------------------------------------------------------------*/

    // Smaller level and trail.  Comparing literals on their level is
    // necessary for chronological backtracking, since trail order might in
    // this case not respect level order ('score_smaller' in C++ is defined
    // in 'score.hpp').
    fn score_smaller(&self, a: i32, b: i32) -> bool {
        let s = self.score(a);
        let t = self.score(b);
        if s < t {
            return true;
        }
        if s > t {
            return false;
        }
        // Upstream tie-break ('score_smaller::operator()' in
        // legacy/src/internal.hpp): 'return a > b' on equal scores.
        // This previously read 'a < b' here, diverging from upstream
        // (and from 'score.rs' / 'restart.rs'); fixed to match.
        a > b
    }

    pub fn determine_actual_backtrack_level(&mut self, jump: i32) -> i32 {
        let mut res: i32;

        debug_assert!(self.level > jump);

        if self.opts.chrono == 0 {
            res = jump;
            crate::LOG!("chronological backtracking disabled using jump level {}", res);
        } else if self.opts.chronoalways != 0 {
            self.stats.conflicts_chrono += 1;
            res = self.level - 1;
            crate::LOG!("forced chronological backtracking to level {}", res);
        } else if jump >= self.level - 1 {
            res = jump;
            crate::LOG!("jump level identical to chronological backtrack level {}", res);
        } else if (jump as usize) < self.assumptions.len() {
            res = jump;
            crate::LOG!(
                "using jump level {} since it is lower than assumption level {}",
                res,
                self.assumptions.len()
            );
        } else if self.level - jump > self.opts.chronolevelim {
            self.stats.conflicts_chrono += 1;
            res = self.level - 1;
            crate::LOG!(
                "back-jumping over {} > {} levels prohibited thus backtracking chronologically to level {}",
                self.level - jump,
                self.opts.chronolevelim,
                res
            );
        } else if self.opts.chronoreusetrail != 0 {
            let mut best_idx: i32 = 0;
            let mut best_pos: i32 = 0;

            let start = self.control[(jump + 1) as usize].trail as usize;
            let mut i = start;
            if self.use_scores() {
                while i < self.trail.len() {
                    let idx = self.trail[i].abs();
                    if best_idx != 0 && !self.score_smaller(best_idx, idx) {
                        i += 1;
                        continue;
                    }
                    best_idx = idx;
                    best_pos = i as i32;
                    i += 1;
                }
                crate::LOG!("best variable score {}", self.score(best_idx));
            } else {
                while i < self.trail.len() {
                    let idx = self.trail[i].abs();
                    if best_idx != 0 && self.bumped(best_idx) >= self.bumped(idx) {
                        i += 1;
                        continue;
                    }
                    best_idx = idx;
                    best_pos = i as i32;
                    i += 1;
                }
                crate::LOG!("best variable bumped {}", self.bumped(best_idx));
            }
            debug_assert!(best_idx != 0);
            crate::LOG!("best variable {} at trail position {}", best_idx, best_pos);

            // Now find the frame and decision level in the control stack of
            // that best variable index.  Note that, as in 'reuse_trail',
            // the frame 'control[i]' for decision level 'i' contains the
            // trail before that decision level, i.e., the decision
            // 'control[i].decision' sits at 'control[i].trail' in the trail
            // and we thus have to check the level of the control frame one
            // higher than at the result level.
            //
            res = jump;
            while res < self.level - 1
                && self.control[(res + 1) as usize].trail <= best_pos
            {
                res += 1;
            }

            if res == jump {
                crate::LOG!("default non-chronological back-jumping to level {}", res);
            } else {
                self.stats.conflicts_chrono += 1;
                crate::LOG!("chronological backtracking to level {} to reuse trail", res);
            }
        } else {
            res = jump;
            crate::LOG!("non-chronological back-jumping to level {}", res);
        }

        res
    }

    /*------------------------------------------------------------------*/

    pub fn eagerly_subsume_recently_learned_clauses(&mut self, c: *mut Clause) {
        debug_assert!(self.opts.eagersubsume != 0);
        crate::LOG!(c, "trying eager subsumption with");
        self.mark_clause_literals(c);
        // SAFETY: 'c' is a live clause and stays alive until the
        // 'unmark_clause_literals' below.
        let c_ref = unsafe { ClauseRef::from_raw(c) };
        let c_size = c_ref.size();
        let lim = self.stats.eager_subsumptions + self.opts.eagersubsumelim as i64;
        let mut i = self.clauses.len();
        loop {
            if i == 0 {
                break;
            }
            let tried = self.stats.eager_subsumptions;
            self.stats.eager_subsumptions += 1;
            if tried > lim {
                break;
            }
            i -= 1;
            // SAFETY: 'i' was just decremented from a value '< clauses.len ()'
            // (the loop breaks at zero), and 'clauses' is not modified here.
            let d = unsafe { *self.clauses.get_unchecked(i) };
            if c == d {
                continue;
            }
            // SAFETY: 'd' is a live clause of 'self.clauses'.
            let d_ref = unsafe { ClauseRef::from_raw(d) };
            if d_ref.garbage() {
                continue;
            }
            if !d_ref.redundant() {
                continue;
            }
            // The inner loop only reads marks; 'mark_garbage(d)'
            // below runs only after it has finished (it does not
            // shrink literal lists in any case).
            let mut needed = c_size;
            for lit in d_ref.lits_iter() {
                let idx = lit.unsigned_abs() as usize;
                debug_assert!(idx < self.marks.len());
                // SAFETY: 'idx <= max_var' and 'marks' is kept sized past
                // 'max_var'.  'marked_lit (lit) > 0' is equivalent to
                // 'marks[idx] * lit > 0' (for either sign of 'lit'), but
                // avoids the per-literal sign fixup; the signed marks
                // here are the ones set by 'mark_lit' for 'c'.
                let mark = unsafe { *self.marks.get_unchecked(idx) } as i32;
                if mark * lit <= 0 {
                    continue;
                }
                needed -= 1;
                if needed == 0 {
                    break;
                }
            }
            if needed != 0 {
                continue;
            }
            crate::LOG!(d, "eager subsumed");
            self.stats.eager_subsumed += 1;
            self.stats.subsumed += 1;
            self.mark_garbage(d);
        }
        self.unmark_clause_literals(c);
    }

    /*------------------------------------------------------------------*/

    pub fn on_the_fly_strengthen(&mut self, new_conflict: *mut Clause, uip: i32) -> *mut Clause {
        debug_assert!(!new_conflict.is_null());
        // SAFETY: 'new_conflict' is a live clause; the header is only
        // read here (the shrinking happens in 'otfs_strengthen_clause').
        let conflict_ref = unsafe { ClauseRef::from_raw(new_conflict) };
        debug_assert!(conflict_ref.size() > 2);
        crate::LOG!(new_conflict, "applying OTFS on lit {}", uip);
        let mut sorted: Vec<i32> = Vec::with_capacity(conflict_ref.size() as usize);
        self.stats.otfs_strengthened += 1;

        let lits: *mut i32 = unsafe { (*new_conflict).lits_mut().as_mut_ptr() };

        debug_assert!(conflict_ref.lit(0) == uip || conflict_ref.lit(1) == uip);
        let other_init = conflict_ref.lit(0) ^ conflict_ref.lit(1) ^ uip;

        debug_assert!(self.mini_chain.is_empty());

        let old_size = conflict_ref.size() as usize;
        let mut new_size: usize = 0;
        let mut best: i32 = 0;
        let mut second_best: i32 = 0;
        for i in 0..old_size {
            let other = conflict_ref.lit(i);
            sorted.push(other);
            if self.var(other).level != 0 {
                unsafe { *lits.add(new_size) = other };
                new_size += 1;
            }
            if other == uip {
                continue;
            }
            if best == 0 || self.var(other).level > self.var(best).level {
                second_best = best;
                best = other;
            } else if second_best == 0 || self.var(other).level > self.var(second_best).level {
                second_best = other;
            }
        }

        crate::LOG!(new_conflict, "removing all units in");

        debug_assert!(conflict_ref.lit(0) == uip || conflict_ref.lit(1) == uip);
        // Kept in release: the next statement decrements `new_size`, so a
        // violated invariant would wrap and turn the following
        // `lits.add(1)` and `conflict_ref.lit(new_size)` into out-of-bounds
        // accesses (`Clause::lit` only has a debug assertion of its own).
        assert!(new_size >= 2);
        let mut other = conflict_ref.lit(0) ^ conflict_ref.lit(1) ^ uip;
        unsafe { *lits = other };
        new_size -= 1;
        let last = conflict_ref.lit(new_size);
        unsafe { *lits.add(1) = last };
        crate::LOG!(new_conflict, "putting uip at pos 1");

        if conflict_ref.lit(0) != best {
            let repl = conflict_ref.lit(0);
            other = best;
            unsafe { *lits = best };
            let mut i = 1usize;
            while i < new_size {
                if conflict_ref.lit(i) != best {
                    i += 1;
                    continue;
                }
                unsafe { *lits.add(i) = repl };
                break;
            }
        }
        if conflict_ref.lit(1) != second_best {
            let repl = conflict_ref.lit(1);
            unsafe { *lits.add(1) = second_best };
            let mut i = 2usize;
            while i < new_size {
                if conflict_ref.lit(i) != second_best {
                    i += 1;
                    continue;
                }
                unsafe { *lits.add(i) = repl };
                break;
            }
        }
        crate::LOG!(new_conflict, "fix watch invariant");

        if other_init != other {
            let ws = self.watches(other_init);
            remove_watch(ws, new_conflict);
        }
        let ws = self.watches(uip);
        remove_watch(ws, new_conflict);

        if self.lrat {
            debug_assert!(
                *self.lrat_chain.last().expect("lrat_chain empty") == conflict_ref.id()
            );
            let unit_chain = std::mem::take(&mut self.unit_chain);
            for id in unit_chain {
                self.mini_chain.push(id);
            }
            let lrat_chain = std::mem::take(&mut self.lrat_chain);
            for &id in lrat_chain.iter().rev() {
                self.mini_chain.push(id);
            }
            self.clear_unit_analyzed_literals();
        }
        debug_assert!(self.unit_analyzed.is_empty());

        // sort the clause
        {
            let mut highest_pos = 0usize;
            let mut highest_level = 0;
            let mut i = 1usize;
            while i < new_size {
                let o = conflict_ref.lit(i);
                debug_assert!(self.val(o) < 0);
                let level = self.var(o).level;
                debug_assert!(level != 0);
                crate::LOG!("checking {}", o);
                if level <= highest_level {
                    i += 1;
                    continue;
                }
                highest_pos = i;
                highest_level = level;
                i += 1;
            }
            crate::LOG!("highest lit is {}", conflict_ref.lit(highest_pos));
            if highest_pos != 1 {
                unsafe { std::ptr::swap(lits.add(1), lits.add(highest_pos)) };
            }
            crate::LOG!(
                "removing {} literals",
                conflict_ref.size() - new_size as i32
            );

            if new_size == 1 {
                crate::LOG!(new_conflict, "new size = 1, so interrupting");
                debug_assert!(self.opts.exteagerreasons == 0);
                return std::ptr::null_mut();
            } else {
                self.otfs_strengthen_clause(new_conflict, uip, new_size as i32, &sorted);
                debug_assert!(new_size as i32 == conflict_ref.size());
            }
        }

        let blit = conflict_ref.lit(1);
        if other_init != other {
            self.watch_literal(other, blit, new_conflict);
        } else {
            let ws = self.watches(other);
            update_watch_size(ws, blit, new_conflict);
        }
        let l1 = conflict_ref.lit(1);
        self.watch_literal(l1, other, new_conflict);

        crate::LOG!(new_conflict, "strengthened clause by OTFS");

        new_conflict
    }

    /*------------------------------------------------------------------*/

    pub fn otfs_subsume_clause(&mut self, subsuming: *mut Clause, subsumed: *mut Clause) {
        self.stats.subsumed += 1;
        // SAFETY: both pointers are live clauses.
        let subsuming_ref = unsafe { ClauseRef::from_raw(subsuming) };
        let subsumed_ref = unsafe { ClauseRef::from_raw(subsumed) };
        debug_assert!(subsuming_ref.size() <= subsumed_ref.size());
        crate::LOG!(subsumed, "subsumed");
        let (subsumed_redundant, subsuming_redundant) =
            (subsumed_ref.redundant(), subsuming_ref.redundant());
        if subsumed_redundant {
            self.stats.subsumed_redundant += 1;
        } else {
            self.stats.subsumed_irredundant += 1;
        }
        if subsumed_redundant || !subsuming_redundant {
            self.mark_garbage(subsumed);
            return;
        }
        // TODO(post-3.1.0): upstream factors this into 'make_irredundant'
        // ('clause.rs', not yet ported) and -- unlike 'subsume_clause' in
        // 'subsume.cpp' -- no longer calls 'mark_garbage (subsumed)' in this
        // branch.  The inline logic below is the pre-3.1 code; keep the
        // 'mark_garbage' until 'make_irredundant' exists in 'clause.rs'.
        crate::LOG!("turning redundant subsuming clause into irredundant clause");
        // SAFETY: 'subsuming' is a live clause exclusively accessed here.
        unsafe { (*subsuming).set_redundant(false) };
        if self.proof != 0 {
            let proof = self.proof as *mut crate::proof::Proof;
            let id = subsuming_ref.id();
            unsafe { (*proof).strengthen(id) };
        }
        self.mark_garbage(subsumed);
        self.stats.clauses_now_irr += 1;
        self.stats.clauses_irredundant += 1;
        self.stats.irredundant_literals += subsuming_ref.size() as i64;
        debug_assert!(self.stats.clauses_now_red > 0);
        self.stats.clauses_now_red -= 1;
        debug_assert!(self.stats.clauses_redundant > 0);
        self.stats.clauses_redundant -= 1;
        // ... and keep 'stats.clauses'.
    }

    /*------------------------------------------------------------------*/

    // Candidate clause 'c' is strengthened by removing 'lit' and units.
    //
    pub fn otfs_strengthen_clause(&mut self, c: *mut Clause, lit: i32, new_size: i32, old: &Vec<i32>) {
        self.stats.strengthened += 1;
        // SAFETY: 'c' is a live clause; 'size' is re-read after the
        // header update below.
        let c_ref = unsafe { ClauseRef::from_raw(c) };
        debug_assert!(c_ref.size() > 2);
        self.shrink_clause(c, new_size);
        if self.proof != 0 {
            let proof = self.proof as *mut crate::proof::Proof;
            let chain = self.mini_chain.clone();
            unsafe { (*proof).otfs_strengthen_clause(c, old, &chain) };
        }
        if !c_ref.redundant() {
            self.mark_removed(lit);
        }
        self.mini_chain.clear();
        // SAFETY: 'c' is a live clause exclusively accessed here.
        unsafe { (*c).used = MAX_USED };
        crate::LOG!(c, "strengthened");
        if self.external != 0 {
            // TODO: external->check_shrunken_clause (c);
        }
        if c_ref.binary() {
            self.new_binary_since_dedup = true;
        }
    }

    /*------------------------------------------------------------------*/

    // If the average number of decisions per conflict (analysis actually so
    // not taking OTFS conflicts into account) is high we do not bump
    // reasons. This is the function which updates the exponential moving
    // decision rate average.
    pub fn update_decision_rate_average(&mut self) {
        let current = self.stats.decisions;
        let decisions = current - self.saved_decisions;
        self.averages.current.decisions.update(decisions as f64);
        self.saved_decisions = current;
    }

    pub fn fix_trail_levels(&mut self) {
        debug_assert!(self.out_of_order_level != -1);
        if self.out_of_order_level > self.level || self.opts.elevate != 3 {
            self.out_of_order_level = -1;
            self.out_of_order_trail = -1;
            return;
        }
        crate::LOG!("fixing all trail levels before backtracking");
        let trix = self.control[self.out_of_order_level as usize].trail as usize;
        debug_assert!(trix <= self.trail.len());
        let mut i = trix;
        while i < self.trail.len() {
            let lit = self.trail[i];
            i += 1;
            let reason = self.var(lit).reason;
            if reason.is_unit() || reason.is_external() {
                continue;
            }

            let mut res = 0;

            if let Some(reason) = reason.clause() {
                // SAFETY: 'reason' is a live reason clause.  This inner loop
                // only reads levels; 'learn_unit_clause' /
                // 'mark_garbage(reason)' below run after it finishes.
                let reason_ref = unsafe { ClauseRef::from_raw(reason.as_ptr()) };
                for other in reason_ref.lits_iter() {
                    if other == lit {
                        continue;
                    }
                    debug_assert!(self.val(other) != 0);
                    let tmp = self.var(other).level;
                    if tmp > res {
                        res = tmp;
                    }
                }
            }
            let old_level = self.var(lit).level;
            if old_level != res {
                crate::LOG!(
                    reason.as_ptr(),
                    "update level of {} from {} to {} with",
                    lit,
                    old_level,
                    res
                );
            }

            self.var_mut(lit).level = res;
            if res == 0 {
                if self.lrat {
                    let tmp = std::mem::take(&mut self.lrat_chain);
                    if let Some(reason) = reason.clause() {
                        self.build_chain_for_units(lit, reason.as_ptr(), false);
                    }
                    self.learn_unit_clause(lit);
                    self.lrat_chain = tmp;
                } else {
                    self.learn_unit_clause(lit);
                }
                if let Some(reason) = reason.clause() {
                    self.mark_garbage(reason.as_ptr());
                }
                self.var_mut(lit).reason = Reason::UNIT;
            }
        }
        self.out_of_order_level = -1;
        self.out_of_order_trail = -1;
    }

    /*------------------------------------------------------------------*/

    // This is the main conflict analysis routine.  It assumes that a
    // conflict was found.  Then we derive the 1st UIP clause, optionally
    // minimize it, add it as learned clause, and then uses the clause for
    // conflict directed back-jumping and flipping the 1st UIP literal.  In
    // combination with chronological backtracking (see discussion above)
    // the algorithm becomes slightly more involved.
    pub fn analyze(&mut self) {
        // START (analyze): time profiling is not ported yet.

        debug_assert!(!self.conflict.is_null());
        debug_assert!(self.lrat_chain.is_empty());
        debug_assert!(self.unit_chain.is_empty());
        debug_assert!(self.unit_analyzed.is_empty());
        debug_assert!(self.clause.is_empty());

        // First update moving averages of trail height at conflict.
        //
        self.averages.current.trail.fast.update(self.num_assigned as f64);
        self.averages.current.trail.slow.update(self.num_assigned as f64);
        self.update_decision_rate_average();

        /*----------------------------------------------------------------*/

        if self.external_prop && !self.external_prop_is_lazy && self.opts.exteagerreasons != 0 {
            self.explain_external_propagations();
        }

        let mut forced: i32 = 0;

        let mut conflict_level = self.find_conflict_level(&mut forced);

        if self.control[conflict_level as usize].trail <= self.out_of_order_trail {
            self.fix_trail_levels();
            conflict_level = self.find_conflict_level(&mut forced);
        }

        // In principle we can perform conflict analysis as in
        // non-chronological backtracking except if there is only one
        // literal with the maximum assignment level in the clause.  Then
        // standard conflict analysis is unnecessary and we can use the
        // conflict as a driving clause.  In the pseudo code of the SAT'18
        // paper on chronological backtracking this corresponds to the
        // situation handled in line 4-6 in Alg. 1, except that the pseudo
        // code in the paper only backtracks while we eagerly assign the
        // single literal on the highest decision level.

        if forced != 0 {
            debug_assert!(forced != 0);
            debug_assert!(conflict_level > 0);
            crate::LOG!("single highest level literal {}", forced);

            // The pseudo code in the SAT'18 paper actually backtracks to
            // the 'second highest decision' level, while their code
            // backtracks to 'conflict_level-1', which is more in the spirit
            // of chronological backtracking anyhow and thus we also do the
            // latter.
            //
            let conflict = self.conflict;
            self.backtrack(conflict_level - 1);

            // if we are on decision level 0 search assign will learn unit
            // so we need a valid chain here (of course if we are not on
            // decision level 0 this will not result in a valid chain).
            // we can just use build_chain_for_units in propagate
            //
            self.build_chain_for_units(forced, conflict, false);

            crate::LOG!("forcing {}", forced);
            self.search_assign_driving(forced, conflict);

            self.conflict = std::ptr::null_mut();
            if self.opts.chrono == 0 {
                self.did_external_prop = true;
            }
            // STOP (analyze): time profiling is not ported yet.
            return;
        }

        // Backtracking to the conflict level is in the pseudo code in the
        // SAT'18 chronological backtracking paper, but not in their actual
        // implementation.  In principle we do not need to backtrack here.
        // However, as a side effect of backtracking to the conflict level
        // we set 'level' to the conflict level which then allows us to
        // reuse the old 'analyze' code as is.  The alternative (which we
        // also tried but then abandoned) is to use 'conflict_level' instead
        // of 'level' in the analysis, which however requires to pass it to
        // the 'analyze_reason' and 'analyze_literal' functions.
        //
        self.backtrack(conflict_level);

        // Actual conflict on root level, thus formula unsatisfiable.
        //
        if self.level == 0 {
            self.learn_empty_clause();
            if self.external != 0 {
                // TODO: external->export_learned_empty_clause ();
            }
            // STOP (analyze): time profiling is not ported yet.
            return;
        }

        /*----------------------------------------------------------------*/

        // First derive the 1st UIP clause by going over literals assigned
        // on the current decision level.  Literals in the conflict are
        // marked as 'seen' as well as all literals in reason clauses of
        // already 'seen' literals on the current decision level.  Thus the
        // outer loop starts with the conflict clause as 'reason' and then
        // uses the 'reason' of the next seen literal on the trail assigned
        // on the current decision level.  During this process maintain the
        // number 'open' of seen literals on the current decision level with
        // not yet processed 'reason'.  As soon 'open' drops to one, we have
        // found the first unique implication point.  This is sound because
        // the topological order in which literals are processed follows the
        // assignment order and a more complex algorithm to find
        // articulation points is not necessary.
        //
        let mut reason: *mut Clause = self.conflict;
        crate::LOG!(reason, "analyzing conflict");

        debug_assert!(self.clause.is_empty());
        debug_assert!(self.lrat_chain.is_empty());

        let mut i: usize = self.trail.len(); // Start at end-of-trail.
        let mut open: i32 = 0; // Seen but not processed on this level.
        let mut uip: i32 = 0; // The first UIP literal.
        let mut resolvent_size: i32 = 0; // without the uip
        let mut antecedent_size: i32; // with the uip and without unit literals
        let mut conflict_size: i32 = 0; // without the uip and without unit literals
        let mut resolved: i32 = 0; // number of resolution (0 = clause in CNF)
        let otfs = self.opts.otfs != 0;

        loop {
            antecedent_size = 1; // for uip
            self.analyze_reason(uip, reason, &mut open, &mut resolvent_size, &mut antecedent_size);
            if resolved == 0 {
                conflict_size = antecedent_size - 1;
            }
            crate::LOG!("conflict size {} after {}", conflict_size, resolved);
            debug_assert!(resolvent_size == open + self.clause.len() as i32);

            if otfs
                && resolved > 0
                && antecedent_size > 2
                && resolvent_size < antecedent_size
            {
                debug_assert!(reason != self.conflict);
                // Only the first two literals are needed, and only
                // before 'on_the_fly_strengthen' below -- which DOES
                // shrink/reorder this very clause.  Snapshot those
                // two values into a scalar first (the exact
                // pre-call-copy semantics the old clone provided for
                // the only later use, 'other'); no pointer into the
                // clause is held across the call.
                // SAFETY: 'reason' is a live reason clause; only its
                // first two literals are read before it is strengthened.
                let reason_ref = unsafe { ClauseRef::from_raw(reason) };
                let (first, second) = (reason_ref.lit(0), reason_ref.lit(1));
                let other = first ^ second ^ uip;
                debug_assert!(other != uip);
                reason = self.on_the_fly_strengthen(reason, uip);
                if self.opts.bump != 0 {
                    self.bump_variables();
                }

                debug_assert!(conflict_size != 0);
                if reason.is_null() {
                    uip = -other;
                    debug_assert!(open == 1);
                    crate::LOG!("clause is actually unit {}, stopping", -uip);
                    let mut mini_chain = std::mem::take(&mut self.mini_chain);
                    mini_chain.reverse();
                    for id in mini_chain {
                        self.lrat_chain.push(id);
                    }
                    self.clear_analyzed_levels();
                    debug_assert!(self.opts.exteagerreasons == 0);
                    self.clause.clear();
                    break;
                }
                if resolved == 1 && resolvent_size < conflict_size {
                    // here both clauses are part of the CNF, so one subsumes
                    // the other
                    let old_conflict = self.conflict;
                    self.otfs_subsume_clause(reason, old_conflict);
                    crate::LOG!(reason, "changing conflict to");
                    conflict_size -= 1;
                    // SAFETY: 'reason' is a live clause (checked non-null above).
                    debug_assert!(conflict_size == unsafe { ClauseRef::from_raw(reason) }.size());
                    self.stats.otfs_subsumed += 1;
                    self.stats.subsumed += 1;
                }

                crate::LOG!(reason, "changing conflict to");
                self.conflict = reason;
                if open == 1 {
                    let mut forced: i32 = 0;
                    let conflict_level = self.otfs_find_backtrack_level(&mut forced);
                    let new_level = self.determine_actual_backtrack_level(conflict_level);
                    self.averages.current.level.update(new_level as f64);
                    self.backtrack(new_level);

                    crate::LOG!("forcing {}", forced);
                    self.search_assign_driving(forced, reason);

                    // Clean up.
                    //
                    self.conflict = std::ptr::null_mut();
                    self.clear_analyzed_literals();
                    self.clear_analyzed_levels();
                    self.clause.clear();
                    // STOP (analyze): time profiling is not ported yet.
                    return;
                }

                self.stats.conflicts += 1;

                self.clear_analyzed_literals();
                self.clear_analyzed_levels();
                self.clause.clear();
                resolvent_size = 0;
                antecedent_size = 1;
                resolved = 0;
                open = 0;
                self.analyze_reason(0, reason, &mut open, &mut resolvent_size, &mut antecedent_size);
                conflict_size = antecedent_size - 1;
                debug_assert!(open > 1);
            }

            resolved += 1;

            uip = 0;
            while uip == 0 {
                if i == 0 {
                    if self.lazy_external_up_out_of_order_clause(&mut uip) {
                        return;
                    } else if self.unsat {
                        return;
                    } else if uip != 0 {
                        open = 1;
                        break;
                    } else {
                        self.stats.conflicts += 1;
                        reason = self.conflict;
                        crate::LOG!(reason, "restarting the analysis on the new conflict");
                        resolvent_size = 0;
                        antecedent_size = 1;
                        resolved = 0;
                        open = 0;
                        self.analyze_reason(
                            0,
                            reason,
                            &mut open,
                            &mut resolvent_size,
                            &mut antecedent_size,
                        );
                        conflict_size = antecedent_size - 1;
                        debug_assert!(open > 1);
                        i = self.trail.len();
                    }
                }
                debug_assert!(i > 0);
                i -= 1;
                // SAFETY: 'i' starts at 'trail.len ()' and is only
                // decremented here after this check (the restart above
                // re-sets it to 'trail.len ()'), so 'i < trail.len ()'.
                let lit = unsafe { *self.trail.get_unchecked(i) };
                let idx = self.vidx(lit) as usize;
                debug_assert!(idx < self.ftab.len());
                debug_assert!(idx < self.vtab.len());
                // SAFETY: 'vidx' guarantees 'idx <= max_var' and the tables
                // are kept sized past 'max_var'.  One index derivation is
                // shared by the flag and level reads.
                if !unsafe { self.ftab.get_unchecked(idx) }.seen {
                    continue;
                }
                if unsafe { self.vtab.get_unchecked(idx) }.level == self.level {
                    uip = lit;
                }
            }
            open -= 1;
            if open == 0 {
                break;
            }
            let uip_reason = self.var(uip).reason;
            reason = if uip_reason.is_external() {
                debug_assert!(self.opts.exteagerreasons == 0);
                let r = self.learn_external_reason_clause(-uip, 0, true);
                self.var_mut(uip).reason = Reason::from_ptr(r);
                r
            } else {
                uip_reason.as_ptr()
            };
            debug_assert!(!self.var(uip).reason.is_external());
            crate::LOG!(reason, "analyzing {} reason", uip);
            debug_assert!(resolvent_size != 0);
            resolvent_size -= 1;
        }
        crate::LOG!("first UIP {}", uip);
        self.clause.push(-uip);

        // Update glue and learned (1st UIP literals) statistics.
        //
        let mut size = self.clause.len() as i32;
        let mut glue = self.levels.len() as i32 - 1;
        // Optionally discount assumption levels from the glue
        // ('opts.glueassumptions': 0=none, 1=one for all assumptions,
        // 2=all; default 2, i.e. this adjustment is inactive by
        // default).
        let last_assumption_level =
            self.assumptions.len() + (!self.constraint.is_empty()) as usize;
        if last_assumption_level > 0 && self.opts.glueassumptions < 2 && size > 1 {
            debug_assert!(glue > 0);
            let old_glue = glue;
            for &l in &self.levels {
                if l > 0 && (l as usize) <= last_assumption_level {
                    glue -= 1;
                }
            }
            if old_glue > glue {
                if self.opts.glueassumptions != 0 {
                    glue += 1;
                }
                if glue < 1 {
                    glue = 1;
                }
            }
        }
        crate::LOG!(self.clause, "1st UIP size {} and glue {} clause", size, glue);
        self.averages.current.glue.fast.update(glue as f64);
        self.averages.current.glue.slow.update(glue as f64);
        self.stats.learned_literals += size as i64;
        self.stats.learned_clauses += 1;
        debug_assert!(glue < size);

        // up to this point lrat_chain contains the proof for current clause
        // in reversed order. in minimize and shrink the clause is changed
        // and therefore lrat_chain has to be extended. Unfortunately we
        // cannot create the chain directly during minimization (or
        // shrinking) but afterwards we can calculate it pretty easily and
        // even better the same algorithm works for both shrinking and
        // minimization.

        // Minimize the 1st UIP clause as pioneered by Niklas Soerensson in
        // MiniSAT and described in our joint SAT'09 paper.
        //
        if size > 1 {
            if self.opts.shrink != 0 {
                self.shrink_and_minimize_clause();
            } else if self.opts.minimize != 0 {
                self.minimize_clause();
            }

            size = self.clause.len() as i32;

            // Update decision heuristics.
            //
            if self.opts.bump != 0 {
                self.bump_also_all_reason_literals();
                self.bump_variables();
            }

            if self.external != 0 {
                // TODO: external->export_learned_large_clause (clause);
            }
        } else if self.external != 0 {
            // TODO: external->export_learned_unit_clause (-uip);
        }

        // Update actual size statistics.
        //
        if size == 1 {
            self.stats.learned_units += 1;
        }
        if size == 2 {
            self.stats.learned_binaries += 1;
        }
        self.averages.current.size.update(size as f64);

        // reverse lrat_chain. We could probably work with reversed
        // iterators (views) to be more efficient but we would have to
        // distinguish in proof
        //
        if self.lrat {
            crate::LOG!(self.unit_chain, "unit chain: ");
            let unit_chain = std::mem::take(&mut self.unit_chain);
            for id in unit_chain {
                self.lrat_chain.push(id);
            }
            self.lrat_chain.reverse();
        }

        // Determine back-jump level, learn driving clause, backtrack and
        // assign flipped 1st UIP literal.
        //
        let mut jump: i32 = 0;
        let mut driving: i32 = 0;
        let driving_clause = self.new_driving_clause(glue, &mut jump, &mut driving);
        self.averages.current.jump.update(jump as f64);

        let new_level = self.determine_actual_backtrack_level(jump);
        self.averages.current.level.update(new_level as f64);
        self.backtrack(new_level);

        // It should hold that (!level <=> size == 1)
        //                 and (!uip   <=> size == 0)
        // this means either we have already learned a clause => size >= 2
        // in this case we will not learn empty clause or unit here
        // or we haven't actually learned a clause in new_driving_clause
        // then lrat_chain is still valid and we will learn a unit or empty
        // clause
        //
        if uip != 0 {
            self.search_assign_driving(-uip, driving_clause);
        } else {
            self.learn_empty_clause();
        }

        if self.stable {
            self.reluctant.tick(); // Reluctant has its own 'conflict' counter.
        }

        // Clean up.
        //
        self.clear_analyzed_literals();
        self.clear_unit_analyzed_literals();
        self.clear_analyzed_levels();
        self.clause.clear();
        self.conflict = std::ptr::null_mut();

        self.lrat_chain.clear();
        // STOP (analyze): time profiling is not ported yet.

        if !driving_clause.is_null() && self.opts.eagersubsume != 0 {
            self.eagerly_subsume_recently_learned_clauses(driving_clause);
        }

        if self.lim.recompute_tier <= self.stats.conflicts {
            self.recompute_tier();
        }
    }

    /*------------------------------------------------------------------*/

    // In the special case where the external propagator is lazy, the same
    // invariants as OTFS break (but even more complicated). There are three
    // possible cases:
    //   - the clause becomes empty (unsat must be answered)
    //   - the clause is a unit (backtrack and set the clause)
    //   - the clause is a new conflict on lower level and we restart the
    //   - the clause is a fake conflict with only one decision level
    //   analysis
    //
    // TODO: we do not really need to keep the clause longer than the
    // conflict analysis.
    pub fn lazy_external_up_out_of_order_clause(&mut self, uip: &mut i32) -> bool {
        debug_assert!(self.opts.exteagerreasons == 0);
        debug_assert!(self.external_prop);
        crate::LOG!(self.clause, "out-of-order conflict");
        *uip = 0;
        let mut exiting = false;
        if self.clause.is_empty() {
            if self.lrat {
                crate::LOG!(self.unit_chain, "unit chain: ");
                let unit_chain = std::mem::take(&mut self.unit_chain);
                for id in unit_chain {
                    self.lrat_chain.push(id);
                }
                self.lrat_chain.reverse();
            }
            self.learn_empty_clause();
            if self.external != 0 {
                // TODO: external->export_learned_empty_clause ();
            }
            self.conflict = std::ptr::null_mut();
            exiting = true;
        } else if self.clause.len() == 1 {
            crate::LOG!("found out-of-order unit");
            *uip = -self.clause[0];
            debug_assert!(*uip != 0);
            let level = self.var(*uip).level;
            self.backtrack(level);
            debug_assert!(self.val(*uip) > 0);
            self.clause.clear();
        } else {
            let mut jump: i32 = 0;
            let mut driving: i32 = 0;
            let glue = self.clause.len() as i32 - 1;
            if self.lrat {
                crate::LOG!(self.unit_chain, "unit chain: ");
                let unit_chain = std::mem::take(&mut self.unit_chain);
                for id in unit_chain {
                    self.lrat_chain.push(id);
                }
                self.lrat_chain.reverse();
            }
            let new_conflict = self.new_driving_clause(glue, &mut jump, &mut driving);
            self.conflict = new_conflict;
            self.averages.current.level.update(jump as f64);
            self.backtrack(driving);

            if jump != driving {
                crate::LOG!(self.conflict, "fake conflict");
                let mut forced: i32 = 0;
                let conflict_level = self.otfs_find_backtrack_level(&mut forced);
                let new_level = self.determine_actual_backtrack_level(conflict_level);
                self.backtrack(new_level);

                crate::LOG!("forcing {}", forced);
                let conflict = self.conflict;
                self.search_assign_driving(forced, conflict);
                exiting = true;
            } else {
                crate::LOG!(self.conflict, "new conflict");
            }
        }
        // Clean up.
        //
        self.clear_analyzed_literals();
        self.clear_unit_analyzed_literals();
        self.clear_analyzed_levels();
        self.clause.clear();

        if exiting {
            self.conflict = std::ptr::null_mut();
            self.clear_unit_analyzed_literals();
            self.lrat_chain.clear();
            // STOP (analyze): time profiling is not ported yet.
        }
        exiting
    }

    /*------------------------------------------------------------------*/

    // We wait reporting a learned unit until propagation of that unit is
    // completed.  Otherwise the 'i' report gives the number of remaining
    // variables before propagating the unit (and hides the actual remaining
    // variables after propagating it).
    pub fn iterate(&mut self) {
        self.iterating = false;
        // Upstream 'report (type, verbose_level = 0)' default
        // (legacy/src/internal.hpp:1791), called as 'report ('i')'
        // in 'iterate' (legacy/src/analyze.cpp:1503).
        self.report('i', 0);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::internal::Vals;
    use crate::flags::Flags;
    use crate::var::Var;

    /// Minimal 'Internal' setup sufficient for 'otfs_strengthen_clause'
    /// (no assignments; flag tables sized for the literals used).
    fn new_internal(max_var: i32) -> Internal {
        let mut internal = Internal::default();
        let nvars = (max_var + 1) as usize;
        internal.max_var = max_var;
        internal.vals = Vals::new(nvars);
        internal.marks = vec![0i8; nvars];
        internal.ftab = vec![Flags::default(); nvars];
        internal.vtab = vec![Var::default(); nvars];
        internal.stats.vars_active = max_var as i64;
        internal.opts.quiet = 1;
        internal
    }

    fn redundant_clause(id: i64, glue: i32, literals: Vec<i32>) -> *mut Clause {
        Clause::new_alloc(id, true, glue, &literals)
    }

    #[test]
    fn test_otfs_strengthen_to_binary_sets_new_binary_since_dedup() {
        let mut internal = new_internal(3);
        // Default is 'true' (see 'Internal::default'); clear it so the
        // strengthening below is observably what sets it again.
        internal.new_binary_since_dedup = false;
        let c = redundant_clause(1, 2, vec![1, 2, 3]);
        internal.otfs_strengthen_clause(c, 3, 2, &vec![1, 2, 3]);
        assert_eq!(unsafe { ClauseRef::from_raw(c) }.size(), 2);
        assert!(internal.new_binary_since_dedup);
        unsafe { crate::clause::Clause::free_alloc(c) };
    }

    #[test]
    fn test_iterate_reports_learned_unit_at_verbose_level_zero() {
        // Upstream 'iterate' calls "report ('i')" with the default
        // verbose level 0 (legacy/src/analyze.cpp:1503 and the default
        // argument in legacy/src/internal.hpp:1791), so the 'i' line is
        // printed at default verbosity.  A level-2 call would be
        // suppressed unless '-v -v' is given and 'reported' would stay
        // false here (and no 'i' lines would ever appear, as happened
        // on php9/phpfunc9).
        let mut internal = new_internal(2);
        internal.opts.quiet = 0;
        internal.opts.report = 1;
        internal.opts.verbose = 0;
        internal.iterating = true;
        internal.iterate();
        assert!(!internal.iterating);
        assert!(internal.reported);
    }

    #[test]
    fn test_otfs_strengthen_above_binary_leaves_flag_clear() {
        let mut internal = new_internal(4);
        internal.new_binary_since_dedup = false;
        let c = redundant_clause(1, 3, vec![1, 2, 3, 4]);
        internal.otfs_strengthen_clause(c, 4, 3, &vec![1, 2, 3, 4]);
        assert_eq!(unsafe { ClauseRef::from_raw(c) }.size(), 3);
        assert!(!internal.new_binary_since_dedup);
        unsafe { crate::clause::Clause::free_alloc(c) };
    }
}
