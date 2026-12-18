// Ported from legacy/src/shrink.cpp

use crate::internal::Internal;
use crate::var::Reason;

impl Internal {
    pub fn reset_shrinkable(&mut self) {
        // Index loop over a snapshot length instead of cloning:
        // the loop only clears a flag per literal and never pushes
        // to 'shrinkable' (upstream iterates the vector directly;
        // the caller clears the vector afterwards).
        let n = self.shrinkable.len();
        for i in 0..n {
            let lit = self.shrinkable[i];
            crate::LOG!("resetting lit {}", lit);
            let f = self.flags_mut(lit);
            debug_assert!(f.shrinkable);
            f.shrinkable = false;
        }
    }

    pub fn mark_shrinkable_as_removable(&mut self, blevel: i32, minimized_start: usize) {
        #[cfg(debug_assertions)]
        {
            let mut kept = 0u32;
            let mut minireset = 0u32;
            for &lit in &self.minimized[minimized_start..] {
                let f = self.flags(lit);
                let v = self.var(lit);
                if v.level == blevel {
                    debug_assert!(!f.poison);
                    minireset += 1;
                } else {
                    kept += 1;
                }
            }
            let _ = kept;
            let _ = minireset;
        }
        #[cfg(not(debug_assertions))]
        {
            let _ = (blevel, minimized_start);
        }

        // Index loop over a snapshot length instead of cloning:
        // the loop pushes to 'minimized', never to 'shrinkable', so
        // the snapshot length and the entries stay exactly as at
        // entry (upstream iterates the vector directly).
        let n = self.shrinkable.len();
        for i in 0..n {
            let lit = self.shrinkable[i];
            {
                let f = self.flags_mut(lit);
                debug_assert!(f.shrinkable);
                debug_assert!(!f.poison);
                f.shrinkable = false;
            }
            if self.flags(lit).removable {
                continue;
            }
            let f = self.flags_mut(lit);
            f.removable = true;
            self.minimized.push(lit);
        }
    }

    pub fn shrink_literal(&mut self, lit: i32, blevel: i32, max_trail: usize) -> i32 {
        debug_assert!(self.val(lit) < 0);

        let vlevel = self.var(lit).level;
        debug_assert!(vlevel <= blevel);

        if vlevel == 0 {
            return 0;
        }

        if self.var(lit).reason.is_external() {
            debug_assert!(self.opts.exteagerreasons == 0);
            let r = self.learn_external_reason_clause(-lit, 0, true);
            self.var_mut(lit).reason = Reason::from_ptr(r);
            if r.is_null() {
                debug_assert!(self.var(lit).level == 0);
                return 0;
            }
        }
        // Upstream holds 'Var &v' and thus observes the level change
        // 'learn_external_reason_clause' (through
        // 'handle_external_clause') may have made for this literal.
        let vlevel = self.var(lit).level;
        debug_assert!(!self.var(lit).reason.is_external());
        if self.flags(lit).shrinkable {
            return 0;
        }

        if vlevel < blevel {
            if self.flags(lit).removable {
                return 0;
            }
            let always_minimize_on_lower_blevel = self.opts.shrink > 2;
            if always_minimize_on_lower_blevel && self.minimize_literal(-lit, 1) {
                return 0;
            }
            return -1;
        }

        self.flags_mut(lit).shrinkable = true;
        self.flags_mut(lit).poison = false;
        self.shrinkable.push(lit);
        if self.opts.shrinkreap != 0 {
            debug_assert!(max_trail < self.trail.len());
            let vtrail = self.var(lit).trail as usize;
            let dist = max_trail.wrapping_sub(vtrail) as u32;
            self.reap.push(dist);
        }
        1
    }

    pub fn shrunken_block_uip(
        &mut self,
        uip: i32,
        blevel: i32,
        rbegin_block: usize,
        rend_block: usize,
        minimized_start: usize,
        uip0: i32,
    ) -> usize {
        debug_assert!(self.clause[0] == uip0);

        crate::LOG!("UIP on level {}, uip: {} (replacing by {})", blevel, uip, uip0);
        debug_assert!(rend_block < rbegin_block);
        debug_assert!(rbegin_block < self.clause.len());
        let mut block_shrunken = 0usize;
        self.clause[rbegin_block] = -uip;
        let vlevel = self.var(-uip).level;
        let vtrail = self.var(-uip).trail;
        {
            let l = &mut self.control[vlevel as usize];
            l.seen.trail = vtrail;
            l.seen.count = 1;
        }

        if !self.flags(-uip).seen {
            self.analyzed.push(-uip);
            self.flags_mut(-uip).seen = true;
        }

        self.flags_mut(-uip).keep = true;
        for p in (rend_block + 1..rbegin_block).rev() {
            let lit = self.clause[p];
            if lit == -uip0 {
                continue;
            }
            self.clause[p] = uip0;
            // if (lit == -uip) continue;
            block_shrunken += 1;
            debug_assert!(self.clause[0] == uip0);
        }
        self.mark_shrinkable_as_removable(blevel, minimized_start);
        debug_assert!(self.clause[0] == uip0);
        block_shrunken
    }

    pub fn shrunken_block_no_uip(
        &mut self,
        rbegin_block: usize,
        rend_block: usize,
        block_minimized: &mut usize,
        uip0: i32,
    ) {
        // STOP (shrink) / START (minimize): time profiling is not ported yet.
        debug_assert!(rend_block < rbegin_block);
        crate::LOG!("no UIP found, now minimizing");
        for p in (rend_block + 1..=rbegin_block).rev() {
            debug_assert!(p != 0);
            let lit = self.clause[p];
            if self.opts.minimize != 0 && self.minimize_literal(-lit, 0) {
                debug_assert!(!self.flags(lit).keep);
                *block_minimized += 1;
                self.clause[p] = uip0;
            } else {
                self.flags_mut(lit).keep = true;
                debug_assert!(self.flags(lit).keep);
            }
        }
        // STOP (minimize) / START (shrink): time profiling is not ported yet.
    }

    pub fn push_literals_of_block(
        &mut self,
        rbegin_block: usize,
        rend_block: usize,
        blevel: i32,
        max_trail: usize,
    ) {
        debug_assert!(rend_block < rbegin_block);
        for p in (rend_block + 1..=rbegin_block).rev() {
            debug_assert!(p != 0);
            debug_assert!(!self.flags(self.clause[p]).keep);
            let lit = self.clause[p];
            crate::LOG!("pushing lit {} of blevel {}", lit, self.var(lit).level);
            let tmp = self.shrink_literal(lit, blevel, max_trail);
            debug_assert!(tmp > 0);
        }
    }

    pub fn shrink_next(&mut self, _blevel: i32, open: &mut usize, max_trail: &mut usize) -> i32 {
        if self.opts.shrinkreap != 0 {
            debug_assert!(!self.reap.empty());
            let dist = self.reap.pop();
            *open -= 1;
            debug_assert!(dist as usize <= *max_trail);
            let pos = *max_trail - dist as usize;
            debug_assert!(pos < self.trail.len());
            let uip = self.trail[pos];
            debug_assert!(self.val(uip) > 0);
            crate::LOG!("trying to shrink literal {} at trail[{}]", uip, pos);
            uip
        } else {
            let mut uip;
            loop {
                uip = self.trail[*max_trail];
                *max_trail -= 1;
                if self.flags(uip).shrinkable {
                    break;
                }
            }
            *open -= 1;
            uip
        }
    }

    pub fn shrink_along_reason(
        &mut self,
        uip: i32,
        blevel: i32,
        resolve_large_clauses: bool,
        failed_ptr: &mut bool,
        max_trail: usize,
    ) -> usize {
        crate::LOG!("shrinking along the reason of lit {}", uip);
        let mut open = 0usize;

        debug_assert!(self.flags(uip).shrinkable);
        debug_assert!(self.var(uip).level == blevel);
        debug_assert!(!self.var(uip).reason.is_unit());

        if self.opts.minimizeticks != 0 {
            if self.stable {
                self.stats.ticks_search_stable += 1;
            } else {
                self.stats.ticks_search_unstable += 1;
            }
            self.stats.ticks += 1;
        }

        let reason = self.var(uip).reason;
        let reason_clause = reason.clause();
        if resolve_large_clauses
            || reason_clause.is_some_and(|reason| unsafe { (*reason.as_ptr()).size == 2 })
        {
            if let Some(reason) = reason_clause {
                crate::LOG!(reason.as_ptr(), "resolving with reason");
                // Snapshot ptr+len instead of cloning: 'shrink_literal'
                // on the other literals only sets flags, pushes to
                // 'shrinkable' / 'reap', or (recursively, via
                // 'minimize_literal' / external-reason learning for that
                // literal) touches that literal's own, different reason
                // clause -- it never shrinks this reason clause.
                let (lits_ptr, lits_len) = unsafe {
                    let lits = (*reason.as_ptr()).lits();
                    (lits.as_ptr(), lits.len())
                };
                for i in 0..lits_len {
                    let lit = unsafe { *lits_ptr.add(i) };
                    if lit == uip {
                        continue;
                    }
                    debug_assert!(self.val(lit) < 0);
                    let tmp = self.shrink_literal(lit, blevel, max_trail);
                    if tmp < 0 {
                        *failed_ptr = true;
                        break;
                    }
                    if tmp > 0 {
                        open += 1;
                    }
                }
            }
        } else {
            *failed_ptr = true;
        }
        open
    }

    pub fn shrink_block(
        &mut self,
        rbegin_block: usize,
        rend_block: usize,
        blevel: i32,
        open: &mut usize,
        block_minimized: &mut usize,
        uip0: i32,
        max_trail: usize,
    ) -> usize {
        debug_assert!(self.shrinkable.is_empty());
        debug_assert!(blevel <= self.level);
        debug_assert!(*open < self.clause.len());
        debug_assert!(rbegin_block < self.clause.len()); // rbegin_lits >= clause.rbegin ()
        debug_assert!(rend_block < rbegin_block); // rbegin_lits < rend_block (reverse order)
        debug_assert!(self.opts.shrink != 0);

        crate::LOG!("trying to shrink {} literals on level {}", open, blevel);
        if self.opts.shrinkreap != 0 {
            crate::LOG!("shrinking up to {}", max_trail);
        }

        let resolve_large_clauses = self.opts.shrink > 1;
        let mut failed = false;
        let mut block_shrunken = 0usize;
        let minimized_start = self.minimized.len();
        let mut uip = uip0;
        let max_trail2 = max_trail;
        let mut max_trail = max_trail;

        // The C++ 'if (!failed)' wrapper is always entered here ('failed'
        // is 'false' until the loop below may set it).
        self.push_literals_of_block(rbegin_block, rend_block, blevel, max_trail);
        debug_assert!(self.opts.shrinkreap == 0 || self.reap.size() == *open);

        debug_assert!(*open > 0);
        while !failed {
            debug_assert!(self.opts.shrinkreap == 0 || self.reap.size() == *open);
            uip = self.shrink_next(blevel, open, &mut max_trail);
            if *open == 0 {
                break;
            }
            *open += self.shrink_along_reason(
                uip,
                blevel,
                resolve_large_clauses,
                &mut failed,
                max_trail2,
            );
            debug_assert!(*open >= 1);
        }

        if !failed {
            crate::LOG!("shrinking found UIP {} on level {} (open: {})", uip, blevel, open);
        } else {
            crate::LOG!("shrinking failed on level {}", blevel);
        }

        if failed {
            self.reset_shrinkable();
            self.shrunken_block_no_uip(rbegin_block, rend_block, block_minimized, uip0);
        } else {
            block_shrunken = self.shrunken_block_uip(
                uip,
                blevel,
                rbegin_block,
                rend_block,
                minimized_start,
                uip0,
            );
        }

        if self.opts.shrinkreap != 0 {
            self.reap.clear();
        }
        self.shrinkable.clear();
        block_shrunken
    }

    // Finds the beginning of the block ending at 'rbegin_block' (included)
    // and then tries to shrink and minimize the literals of the block.
    //
    // The C++ version passes and returns
    // 'std::vector<int>::reverse_iterator's.  Here such an iterator is
    // represented by the forward index of the element it points to:
    // 'clause.rbegin ()' is 'clause.len () - 1' and 'clause.rend () - 1' is
    // '0'.  A block occupies the forward indices 'rend_block + 1' to
    // 'rbegin_block' (both included) and the returned index is the forward
    // index of the first literal which is not on the block's decision level
    // (the top of the next block).
    pub fn minimize_and_shrink_block(
        &mut self,
        rbegin_block: usize,
        total_shrunken: &mut usize,
        total_minimized: &mut usize,
        uip0: i32,
    ) -> usize {
        crate::LOG!("shrinking block");
        // 'rbegin_block < clause.rend () - 1': the block top is not 'clause[0]'.
        debug_assert!(rbegin_block > 0);
        let mut open: usize = 0;
        let mut max_trail: usize;

        // find beginning of block;
        let rend_block;
        let blevel;
        {
            let lit = self.clause[rbegin_block];
            let idx = self.vidx(lit) as usize;
            blevel = self.vtab[idx].level;
            max_trail = self.vtab[idx].trail as usize;
            crate::LOG!("Block at level {} (first lit: {})", blevel, lit);

            let mut j = rbegin_block;
            loop {
                debug_assert!(j > 0); // rend_block < clause.rend () - 1
                j -= 1;
                let lit = self.clause[j];
                let idx = self.vidx(lit) as usize;
                let finished = blevel != self.vtab[idx].level;
                if !finished && (self.vtab[idx].trail as usize) > max_trail {
                    max_trail = self.vtab[idx].trail as usize;
                }
                open += 1;
                crate::LOG!(
                    "testing if lit {} is on the same level (of lit: {}, global: {})",
                    lit,
                    self.vtab[idx].level,
                    blevel
                );
                if finished {
                    break;
                }
            }
            rend_block = j;
        }
        debug_assert!(open > 0);
        debug_assert!(open < self.clause.len());
        debug_assert!(rbegin_block < self.clause.len());
        debug_assert!(rend_block < self.clause.len());

        let mut block_shrunken = 0usize;
        let mut block_minimized = 0usize;
        if open < 2 {
            let lit = self.clause[rbegin_block];
            self.flags_mut(lit).keep = true;
            self.minimized.push(lit);
        } else {
            block_shrunken = self.shrink_block(
                rbegin_block,
                rend_block,
                blevel,
                &mut open,
                &mut block_minimized,
                uip0,
                max_trail,
            );
        }

        crate::LOG!(
            "shrunken {} literals on level {} (including {} minimized)",
            block_shrunken,
            blevel,
            block_minimized
        );

        *total_shrunken += block_shrunken;
        *total_minimized += block_minimized;

        rend_block
    }

    pub fn shrink_and_minimize_clause(&mut self) {
        debug_assert!(self.opts.minimize != 0 || self.opts.shrink > 0);
        crate::LOG!(self.clause, "shrink first UIP clause");

        // START (shrink): time profiling is not ported yet.
        if self.external != 0 {
            // TODO: external->check_learned_clause (); // check 1st UIP learned clause first
        }

        // MSORT with 'shrink_trail_negative_rank' / 'shrink_trail_larger':
        // sort the clause in descending '(level, trail)' order.  Comparing
        // literals on their level is necessary for chronological
        // backtracking, since trail order might in this case not respect
        // level order.
        {
            // Pair specialization (rank already in '.0').  Reuse
            // the 'sort_pairs' scratch buffer (see 'bump_variables'
            // in 'analyze.rs'): ranks are snapshotted from
            // 'self.clause'/'vtab' into the taken-out pairs, sorted
            // detached from 'self', written back to 'self.clause',
            // and the cleared buffer is restored (capacity retained)
            // before any further shrinking/minimizing work below.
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
        }

        let mut total_shrunken = 0usize;
        let mut total_minimized = 0usize;

        crate::LOG!(
            self.clause,
            "shrink first UIP clause (asserting lit: {})",
            self.clause[0]
        );

        let rend_lits = 0usize; // 'clause.rend () - 1'
        let mut rend_block = self.clause.len() - 1; // 'clause.rbegin ()'
        let uip0 = self.clause[0];

        // for direct LRAT we remember how the clause used to look
        let mut old_clause_lrat: Vec<i32> = Vec::new();
        debug_assert!(self.minimize_chain.is_empty());
        if self.lrat {
            old_clause_lrat = self.clause.clone();
        }

        while rend_block != rend_lits {
            rend_block = self.minimize_and_shrink_block(
                rend_block,
                &mut total_shrunken,
                &mut total_minimized,
                uip0,
            );
        }

        crate::LOG!(
            self.clause,
            "post shrink pass (with uips, not removed) first UIP clause"
        );
        crate::LOG!(old_clause_lrat, "(used for lratdirect) before shrink: clause");
        let old_size = self.clause.len();
        let mut stack: Vec<i32> = Vec::new();
        {
            let mut i = 1usize;
            for j in 1..self.clause.len() {
                debug_assert!(i <= j);
                self.clause[i] = self.clause[j];
                if self.lrat {
                    debug_assert!(j < old_clause_lrat.len());
                    debug_assert!(self.mini_chain.is_empty());
                    if self.clause[j] != old_clause_lrat[j] {
                        self.calculate_minimize_chain(-old_clause_lrat[j], &mut stack);
                        let mini_chain = std::mem::take(&mut self.mini_chain);
                        for p in mini_chain {
                            self.minimize_chain.push(p);
                        }
                        debug_assert!(self.mini_chain.is_empty());
                    }
                }
                if self.clause[j] == uip0 {
                    continue;
                }
                debug_assert!(self.flags(self.clause[i]).keep);
                i += 1;
                crate::LOG!("keeping literal {}", self.clause[j]);
            }
            self.clause.truncate(i);
        }
        debug_assert!(
            old_size == self.clause.len() + total_shrunken + total_minimized,
            "old_size {} != clause {} + shrunken {} + minimized {}",
            old_size,
            self.clause.len(),
            total_shrunken,
            total_minimized
        );
        crate::LOG!(self.clause, "after shrinking first UIP clause");
        crate::LOG!(
            "clause shrunken by {} literals (including {} minimized)",
            old_size - self.clause.len(),
            total_minimized
        );

        self.stats.shrunken += total_shrunken as i64;
        self.stats.shrunken_minimize += total_minimized as i64;
        // STOP (shrink): time profiling is not ported yet.

        // START (minimize): time profiling is not ported yet.
        self.clear_minimized_literals();
        for &p in self.minimize_chain.iter().rev() {
            self.lrat_chain.push(p);
        }
        self.minimize_chain.clear();
        // STOP (minimize): time profiling is not ported yet.
    }
}
