// Ported from legacy/src/collect.cpp

use crate::clause::{Clause, ClauseRef};
use crate::internal::Internal;
use crate::var::Reason;
use crate::watch::Watches;

/// Physical arena slot for a clause with the given live 'size': the
/// 'Clause' header plus that many inline literals, 8-byte aligned
/// (the copy sets 'cap == size', see 'copy_clause').  Distinct from
/// the C++ accounting measure 'Clause::bytes(size)' used for
/// statistics totals.
fn arena_clause_slot_bytes(size: usize) -> usize {
    Clause::alloc_bytes_for_cap(size)
}

impl Internal {
    /// Returns the positive number '1' ( > 0) if the given clause is root
    /// level satisfied or the negative number '-1' ( < 0) if it is not root
    /// level satisfied but contains a root level falsified literal.
    /// Otherwise, if it contains neither a satisfied nor falsified literal,
    /// then '0' is returned ('clause_contains_fixed_literal' in C++).
    pub fn clause_contains_fixed_literal(&mut self, c: *mut Clause) -> i32 {
        let mut satisfied = 0;
        let mut falsified = 0;
        // SAFETY: 'c' is a live clause.
        let clause = unsafe { ClauseRef::from_raw(c) };
        for lit in clause.lits_iter() {
            let tmp = self.fixed(lit);
            if tmp > 0 {
                crate::LOG!(c, "root level satisfied literal {} in", lit);
                satisfied += 1;
            }
            if tmp < 0 {
                crate::LOG!(c, "root level falsified literal {} in", lit);
                falsified += 1;
            }
        }
        if satisfied != 0 {
            1
        } else if falsified != 0 {
            -1
        } else {
            0
        }
    }

    /// Assume that the clause is not root level satisfied but contains a
    /// literal set to false (root level falsified literal), so it can be
    /// shrunken.  The clause data is not actually reallocated at this point
    /// to avoid dealing with issues of special policies for watching binary
    /// clauses or whether a clause is extended or not.  Only its size field
    /// is adjusted accordingly after flushing out root level falsified
    /// literals ('remove_falsified_literals' in C++).
    pub fn remove_falsified_literals(&mut self, c: *mut Clause) {
        // SAFETY: 'c' is a live clause.
        let clause = unsafe { ClauseRef::from_raw(c) };
        let size = clause.size() as usize;
        let mut num_non_false = 0;
        for i in 0..size {
            if num_non_false >= 2 {
                break;
            }
            let lit = clause.lit(i);
            if self.fixed(lit) >= 0 {
                num_non_false += 1;
            }
        }
        if num_non_false < 2 {
            return;
        }
        if self.proof != 0 {
            // Flush changes the clause id, external forgettables need to be
            // marked here (or the new id could be used instead of old one)
            let id = clause.id();
            if self.opts.check != 0 && self.is_external_forgettable(id) {
                self.mark_garbage_external_forgettable(id);
            }
            let proof = self.proof as *mut crate::proof::Proof;
            unsafe { (*proof).flush_clause(c) };
        }
        let mut j = 0usize;
        for i in 0..size {
            let lit = clause.lit(i);
            unsafe {
                (*c).lits_mut()[j] = lit;
            }
            j += 1;
            let tmp = self.fixed(lit);
            debug_assert!(tmp <= 0);
            if tmp >= 0 {
                continue;
            }
            crate::LOG!("flushing {}", lit);
            j -= 1;
        }
        self.stats.collected += self.shrink_clause(c, j as i32) as i64;
        if clause.binary() {
            self.new_binary_since_dedup = true;
        }
    }

    /// If there are new units (fixed variables) since the last garbage
    /// collection we go over all clauses, mark satisfied ones as garbage and
    /// flush falsified literals.  Otherwise if no new units have been
    /// generated since the last garbage collection just skip this step
    /// ('mark_satisfied_clauses_as_garbage' in C++).
    pub fn mark_satisfied_clauses_as_garbage(&mut self) {
        if self.last.collect.fixed >= self.stats.vars_all_fixed {
            return;
        }
        self.last.collect.fixed = self.stats.vars_all_fixed;

        crate::LOG!("marking satisfied clauses and removing falsified literals");

        let n = self.clauses.len();
        for i in 0..n {
            let c = self.clauses[i];
            // SAFETY: 'c' is a live clause of 'self.clauses'.
            if unsafe { ClauseRef::from_raw(c) }.garbage() {
                continue;
            }
            let tmp = self.clause_contains_fixed_literal(c);
            if tmp > 0 {
                self.mark_garbage(c);
            } else if tmp < 0 {
                self.remove_falsified_literals(c);
            }
        }
    }

    /// Reason clauses can not be collected.
    ///
    /// We protect reasons before and release protection after garbage
    /// collection (actually within garbage collection).
    ///
    /// For 'reduce' we still need to make sure that all clauses which should
    /// not be removed are marked as such and thus we need to call it before
    /// marking clauses to be flushed ('protect_reasons' in C++).
    pub fn protect_reasons(&mut self) {
        crate::LOG!("protecting reason clauses of all assigned variables on trail");
        debug_assert!(!self.protected_reasons);
        for i in 0..self.trail.len() {
            let lit = self.trail[i];
            if !self.active(lit) {
                continue;
            }
            debug_assert!(self.val(lit) != 0);
            let v = self.var(lit);
            debug_assert!(v.level > 0);
            if v.reason.is_unit() || v.reason.is_decision() || v.reason.is_external() {
                continue;
            }
            let reason = v.reason.as_ptr();
            crate::LOG!(reason, "protecting assigned {} reason {:p}", lit, reason);
            // SAFETY: 'reason' is a live reason clause exclusively
            // accessed here.
            let reason = unsafe { &mut *reason };
            debug_assert!(!reason.reason());
            reason.set_reason(true);
        }
        crate::LOG!("protected reason clauses referenced on trail");
        self.protected_reasons = true;
    }

    /// After garbage collection we reset the 'reason' flag of the reasons of
    /// assigned literals on the trail ('unprotect_reasons' in C++).
    pub fn unprotect_reasons(&mut self) {
        crate::LOG!("unprotecting reasons clauses of all assigned variables on trail");
        debug_assert!(self.protected_reasons);
        for i in 0..self.trail.len() {
            let lit = self.trail[i];
            if !self.active(lit) {
                continue;
            }
            debug_assert!(self.val(lit) != 0);
            let v = self.var(lit);
            debug_assert!(v.level > 0);
            if v.reason.is_unit() || v.reason.is_decision() || v.reason.is_external() {
                continue;
            }
            let reason = v.reason.as_ptr();
            crate::LOG!(reason, "unprotecting assigned {} reason {:p}", lit, reason);
            // SAFETY: 'reason' is a live reason clause exclusively
            // accessed here.
            let reason = unsafe { &mut *reason };
            debug_assert!(reason.reason());
            reason.set_reason(false);
        }
        crate::LOG!("unprotected reason clauses referenced on trail");
        self.protected_reasons = false;
    }

    /// Update occurrence lists before deleting garbage clauses in the context
    /// of preprocessing, e.g., during bounded variable elimination 'elim'.
    /// The result is the number of remaining clauses, which in this context
    /// means the number of non-garbage clauses ('flush_occs' in C++).
    pub fn flush_occs(&mut self, lit: i32) -> usize {
        let idx = self.vlit(lit);
        let os = &mut self.otab[idx];
        let mut j = 0usize;
        let mut res = 0usize;
        for i in 0..os.len() {
            // 'i < len' by the loop bound and 'j <= i' by compaction,
            // as in upstream's unchecked vector access.
            let c = unsafe { *os.get_unchecked(i) };
            // SAFETY: 'c' is a live clause of the occurrence list.
            let clause = unsafe { ClauseRef::from_raw(c) };
            if clause.collect() {
                continue;
            }
            let kept = if clause.moved() { clause.copy().as_ptr() } else { c };
            unsafe { *os.get_unchecked_mut(j) = kept };
            // assert (!c->redundant); // -> not true in sweeping
            j += 1;
            res += 1;
        }
        os.truncate(j);
        crate::occs::shrink_occs(os);
        res
    }

    /// Update watch lists before deleting garbage clauses in the context of
    /// 'reduce' where we watch and no occurrence lists.  We have to protect
    /// reason clauses not be collected and thus we have this additional check
    /// hidden in 'Clause.collect', which for the root level context of
    /// preprocessing is actually redundant ('flush_watches' in C++).
    pub fn flush_watches(&mut self, lit: i32, saved: &mut Watches) {
        debug_assert!(saved.is_empty());
        let idx = self.vlit(lit);
        let ws = &mut self.wtab[idx];
        let mut j = 0usize;
        for i in 0..ws.len() {
            // 'i < len' by the loop bound and 'j <= i' by compaction,
            // as in upstream's unchecked vector access.
            let mut w = unsafe { *ws.get_unchecked(i) };
            let mut c = w.clause;
            // SAFETY: 'c' is a live watched clause.
            let mut clause = unsafe { ClauseRef::from_raw(c) };
            if clause.collect() {
                continue;
            }
            if clause.moved() {
                clause = clause.copy();
                c = clause.as_ptr();
                w.clause = c;
            }
            w.size = clause.size();
            debug_assert!(clause.size() >= 2);
            // Watched clauses have at least two literals.
            let first_lit = clause.lit(0);
            let new_blit_pos = (first_lit == lit) as usize;
            crate::LOG!(c, "clause in flush_watch starting from {}", lit);
            debug_assert!(clause.lit(1 - new_blit_pos) == lit); /*FW1*/
            w.blit = clause.lit(new_blit_pos);
            if w.binary() {
                unsafe { *ws.get_unchecked_mut(j) = w };
                j += 1;
            } else {
                saved.push(w);
            }
        }
        ws.truncate(j);
        for w in saved.iter() {
            ws.push(*w);
        }
        saved.clear();
        crate::util::shrink_vector(ws);
    }

    pub fn flush_all_occs_and_watches(&mut self) {
        if self.occurring() {
            for idx in 1..=self.max_var {
                self.flush_occs(idx);
                self.flush_occs(-idx);
            }
        }

        if self.watching() {
            let mut tmp: Watches = Vec::new();
            for idx in 1..=self.max_var {
                self.flush_watches(idx, &mut tmp);
                self.flush_watches(-idx, &mut tmp);
            }
        }
    }

    pub fn update_reason_references(&mut self) {
        crate::LOG!("update assigned reason references");
        for i in 0..self.trail.len() {
            let lit = self.trail[i];
            if !self.active(lit) {
                continue;
            }
            let reason = self.var(lit).reason;
            if reason.is_unit() || reason.is_decision() || reason.is_external() {
                continue;
            }
            let c = reason.as_ptr();
            crate::LOG!(c, "updating assigned {} reason", lit);
            // SAFETY: 'c' is a live reason clause.
            let clause = unsafe { ClauseRef::from_raw(c) };
            debug_assert!(clause.reason());
            debug_assert!(clause.moved());
            let d = clause.copy();
            self.var_mut(lit).reason = Reason::from_clause(d.as_ptr());
        }
        crate::LOG!("updated assigned reason references");
    }

    /// This is a simple garbage collector which does not move clauses.  It
    /// needs less space than the arena based clause allocator, but is not as
    /// cache efficient, since the copying garbage collector can put clauses
    /// together which are likely accessed after each other
    /// ('delete_garbage_clauses' in C++).
    pub fn delete_garbage_clauses(&mut self) {
        self.flush_all_occs_and_watches();

        crate::LOG!("deleting garbage clauses");
        let mut collected_bytes = 0i64;
        let mut collected_clauses = 0i64;
        let n = self.clauses.len();
        let mut j = 0usize;
        for i in 0..n {
            let c = self.clauses[i];
            self.clauses[j] = c;
            j += 1;
            // SAFETY: 'c' is a live clause of 'self.clauses'.
            let clause = unsafe { ClauseRef::from_raw(c) };
            if !clause.collect() {
                continue;
            }
            collected_bytes += clause.bytes_instance() as i64;
            collected_clauses += 1;
            self.delete_clause(c);
            j -= 1;
        }
        self.clauses.truncate(j);
        crate::util::shrink_vector(&mut self.clauses);

        crate::PHASE!(
            "collect",
            self.stats.collections,
            "collected {} bytes of {} garbage clauses",
            collected_bytes,
            collected_clauses
        );
    }

    /// This is the start of the copying garbage collector using the arena.
    /// At the core is the following function, which copies a clause to the
    /// 'to' space of the arena.  Be careful if this clause is a reason of an
    /// assignment.  In that case update the reason reference
    /// ('copy_clause' in C++).
    pub fn copy_clause(&mut self, c: *mut Clause) {
        crate::LOG!(c, "moving");
        // SAFETY: 'c' is a live clause (arena copies keep it alive until
        // the end of the collection).
        let clause = unsafe { ClauseRef::from_raw(c) };
        debug_assert!(!clause.moved());
        // Physical arena slot: the header plus the live literals
        // inline, 8-byte aligned.  This is deliberately *not*
        // 'Clause::bytes(size)' (the C++ accounting measure, 32 bytes
        // for a binary clause): the Rust header is larger (32 bytes,
        // the C++ layout plus 'cap').  'copy_non_garbage_clauses'
        // sizes the arena with this stride, per clause, by its
        // current size.
        let size = clause.size() as usize;
        let slot_bytes = arena_clause_slot_bytes(size);
        unsafe {
            let q = self.arena.alloc_bytes(slot_bytes);
            let dst = q as *mut Clause;
            crate::LOG!("copied clause[{}] from {:p} to {:p}", clause.id(), c, dst);
            // Copy the header verbatim, then the live literals inline
            // behind it.  Literals beyond 'size' (up to the source
            // 'cap') are dead, so the copy's capacity is reset to
            // 'size' -- which is also what the slot was sized for.
            std::ptr::copy_nonoverlapping(c as *const u8, q, Clause::HEADER_SIZE);
            if size > 0 {
                std::ptr::copy_nonoverlapping(
                    clause.lits_ptr() as *const i32,
                    q.add(Clause::HEADER_SIZE) as *mut i32,
                    size,
                );
            }
            (*dst).cap = size as i32;
            // 'copy' shares the 'id' word (C++ union): written only
            // after the header memcpy above preserved dst's own id.
            (*c).set_copy(dst);
            (*c).set_moved(true);
        }
    }

    /// Copy the clauses watched by 'lit' in watch-list order.
    /// 'copy_clause' does not mutate watch lists (it only steals
    /// literals and sets moved/copy; watches are flushed to the copies by
    /// 'flush_all_occs_and_watches' after all copying), and the watch
    /// entry is copied out before the call, so no borrow is held across
    /// it.
    fn copy_watched_clauses(&mut self, lit: i32) {
        let ws_len = self.watches(lit).len();
        let ws_ptr = self.watches(lit).as_ptr();
        for i in 0..ws_len {
            // SAFETY: 'i < ws_len' and 'copy_clause' does not mutate watch
            // lists (they are flushed to the copies afterwards).
            let wc = unsafe { *ws_ptr.add(i) }.clause;
            // SAFETY: 'wc' is a live watched clause.
            let clause = unsafe { ClauseRef::from_raw(wc) };
            if !clause.moved() && !clause.collect() {
                self.copy_clause(wc);
            }
        }
    }

    /// This is the moving garbage collector
    /// ('copy_non_garbage_clauses' in C++).
    pub fn copy_non_garbage_clauses(&mut self) {
        let mut collected_clauses = 0usize;
        let mut collected_bytes = 0usize;
        let mut moved_clauses = 0usize;
        let mut moved_bytes = 0usize;
        // Physical arena bytes to prepare (see 'arena_clause_slot_bytes'):
        // tracked separately from the C++-accounting 'moved_bytes' above,
        // which is smaller than one Rust header for small clauses and
        // would under-allocate the arena if used for 'prepare'.
        let mut moved_arena_bytes = 0usize;

        // First determine 'moved_bytes' and 'collected_bytes'.
        //
        let n = self.clauses.len();
        for i in 0..n {
            // None of the passes below resize 'clauses' (compaction
            // truncates only at the end).
            let c = self.clauses[i];
            // SAFETY: 'c' is a live clause of 'self.clauses'.
            let clause = unsafe { ClauseRef::from_raw(c) };
            if !clause.collect() {
                moved_bytes += clause.bytes_instance();
                moved_arena_bytes += arena_clause_slot_bytes(clause.size() as usize);
                moved_clauses += 1;
            } else {
                collected_bytes += clause.bytes_instance();
                collected_clauses += 1;
            }
        }

        crate::PHASE!(
            "collect",
            self.stats.collections,
            "moving {} bytes {:.0}% of {} non garbage clauses",
            moved_bytes,
            crate::util::percent(moved_bytes as f64, (collected_bytes + moved_bytes) as f64),
            moved_clauses
        );
        let _ = moved_bytes; // consumed by 'PHASE!' above when enabled

        // Prepare 'to' space: physically, one arena slot per survivor
        // ('moved_arena_bytes'); 'moved_bytes' remains the C++-accounting
        // total reported above.
        //
        self.arena.prepare(moved_arena_bytes);

        // Keep clauses in arena in the same order.
        //
        if self.opts.arenacompact != 0 {
            for i in 0..n {
                let c = self.clauses[i];
                // SAFETY: 'c' is a live clause of 'self.clauses'.
                if !unsafe { ClauseRef::from_raw(c) }.collect()
                    && self.arena.contains(c as *const std::ffi::c_void)
                {
                    self.copy_clause(c);
                }
            }
        }

        if self.opts.arenatype == 1 || !self.watching() {
            // Localize according to current clause order.

            // If the option 'opts.arenatype == 1' is set, then this means the
            // solver uses the original order of clauses.  If there are no
            // watches, we can not use the watched based copying policies
            // below.  This happens if garbage collection is triggered during
            // bounded variable elimination.

            // Copy clauses according to the order of calling 'copy_clause',
            // which in essence just gives a compacting garbage collector,
            // since their relative order is kept, and actually already gives
            // the largest benefit due to better cache locality.

            for i in 0..n {
                let c = self.clauses[i];
                // SAFETY: 'c' is a live clause of 'self.clauses'.
                let clause = unsafe { ClauseRef::from_raw(c) };
                if !clause.moved() && !clause.collect() {
                    self.copy_clause(c);
                }
            }
        } else if self.opts.arenatype == 2 {
            // Localize according to (original) variable order.

            // This is almost the version used by MiniSAT and descendants.
            // Our version uses saved phases too.

            for sign in [-1i32, 1i32] {
                for idx in 1..=self.max_var {
                    let lit = sign * self.likely_phase(idx);
                    self.copy_watched_clauses(lit);
                }
            }
        } else {
            // Localize according to decision queue order.

            // This is the default for search. It allocates clauses in the
            // order of the decision queue and also uses saved phases.  It
            // seems faster than the MiniSAT version and thus we keep
            // 'opts.arenatype == 3'.

            debug_assert!(self.opts.arenatype == 3);

            for sign in [-1i32, 1i32] {
                let mut idx = self.queue.last;
                while idx != 0 {
                    let lit = sign * self.likely_phase(idx);
                    self.copy_watched_clauses(lit);
                    idx = self.link(idx).prev;
                }
            }
        }

        // Do not forget to move clauses which are not watched, which happened
        // in a rare situation, and now is only left as defensive code.
        //
        for i in 0..n {
            let c = self.clauses[i];
            // SAFETY: 'c' is a live clause of 'self.clauses'.
            let clause = unsafe { ClauseRef::from_raw(c) };
            if !clause.collect() && !clause.moved() {
                self.copy_clause(c);
            }
        }

        self.flush_all_occs_and_watches();
        self.update_reason_references();

        // Replace and flush clause references in 'clauses'.
        //
        let mut j = 0usize;
        for i in 0..n {
            let c = self.clauses[i];
            // SAFETY: 'c' is a live clause of 'self.clauses'.
            let clause = unsafe { ClauseRef::from_raw(c) };
            if clause.collect() {
                self.delete_clause(c);
            } else {
                debug_assert!(clause.moved());
                let copy = clause.copy();
                self.clauses[j] = copy.as_ptr();
                j += 1;
                self.deallocate_clause(c);
            }
        }
        self.clauses.truncate(j);
        if self.clauses.len() < self.clauses.capacity() / 2 {
            crate::util::shrink_vector(&mut self.clauses);
        }

        if self.opts.arenasort != 0 {
            let mut clauses = std::mem::take(&mut self.clauses);
            crate::radix::rsort(&mut clauses, |c| *c as u64);
            self.clauses = clauses;
        }

        // Release 'from' space completely and then swap 'to' with 'from'.
        //
        self.arena.swap();

        crate::PHASE!(
            "collect",
            self.stats.collections,
            "collected {} bytes {:.0}% of {} garbage clauses",
            collected_bytes,
            crate::util::percent(collected_bytes as f64, (collected_bytes + moved_bytes) as f64),
            collected_clauses
        );
    }

    /// Maintaining clause statistics is complex and error prone but necessary
    /// for proper scheduling of garbage collection, particularly during
    /// bounded variable elimination.  With this function we can check whether
    /// these statistics are updated correctly ('check_clause_stats' in C++).
    pub fn check_clause_stats(&mut self) {
        #[cfg(debug_assertions)]
        {
            let mut irredundant = 0i64;
            let mut redundant = 0i64;
            let mut total = 0i64;
            let mut irrlits = 0i64;
            let n = self.clauses.len();
            for i in 0..n {
                let c = self.clauses[i];
                // SAFETY: 'c' is a live clause of 'self.clauses'.
                let clause = unsafe { ClauseRef::from_raw(c) };
                let (garbage, redundant_c, size) =
                    (clause.garbage(), clause.redundant(), clause.size());
                if garbage {
                    continue;
                }
                if redundant_c {
                    redundant += 1;
                } else {
                    irredundant += 1;
                }
                if !redundant_c {
                    irrlits += size as i64;
                }
                total += 1;
            }
            debug_assert!(self.stats.clauses_now_irr == irredundant);
            debug_assert!(self.stats.clauses_now_red == redundant);
            debug_assert!(self.stats.clauses_now_total == total);
            debug_assert!(self.stats.irredundant_literals == irrlits);
        }
    }

    /// Only delete binary clauses from watch list that are already mark as
    /// deleted ('remove_garbage_binaries' in C++).
    pub fn remove_garbage_binaries(&mut self) {
        if self.unsat {
            return;
        }
        // START (collect): time profiling is not ported yet.

        if !self.protected_reasons {
            self.protect_reasons();
        }
        let mut backtrack_level = self.level + 1;
        let mut saved: Watches = Vec::new();
        for v in 1..=self.max_var {
            for lit in [-v, v] {
                debug_assert!(saved.is_empty());
                let idx = self.vlit(lit);
                let mut ws = std::mem::take(&mut self.wtab[idx]);
                let mut j = 0usize;
                for i in 0..ws.len() {
                    let w = ws[i];
                    ws[j] = w;
                    j += 1;
                    let c = w.clause;
                    // COVER (!w.binary () && c->size == 2);
                    if !w.binary() {
                        continue;
                    }
                    // SAFETY: 'c' is a live watched clause.
                    let clause = unsafe { ClauseRef::from_raw(c) };
                    if clause.reason() && clause.garbage() {
                        // COVER (true);
                        debug_assert!(clause.size() == 2);
                        let first = clause.lit(0);
                        backtrack_level = std::cmp::min(backtrack_level, self.var(first).level);
                        crate::LOG!("need to backtrack to before level {}", backtrack_level);
                        j -= 1;
                        continue;
                    }
                    if !clause.collect() {
                        continue;
                    }
                    crate::LOG!(c, "removing from watch list");
                    j -= 1;
                }
                ws.truncate(j);
                crate::util::shrink_vector(&mut ws);
                self.wtab[idx] = ws;
            }
        }
        self.delete_garbage_clauses();
        self.unprotect_reasons();
        if backtrack_level - 1 < self.level {
            let target = backtrack_level - 1;
            self.backtrack(target);
        }
        // STOP (collect): time profiling is not ported yet.
    }

    pub fn arenaing(&self) -> bool {
        self.opts.arena != 0 && self.stats.collections > 1
    }

    pub fn garbage_collection(&mut self) {
        if self.unsat {
            return;
        }
        // START (collect): time profiling is not ported yet.
        self.report('G', 1);
        self.stats.collections += 1;
        self.mark_satisfied_clauses_as_garbage();
        if !self.protected_reasons {
            self.protect_reasons();
        }
        if self.arenaing() {
            self.copy_non_garbage_clauses();
        } else {
            self.delete_garbage_clauses();
        }
        self.check_clause_stats();
        self.check_var_stats();
        self.unprotect_reasons();
        self.report('C', 1);
        // STOP (collect): time profiling is not ported yet.
    }
}
