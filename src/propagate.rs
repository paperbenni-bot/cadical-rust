// Ported from legacy/src/propagate.cpp and legacy/src/propagate.hpp

use crate::clause::{Clause, ClauseRef};
use crate::internal::{Internal, Mode};
use crate::var::Reason;
use crate::watch::Watch;

// The propagation tick accounting uses `(len + 7) >> 3` for
// `cache_lines(len * size_of::<Watch>())`; that identity holds exactly for
// 16-byte watches.
const _: () = assert!(std::mem::size_of::<Watch>() == 16);

/// `__builtin_prefetch (ptr, 0, 1)` hint (upstream propagate.cpp:158):
/// bring the cache line containing `ptr` in for writing.  Pure hint,
/// no architectural effect; a no-op off x86_64.  The asm is not marked
/// `pure`, so the compiler cannot drop or merge it; no memory clobber
/// is needed since a prefetch neither reads nor writes memory
/// architecturally (and never faults).
#[inline(always)]
fn prefetch_t0(ptr: usize) {
    #[cfg(target_arch = "x86_64")]
    unsafe {
        core::arch::asm!(
            "prefetcht0 [{ptr}]",
            ptr = in(reg) ptr,
            // A prefetch neither reads nor writes memory architecturally
            // and preserves the flags, so it must not constrain the
            // optimizer like a full memory-clobbering asm block.
            options(nostack, nomem, preserves_flags),
        );
    }
    #[cfg(not(target_arch = "x86_64"))]
    let _ = ptr;
}

/// Cursor over one watch list during in-place compaction.
///
/// The propagation loops compact `wtab[widx]` in place while calling
/// `&mut self` methods (`watch_literal`, `search_assign`, `val`, ...),
/// so they cannot hold a `&mut Watches` borrow.  This cursor owns the raw
/// slot pointer instead and exposes only safe operations on it.
///
/// # Invariant (established by `new`, maintained by the callers)
/// * `base` points to the first of `len` initialized watches of one
///   `wtab` list, and that allocation is neither resized nor
///   reallocated while the cursor is live: no variable is imported
///   during propagation, and the list never grows because every
///   `watch_literal` push in these loops targets the list of a
///   *replacement* literal different from the propagated one (see the
///   `r != lit` / `s != lit` arguments at the call sites), i.e. another
///   `Vec` allocation.
/// * `write <= read <= end` at all times; slots outside `[base, end)`
///   are never read or written.
struct WatchCursor {
    /// First watch of the list (only used for debug assertions and the
    /// final length).
    base: std::ptr::NonNull<Watch>,
    /// Next watch to read.
    read: std::ptr::NonNull<Watch>,
    /// Next slot to write a kept watch to (the watches before it are kept).
    write: std::ptr::NonNull<Watch>,
    /// One past the last watch.
    end: std::ptr::NonNull<Watch>,
}

impl WatchCursor {
    /// # Safety
    /// `base` must point to `len` initialized watches of a watch list
    /// that is not resized or reallocated while the cursor is used.
    #[inline(always)]
    unsafe fn new(base: *mut Watch, len: usize) -> Self {
        let end = base.add(len);
        let ptr = std::ptr::NonNull::new_unchecked(base);
        WatchCursor {
            base: ptr,
            read: ptr,
            write: ptr,
            end: std::ptr::NonNull::new_unchecked(end),
        }
    }

    /// Read the watch at the read position and tentatively keep it
    /// (copy it down to the write position).  `drop_current` undoes the
    /// keep for the returned watch.
    #[inline(always)]
    fn next(&mut self) -> Option<Watch> {
        if self.read == self.end {
            return None;
        }
        unsafe {
            // SAFETY: `read < end` (invariant).
            let w = *self.read.as_ptr();
            // SAFETY: `write <= read < end` (invariant).
            *self.write.as_ptr() = w;
            self.read = std::ptr::NonNull::new_unchecked(self.read.as_ptr().add(1));
            self.write = std::ptr::NonNull::new_unchecked(self.write.as_ptr().add(1));
            Some(w)
        }
    }

    /// Drop the watch last returned by `next` from the compacted list.
    #[inline(always)]
    fn drop_current(&mut self) {
        debug_assert!(self.write > self.base);
        self.write = unsafe { std::ptr::NonNull::new_unchecked(self.write.as_ptr().sub(1)) };
    }

    /// Set the blocking literal of the watch last returned by `next`.
    #[inline(always)]
    fn set_blit(&mut self, blit: i32) {
        debug_assert!(self.write > self.base);
        // SAFETY: the last kept watch lives at `write - 1 < end`.
        unsafe { (*self.write.as_ptr().sub(1)).blit = blit }
    }

    /// Move the tail down after an early `break` and return the final list
    /// length.  Without a dropped watch (`write == read`) the list is
    /// unchanged and keeps its full length, even after an early `break`;
    /// otherwise the tail is copied down and the result is the compacted
    /// length.
    #[inline(always)]
    fn finish(&mut self) -> usize {
        if self.write == self.read {
            // No watch was dropped: the list keeps its full length.
            return unsafe { self.end.as_ptr().offset_from(self.base.as_ptr()) as usize };
        }
        while self.read != self.end {
            unsafe {
                // SAFETY: `write < read < end`.
                *self.write.as_ptr() = *self.read.as_ptr();
                self.read = std::ptr::NonNull::new_unchecked(self.read.as_ptr().add(1));
                self.write = std::ptr::NonNull::new_unchecked(self.write.as_ptr().add(1));
            }
        }
        unsafe { self.write.as_ptr().offset_from(self.base.as_ptr()) as usize }
    }
}

impl Internal {
    /// Start a [`WatchCursor`] over the watch list at index `widx`.
    ///
    /// The caller must not resize or reallocate that watch list while the
    /// cursor is used (the propagation loops guarantee this; see
    /// [`WatchCursor`]).
    #[inline(always)]
    fn watch_cursor(&mut self, widx: usize) -> WatchCursor {
        // SAFETY: `widx < wtab.len()` for every internal literal (the
        // same invariant the previous checked `wtab[widx]` relied on),
        // and the caller keeps the list's allocation stable.
        unsafe {
            let slot = self.wtab.as_mut_ptr().add(widx);
            WatchCursor::new((*slot).as_mut_ptr(), (*slot).len())
        }
    }

    // If chronological backtracking is used the actual assignment level
    // might be lower than the current decision level. In this case the
    // assignment level is defined as the maximum level of the literals in
    // the reason clause except the literal for which the clause is a
    // reason.  This function determines this assignment level. For
    // non-chronological backtracking as in classical CDCL this function
    // always returns the current decision level, the concept of assignment
    // level does not make sense, and accordingly this function can be
    // skipped.
    //
    // In case of external propagation, it is implicitly assumed that the
    // assignment level is the level of the literal (since the reason
    // clause, i.e., the set of other literals, is unknown).
    pub fn assignment_level(&self, lit: i32, reason: Reason) -> i32 {
        if reason.is_unit() || reason.is_external() {
            return self.level;
        }
        let Some(reason) = reason.clause() else {
            // Pseudo reason of a decision: upstream's empty pseudo clause
            // yields level 0 (it is normally handled before this point).
            return 0;
        };

        // SAFETY: non-null reason clause of a propagated literal.
        let reason = unsafe { ClauseRef::from_raw(reason.as_ptr()) };
        let mut res = 0;

        for other in reason.lits_iter() {
            if other == lit {
                continue;
            }
            debug_assert!(self.val(other) != 0);
            let tmp = self.var(other).level;
            if tmp > res {
                res = tmp;
            }
        }

        res
    }

    // calculate lrat_chain
    //
    pub fn build_chain_for_units(&mut self, lit: i32, reason: *mut Clause, forced: bool) {
        if !self.lrat {
            return;
        }
        if self.assignment_level(lit, Reason::from_ptr(reason)) != 0 && !forced {
            return;
        }
        debug_assert!(self.lrat_chain.is_empty());
        // SAFETY: non-null reason clause of a propagated literal.
        let reason = unsafe { ClauseRef::from_raw(reason) };
        for reason_lit in reason.lits_iter() {
            if lit == reason_lit {
                continue;
            }
            debug_assert!(self.val(reason_lit) != 0);
            let signed_reason_lit = self.val(reason_lit) as i32 * reason_lit;
            let id = self.unit_id(signed_reason_lit);
            self.lrat_chain.push(id);
        }
        self.lrat_chain.push(reason.id());
    }

    // same code as above but reason is assumed to be conflict and lit is not
    // needed
    //
    pub fn build_chain_for_empty(&mut self) {
        if !self.lrat || !self.lrat_chain.is_empty() {
            return;
        }
        debug_assert!(self.level == 0 || self.in_mode(Mode::Backbone));
        debug_assert!(self.lrat_chain.is_empty());
        debug_assert!(!self.conflict.is_null());
        let conflict = self.conflict;
        crate::LOG!(conflict, "lrat for global empty clause with conflict");
        // SAFETY: 'conflict' is a non-null live conflict clause.
        let conflict = unsafe { ClauseRef::from_raw(conflict) };
        for lit in conflict.lits_iter() {
            debug_assert!(self.val(lit) < 0);
            let id = self.unit_id(-lit);
            self.lrat_chain.push(id);
        }
        self.lrat_chain.push(conflict.id());
    }

    /*------------------------------------------------------------------------*/

    #[inline(always)]
    pub fn search_assign(&mut self, lit: i32, reason: Reason) {
        if self.level != 0 {
            self.require_mode(Mode::Search);
        }

        // Compute the variable index once and read the flag/variable
        // tables directly (instead of re-deriving it through
        // 'flags'/'var_mut' on every access) in this hot path.
        let idx = self.vidx(lit);
        let iu = idx as usize;
        // In-function asserts mirror upstream C++ 'assert's, which
        // vanish under 'NDEBUG'; hence 'debug_assert!' in this hot path.
        debug_assert!(!self.ftab[iu].unused());
        let from_external = reason.is_external();
        debug_assert!(self.val(idx) == 0);
        debug_assert!(
            !self.ftab[iu].eliminated() || reason.is_decision() || reason.is_external()
        );
        debug_assert!(
            !self.lrat
                || self.level != 0
                || reason.is_external()
                || reason.is_decision()
                || !self.lrat_chain.is_empty()
        );
        // The following cases are explained in the comments of
        // 'Reason' ('var.rs') and before 'assignment_level'.
        //
        // External decision reason means that the propagation was done by
        // an external propagation and the reason clause not known (yet).
        // In that case it is assumed that the propagation is NOT out of
        // order (i.e. lit_level = level), because due to lazy explanation,
        // we can not calculate the real assignment level.
        // The function assignment_level () will also assign the current
        // level to literals with external reason.
        let mut reason = reason;
        let lit_level;
        if reason.is_unit() {
            lit_level = 0; // unit
        } else if reason.is_decision() {
            lit_level = self.level;
            reason = Reason::UNIT;
        } else {
            lit_level = self.assignment_level(lit, reason);
        }
        if lit_level == 0 {
            reason = Reason::UNIT;
        }

        let trail_size = self.trail.len() as i32;
        {
            // SAFETY: `iu` is a variable index of this solver and the
            // variable table covers every variable (see `var_mut`).
            let v = unsafe { self.vtab.get_unchecked_mut(iu) };
            v.level = lit_level;
            v.trail = trail_size;
            v.reason = reason;
        }
        debug_assert!((self.num_assigned as i64) < self.max_var as i64);
        debug_assert!(self.num_assigned == self.trail.len());
        self.num_assigned += 1;
        if lit_level == 0 && !from_external {
            self.learn_unit_clause(lit); // increases 'stats.fixed'
        }
        debug_assert!(lit_level != 0 || !from_external);
        let tmp = crate::util::sign(lit) as i8;
        self.set_val(idx, tmp);
        debug_assert!(self.val(lit) > 0); // Just a bit paranoid but useful.
        debug_assert!(self.val(-lit) < 0); // Ditto.
        if !self.searching_lucky_phases {
            // SAFETY: `iu` indexes the phase array, which is sized like the
            // variable table.
            unsafe { *self.phases.saved.get_unchecked_mut(iu) = tmp }; // phase saving during search
        }
        self.trail.push(lit);
        if crate::logging::LOGGING {
            if lit_level == 0 {
                crate::LOG!("root-level unit assign {} @ 0", lit);
            } else {
                crate::LOG!(reason, "search assign {} @ {}", lit, lit_level);
            }
        }

        // Restore the upstream first-watch prefetch
        // (legacy/src/propagate.cpp:154-160): 'propagate' is about to
        // scan 'watches (-lit)', so hint its first entry into cache.
        // (Next-clause pipelining in the watch loop was trialed and
        // reverted: +8% php9 / +3% rand3 spot medians.)
        if self.watching() {
            // SAFETY: `vlit(-lit) < wtab.len()` for every internal literal
            // (the same invariant `watch_cursor` relies on).
            let ws = unsafe { self.wtab.get_unchecked(self.vlit(-lit)) };
            // The prefetch is a pure hint and never faults, so the empty
            // check is skipped: an empty list's dangling pointer is a
            // harmless prefetch target.
            prefetch_t0(ws.as_ptr() as usize);
        }

        self.lrat_chain.clear();
    }

    /*------------------------------------------------------------------------*/

    // External versions of 'search_assign' which are not inlined.  They
    // either are used to assign unit clauses on the root-level, in 'decide'
    // to assign a decision or in 'analyze' to assign the literal 'driven'
    // by a learned clause.  This happens far less frequently than the
    // 'search_assign' above, which is called directly in 'propagate' below
    // and thus is inlined.

    pub fn assign_unit(&mut self, lit: i32) {
        debug_assert!(self.level == 0);
        self.search_assign(lit, Reason::UNIT);
    }

    // Just assume the given literal as decision (increase decision level
    // and assign it).  This is used below in 'decide'.

    pub fn search_assume_decision(&mut self, decision: i32) {
        self.require_mode(Mode::Search);
        debug_assert!(self.propagated == self.trail.len());
        self.new_trail_level(decision);
        self.notify_decision();
        crate::LOG!("search decide {}", decision);
        self.search_assign(decision, Reason::DECISION);
    }

    pub fn search_assign_driving(&mut self, lit: i32, c: *mut Clause) {
        self.require_mode(Mode::Search);
        self.search_assign(lit, Reason::from_ptr(c));
        self.notify_assignments();
    }

    pub fn search_assign_external(&mut self, lit: i32) {
        self.require_mode(Mode::Search);
        self.search_assign(lit, Reason::EXTERNAL);
        self.notify_assignments();
    }

    /*------------------------------------------------------------------------*/

    // The 'propagate' function is usually the hot-spot of a CDCL SAT
    // solver. The 'trail' stack saves assigned variables and is used here
    // as BFS queue for checking clauses with the negation of assigned
    // variables for being in conflict or whether they produce additional
    // assignments.
    //
    // This version of 'propagate' uses lazy watches and keeps two watched
    // literals at the beginning of the clause.  We also use 'blocking
    // literals' to reduce the number of times clauses have to be visited
    // (2008 JSAT paper by Chu, Harwood and Stuckey).  The watches know if a
    // watched clause is binary, in which case it never has to be visited.
    // If a binary clause is falsified we continue propagating.
    //
    // Finally, for long clauses we save the position of the last watch
    // replacement in 'pos', which in turn reduces certain quadratic
    // accumulated propagation costs (2013 JAIR article by Ian Gent) at the
    // expense of four more bytes for each clause.

    pub fn propagate(&mut self) -> bool {
        if self.level != 0 {
            self.require_mode(Mode::Search);
        }
        debug_assert!(!self.unsat);
        crate::LOG!("starting propagate");
        // START (propagate): time profiling is not ported yet.
        // IPASIR-UP: activate newly imported literals first.
        if !self.imports.is_empty() {
            self.activating_all_new_imported_literals();
        }

        // Updating statistics counter in the propagation loops is costly so
        // we delay until propagation ran to completion.
        //
        let before = self.propagated;
        let mut ticks: i64 = 0;

        while self.conflict.is_null() && self.propagated != self.trail.len() {
            // Invariant: `propagated < trail.len()` here (loop condition;
            // `propagated` only advances by one below), so the unchecked
            // read is safe. It is re-derived each iteration because
            // `search_assign` may push to `trail` (reallocating it); no
            // trail pointer is held across the inner loop.
            let lit = -unsafe { *self.trail.get_unchecked(self.propagated) };
            self.propagated += 1;
            crate::LOG!("propagating {}", -lit);
            let widx = self.vlit(lit);

            // Compact the watch list of `lit` in place through a
            // `WatchCursor`.  Invariants keeping its slot pointer valid
            // for the whole compaction, including across the `&mut self`
            // calls below:
            //  - `wtab` itself never resizes during propagation (no new
            //    variables or watch tables are created here), and
            //    `widx < wtab.len()` for every internal literal (same
            //    invariant the previous checked `wtab[widx]` relied on).
            //  - This list never grows: `watch_literal` pushes to the
            //    replacement literal's list, and that literal differs
            //    from `lit` (see `r != lit` at the `v == 0` branch:
            //    `val(r) == 0` vs `val(lit) < 0`; `s != lit` in the chrono
            //    branch: `level(s) > level(lit)` singles out a different
            //    variable), so the push targets another list/allocation.
            //  - `search_assign` (binary/unit assignments) and
            //    `build_chain_for_units` touch values/`trail`/LRAT state
            //    only, never `wtab`.
            // SAFETY: `widx < wtab.len()` for every internal literal (see
            // `watch_cursor`).
            let eow = unsafe { self.wtab.get_unchecked(widx) }.len();
            // Same as `1 + cache_lines(eow * size_of::<Watch>())`: with
            // 16-byte watches `(16*eow + 127) / 128 == (eow + 7) / 8`
            // exactly, and the shift form avoids the multiply.
            ticks += 1 + (((eow + 7) >> 3) as i64);
            let mut ws = self.watch_cursor(widx);

            while let Some(w) = ws.next() {
                let b = self.val(w.blit);
                crate::LOG!(w.clause, "checking");

                if b > 0 {
                    continue; // blocking literal satisfied
                }

                if w.binary() {
                    // Binary clauses are treated separately since they do not
                    // require to access the clause at all (only during
                    // conflict analysis, and there also only to simplify the
                    // code).
                    if b < 0 {
                        self.conflict = w.clause; // but continue ...
                    } else {
                        // The call is a no-op without LRAT tracing; skip it
                        // entirely in that (default) case.
                        if self.lrat {
                            self.build_chain_for_units(w.blit, w.clause, false);
                        }
                        self.search_assign(w.blit, Reason::from_ptr(w.clause));
                        // lrat_chain.clear (); done in search_assign
                        ticks += 1;
                    }
                } else {
                    // SAFETY: a non-binary watch points to a live clause.
                    let clause = unsafe { ClauseRef::from_raw(w.clause) };
                    debug_assert!(clause.size() > 2);

                    if !self.conflict.is_null() {
                        break; // Stop if there was a binary conflict already.
                    }

                    // The cache line with the clause data is forced to be
                    // loaded here and thus this first memory access below is
                    // the real hot-spot of the solver.  Note, that this check
                    // is positive very rarely and thus branch prediction
                    // should be almost perfect here.

                    ticks += 1;

                    if clause.garbage() {
                        ws.drop_current();
                        continue;
                    }

                    let lits: *mut i32 = clause.lits_ptr();
                    debug_assert!(clause.lit(0) == lit || clause.lit(1) == lit);

                    // Simplify code by forcing 'lit' to be the second literal
                    // in the clause.  This goes back to MiniSAT.  We use a
                    // branch-less version for conditionally swapping the
                    // first two literals, since it turned out to be
                    // substantially faster than
                    //
                    //  if (lits[0] == lit) swap (lits[0], lits[1]);
                    //
                    // which achieves the same effect, but needs a branch.
                    //
                    let other = clause.lit(0) ^ clause.lit(1) ^ lit;
                    let u = self.val(other); // value of the other watch

                    if u > 0 {
                        // The watch was kept: replace its blocking literal.
                        ws.set_blit(other); // satisfied, just replace blit
                    } else {
                        // This follows Ian Gent's (JAIR'13) idea of saving the
                        // position of the last watch replacement.  In essence
                        // it needs two copies of the default search for a
                        // watch replacement (in essence the code in the
                        // 'if (v < 0) { ... }' block below), one starting at
                        // the saved position until the end of the clause and
                        // then if that one failed to find a replacement
                        // another one starting at the first non-watched
                        // literal until the saved position.

                        let size = clause.size() as usize;
                        let middle = clause.pos() as usize;
                        let mut k = middle;

                        // Find replacement watch 'r' at position 'k' with
                        // value 'v'.
                        debug_assert!(2 <= k);
                        crate::LOG!(w.clause, "search starting at {}", clause.pos());
                        let mut r: i32 = 0;
                        let mut v: i8 = -1;

                        while k < size {
                            r = clause.lit(k);
                            v = self.val(r);
                            if v < 0 {
                                k += 1;
                            } else {
                                break;
                            }
                        }

                        if v < 0 {
                            // need second search starting at the head?

                            k = 2;
                            debug_assert!((clause.pos() as usize) <= size);
                            while k < middle {
                                r = clause.lit(k);
                                v = self.val(r);
                                if v < 0 {
                                    k += 1;
                                } else {
                                    break;
                                }
                            }
                        }

                        clause.set_pos(k as i32); // always save position

                        debug_assert!(2 <= k);
                        debug_assert!(k <= size);

                        if v > 0 {
                            // Replacement satisfied, so just replace 'blit'.
                            // Replacement `r` has `val(r) > 0` while
                            // `val(lit) < 0`, so `r != lit` (used by the
                            // cursor invariant).

                            ws.set_blit(r);
                        } else if v == 0 {
                            // Found new unassigned replacement literal to be
                            // watched. Here `val(r) == 0` while `val(lit) < 0`,
                            // hence `r != lit`: `watch_literal` pushes to a
                            // different list than the one compacted by the
                            // cursor.

                            crate::LOG!(w.clause, "unwatch {} in", lit);

                            unsafe {
                                *lits.add(0) = other;
                                *lits.add(1) = r;
                                *lits.add(k) = lit;
                            }

                            self.watch_literal(r, lit, w.clause);

                            ws.drop_current(); // Drop this watch from the list of 'lit'.

                            ticks += 1;
                        } else if u == 0 {
                            debug_assert!(v < 0);

                            // The other watch is unassigned ('!u') and all
                            // other literals assigned to false (still
                            // 'v < 0'), thus we found a unit.
                            //
                            if self.lrat {
                                self.build_chain_for_units(other, w.clause, false);
                            }
                            self.search_assign(other, Reason::from_ptr(w.clause));
                            // lrat_chain.clear (); done in search_assign
                            ticks += 1;

                            // Similar code is in the implementation of the
                            // SAT'18 paper on chronological backtracking but
                            // in our experience, this code first does not
                            // really seem to be necessary for correctness,
                            // and further does not improve running time
                            // either.
                            //
                            if self.opts.chrono > 1 {
                                let other_level = self.var(other).level;
                                let lit_level = self.var(lit).level;

                                if other_level > lit_level {
                                    // The assignment level of the new unit
                                    // 'other' is larger than the assignment
                                    // level of 'lit'.  Thus we should find
                                    // another literal in the clause at that
                                    // higher assignment level and watch that
                                    // instead of 'lit'.

                                    debug_assert!(size > 2);

                                    let mut s: i32 = 0;
                                    let mut pos: usize = 2;

                                    while pos < size {
                                        s = clause.lit(pos);
                                        if self.var(s).level == other_level {
                                            break;
                                        }
                                        pos += 1;
                                    }

                                    debug_assert!(s != 0);
                                    debug_assert!(pos < size);

                                    // `level(s) == other_level > lit_level`
                                    // excludes `s == ±lit` (same variable
                                    // would share `lit_level`), so this push
                                    // targets a different list than the
                                    // cursor's.
                                    crate::LOG!(w.clause, "unwatch {} in", lit);
                                    unsafe {
                                        *lits.add(pos) = lit;
                                        *lits.add(0) = other;
                                        *lits.add(1) = s;
                                    }
                                    self.watch_literal(s, lit, w.clause);

                                    ws.drop_current(); // Drop this watch from the list of 'lit'.
                                }
                            }
                        } else {
                            debug_assert!(u < 0);
                            debug_assert!(v < 0);

                            // The other watch is assigned false ('u < 0') and
                            // all other literals as well (still 'v < 0'),
                            // thus we found a conflict.

                            self.conflict = w.clause;
                            break;
                        }
                    }
                }
            }

            // Truncate only when watches were dropped (watch-truncation
            // bug fix): on an early `break`, `j == i < eow` means the tail
            // is already in place at its final length and must be kept.
            let final_len = ws.finish();
            if final_len != eow {
                // SAFETY: as above; `final_len <= eow` and `Watch` is `Copy`,
                // so shortening the vector is valid (same as `truncate`).
                unsafe { self.wtab.get_unchecked_mut(widx).set_len(final_len) };
            }
        }

        if self.searching_lucky_phases {
            self.stats.ticks += ticks;
            if !self.conflict.is_null() {
                let _conflict = self.conflict;
                crate::LOG!(_conflict, "ignoring lucky conflict");
            }
        } else {
            // Avoid updating stats eagerly in the hot-spot of the solver.
            //
            self.stats.propagations_search += (self.propagated - before) as i64;
            self.stats.propagations += (self.propagated - before) as i64;
            if self.stable {
                self.stats.ticks_search_stable += ticks;
            } else {
                self.stats.ticks_search_unstable += ticks;
            }
            self.stats.ticks += ticks;

            if self.conflict.is_null() {
                self.no_conflict_until = self.propagated;
            } else {
                if self.stable {
                    self.stats.stable_conflicts += 1;
                }
                self.stats.conflicts += 1;

                let _conflict = self.conflict;
                crate::LOG!(_conflict, "conflict");

                // The trail before the current decision level was conflict
                // free.
                //
                self.no_conflict_until = self.control[self.level as usize].trail as usize;
            }
        }

        if !self.conflict.is_null() && self.randomized_deciding != 0 {
            self.randomized_deciding -= 1;
            if self.randomized_deciding == 0 {
                crate::VERBOSE!(3, "last random decision conflict");
            }
        }
        // STOP (propagate): time profiling is not ported yet.

        debug_assert!(ticks >= 0);
        self.conflict.is_null()
    }

    /*------------------------------------------------------------------------*/

    // Repropagate without blocking literals ('propergate' in C++).
    pub fn propergate(&mut self) {
        debug_assert!(self.conflict.is_null());
        debug_assert!(self.propagated == self.trail.len());

        while self.propergated != self.trail.len() {
            // Invariant: `propergated < trail.len()` here (loop condition;
            // only advances by one below), so the unchecked read is safe.
            let lit = -unsafe { *self.trail.get_unchecked(self.propergated) };
            self.propergated += 1;
            crate::LOG!("propergating {}", -lit);
            let widx = self.vlit(lit);

            // Same `base` invariants as in `propagate` (see there): `wtab`
            // never resizes here, `widx` is in bounds, and this list never
            // grows -- the only push below is `watch_literal(r, ..)` with
            // `val(r) > 0` (asserted) vs `val(lit) < 0`, hence `r != lit`,
            // so it targets another list. This loop makes no assignments.
            let eow = self.wtab[widx].len();
            // Same invariants as in `propagate` (see there).
            let mut ws = self.watch_cursor(widx);

            while let Some(w) = ws.next() {
                crate::LOG!(w.clause, "propergate");
                if w.binary() {
                    debug_assert!(self.val(w.blit) > 0);
                    continue;
                }
                // SAFETY: a non-binary watch points to a live clause.
                let clause = unsafe { ClauseRef::from_raw(w.clause) };
                if clause.garbage() {
                    ws.drop_current();
                    continue;
                }

                let lits: *mut i32 = clause.lits_ptr();

                let other = clause.lit(0) ^ clause.lit(1) ^ lit;
                let u = self.val(other);

                // TODO: check if u == 0 can happen.
                if u > 0 {
                    continue;
                }
                debug_assert!(u < 0);

                let size = clause.size() as usize;
                let middle = clause.pos() as usize;
                let mut k = middle;

                let mut r: i32 = 0;
                let mut v: i8 = -1;

                while k < size {
                    r = clause.lit(k);
                    v = self.val(r);
                    if v < 0 {
                        k += 1;
                    } else {
                        break;
                    }
                }

                if v < 0 {
                    k = 2;
                    debug_assert!((clause.pos() as usize) <= size);
                    while k < middle {
                        r = clause.lit(k);
                        v = self.val(r);
                        if v < 0 {
                            k += 1;
                        } else {
                            break;
                        }
                    }
                }

                debug_assert!(2 <= k);
                debug_assert!(k <= size);
                clause.set_pos(k as i32);

                debug_assert!(v > 0);

                crate::LOG!(w.clause, "unwatch {} in", lit);

                unsafe {
                    *lits.add(0) = other;
                    *lits.add(1) = r;
                    *lits.add(k) = lit;
                }

                self.watch_literal(r, lit, w.clause);

                ws.drop_current();
            }

            // Truncate only when watches were dropped, as in `propagate`.
            let final_len = ws.finish();
            if final_len != eow {
                self.wtab[widx].truncate(final_len);
            }
        }
    }
}
