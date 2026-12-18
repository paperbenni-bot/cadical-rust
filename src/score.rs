// Ported from legacy/src/score.hpp and score.cpp

use crate::heap::{Heap, Less};
use crate::internal::Internal;
use crate::random::Random;

/// The 'score_smaller' functor of legacy/src/score.hpp (definition in
/// legacy/src/internal.hpp): compares the EVSIDS scores 'stab[a]' and
/// 'stab[b]' of two variables.
///
/// Upstream semantics (internal.hpp, 'score_smaller::operator()'):
///   s = stab[a], t = stab[b];
///   if (s < t) return true;
///   if (s > t) return false;
///   return a > b;
///
/// Fed to the heap (whose invariant is '!less(parent, child)'), this
/// makes 'front'/'pop_front' yield the variable with the highest score
/// first.  Note the exact tie semantics: returning 'a > b' makes the
/// larger index the heap-"smaller" one, so among equal scores the
/// *smaller* index is the heap maximum and pops first (the same
/// 'a > b' tie-break pattern as 'elim_more' in elim.rs).
pub struct ScoreSmaller {
    /// Owning 'Internal', or null while unbound.
    ///
    /// The comparator is embedded in 'Internal' itself, so the owner can
    /// only be installed once a suitable borrow exists (see 'embedded').
    /// It is rebound by 'Internal''s 'DerefMut' implementation (internal.rs)
    /// right before every heap operation: under Stacked Borrows a pointer
    /// stored across a later '&mut Internal' reborrow is popped when that
    /// reborrow happens (Miri's exact complaint about the old
    /// "container_of" arithmetic: the tag only covered the comparator
    /// field).  A pointer captured from the *current* '&mut Internal'
    /// borrow is a descendant of it, so reading through it inside that
    /// borrow is sound.
    pub internal: *mut Internal,
}

impl ScoreSmaller {
    /// Comparator capturing an explicit 'Internal' pointer, as in
    /// 'score_smaller (Internal *i)' in C++.  Suitable for a heap that
    /// is not embedded in that 'Internal'.
    pub fn new(internal: *mut Internal) -> Self {
        ScoreSmaller { internal }
    }

    /// Comparator for the score heap embedded in 'Internal'
    /// ('Internal::scores', constructed upstream as
    /// 'scores (score_smaller (this))').
    ///
    /// In C++ 'Internal' is heap-allocated and never moves, so storing
    /// 'this' at construction is sound.  In this port an 'Internal' can
    /// be stack-allocated, moved, or created as a temporary and boxed
    /// afterwards ('Box::new(Internal::default())' in 'Solver::new'),
    /// so the owner starts null and is rebound by 'DerefMut' (see the
    /// 'internal' field).  While unbound, comparisons fall back to the
    /// plain index tie-break (all scores 0.0), which is also what the
    /// old code did for an empty score table.
    pub(crate) fn embedded() -> Self {
        ScoreSmaller {
            internal: std::ptr::null_mut(),
        }
    }

    /// Rebind an explicitly constructed comparator to 'internal'.
    pub fn set_internal(&mut self, internal: *mut Internal) {
        self.internal = internal;
    }

    #[inline]
    fn owner(&self) -> *mut Internal {
        self.internal
    }
}

impl Less for ScoreSmaller {
    #[inline]
    fn less(&self, a: u32, b: u32) -> bool {
        // 'score_smaller::operator()' in legacy/src/internal.hpp.
        // The asserts there are C++ 'assert', i.e. disabled under
        // -DNDEBUG, hence 'debug_assert!' here.
        let internal = self.owner();
        if internal.is_null() {
            // Not bound yet: this happens for minimally constructed
            // fixtures that push onto 'Internal::scores' without ever
            // binding an owner (see 'embedded').  With no 'Internal'
            // there is no score table either, so treat all scores as
            // 0.0 and keep the plain index tie-break, exactly like the
            // old empty-'stab' fallback below.
            return a > b;
        }
        // SAFETY: 'owner' returns the 'Internal' bound for this borrow
        // by 'DerefMut' (or explicitly by 'ScoreSmaller::new'); it is
        // alive for the whole comparison (the heap is its field) and the
        // pointer is only used for reads here.  'a'/'b' are checked
        // against 'max_var' before 'stab' is indexed.
        let max_var = unsafe { (*internal).max_var };
        debug_assert!(1 <= a);
        debug_assert!(a as usize <= max_var as usize);
        debug_assert!(1 <= b);
        debug_assert!(b as usize <= max_var as usize);
        // SAFETY: same live 'Internal'; 'stab' is a 'Vec' field.
        let stab = unsafe { &(*internal).stab };
        let au = a as usize;
        let bu = b as usize;
        // In the solver flow 'stab' is sized to 'vsize > max_var' by
        // 'resize_var_tables' (internal.rs, called from 'enlarge' /
        // 'reserve_vars') before any variable is pushed to this heap,
        // and only grown (never shrunk) afterwards, so both indices
        // are in bounds.  Caching the slice pointer/len in the
        // comparator instead would go stale on that resize (and on
        // 'Internal' moves), so the header is reloaded per compare.
        // The single combined branch below is predictable (always
        // taken in the solver flow) and keeps the old per-element
        // fallback for minimally constructed fixtures with an empty
        // or short 'stab' (e.g. the probe.rs test fixture, whose
        // backtracking still pushes variables onto this heap): those
        // tie-break on the index with a 0.0 score, as before.
        let (s, t) = if au.max(bu) < stab.len() {
            unsafe { (*stab.get_unchecked(au), *stab.get_unchecked(bu)) }
        } else {
            (
                stab.get(au).copied().unwrap_or(0.0),
                stab.get(bu).copied().unwrap_or(0.0),
            )
        };
        if s < t {
            return true;
        }
        if s > t {
            return false;
        }
        a > b
    }
}

/// 'ScoreSchedule' in legacy/src/score.hpp: 'heap<score_smaller>'.
pub type ScoreSchedule = Heap<ScoreSmaller>;

// Ported from legacy/src/score.cpp ('shuffle_scores'; the 'score_smaller'
// functor used by 'reuse_trail' is ported as 'score_smaller_internal' in
// restart.rs).

impl Internal {
    // Shuffle the EVSIDS heap.

    pub fn shuffle_scores(&mut self) {
        if self.opts.shuffle == 0 {
            return;
        }
        if self.opts.shufflescores == 0 {
            return;
        }
        debug_assert_eq!(self.level, 0);
        self.stats.scores_shuffled += 1;
        crate::LOG!("shuffling scores");
        let mut shuffle: Vec<i32> = Vec::new();
        if self.opts.shufflerandom != 0 {
            self.scores.erase();
            for idx in (1..=self.max_var).rev() {
                shuffle.push(idx);
            }
            let mut random = Random::from_seed(self.opts.seed as u64); // global seed
            random.add(self.stats.scores_shuffled as u64); // different every time
            for i in 0..=(self.max_var - 2) {
                let j = random.pick_int(i, self.max_var - 1);
                shuffle.swap(i as usize, j as usize);
            }
        } else {
            while !self.scores.empty() {
                let idx = self.scores.front() as i32;
                self.scores.pop_front();
                shuffle.push(idx);
            }
        }
        self.score_inc = 0.0;
        for &idx in &shuffle {
            self.set_score(idx, self.score_inc);
            self.score_inc += 1.0;
            self.scores.push_back(idx as u32);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Upstream 'score_smaller' (legacy/src/internal.hpp): highest score
    // first; the 'a > b' tie-break makes the smaller index the heap
    // maximum among equal scores.  This exercises the embedded
    // comparator of a (stack-allocated) 'Internal' through its own
    // 'scores' heap.
    #[test]
    fn score_heap_pops_highest_score_tie_smaller_index_first() {
        let mut internal = Internal::default();
        internal.enlarge(3);
        internal.max_var = 3;
        internal.set_score(1, 1.0);
        internal.set_score(2, 3.0);
        internal.set_score(3, 3.0);
        // Each 'internal.scores' access goes through 'DerefMut', which
        // rebinds the embedded comparator to that very borrow: a binding
        // from an earlier borrow would be popped by these later
        // '&mut internal' uses under Stacked Borrows.
        internal.scores.push_back(1);
        internal.scores.push_back(2);
        internal.scores.push_back(3);
        assert_eq!(internal.scores.front(), 2);
        assert_eq!(internal.scores.pop_front(), 2);
        assert_eq!(internal.scores.pop_front(), 3);
        assert_eq!(internal.scores.pop_front(), 1);
        assert!(internal.scores.empty());
    }

    #[test]
    fn score_heap_update_percolates_bumped_variable() {
        let mut internal = Internal::default();
        internal.enlarge(3);
        internal.max_var = 3;
        internal.set_score(1, 1.0);
        internal.set_score(2, 2.0);
        internal.set_score(3, 3.0);
        internal.scores.push_back(1);
        internal.scores.push_back(2);
        internal.scores.push_back(3);
        // Bump variable 1 above the others and notify the heap, as
        // 'bump_variable_score' in analyze.rs does.
        internal.set_score(1, 10.0);
        internal.scores.update(1);
        assert_eq!(internal.scores.front(), 1);
        assert_eq!(internal.scores.pop_front(), 1);
        assert_eq!(internal.scores.pop_front(), 3);
        assert_eq!(internal.scores.pop_front(), 2);
    }

    #[test]
    fn score_smaller_with_explicit_pointer() {
        // Standalone heap (not embedded in 'Internal') with an explicit
        // 'ScoreSmaller::new (Internal *)', as in C++.
        let root = Box::into_raw(Box::new(Internal::default()));
        // SAFETY: 'root' is a live Box allocation, owned here until the
        // 'Box::from_raw' at the end; every borrow below is temporary.
        let boxed = unsafe { &mut *root };
        boxed.enlarge(2);
        boxed.max_var = 2;
        boxed.set_score(1, 5.0);
        boxed.set_score(2, 5.0);
        let mut heap: ScoreSchedule = Heap::new(ScoreSmaller::new(root));
        heap.push_back(1);
        heap.push_back(2);
        // Equal scores: 'a > b' tie-break, smaller index pops first.
        assert_eq!(heap.pop_front(), 1);
        assert_eq!(heap.pop_front(), 2);
        // SAFETY: the heap and 'boxed' borrow have ended; reclaim the
        // allocation exactly once.
        drop(unsafe { Box::from_raw(root) });
    }
}
