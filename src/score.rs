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
    /// so a pointer captured inside 'Internal::default' would dangle
    /// or point at the wrong object.  The embedded comparator therefore
    /// stores a null pointer as a sentinel and recovers its owning
    /// 'Internal' from its own address at comparison time: the address
    /// of this functor is the address of the 'less' field of the heap,
    /// which sits at the 'scores' field offset inside 'Internal'.
    /// This stays correct wherever the 'Internal' currently lives and
    /// needs no rebinding at the (many) score-heap call sites in other
    /// modules.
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
        if !self.internal.is_null() {
            return self.internal;
        }
        // A null-bound comparator is only created by 'embedded', which is
        // only used for 'Internal::scores'.  Its address is therefore the
        // address of the 'less' field of that heap, i.e.
        //   Internal + offset_of(scores) + less_offset + offset_of(internal).
        // The offsets are compile-time constants ('offset_of!' is a const
        // expression); the debug assertions below prove the arithmetic
        // stays inside each enclosing object if the layout ever drifts.
        debug_assert!(
            std::mem::offset_of!(Internal, scores)
                + Heap::<ScoreSmaller>::less_offset()
                + std::mem::offset_of!(ScoreSmaller, internal)
                + std::mem::size_of::<*mut Internal>()
                <= std::mem::size_of::<Internal>()
        );
        debug_assert!(
            Heap::<ScoreSmaller>::less_offset() + std::mem::size_of::<ScoreSmaller>()
                <= std::mem::size_of::<Heap<ScoreSmaller>>()
        );
        debug_assert!(
            std::mem::offset_of!(ScoreSmaller, internal)
                + std::mem::size_of::<*mut Internal>()
                <= std::mem::size_of::<ScoreSmaller>()
        );
        let offset = std::mem::offset_of!(Internal, scores)
            + Heap::<ScoreSmaller>::less_offset()
            + std::mem::offset_of!(ScoreSmaller, internal);
        let slot = std::ptr::addr_of!(self.internal).cast::<u8>();
        // SAFETY: 'self' is the 'less' field of the 'scores' heap embedded
        // in an 'Internal' (the only way to obtain a null-bound
        // comparator), and 'offset' is exactly the byte distance back to
        // that 'Internal'; the assertions above show the distance is
        // within the enclosing objects.  'sub' preserves the provenance
        // of the field reference instead of round-tripping through
        // 'usize'.
        let owner = unsafe { slot.sub(offset) as *mut Internal };
        debug_assert!(!owner.is_null());
        debug_assert_eq!(owner as usize % std::mem::align_of::<Internal>(), 0);
        owner
    }
}

impl Less for ScoreSmaller {
    #[inline]
    fn less(&self, a: u32, b: u32) -> bool {
        // 'score_smaller::operator()' in legacy/src/internal.hpp.
        // The asserts there are C++ 'assert', i.e. disabled under
        // -DNDEBUG, hence 'debug_assert!' here.
        let internal = self.owner();
        debug_assert!(!internal.is_null());
        // SAFETY: 'owner' returns the live 'Internal' containing this
        // comparator (see above); 'a'/'b' are checked against 'max_var'
        // before 'stab' is indexed.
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
        assert_eq!(self.level, 0);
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
        let mut boxed = Box::new(Internal::default());
        boxed.enlarge(2);
        boxed.max_var = 2;
        boxed.set_score(1, 5.0);
        boxed.set_score(2, 5.0);
        let ptr = &mut *boxed as *mut Internal;
        let mut heap: ScoreSchedule = Heap::new(ScoreSmaller::new(ptr));
        heap.push_back(1);
        heap.push_back(2);
        // Equal scores: 'a > b' tie-break, smaller index pops first.
        assert_eq!(heap.pop_front(), 1);
        assert_eq!(heap.pop_front(), 2);
    }
}
