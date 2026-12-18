// Ported from legacy/src/exttoint.cpp and legacy/src/exttoint.hpp
// (the 'ExtToInt' external-to-internal literal mapping).
//
// In the C++ code 'ExtToInt' is a member ('External::e2i') of the
// 'External' communication layer between 'Solver' and 'Internal'.  It
// maps external variable indices to internal literals, using a dense
// vector ('array_hashmap') while the covered index range is not too
// sparse, and switching to a hash map once a check finds that at most
// 3/4 of the indices up to the current maximum are actually used.  This
// keeps the common (dense, SMT-like) case fast while still allowing a
// CNF with a single literal of size 1000000.
//
// Deviations / adaptations to the Rust port:
//  * The Rust port keeps the external state on 'Internal' itself (see
//    'src/restore.rs', 'src/extend.rs', 'src/internal.rs': the fields
//    'e2i'/'i2e'/'ervars'/'ext_max_var'), and 'Internal' has no
//    'ExtToInt' field yet ('internal.rs' is out of scope for this
//    port).  'ExtToInt' below is therefore a faithful standalone
//    struct, and the 'Internal' methods at the end of this file are
//    the bridge to the existing vector-backed 'Internal::e2i' field:
//    they implement the vector representation only (the hash-map
//    switch is not applied to 'Internal::e2i', which is always a
//    'Vec<i32>').  Once 'Internal' gains an 'ExtToInt' field the
//    standalone struct can be stored there unchanged.
//  * 'ExtToInt::new' copies 'varinitswitch'/'varswitchscale' from
//    'internal->opts' into 'limit_to_check'/'incremental_scaling'
//    (as the C++ 'External' constructor does), falling back to the
//    option defaults (1000000 and 20) for a null 'internal' or when
//    explicit limits are given to 'new_with_limits'.
//  * 'compress'/'maybe_compress' maintain the two counters on the
//    struct itself (for standalone use/testing) and also increment
//    'internal->stats.exttointswitched'/'exttointchecked' when the
//    back-pointer is non-null, as upstream does.
//  * The C++ 'hashmap<int, int, ...>' ('hashmap.hpp', open addressing
//    with the 'IntFirstHash'/'IntSecondHash' hash functions and
//    '(0, 0)' tombstones) is represented by a 'std::collections::
//    HashMap'.  Iteration over 'h_e2i' therefore yields only live
//    entries in arbitrary order, instead of the raw table including
//    tombstone slots; use 'pairs()' for a deterministic (sorted)
//    snapshot.  The 'IntFirstHash'/'IntSecondHash'/'IntTumb'/
//    'IntEqualTo' functors are ported below as unit structs.
//  * 'compress' deliberately does not clear 'vec_e2i', exactly as in
//    C++ (the vector table becomes stale but is retained); only the
//    empty-vector branch of 'insert' erases it.
//  * Arithmetic that could overflow 'i32' in C++ (the geometric
//    rescaling of 'limit_to_check' and '(max_var * 3) / 4' in
//    'maybe_compress') is computed in 'i64' here and clamped, which
//    only differs where the C++ code would overflow.

use crate::internal::Internal;
use std::collections::HashMap;
use std::ops::Index as StdIndex;

/*========================================================================*/
// Hash functors of 'exttoint.hpp' ('hashmap.hpp' instantiations).

/// First hash function for integers ('IntFirstHash').
#[derive(Clone, Copy, Debug, Default)]
pub struct IntFirstHash;

impl IntFirstHash {
    pub fn hash(&self, el: i32) -> usize {
        el as usize
    }
}

/// Second hash function for integers, used when the first hashing
/// function collides ('IntSecondHash').  The result is always odd.
#[derive(Clone, Copy, Debug, Default)]
pub struct IntSecondHash;

impl IntSecondHash {
    pub fn hash(&self, el: i32) -> usize {
        (321321353usize.wrapping_mul(el as usize)) | 1
    }
}

/// Default (tombstone) value of the hash map ('IntTumb').
#[derive(Clone, Copy, Debug, Default)]
pub struct IntTumb;

impl IntTumb {
    pub fn tumb(&self) -> (i32, i32) {
        (0, 0)
    }
}

/// Equality on integers ('IntEqualTo').
#[derive(Clone, Copy, Debug, Default)]
pub struct IntEqualTo;

impl IntEqualTo {
    pub fn equal(&self, a: i32, b: i32) -> bool {
        a == b
    }
}

/*========================================================================*/

/// Default for 'limit_to_check' (the C++ 'varinitswitch' default).
pub const DEFAULT_LIMIT_TO_CHECK: i32 = 1_000_000;
/// Default for 'incremental_scaling' (the C++ 'varswitchscale' default).
pub const DEFAULT_INCREMENTAL_SCALING: i32 = 20;

/// The external-to-internal literal mapping ('ExtToInt' in C++).
pub struct ExtToInt {
    /// Back-pointer to the internal solver (only used for the
    /// statistics in C++), kept for API compatibility; may be null.
    pub internal: *mut Internal,
    /// Are we using a hash map or still a vector?
    pub use_hash_map: bool,
    /// Hash map mapping external 'idx' to internal 'ilit'
    /// ('h_e2i' in C++).
    pub h_e2i: HashMap<i32, i32>,
    /// Vector ('array_hashmap' table) mapping external 'idx' to
    /// internal 'ilit' ('vec_e2i.table' in C++).  Index 0 is unused
    /// (it is kept, as in C++, so indices line up with literals).
    pub vec_e2i: Vec<i32>,
    /// Limit to check when adding literals to switch from vector to
    /// hash map.
    pub limit_to_check: i32,
    /// Geometric reason (in percent) for increasing the limit to check.
    pub incremental_scaling: i32,
    /// Number of 'maybe_compress' checks ('stats.exttointchecked').
    pub exttointchecked: i64,
    /// Number of actual switches to the hash map
    /// ('stats.exttointswitched').
    pub exttointswitched: i64,
}

impl Default for ExtToInt {
    fn default() -> Self {
        Self::new_with_limits(
            std::ptr::null_mut(),
            DEFAULT_LIMIT_TO_CHECK,
            DEFAULT_INCREMENTAL_SCALING,
        )
    }
}

impl ExtToInt {
    /// Create a mapping for 'internal', copying 'varinitswitch' /
    /// 'varswitchscale' from its options (the option defaults when
    /// 'internal' is null).
    pub fn new(internal: *mut Internal) -> Self {
        if internal.is_null() {
            return Self::new_with_limits(
                internal,
                DEFAULT_LIMIT_TO_CHECK,
                DEFAULT_INCREMENTAL_SCALING,
            );
        }
        let (limit, scaling) = unsafe {
            (
                (*internal).opts.varinitswitch,
                (*internal).opts.varswitchscale,
            )
        };
        Self::new_with_limits(internal, limit, scaling)
    }

    /// Create a mapping with explicit 'limit_to_check' and
    /// 'incremental_scaling' (the values the C++ 'External'
    /// constructor copies from 'internal->opts').
    pub fn new_with_limits(
        internal: *mut Internal,
        limit_to_check: i32,
        incremental_scaling: i32,
    ) -> Self {
        ExtToInt {
            internal,
            use_hash_map: false,
            h_e2i: HashMap::new(),
            vec_e2i: Vec::new(),
            limit_to_check,
            incremental_scaling,
            exttointchecked: 0,
            exttointswitched: 0,
        }
    }

    /// 'array_hashmap::insert': grow the vector table (with zeros) so
    /// that index 'k' exists, then store 'el' there.
    fn vec_insert(&mut self, k: i32, el: i32) {
        debug_assert!(k >= 0);
        let idx = k as usize;
        if idx >= self.vec_e2i.len() {
            self.vec_e2i.resize(idx + 1, 0);
        }
        self.vec_e2i[idx] = el;
    }

    /// Returns the corresponding ilit or the default value
    /// ('find_or_default' in C++).
    pub fn find_or_default(&self, key: i32, default_el: i32) -> i32 {
        if self.use_hash_map {
            // In C++ a missing key yields the tombstone pair (0, 0),
            // whose first component is 0, so 'key == 0' also yields
            // the default even if (0, x) was stored.
            if key == 0 {
                return default_el;
            }
            match self.h_e2i.get(&key) {
                Some(&v) => v,
                None => default_el,
            }
        } else {
            // The C++ check casts to 'size_t', so negative keys also
            // yield the default.
            if key < 0 || (key as usize) >= self.vec_e2i.len() {
                return default_el;
            }
            self.vec_e2i[key as usize]
        }
    }

    /// Compress the representation from a vector to the hash map
    /// ('compress' in 'exttoint.cpp').
    fn compress(&mut self) {
        debug_assert!(!self.use_hash_map);
        for (evar, &ilit) in self.vec_e2i.iter().enumerate() {
            if ilit != 0 {
                self.h_e2i.insert(evar as i32, ilit);
            }
        }
        self.exttointswitched += 1;
        if !self.internal.is_null() {
            unsafe { (*self.internal).stats.exttointswitched += 1 };
        }
        self.use_hash_map = true;
    }

    /// Check if we need to compress the representation or not
    /// ('maybe_compress' in 'exttoint.cpp'): switch to the hash map
    /// iff at most 3/4 of the indices in '[0, max_var]' are used.
    pub fn maybe_compress(&mut self, max_var: i32) {
        if self.use_hash_map {
            return;
        }
        self.exttointchecked += 1;
        if !self.internal.is_null() {
            unsafe { (*self.internal).stats.exttointchecked += 1 };
        }
        if max_var < 0 {
            return;
        }
        debug_assert!((max_var as usize) < self.vec_e2i.len());
        let threshold = ((max_var as i64) * 3) / 4;
        let mut count: i64 = 0;
        for i in 0..=max_var {
            if self.vec_e2i[i as usize] != 0 {
                count += 1;
            }
            if count > threshold {
                return;
            }
        }
        // The second (post-loop) check of the C++ code is unreachable
        // dead code and is kept only implicitly by the early return
        // above.
        if count > threshold {
            return;
        }
        self.compress();
    }

    /// Returns the corresponding ilit, assuming that there is an ilit
    /// ('operator[]' in C++).  Panics (like the C++ assertions) if
    /// there is none.
    pub fn at(&self, i: i32) -> i32 {
        if self.use_hash_map {
            match self.h_e2i.get(&i) {
                Some(&v) => {
                    debug_assert!(v != 0);
                    v
                }
                None => panic!("ExtToInt operator[]: no mapping for {}", i),
            }
        } else {
            debug_assert!(i > 0 && (i as usize) < self.vec_e2i.len());
            self.vec_e2i[i as usize]
        }
    }

    /// Update the mapping ('update' in C++).  The key must already
    /// exist (as asserted by the C++ 'array_hashmap'/'hashmap'
    /// 'update' functions).
    pub fn update(&mut self, i: i32, j: i32) {
        if self.use_hash_map {
            debug_assert!(self.h_e2i.contains_key(&i));
            self.h_e2i.insert(i, j);
        } else {
            debug_assert!(i >= 0 && (i as usize) < self.vec_e2i.len());
            self.vec_e2i[i as usize] = j;
        }
    }

    /// Insert the elit mapping it to the ilit 'j' ('insert' in C++).
    /// Beyond 'limit_to_check' the density of the vector representation
    /// is (re-)checked, geometrically less often, and the mapping may
    /// switch to the hash map.
    pub fn insert(&mut self, i: i32, j: i32) {
        if self.use_hash_map {
            self.h_e2i.insert(i, j);
            return;
        }

        if i > self.limit_to_check {
            // Ensure that we do not test too often when adding
            // literals one-by-one.
            if self.limit_to_check <= i32::MAX / 100 {
                let inc = (self.incremental_scaling as i64 * self.limit_to_check as i64) / 100;
                let new_limit = self.limit_to_check as i64 + inc;
                self.limit_to_check = if new_limit > i32::MAX as i64 {
                    i32::MAX
                } else if new_limit < i32::MIN as i64 {
                    i32::MIN
                } else {
                    new_limit as i32
                };
            } else {
                self.limit_to_check = i32::MAX;
            }
            debug_assert!(self.limit_to_check != 0);
            if !self.vec_e2i.is_empty() {
                self.maybe_compress((self.vec_e2i.len() - 1) as i32);
                if self.use_hash_map {
                    self.h_e2i.insert(i, j);
                } else {
                    self.vec_insert(i, j);
                }
            } else {
                self.use_hash_map = true;
                self.vec_e2i.clear(); // 'erase_vector (vec_e2i.table)'
                self.h_e2i.insert(i, j);
            }
            return;
        }
        self.vec_insert(i, j);
    }

    /// Find, mimicking the iterator from hash maps ('find' in C++):
    /// returns '(key, value)' if present and '(0, 0)' otherwise.  In
    /// vector mode an in-range zero entry still yields '(key, 0)',
    /// as in 'array_hashmap::find'.
    pub fn find(&self, i: i32) -> (i32, i32) {
        if self.use_hash_map {
            match self.h_e2i.get(&i) {
                Some(&v) => (i, v),
                None => IntTumb.tumb(),
            }
        } else if i < 0 || (i as usize) >= self.vec_e2i.len() {
            (0, 0)
        } else {
            (i, self.vec_e2i[i as usize])
        }
    }

    /// Is the container empty? ('empty' in C++)
    pub fn empty(&self) -> bool {
        if self.use_hash_map {
            self.h_e2i.is_empty()
        } else {
            self.vec_e2i.is_empty()
        }
    }

    /// Snapshot of all '(external index, internal literal)' pairs, as
    /// iterated by the C++ callers in 'cadical.cpp'/'extprop.cpp':
    /// in vector mode the pairs '(i, vec[i])' for 'i = 1..len'
    /// (including zero entries; callers filter them), in hash-map
    /// mode the live entries sorted by key (the C++ iteration order
    /// is the raw hash-table order).
    pub fn pairs(&self) -> Vec<(i32, i32)> {
        if self.use_hash_map {
            let mut v: Vec<(i32, i32)> =
                self.h_e2i.iter().map(|(&k, &el)| (k, el)).collect();
            v.sort_by_key(|&(k, _)| k);
            v.retain(|&(k, _)| k != 0);
            v
        } else {
            (1..self.vec_e2i.len())
                .map(|i| (i as i32, self.vec_e2i[i]))
                .collect()
        }
    }
}

/// 'operator[]' of 'ExtToInt' (see 'ExtToInt::at').
impl StdIndex<i32> for ExtToInt {
    type Output = i32;

    fn index(&self, i: i32) -> &i32 {
        if self.use_hash_map {
            match self.h_e2i.get(&i) {
                Some(v) => {
                    debug_assert!(*v != 0);
                    v
                }
                None => panic!("ExtToInt operator[]: no mapping for {}", i),
            }
        } else {
            debug_assert!(i > 0 && (i as usize) < self.vec_e2i.len());
            &self.vec_e2i[i as usize]
        }
    }
}

/*========================================================================*/
// Bridge to the vector-backed 'Internal::e2i' field of the Rust port
// (see the header comment).  'Internal::e2i' stores the positive
// internal literal for an external index ('eidx', 'abs (elit)') and
// index 0 is unused, exactly like 'vec_e2i.table' above; the hash-map
// representation is only available through the standalone 'ExtToInt'.

impl Internal {
    /// Snapshot of 'Internal::e2i' as a standalone vector-mode
    /// 'ExtToInt' (with the C++ default limits).
    pub fn make_exttoint(&self) -> ExtToInt {
        // No back-pointer: this is a detached snapshot of a shared
        // 'Internal', so it must not be able to mutate the solver's
        // statistics later.  Deriving a '*mut' from '&self' (as the old
        // code did) only carries SharedReadOnly provenance and any later
        // write through it would be UB (Miri).  The limits are copied
        // read-only, exactly as 'ExtToInt::new' did.
        let mut e = ExtToInt::new_with_limits(
            std::ptr::null_mut(),
            self.opts.varinitswitch,
            self.opts.varswitchscale,
        );
        e.vec_e2i = self.e2i.clone();
        e
    }

    /// 'ExtToInt::find_or_default' on the vector-backed
    /// 'Internal::e2i' field.
    pub fn e2i_find_or_default(&self, key: i32, default_el: i32) -> i32 {
        if key < 0 || (key as usize) >= self.e2i.len() {
            return default_el;
        }
        self.e2i[key as usize]
    }

    /// 'ExtToInt::find' on the vector-backed 'Internal::e2i' field.
    pub fn e2i_find(&self, i: i32) -> (i32, i32) {
        if i < 0 || (i as usize) >= self.e2i.len() {
            (0, 0)
        } else {
            (i, self.e2i[i as usize])
        }
    }

    /// 'ExtToInt::operator[]' on the vector-backed 'Internal::e2i'
    /// field; asserts that the index is in range, as in C++.
    pub fn e2i_at(&self, i: i32) -> i32 {
        debug_assert!(i > 0 && (i as usize) < self.e2i.len());
        self.e2i[i as usize]
    }

    /// 'ExtToInt::update' on the vector-backed 'Internal::e2i' field;
    /// the index must already exist ('array_hashmap::update').
    pub fn e2i_update(&mut self, i: i32, j: i32) {
        debug_assert!(i >= 0 && (i as usize) < self.e2i.len());
        self.e2i[i as usize] = j;
    }

    /// 'ExtToInt::insert' (vector branch) on the vector-backed
    /// 'Internal::e2i' field: grows the table with zeros if needed.
    pub fn e2i_insert(&mut self, i: i32, j: i32) {
        debug_assert!(i >= 0);
        let idx = i as usize;
        if idx >= self.e2i.len() {
            self.e2i.resize(idx + 1, 0);
        }
        self.e2i[idx] = j;
    }

    /// 'ExtToInt::empty' on the vector-backed 'Internal::e2i' field.
    pub fn e2i_empty(&self) -> bool {
        self.e2i.is_empty()
    }

    /// Whether the density check of 'ExtToInt::maybe_compress' would
    /// compress a vector table of this shape: true iff at most 3/4 of
    /// the entries in '[0, max_var]' are non-zero.  (On 'Internal'
    /// itself there is no hash-map representation to switch to yet,
    /// see the header comment.)
    pub fn e2i_would_compress(&self, max_var: i32) -> bool {
        if max_var < 0 {
            return false;
        }
        debug_assert!((max_var as usize) < self.e2i.len());
        let threshold = ((max_var as i64) * 3) / 4;
        let mut count: i64 = 0;
        for i in 0..=max_var {
            if self.e2i[i as usize] != 0 {
                count += 1;
            }
            if count > threshold {
                return false;
            }
        }
        count <= threshold
    }
}

/*========================================================================*/

#[cfg(test)]
mod tests {
    use super::*;

    fn small(limit: i32) -> ExtToInt {
        ExtToInt::new_with_limits(std::ptr::null_mut(), limit, 20)
    }

    #[test]
    fn test_hash_functors() {
        assert_eq!(IntFirstHash.hash(7), 7usize);
        assert_eq!(IntFirstHash.hash(-1), usize::MAX);
        // The second hash is always odd (a valid probing step).
        for el in [-3, -1, 0, 1, 2, 1000000] {
            assert_eq!(IntSecondHash.hash(el) & 1, 1);
        }
        assert_eq!(IntTumb.tumb(), (0, 0));
        assert!(IntEqualTo.equal(3, 3));
        assert!(!IntEqualTo.equal(3, -3));
    }

    #[test]
    fn test_vector_insert_find_update() {
        let mut e = small(100);
        assert!(e.empty());
        assert_eq!(e.find_or_default(5, -1), -1);
        assert_eq!(e.find(5), (0, 0));

        e.insert(1, 10);
        e.insert(3, 30);
        assert!(!e.empty());
        assert_eq!(e.vec_e2i, vec![0, 10, 0, 30]);
        assert_eq!(e.find_or_default(1, -1), 10);
        assert_eq!(e.find_or_default(2, -1), 0);
        assert_eq!(e.find_or_default(100, -1), -1);
        assert_eq!(e.find_or_default(-2, -1), -1);
        assert_eq!(e.find(3), (3, 30));
        assert_eq!(e.find(2), (2, 0)); // in-range zero entry
        assert_eq!(e.at(1), 10);
        assert_eq!(e[3], 30);

        e.update(3, 31);
        assert_eq!(e.at(3), 31);
        assert_eq!(
            e.pairs(),
            vec![(1, 10), (2, 0), (3, 31)]
        );
        assert!(!e.use_hash_map);
    }

    #[test]
    fn test_sparse_insert_switches_to_hash_map() {
        let mut e = small(4);
        e.insert(1, 11);
        e.insert(2, 22);
        e.insert(3, 33);
        // vec = [0, 11, 22, 33], len 4.  Inserting beyond the limit
        // checks density up to max_var = 3: count 3 > (3*3)/4 = 2, so
        // the check returns early without compressing.
        e.insert(100, 7);
        assert!(!e.use_hash_map);
        assert!(e.exttointchecked >= 1);
        assert_eq!(e.exttointswitched, 0);
        assert_eq!(e.at(100), 7);

        // Sparse from the start: count 2 in [0, 5], threshold 3.
        let mut s = small(4);
        s.insert(1, 11);
        s.insert(5, 55);
        assert_eq!(s.vec_e2i.len(), 6);
        s.insert(1000, 7);
        assert!(s.use_hash_map);
        assert_eq!(s.exttointswitched, 1);
        assert_eq!(s.find_or_default(1, -1), 11);
        assert_eq!(s.find_or_default(5, -1), 55);
        assert_eq!(s.find_or_default(1000, -1), 7);
        assert_eq!(s.find_or_default(2, -1), -1);
        assert_eq!(s.find_or_default(0, -1), -1);
        assert_eq!(s.find(1000), (1000, 7));
        assert_eq!(s.find(2), (0, 0));
        assert_eq!(s.pairs(), vec![(1, 11), (5, 55), (1000, 7)]);
        // The stale vector table is retained, as in C++ 'compress'.
        assert_eq!(s.vec_e2i.len(), 6);

        // Updates and inserts keep working in hash-map mode.
        s.update(5, 56);
        assert_eq!(s.at(5), 56);
        s.insert(2000, 8);
        assert_eq!(s.at(2000), 8);
        assert!(!s.empty());
    }

    #[test]
    fn test_dense_insert_does_not_switch_and_limit_grows() {
        let mut e = small(4);
        // Dense table [x, 1, 2, 3, 4]: count in [0, 4] is 5 > 3.
        e.insert(0, 99);
        e.insert(1, 1);
        e.insert(2, 2);
        e.insert(3, 3);
        e.insert(4, 4);
        let before = e.exttointchecked;
        e.insert(100, 7);
        assert!(!e.use_hash_map);
        assert_eq!(e.exttointswitched, 0);
        assert!(e.exttointchecked > before);
        // Geometric rescaling: 4 + (20 * 4) / 100 = 4 (integer
        // truncation), so the limit is unchanged here.
        assert_eq!(e.limit_to_check, 4);
        assert_eq!(e.at(100), 7);

        // With a limit where the 20% growth is visible.
        let mut g = small(100);
        g.insert(1, 1);
        g.insert(150, 2);
        assert_eq!(g.limit_to_check, 120);
    }

    #[test]
    fn test_first_insert_beyond_limit_uses_hash_map_directly() {
        let mut e = small(4);
        e.insert(1_000_000, 42);
        assert!(e.use_hash_map);
        assert!(e.vec_e2i.is_empty());
        assert_eq!(e.exttointswitched, 0); // no 'compress' happened
        assert_eq!(e.at(1_000_000), 42);
        assert_eq!(e.find_or_default(1, -1), -1);
    }

    #[test]
    fn test_maybe_compress_directly() {
        let mut e = small(100);
        e.insert(2, 22);
        e.insert(4, 44);
        // [0, 0, 22, 0, 44]: count 2 <= (4*3)/4 = 3 -> compress.
        e.maybe_compress(4);
        assert!(e.use_hash_map);
        assert_eq!(e.exttointchecked, 1);
        assert_eq!(e.exttointswitched, 1);
        // A second check is a no-op in hash-map mode.
        e.maybe_compress(4);
        assert_eq!(e.exttointchecked, 1);
    }

    #[test]
    fn test_internal_bridge() {
        let mut internal = Internal::default();
        assert!(internal.e2i_empty());
        internal.e2i_insert(1, 10);
        internal.e2i_insert(3, 30);
        assert!(!internal.e2i_empty());
        assert_eq!(internal.e2i_find_or_default(1, -1), 10);
        assert_eq!(internal.e2i_find_or_default(9, -1), -1);
        assert_eq!(internal.e2i_find_or_default(-1, -1), -1);
        assert_eq!(internal.e2i_find(3), (3, 30));
        assert_eq!(internal.e2i_find(9), (0, 0));
        assert_eq!(internal.e2i_at(1), 10);
        internal.e2i_update(3, 31);
        assert_eq!(internal.e2i_at(3), 31);

        // [0, 10, 0, 31]: count 2 <= (3*3)/4 = 2 -> would compress.
        assert!(internal.e2i_would_compress(3));
        internal.e2i_insert(2, 20);
        assert!(!internal.e2i_would_compress(3));

        let snap = internal.make_exttoint();
        assert!(!snap.use_hash_map);
        assert_eq!(snap.vec_e2i, internal.e2i);
        assert_eq!(snap.limit_to_check, DEFAULT_LIMIT_TO_CHECK);
        assert_eq!(snap.incremental_scaling, DEFAULT_INCREMENTAL_SCALING);
    }
}
