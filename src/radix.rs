// Ported from legacy/src/radix.hpp
//
// This is a faithful port of the C++ bounded-mask skipping radix sort:
//   * 'lower' / 'upper' are the bitwise AND / OR of all ranks, computed
//     on the first pass.  Once 'bounded', any byte position 'i' for which
//     '(lower & mask_i) == (upper & mask_i)' is uniform across all keys
//     and the whole pass is skipped (no counting, no scattering).
//   * A pass whose byte sequence in the current buffer is already
//     non-decreasing ('sorted') is likewise skipped without scattering.
//   * Passes ping-pong between the input slice and one scratch buffer,
//     so there is at most one final copy-back (only when the data ends
//     up in the scratch buffer), instead of a copy-back after every
//     pass.  The scratch buffer is allocated lazily on the first
//     scattering pass, as upstream.
//   * Only the bucket range used by the previous pass is re-zeroed
//     ('masked_lower..=masked_upper'); this is sound by the invariant
//     that, before a pass, every bucket outside the previous pass's
//     range is already zero (see the discussion in the port notes:
//     a pass zeroes its predecessor's range, counts/prefixes only its
//     own range, and leaves everything else untouched-and-zero).
//   * Stability: every scattering pass is a stable LSD counting pass
//     (elements are placed in input order into increasing bucket
//     positions), and skipped passes do not reorder anything, so equal
//     ranks keep their original relative order.  This matters where
//     ties are expected, e.g. bumped timestamps in 'bump_variables'.

#![forbid(unsafe_code)]

pub struct PointerRank;

impl PointerRank {
    pub fn rank(&self, ptr: usize) -> u64 {
        ptr as u64
    }
}

fn count_pass<T, F>(
    src: &[T],
    shift: u32,
    count: &mut [usize; 256],
    rank: &mut F,
    bounded: bool,
    lower: &mut u64,
    upper: &mut u64,
) -> bool
where
    T: Clone,
    F: FnMut(&T) -> u64,
{
    let mut sorted = true;
    let mut last: u64 = 0;
    for x in src {
        let r = rank(x);
        if !bounded {
            *lower &= r;
            *upper |= r;
        }
        let m = ((r >> shift) & 0xff) as usize;
        // Upstream: 'if (sorted && last > m) sorted = false; else last = m;'
        if sorted && last > m as u64 {
            sorted = false;
        } else {
            last = m as u64;
        }
        count[m] += 1;
    }
    sorted
}

fn scatter_pass<T, F>(
    src: &[T],
    dst: &mut [T],
    shift: u32,
    count: &mut [usize; 256],
    rank: &mut F,
) where
    T: Clone,
    F: FnMut(&T) -> u64,
{
    for x in src {
        let m = ((rank(x) >> shift) & 0xff) as usize;
        dst[count[m]] = x.clone();
        count[m] += 1;
    }
}

fn rsort_impl<T, F>(data: &mut [T], rank: &mut F)
where
    T: Clone,
    F: FnMut(&T) -> u64,
{
    let n = data.len();
    if n <= 1 {
        return;
    }

    let mut scratch: Option<Vec<T>> = None;
    let mut count = [0usize; 256];

    let mut lower: u64 = u64::MAX; // '~0' upstream
    let mut upper: u64 = 0;
    let mut bounded = false;
    let mut using_v = false; // current source buffer is the scratch ('v')

    let mut masked_lower = 0usize;
    let mut masked_upper = 255usize;

    // Rank type is 'u64', so at most eight byte passes (upstream:
    // '8 * sizeof (rank (*first))').
    for pass in 0..8u32 {
        let shift = pass * 8;
        let shifted_mask = 0xffu64 << shift;

        if bounded && (lower & shifted_mask) == (upper & shifted_mask) {
            continue;
        }

        // Zero only the previous pass's bucket range (see header note).
        for c in count[masked_lower..=masked_upper].iter_mut() {
            *c = 0;
        }

        let sorted = if using_v {
            count_pass(
                scratch.as_deref().expect("scratch initialized when using_v"),
                shift,
                &mut count,
                rank,
                bounded,
                &mut lower,
                &mut upper,
            )
        } else {
            count_pass(data, shift, &mut count, rank, bounded, &mut lower, &mut upper)
        };

        masked_lower = ((lower >> shift) & 0xff) as usize;
        masked_upper = ((upper >> shift) & 0xff) as usize;

        if !bounded {
            bounded = true;
            if (lower & shifted_mask) == (upper & shifted_mask) {
                continue;
            }
        }

        if sorted {
            continue;
        }

        // Prefix sums over this byte's bucket range.
        let mut pos = 0usize;
        for j in masked_lower..=masked_upper {
            let delta = count[j];
            count[j] = pos;
            pos += delta;
        }

        if scratch.is_none() {
            scratch = Some(vec![data[0].clone(); n]);
        }

        if using_v {
            let scr = scratch.as_deref().expect("scratch initialized");
            scatter_pass(scr, data, shift, &mut count, rank);
            using_v = false;
        } else {
            let dst = &mut scratch.as_mut().expect("scratch initialized")[..];
            scatter_pass(data, dst, shift, &mut count, rank);
            using_v = true;
        }
    }

    if using_v {
        // Single final copy-back from the scratch buffer.
        let scr = scratch.as_deref().expect("scratch initialized when using_v");
        for i in 0..n {
            data[i] = scr[i].clone();
        }
    }

    // debug check
    #[cfg(debug_assertions)]
    {
        for i in 0..n - 1 {
            debug_assert!(rank(&data[i]) <= rank(&data[i + 1]));
        }
    }
}

pub fn rsort<T, F>(data: &mut [T], mut rank: F)
where
    T: Clone,
    F: FnMut(&T) -> u64,
{
    rsort_impl(data, &mut rank);
}

/// Specialized radix sort for '(rank, literal)' pairs: the rank is
/// already stored in '.0', so no rank recomputation (such as a trail /
/// level table lookup) is needed on any pass -- reading '.0' is the
/// whole rank function.  Used by the per-conflict sorts in
/// 'analyze.rs', 'minimize.rs' and 'shrink.rs'.
pub fn rsort_pairs(data: &mut [(u64, i32)]) {
    rsort_impl(data, &mut |p: &(u64, i32)| p.0);
}

/// 'MSORT' for '(rank, literal)' pairs: stable standard sort up to
/// 'limit' elements (matching the stability of the radix path), radix
/// sort above it.
pub fn msort_pairs(limit: usize, data: &mut [(u64, i32)]) {
    if data.len() <= limit {
        // 'sort_by' is stable in Rust, so ties keep their input order
        // exactly as the radix path (and upstream 'std::sort' callers
        // that rely on stable behaviour for equal ranks) require.
        data.sort_by(|a, b| a.0.cmp(&b.0));
    } else {
        rsort_pairs(data);
    }
}

pub fn msort<T, F, G>(limit: usize, data: &mut [T], mut rank: F, less: G)
where
    T: Clone,
    F: FnMut(&T) -> u64,
    G: Fn(&T, &T) -> bool,
{
    let n = data.len();
    if n <= limit {
        // insertion-ish via sort_by not available easily; do simple stable? use sort_by
        data.sort_by(|a, b| {
            if less(a, b) {
                std::cmp::Ordering::Less
            } else if less(b, a) {
                std::cmp::Ordering::Greater
            } else {
                std::cmp::Ordering::Equal
            }
        });
    } else {
        rsort_impl(data, &mut rank);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Reference: Rust's stable sort by rank.  Radix output must match
    // it exactly, including the relative order of equal-rank elements
    // (stability), for every pattern below.
    fn check_pairs(input: &[(u64, i32)]) {
        let mut expected: Vec<(u64, i32)> = input.to_vec();
        expected.sort_by_key(|p| p.0); // stable

        let mut got = input.to_vec();
        rsort_pairs(&mut got);
        assert_eq!(got, expected, "rsort_pairs mismatch for len {}", input.len());

        let mut got_generic = input.to_vec();
        rsort(&mut got_generic, |p| p.0);
        assert_eq!(
            got_generic, expected,
            "generic rsort mismatch for len {}",
            input.len()
        );

        // msort_pairs below the limit (stable std sort) and with
        // limit 0 (pure radix) must agree with the reference too.
        let mut got_small = input.to_vec();
        msort_pairs(usize::MAX, &mut got_small);
        assert_eq!(got_small, expected, "msort_pairs(small) mismatch");

        let mut got_radix = input.to_vec();
        msort_pairs(0, &mut got_radix);
        assert_eq!(got_radix, expected, "msort_pairs(radix) mismatch");
    }

    fn gen(n: usize, mut state: u64, f: impl Fn(u64, usize) -> u64) -> Vec<(u64, i32)> {
        let mut v = Vec::with_capacity(n);
        for i in 0..n {
            // xorshift64*, deterministic
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            v.push((f(state, i), i as i32));
        }
        v
    }

    #[test]
    fn rsort_pairs_empty_and_singleton() {
        check_pairs(&[]);
        check_pairs(&[(7, 0)]);
        check_pairs(&[(2, 0), (1, 1)]);
    }

    #[test]
    fn rsort_pairs_all_equal_ranks_is_stable_no_reorder() {
        // Uniform in every byte: all passes are bounded-skipped.
        let v: Vec<(u64, i32)> = (0..50).map(|i| (42u64, i)).collect();
        check_pairs(&v);
        // Explicit stability: original order preserved verbatim.
        let mut got = v.clone();
        rsort_pairs(&mut got);
        assert_eq!(got, v);
    }

    #[test]
    fn rsort_pairs_ties_keep_original_order() {
        // Bumped-timestamp-like ties: many duplicates of small ranks.
        let v = gen(200, 0x1234_5678_9abc_def1, |s, _| s % 7);
        check_pairs(&v);
        let v = gen(200, 0xdead_beef_cafe_f00d, |s, _| (s >> 32) % 3);
        check_pairs(&v);
    }

    #[test]
    fn rsort_pairs_various_byte_patterns() {
        // Only low bytes vary (high bytes uniform zero -> skipped).
        check_pairs(&gen(300, 11, |s, _| s & 0xff));
        check_pairs(&gen(300, 22, |s, _| s & 0xffff));
        check_pairs(&gen(300, 33, |s, _| s & 0xff_ff_ff));
        // Middle / high bytes only varying.
        check_pairs(&gen(300, 44, |s, _| (s & 0xff) << 24));
        check_pairs(&gen(300, 55, |s, _| (s & 0xffff) << 40));
        check_pairs(&gen(300, 66, |s, _| (s & 0xff) << 56));
        // Byte0 range wide, byte1 range narrow (exercises the
        // masked-range re-zeroing invariant), and vice versa.
        check_pairs(&gen(300, 77, |s, _| (s & 0xff) | ((s >> 8) & 0x3) << 8));
        check_pairs(&gen(300, 88, |s, _| (s & 0x3) | ((s >> 8) & 0xff) << 8));
        check_pairs(&gen(
            300,
            99,
            |s, _| (s & 0xff) | ((s >> 8) & 0xff) << 16 | ((s >> 16) & 0x1) << 8,
        ));
        // Full 64-bit ranks.
        check_pairs(&gen(500, 0xfeed_face_1234_5678, |s, _| s));
        check_pairs(&gen(500, 0x0bad_f00d_8888_8888, |s, _| {
            // sparse duplicates in high byte
            (s & 0xff_ffff) | ((s >> 40) & 0x3) << 56
        }));
    }

    #[test]
    fn rsort_pairs_sorted_and_reverse_sorted() {
        let sorted: Vec<(u64, i32)> = (0..200).map(|i| ((i * 37 % 211) as u64, i)).collect();
        let mut sorted = sorted;
        sorted.sort_by_key(|p| p.0);
        // Re-stamp ids in sorted order insertion order does not matter;
        // check_pairs compares against the stable reference either way.
        check_pairs(&sorted);
        let mut rev = sorted.clone();
        rev.reverse();
        check_pairs(&rev);
    }

    #[test]
    fn rsort_pairs_many_seeds_and_byte_ranges() {
        // Deterministic sweep over seeds / sizes / byte-range shapes,
        // exercising the masked-range re-zeroing invariant across
        // scattering and skipped passes in combination.
        for seed in 0..40u64 {
            let base = 0x9e37_79b9_7f4a_7c15u64.wrapping_mul(seed + 1);
            let v = gen(137, base, |s, _| {
                (s & 0xff) | ((s >> 8) & 0xffff) << 16 | ((s >> 24) & 0x3) << 48
            });
            check_pairs(&v);
            let v = gen(64, base ^ 0xa5a5_5a5a_1234_5678, |s, _| {
                s % 977 // small ranks, many ties, non-power-of-two range
            });
            check_pairs(&v);
        }
    }

    #[test]
    fn rsort_generic_clone_only_element() {
        // Non-Copy element type through the generic API.
        let mut data: Vec<(u64, String)> = gen(100, 7, |s, _| s % 13)
            .into_iter()
            .map(|(r, i)| (r, format!("v{i}")))
            .collect();
        let mut expected = data.clone();
        expected.sort_by_key(|p| p.0);
        rsort(&mut data, |p| p.0);
        assert_eq!(data, expected);
    }
}
