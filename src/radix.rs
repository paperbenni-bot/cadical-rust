// Ported from legacy/src/radix.hpp

pub struct PointerRank;

impl PointerRank {
    pub fn rank(&self, ptr: usize) -> u64 {
        ptr as u64
    }
}

pub fn rsort<T, F>(data: &mut [T], mut rank: F)
where
    T: Clone,
    F: FnMut(&T) -> u64,
{
    let n = data.len();
    if n <= 1 {
        return;
    }

    let mut v: Vec<T> = vec![data[0].clone(); n];
    let mut count = [0usize; 256];

    for pass in 0..8usize {
        // reset counts
        for c in count.iter_mut() {
            *c = 0;
        }

        for x in data.iter() {
            let r = rank(x);
            let b = ((r >> (pass * 8)) & 0xff) as usize;
            count[b] += 1;
        }

        // prefix sums
        let mut pos = 0usize;
        for c in count.iter_mut() {
            let delta = *c;
            *c = pos;
            pos += delta;
        }

        for x in data.iter() {
            let r = rank(x);
            let b = ((r >> (pass * 8)) & 0xff) as usize;
            v[count[b]] = x.clone();
            count[b] += 1;
        }

        for i in 0..n {
            data[i] = v[i].clone();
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

pub fn msort<T, F, G>(limit: usize, data: &mut [T], mut rank: F, less: G)
where
    T: Clone,
    F: FnMut(&T) -> u64,
    G: Fn(&T, &T) -> bool,
{
    let n = data.len();
    if n <= limit {
        // insertion-ish via sort_by not available easily; do simple stable? use sort_by
        data.sort_by(|a, b| if less(a, b) { std::cmp::Ordering::Less } else if less(b, a) { std::cmp::Ordering::Greater } else { std::cmp::Ordering::Equal });
    } else {
        rsort(data, rank);
    }
    let _ = limit;
}
