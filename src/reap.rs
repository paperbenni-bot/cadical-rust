// Ported from legacy/src/reap.hpp and legacy/src/reap.cpp

// This implements a priority queue (max-heap of unsigned numbers) with the
// ability to remove the smallest element (the minimum). It is used in
// 'shrink' to implement a special kind of priority queue, which allows to
// push and pop in a specific order (see 'Reap' in the CaDiCaL paper).
//
// The 'buckets' of the reap: elements are distributed over 33 buckets
// according to the number of bits needed to represent the difference of an
// element and the last deleted element. Bucket '0' holds duplicates of
// 'last_deleted'. Popping finds the smallest non-empty bucket and extracts
// its minimum, redistributing the remaining elements of that bucket into
// lower buckets.
#![forbid(unsafe_code)]

#[derive(Clone)]
pub struct Reap {
    pub num_elements: usize,
    pub last_deleted: u32,
    pub min_bucket: u32,
    pub max_bucket: u32,
    pub buckets: [Vec<u32>; 33],
}

impl Default for Reap {
    fn default() -> Self {
        Reap {
            num_elements: 0,
            last_deleted: 0,
            min_bucket: 32,
            max_bucket: 0,
            buckets: std::array::from_fn(|_| Vec::new()),
        }
    }
}

fn leading_zeroes_of_unsigned(x: u32) -> u32 {
    if x != 0 {
        x.leading_zeros()
    } else {
        32
    }
}

impl Reap {
    pub fn new() -> Self {
        Reap::default()
    }

    pub fn init(&mut self) {
        for bucket in self.buckets.iter_mut() {
            bucket.clear();
        }
        debug_assert!(self.num_elements == 0);
        debug_assert!(self.last_deleted == 0);
        self.min_bucket = 32;
        debug_assert!(self.max_bucket == 0);
    }

    pub fn release(&mut self) {
        self.num_elements = 0;
        self.last_deleted = 0;
        self.min_bucket = 32;
        self.max_bucket = 0;
        for bucket in self.buckets.iter_mut() {
            bucket.clear();
        }
    }

    pub fn empty(&self) -> bool {
        self.num_elements == 0
    }

    pub fn size(&self) -> usize {
        self.num_elements
    }

    pub fn push(&mut self, e: u32) {
        debug_assert!(self.last_deleted <= e);
        let diff = e ^ self.last_deleted;
        let bucket = (32 - leading_zeroes_of_unsigned(diff)) as usize;
        self.buckets[bucket].push(e);
        if (self.min_bucket as usize) > bucket {
            self.min_bucket = bucket as u32;
        }
        if (self.max_bucket as usize) < bucket {
            self.max_bucket = bucket as u32;
        }
        debug_assert!(self.num_elements != usize::MAX);
        self.num_elements += 1;
    }

    pub fn clear(&mut self) {
        debug_assert!(self.max_bucket <= 32);
        for bucket in self.buckets.iter_mut() {
            bucket.clear();
        }
        self.num_elements = 0;
        self.last_deleted = 0;
        self.min_bucket = 32;
        self.max_bucket = 0;
    }

    pub fn pop(&mut self) -> u32 {
        debug_assert!(self.num_elements > 0);
        let mut i = self.min_bucket as usize;
        let res;
        loop {
            debug_assert!(i < 33);
            debug_assert!(i <= self.max_bucket as usize);
            if self.buckets[i].is_empty() {
                i += 1;
                self.min_bucket = i as u32;
                continue;
            }
            res = if i != 0 {
                let s = std::mem::take(&mut self.buckets[i]);
                let mut q = 0usize;
                let mut r = u32::MAX;
                for (p, &tmp) in s.iter().enumerate() {
                    if tmp >= r {
                        continue;
                    }
                    r = tmp;
                    q = p;
                }
                for (p, &other) in s.iter().enumerate() {
                    if p == q {
                        continue;
                    }
                    let diff = other ^ r;
                    let j = (32 - leading_zeroes_of_unsigned(diff)) as usize;
                    debug_assert!(j < i);
                    self.buckets[j].push(other);
                    if (self.min_bucket as usize) > j {
                        self.min_bucket = j as u32;
                    }
                }
                // 's' (and thus 'buckets[i]') is now empty ('s.clear ()').
                drop(s);
                if self.max_bucket as usize == i {
                    #[cfg(debug_assertions)]
                    for j in (i + 1)..33 {
                        debug_assert!(self.buckets[j].is_empty());
                    }
                    // 's.empty ()' always holds here.
                    self.max_bucket = (i - 1) as u32;
                }
                r
            } else {
                let r = self.last_deleted;
                debug_assert!(!self.buckets[0].is_empty());
                debug_assert!(self.buckets[0][0] == r);
                self.buckets[0].pop();
                r
            };
            break;
        }

        if self.min_bucket as usize == i {
            #[cfg(debug_assertions)]
            for j in 0..i {
                debug_assert!(self.buckets[j].is_empty());
            }
            if self.buckets[i].is_empty() {
                self.min_bucket = std::cmp::min(i + 1, 32) as u32;
            }
        }

        self.num_elements -= 1;
        debug_assert!(self.last_deleted <= res);
        self.last_deleted = res;

        res
    }
}
