// Ported from legacy/src/range.hpp

#![forbid(unsafe_code)]

#[derive(Clone, Copy)]
pub struct Range<'a> {
    n: &'a i32,
}

impl<'a> Range<'a> {
    pub fn new(n: &'a i32) -> Self {
        debug_assert!(*n >= 0);
        Range { n }
    }

    pub fn iter(&self) -> std::ops::RangeInclusive<i32> {
        1..=*self.n
    }

    pub fn rev(&self) -> std::iter::Rev<std::ops::RangeInclusive<i32>> {
        (1..=*self.n).rev()
    }
}

impl<'a> IntoIterator for Range<'a> {
    type Item = i32;
    type IntoIter = std::ops::RangeInclusive<i32>;
    fn into_iter(self) -> Self::IntoIter {
        1..=*self.n
    }
}

#[derive(Clone, Copy)]
pub struct Sange<'a> {
    n: &'a i32,
}

impl<'a> Sange<'a> {
    pub fn new(n: &'a i32) -> Self {
        debug_assert!(*n >= 0);
        Sange { n }
    }
}

impl<'a> IntoIterator for Sange<'a> {
    type Item = i32;
    type IntoIter = std::vec::IntoIter<i32>;
    fn into_iter(self) -> Self::IntoIter {
        let mut v = Vec::new();
        for k in 1..=*self.n {
            v.push(-k);
            v.push(k);
        }
        v.into_iter()
    }
}
