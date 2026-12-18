// Ported from legacy/src/bins.hpp and bins.cpp

#![forbid(unsafe_code)]

use crate::internal::Internal;

#[derive(Clone, Copy, Default)]
pub struct Bin {
    pub lit: i32,
    pub id: i64,
}

pub type Bins = Vec<Bin>;

pub fn shrink_bins(bs: &mut Bins) {
    if bs.capacity() > bs.len() {
        bs.shrink_to_fit();
    }
}

pub fn erase_bins(bs: &mut Bins) {
    if bs.capacity() > 0 {
        *bs = Vec::new();
    }
}

impl Internal {
    /// Binary implication graph list of a literal ('bins' in C++).
    pub fn bins(&mut self, lit: i32) -> &mut Bins {
        let idx = self.vlit(lit);
        &mut self.big[idx]
    }

    /// Initialize the binary implication graph ('init_bins' in C++).
    pub fn init_bins(&mut self) {
        debug_assert!(self.big.is_empty());
        let size = 2 * std::cmp::max(self.vsize, self.max_var as usize + 1);
        if self.big.len() < size {
            self.big.resize(size, Bins::new());
        }
        crate::LOG!("initialized binary implication graph");
    }

    /// Reset the binary implication graph ('reset_bins' in C++).
    pub fn reset_bins(&mut self) {
        debug_assert!(!self.big.is_empty());
        crate::util::erase_vector(&mut self.big);
        crate::LOG!("reset binary implication graph");
    }
}
