// Ported from legacy/src/bins.hpp and bins.cpp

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
