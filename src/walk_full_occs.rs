// Ported from legacy/src/walk_full_occs.cpp and legacy/src/walk_full_occs.hpp

use crate::internal::Internal;

pub struct WalkerFO {
    pub internal: *mut Internal,
}

impl WalkerFO {
    pub fn new(internal: *mut Internal) -> Self {
        WalkerFO { internal }
    }
}

impl Internal {
    pub fn walk_full_occs(&mut self) {
        unimplemented!()
    }

    pub fn walk_full_occs_round(&mut self, _limit: i64, _prev: bool) -> i32 {
        unimplemented!()
    }

    pub fn walk_full_occs_save_minimum(&mut self, _walker: &mut WalkerFO) {
        unimplemented!()
    }
}
