// Ported from legacy/src/lratchecker.cpp and legacy/src/lratchecker.hpp

use crate::internal::Internal;

pub struct LratChecker {
    pub internal: *mut Internal,
}

impl LratChecker {
    pub fn new(internal: *mut Internal) -> Self {
        LratChecker { internal }
    }

    pub fn connect_internal(&mut self, _internal: *mut Internal) {}
}
