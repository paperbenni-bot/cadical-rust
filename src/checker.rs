// Ported from legacy/src/checker.cpp and legacy/src/checker.hpp

use crate::internal::Internal;

pub struct Checker {
    pub internal: *mut Internal,
}

impl Checker {
    pub fn new(internal: *mut Internal) -> Self {
        Checker { internal }
    }

    pub fn connect_internal(&mut self, _internal: *mut Internal) {}
}