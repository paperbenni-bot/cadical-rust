// Ported from legacy/src/proof.cpp and legacy/src/proof.hpp

use crate::internal::Internal;

pub struct Proof {
    pub internal: *mut Internal,
    pub tracers: Vec<usize>,
    pub file_tracers: Vec<usize>,
}

impl Proof {
    pub fn new(internal: *mut Internal) -> Self {
        Proof {
            internal,
            tracers: Vec::new(),
            file_tracers: Vec::new(),
        }
    }

    pub fn connect(&mut self, t: usize) {
        self.tracers.push(t);
    }

    pub fn disconnect(&mut self, _t: usize) {}
}