// Ported from legacy/src/veripbtracer.cpp and legacy/src/veripbtracer.hpp

use crate::internal::Internal;

pub struct VeripbTracer {
    pub internal: *mut Internal,
    pub file: usize,
    pub binary: bool,
    pub with_antecedents: bool,
    pub checked_deletions: bool,
}

impl VeripbTracer {
    pub fn new(internal: *mut Internal, file: usize, binary: bool, antecedents: bool, checked: bool) -> Self {
        VeripbTracer {
            internal,
            file,
            binary,
            with_antecedents: antecedents,
            checked_deletions: checked,
        }
    }

    pub fn connect_internal(&mut self, _internal: *mut Internal) {}

    pub fn closed(&self) -> bool {
        false
    }

    pub fn close(&mut self, _print: bool) {}

    pub fn flush(&mut self, _print: bool) {}
}
