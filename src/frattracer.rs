// Ported from legacy/src/frattracer.cpp and legacy/src/frattracer.hpp

use crate::internal::Internal;

pub struct FratTracer {
    pub internal: *mut Internal,
    pub file: usize,
    pub binary: bool,
    pub with_antecedents: bool,
}

impl FratTracer {
    pub fn new(internal: *mut Internal, file: usize, binary: bool, antecedents: bool) -> Self {
        FratTracer {
            internal,
            file,
            binary,
            with_antecedents: antecedents,
        }
    }

    pub fn connect_internal(&mut self, _internal: *mut Internal) {}

    pub fn closed(&self) -> bool {
        false
    }

    pub fn close(&mut self, _print: bool) {}

    pub fn flush(&mut self, _print: bool) {}
}