// Ported from legacy/src/lrattracer.cpp and legacy/src/lrattracer.hpp

use crate::internal::Internal;

pub struct LratTracer {
    pub internal: *mut Internal,
    pub file: usize,
    pub binary: bool,
}

impl LratTracer {
    pub fn new(internal: *mut Internal, file: usize, binary: bool) -> Self {
        LratTracer {
            internal,
            file,
            binary,
        }
    }

    pub fn connect_internal(&mut self, _internal: *mut Internal) {}

    pub fn closed(&self) -> bool {
        false
    }

    pub fn close(&mut self, _print: bool) {}

    pub fn flush(&mut self, _print: bool) {}
}
