// Ported from legacy/src/idruptracer.cpp and legacy/src/idruptracer.hpp

use crate::internal::Internal;

pub struct IdrupTracer {
    pub internal: *mut Internal,
    pub file: usize,
    pub binary: bool,
}

impl IdrupTracer {
    pub fn new(internal: *mut Internal, file: usize, binary: bool) -> Self {
        IdrupTracer {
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
