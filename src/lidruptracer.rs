// Ported from legacy/src/lidruptracer.cpp and legacy/src/lidruptracer.hpp

use crate::internal::Internal;

pub struct LidrupTracer {
    pub internal: *mut Internal,
    pub file: usize,
    pub binary: bool,
}

impl LidrupTracer {
    pub fn new(internal: *mut Internal, file: usize, binary: bool) -> Self {
        LidrupTracer {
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
