// Ported from legacy/src/drattracer.cpp and legacy/src/drattracer.hpp

use crate::internal::Internal;

pub struct DratTracer {
    pub internal: *mut Internal,
    pub file: usize,
    pub binary: bool,
}

impl DratTracer {
    pub fn new(internal: *mut Internal, file: usize, binary: bool) -> Self {
        DratTracer {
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