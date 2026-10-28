// Ported from legacy/src/tracer.hpp

use crate::internal::Internal;

pub struct Tracer {
    pub internal: *mut Internal,
}

impl Tracer {
    pub fn new(internal: *mut Internal) -> Self {
        Tracer { internal }
    }

    pub fn connect_internal(&mut self, _internal: *mut Internal) {}
}

pub struct InternalTracer {
    pub internal: *mut Internal,
}

impl InternalTracer {
    pub fn new(internal: *mut Internal) -> Self {
        InternalTracer { internal }
    }

    pub fn connect_internal(&mut self, _internal: *mut Internal) {}
}

pub struct StatTracer {
    pub internal: *mut Internal,
}

impl StatTracer {
    pub fn new(internal: *mut Internal) -> Self {
        StatTracer { internal }
    }

    pub fn connect_internal(&mut self, _internal: *mut Internal) {}

    pub fn print_stats(&mut self) {}
}

pub struct FileTracer {
    pub internal: *mut Internal,
    pub file: usize,
    pub binary: bool,
}

impl FileTracer {
    pub fn new(internal: *mut Internal, file: usize, binary: bool) -> Self {
        FileTracer {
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