// Ported from legacy/src/parse.cpp and legacy/src/parse.hpp

#![forbid(unsafe_code)]

use crate::internal::Internal;

pub struct Parser {
    pub internal: *mut Internal,
}

impl Parser {
    pub fn new(internal: *mut Internal) -> Self {
        Parser { internal }
    }
}