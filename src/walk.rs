// Ported from legacy/src/walk.cpp and legacy/src/walk.hpp

use crate::clause::Clause;
use crate::internal::Internal;
use crate::random::Random;

pub struct TaggedBinary {
    pub lit: i32,
    pub other: i32,
}

impl TaggedBinary {
    pub fn new() -> Self {
        TaggedBinary { lit: 0, other: 0 }
    }
}

pub enum ClauseOrBinary {
    Clause(*mut Clause),
    Binary(TaggedBinary),
}

impl ClauseOrBinary {
    pub fn is_binary(&self) -> bool {
        matches!(self, ClauseOrBinary::Binary(_))
    }

    pub fn clause(&self) -> *mut Clause {
        match self {
            ClauseOrBinary::Clause(c) => *c,
            _ => std::ptr::null_mut(),
        }
    }
}

pub struct Walker {
    pub internal: *mut Internal,
    pub random: Random,
    pub ticks: i64,
    pub limit: i64,
}

impl Walker {
    pub fn new(internal: *mut Internal, limit: i64) -> Self {
        Walker {
            internal,
            random: Random::new(),
            ticks: 0,
            limit,
        }
    }
}

impl Internal {
    pub fn walk(&mut self) {}
}
