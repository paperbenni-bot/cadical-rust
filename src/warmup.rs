// Ported from legacy/src/warmup.cpp

use crate::clause::Clause;
use crate::internal::Internal;

impl Internal {
    pub fn warmup_assign(&mut self, _lit: i32, _reason: *mut Clause) {}

    pub fn warmup_propagate_beyond_conflict(&mut self) {}

    pub fn warmup_decide(&mut self) -> i32 {
        unimplemented!()
    }

    pub fn warmup(&mut self) -> i32 {
        unimplemented!()
    }
}
