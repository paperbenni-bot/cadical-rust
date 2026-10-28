// Ported from legacy/src/assume.cpp and legacy/src/assume.hpp

use crate::clause::Clause;
use crate::internal::Internal;

impl Internal {
    pub fn assume(&mut self, _lit: i32) {
        unimplemented!()
    }

    pub fn assume_analyze_literal(&mut self, _lit: i32) {
        unimplemented!()
    }

    pub fn assume_analyze_reason(&mut self, _lit: i32, _reason: *mut Clause) {
        unimplemented!()
    }

    pub fn failing(&mut self) {
        unimplemented!()
    }

    pub fn failed(&mut self, _lit: i32) -> bool {
        unimplemented!()
    }

    pub fn conclude_unsat(&mut self) {
        unimplemented!()
    }

    pub fn reset_concluded(&mut self) {
        unimplemented!()
    }

    pub fn reset_assumptions(&mut self) {
        unimplemented!()
    }

    pub fn sort_and_reuse_assumptions(&mut self) {
        unimplemented!()
    }
}
