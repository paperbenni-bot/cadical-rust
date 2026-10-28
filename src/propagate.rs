// Ported from legacy/src/propagate.cpp and legacy/src/propagate.hpp

use crate::clause::Clause;
use crate::internal::Internal;

impl Internal {
    pub fn assign_unit(&mut self, _lit: i32) {
        unimplemented!()
    }

    pub fn assignment_level(&mut self, _lit: i32, _reason: *mut Clause) -> i32 {
        unimplemented!()
    }

    pub fn build_chain_for_empty(&mut self) {
        unimplemented!()
    }

    pub fn build_chain_for_units(&mut self, _lit: i32, _reason: *mut Clause, _forced: bool) {
        unimplemented!()
    }

    pub fn propagate(&mut self) -> bool {
        unimplemented!()
    }

    pub fn propergate(&mut self) {
        unimplemented!()
    }

    pub fn search_assign(&mut self, _lit: i32, _reason: *mut Clause) {
        unimplemented!()
    }

    pub fn search_assign_driving(&mut self, _lit: i32, _reason: *mut Clause) {
        unimplemented!()
    }

    pub fn search_assign_external(&mut self, _lit: i32) {
        unimplemented!()
    }

    pub fn search_assume_decision(&mut self, _decision: i32) {
        unimplemented!()
    }
}
