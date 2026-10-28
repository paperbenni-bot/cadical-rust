// Ported from legacy/src/subsume.cpp

use crate::clause::Clause;
use crate::internal::Internal;

impl Internal {
    pub fn subsume_check(&mut self, _p0: *mut Clause, _p1: *mut Clause) -> i32 {
        unimplemented!()
    }

    pub fn subsume_clause(&mut self, _p0: *mut Clause, _p1: *mut Clause) {
        unimplemented!()
    }

    pub fn strengthen_clause(&mut self, _p0: *mut Clause, _p1: i32) {
        unimplemented!()
    }

    pub fn try_to_subsume_clause(&mut self, _p0: *mut Clause, _p1: *mut Vec<*mut Clause>) -> i32 {
        unimplemented!()
    }

    pub fn subsume_round(&mut self) -> bool {
        unimplemented!()
    }

    pub fn subsume(&mut self) {
        unimplemented!()
    }

}
