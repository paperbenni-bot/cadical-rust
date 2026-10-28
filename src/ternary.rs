// Ported from legacy/src/ternary.cpp

use crate::clause::Clause;
use crate::internal::Internal;

impl Internal {
    pub fn ternary_find_binary_clause(&mut self, _p0: i32, _p1: i32) -> bool {
        unimplemented!()
    }

    pub fn ternary_find_ternary_clause(&mut self, _p0: i32, _p1: i32, _p2: i32) -> bool {
        unimplemented!()
    }

    pub fn hyper_ternary_resolve(&mut self, _p0: *mut Clause, _p1: i32, _p2: *mut Clause) -> bool {
        unimplemented!()
    }

    pub fn ternary_lit(&mut self, _p0: i32, _p1: &mut i64, _p2: &mut i64) {
        unimplemented!()
    }

    pub fn ternary_idx(&mut self, _p0: i32, _p1: &mut i64, _p2: &mut i64) {
        unimplemented!()
    }

    pub fn ternary_round(&mut self, _p0: &mut i64, _p1: &mut i64) -> bool {
        unimplemented!()
    }

    pub fn ternary(&mut self) -> bool {
        unimplemented!()
    }

}
