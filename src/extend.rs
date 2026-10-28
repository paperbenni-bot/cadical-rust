// Ported from legacy/src/extend.cpp and legacy/src/extend.hpp

use crate::clause::Clause;
use crate::solver::External;
use crate::internal::Internal;

impl External {
    pub fn push_zero_on_extension_stack(&mut self) {
        unimplemented!()
    }

    pub fn push_id_on_extension_stack(&mut self, _id: i64) {
        unimplemented!()
    }

    pub fn push_clause_literal_on_extension_stack(&mut self, _ilit: i32) {
        unimplemented!()
    }

    pub fn push_witness_literal_on_extension_stack(&mut self, _ilit: i32) {
        unimplemented!()
    }

    pub fn push_clause_on_extension_stack(&mut self, _c: *mut Clause, _pivot: i32) {
        unimplemented!()
    }

    pub fn push_binary_clause_on_extension_stack(&mut self, _id: i64, _pivot: i32, _other: i32) {
        unimplemented!()
    }

    pub fn push_external_clause_and_witness_on_extension_stack(
        &mut self,
        _c: &Vec<i32>,
        _w: &Vec<i32>,
        _id: i64,
    ) {
        unimplemented!()
    }

    pub fn extend(&mut self) {
        unimplemented!()
    }

    pub fn traverse_witnesses_backward(&mut self) -> bool {
        unimplemented!()
    }

    pub fn traverse_witnesses_forward(&mut self) -> bool {
        unimplemented!()
    }

    pub fn conclude_sat(&mut self) {
        unimplemented!()
    }
}

impl Internal {}
