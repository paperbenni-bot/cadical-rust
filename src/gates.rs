// Ported from legacy/src/gates.cpp

use crate::clause::Clause;
use crate::elim::Eliminator;
use crate::internal::Internal;

impl Internal {
    pub fn second_literal_in_binary_clause(
        &mut self,
        _eliminator: &mut Eliminator,
        _c: *mut Clause,
        _first: i32,
    ) -> i32 {
        unimplemented!()
    }

    pub fn second_literal_in_binary_clause_lrat(&mut self, _c: *mut Clause, _first: i32) -> i32 {
        unimplemented!()
    }

    pub fn find_binary_clause(&mut self, _first: i32, _second: i32) -> *mut Clause {
        unimplemented!()
    }

    pub fn mark_binary_literals(&mut self, _eliminator: &mut Eliminator, _first: i32) {
        unimplemented!()
    }

    pub fn unmark_binary_literals(&mut self, _eliminator: &mut Eliminator) {
        unimplemented!()
    }

    pub fn find_equivalence(&mut self, _eliminator: &mut Eliminator, _pivot: i32) {
        unimplemented!()
    }

    pub fn find_and_gate(&mut self, _eliminator: &mut Eliminator, _pivot: i32) {
        unimplemented!()
    }

    pub fn get_ternary_clause(
        &mut self,
        _d: *mut Clause,
        _a: &mut i32,
        _b: &mut i32,
        _c: &mut i32,
    ) -> bool {
        unimplemented!()
    }

    pub fn match_ternary_clause(&mut self, _d: *mut Clause, _a: i32, _b: i32, _c: i32) -> bool {
        unimplemented!()
    }

    pub fn find_ternary_clause(&mut self, _a: i32, _b: i32, _c: i32) -> *mut Clause {
        unimplemented!()
    }

    pub fn find_if_then_else(&mut self, _eliminator: &mut Eliminator, _pivot: i32) {
        unimplemented!()
    }

    pub fn get_clause(&mut self, _c: *mut Clause, _l: &mut Vec<i32>) -> bool {
        unimplemented!()
    }

    pub fn is_clause(&mut self, _c: *mut Clause, _lits: &Vec<i32>) -> bool {
        unimplemented!()
    }

    pub fn find_clause(&mut self, _lits: &Vec<i32>) -> *mut Clause {
        unimplemented!()
    }

    pub fn find_xor_gate(&mut self, _eliminator: &mut Eliminator, _pivot: i32) {
        unimplemented!()
    }

    pub fn find_gate_clauses(&mut self, _eliminator: &mut Eliminator, _pivot: i32) {
        unimplemented!()
    }

    pub fn unmark_gate_clauses(&mut self, _eliminator: &mut Eliminator) {
        unimplemented!()
    }
}