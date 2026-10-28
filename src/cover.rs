// Ported from legacy/src/cover.cpp and legacy/src/cover.hpp

use crate::clause::Clause;
use crate::internal::Internal;

pub struct Coveror {
    pub added: Vec<i32>,
    pub extend: Vec<i32>,
    pub covered: Vec<i32>,
    pub intersection: Vec<i32>,
    pub alas: usize,
    pub clas: usize,
}

impl Coveror {
    pub fn new() -> Self {
        Coveror {
            added: Vec::new(),
            extend: Vec::new(),
            covered: Vec::new(),
            intersection: Vec::new(),
            alas: 0,
            clas: 0,
        }
    }
}

impl Internal {
    pub fn asymmetric_literal_addition(&mut self, _lit: i32, _coveror: &mut Coveror) {
        unimplemented!()
    }

    pub fn covered_literal_addition(&mut self, _lit: i32, _coveror: &mut Coveror) {
        unimplemented!()
    }

    pub fn cover_push_extension(&mut self, _lit: i32, _coveror: &mut Coveror) {
        unimplemented!()
    }

    pub fn cover_propagate_asymmetric(
        &mut self,
        _lit: i32,
        _ignore: *mut Clause,
        _coveror: &mut Coveror,
    ) -> bool {
        unimplemented!()
    }

    pub fn cover_propagate_covered(&mut self, _lit: i32, _coveror: &mut Coveror) -> bool {
        unimplemented!()
    }

    pub fn cover_clause(&mut self, _c: *mut Clause, _coveror: &mut Coveror) -> bool {
        unimplemented!()
    }

    pub fn cover_round(&mut self) -> i64 {
        unimplemented!()
    }

    pub fn cover(&mut self) -> bool {
        unimplemented!()
    }
}
