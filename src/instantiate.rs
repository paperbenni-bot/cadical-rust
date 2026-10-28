// Ported from legacy/src/instantiate.cpp and legacy/src/instantiate.hpp

use crate::clause::Clause;
use crate::internal::Internal;

pub struct Candidate {
    pub lit: i32,
    pub size: i32,
    pub negoccs: usize,
    pub clause: *mut Clause,
}

impl Candidate {
    pub fn new(l: i32, c: *mut Clause, s: i32, n: usize) -> Self {
        Candidate {
            lit: l,
            size: s,
            negoccs: n,
            clause: c,
        }
    }
}

pub struct Instantiator {
    pub candidates: Vec<Candidate>,
}

impl Instantiator {
    pub fn new() -> Self {
        Instantiator {
            candidates: Vec::new(),
        }
    }

    pub fn candidate(&mut self, l: i32, c: *mut Clause, s: i32, n: usize) {
        self.candidates.push(Candidate::new(l, c, s, n));
    }

    pub fn is_empty(&self) -> bool {
        self.candidates.is_empty()
    }
}

impl Internal {
    pub fn collect_instantiation_candidates(&mut self, _instantiator: &mut Instantiator) {
        unimplemented!()
    }

    pub fn inst_assign(&mut self, _lit: i32) {
        unimplemented!()
    }

    pub fn inst_propagate(&mut self) -> bool {
        unimplemented!()
    }

    pub fn instantiate_candidate(&mut self, _lit: i32, _c: *mut Clause) -> bool {
        unimplemented!()
    }

    pub fn instantiate(&mut self, _instantiator: &mut Instantiator) {
        unimplemented!()
    }
}