// Ported from legacy/src/solution.cpp and legacy/src/solution.hpp

use crate::clause::Clause;
use crate::internal::Internal;
use crate::solver::External;

impl External {
    pub fn check_solution_on_learned_clause(&mut self) {
        unimplemented!()
    }

    pub fn check_solution_on_shrunken_clause(&mut self, _c: *mut Clause) {
        unimplemented!()
    }

    pub fn check_no_solution_after_learning_empty_clause(&mut self) {
        unimplemented!()
    }

    pub fn check_solution_on_learned_unit_clause(&mut self, _unit: i32) {
        unimplemented!()
    }
}

impl Internal {}
