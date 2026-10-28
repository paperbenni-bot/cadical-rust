// Ported from legacy/src/reduce.cpp

use crate::internal::Internal;

impl Internal {
    pub fn flushing(&mut self) -> bool {
        unimplemented!()
    }

    pub fn reducing(&mut self) -> bool {
        unimplemented!()
    }

    pub fn mark_clauses_to_be_flushed(&mut self) {
        unimplemented!()
    }

    pub fn mark_useless_redundant_clauses_as_garbage(&mut self) {
        unimplemented!()
    }

    pub fn propagate_out_of_order_units(&mut self) -> bool {
        unimplemented!()
    }

    pub fn reduce(&mut self) {
        unimplemented!()
    }
}