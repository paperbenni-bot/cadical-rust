// Ported from legacy/src/collect.cpp

use crate::clause::Clause;
use crate::internal::Internal;
use crate::watch::Watches;

impl Internal {
    pub fn arenaing(&mut self) -> bool {
        unimplemented!()
    }

    pub fn check_clause_stats(&mut self) {
        unimplemented!()
    }

    pub fn clause_contains_fixed_literal(&mut self, _c: *mut Clause) -> i32 {
        unimplemented!()
    }

    pub fn copy_clause(&mut self, _c: *mut Clause) {
        unimplemented!()
    }

    pub fn copy_non_garbage_clauses(&mut self) {
        unimplemented!()
    }

    pub fn delete_garbage_clauses(&mut self) {
        unimplemented!()
    }

    pub fn flush_all_occs_and_watches(&mut self) {
        unimplemented!()
    }

    pub fn flush_occs(&mut self, _lit: i32) -> usize {
        unimplemented!()
    }

    pub fn flush_watches(&mut self, _lit: i32, _saved: &mut Watches) {
        unimplemented!()
    }

    pub fn garbage_collection(&mut self) {
        unimplemented!()
    }

    pub fn mark_satisfied_clauses_as_garbage(&mut self) {
        unimplemented!()
    }

    pub fn protect_reasons(&mut self) {
        unimplemented!()
    }

    pub fn remove_falsified_literals(&mut self, _c: *mut Clause) {
        unimplemented!()
    }

    pub fn remove_garbage_binaries(&mut self) {
        unimplemented!()
    }

    pub fn unprotect_reasons(&mut self) {
        unimplemented!()
    }

    pub fn update_reason_references(&mut self) {
        unimplemented!()
    }
}
