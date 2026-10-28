// Ported from legacy/src/probe.cpp

use crate::clause::Clause;
use crate::internal::Internal;

impl Internal {
    pub fn inprobing(&mut self) -> bool {
        unimplemented!()
    }

    pub fn failed_literal(&mut self, _lit: i32) {
        unimplemented!()
    }

    pub fn probe_lrat_for_units(&mut self, _lit: i32) {
        unimplemented!()
    }

    pub fn probe_assign_unit(&mut self, _lit: i32) {
        unimplemented!()
    }

    pub fn probe_assign_decision(&mut self, _lit: i32) {
        unimplemented!()
    }

    pub fn probe_assign(&mut self, _lit: i32, _parent: i32) {
        unimplemented!()
    }

    pub fn get_parent_reason_literal(&mut self, _lit: i32) -> i32 {
        unimplemented!()
    }

    pub fn set_parent_reason_literal(&mut self, _lit: i32, _reason: i32) {
        unimplemented!()
    }

    pub fn clean_probehbr_lrat(&mut self) {
        unimplemented!()
    }

    pub fn init_probehbr_lrat(&mut self) {
        unimplemented!()
    }

    pub fn get_probehbr_lrat(&mut self, _lit: i32, _uip: i32) {
        unimplemented!()
    }

    pub fn set_probehbr_lrat(&mut self, _lit: i32, _uip: i32) {
        unimplemented!()
    }

    pub fn probe_post_dominator_lrat(
        &mut self,
        _clauses: &mut Vec<*mut Clause>,
        _a: i32,
        _b: i32,
    ) {
        unimplemented!()
    }

    pub fn probe_dominator_lrat(&mut self, _dom: i32, _reason: *mut Clause) {
        unimplemented!()
    }

    pub fn probe_dominator(&mut self, _a: i32, _b: i32) -> i32 {
        unimplemented!()
    }

    pub fn hyper_binary_resolve(&mut self, _c: *mut Clause) -> i32 {
        unimplemented!()
    }

    pub fn probe_propagate2(&mut self) {
        unimplemented!()
    }

    pub fn probe_propagate(&mut self) -> bool {
        unimplemented!()
    }

    pub fn is_binary_clause(&mut self, _c: *mut Clause, _a: &mut i32, _b: &mut i32) -> bool {
        unimplemented!()
    }

    pub fn generate_probes(&mut self) {
        unimplemented!()
    }

    pub fn flush_probes(&mut self) {
        unimplemented!()
    }

    pub fn next_probe(&mut self) -> i32 {
        unimplemented!()
    }

    pub fn probe(&mut self) -> bool {
        unimplemented!()
    }

    pub fn inprobe(&mut self, _update_limits: bool) {
        unimplemented!()
    }
}