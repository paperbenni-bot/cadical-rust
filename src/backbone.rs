// Ported from legacy/src/backbone.cpp

use crate::clause::Clause;
use crate::internal::Internal;

impl Internal {
    pub fn backbone_lrat_for_units(&mut self, _lit: i32, _reason: *mut Clause) {
        unimplemented!()
    }

    pub fn backbone_propagate(&mut self, _ticks: &mut i64) -> bool {
        unimplemented!()
    }

    pub fn backbone_propagate2(&mut self, _ticks: &mut i64) {
        unimplemented!()
    }

    pub fn schedule_backbone_cands(&mut self, _candidates: &mut Vec<i32>) {
        unimplemented!()
    }

    pub fn backbone_analyze(&mut self, _c: *mut Clause, _ticks: &mut i64) -> i32 {
        unimplemented!()
    }

    pub fn backbone_unit_reassign(&mut self, _lit: i32) {
        unimplemented!()
    }

    pub fn backbone_unit_assign(&mut self, _lit: i32) {
        unimplemented!()
    }

    pub fn backbone_assign_any(&mut self, _lit: i32, _reason: *mut Clause) {
        unimplemented!()
    }

    pub fn backbone_assign(&mut self, _lit: i32, _reason: *mut Clause) {
        unimplemented!()
    }

    pub fn backbone_decision(&mut self, _lit: i32) {
        unimplemented!()
    }

    pub fn compute_backbone_round(
        &mut self,
        _candidates: &mut Vec<i32>,
        _units: &mut Vec<i32>,
        _ticks_limit: i64,
        _ticks: &mut i64,
        _inconsistent: u32,
    ) -> u32 {
        unimplemented!()
    }

    pub fn keep_backbone_candidates(&mut self, _candidates: &Vec<i32>) {
        unimplemented!()
    }

    pub fn compute_backbone(&mut self) -> usize {
        unimplemented!()
    }

    pub fn binary_clauses_backbone(&mut self) {
        unimplemented!()
    }
}
