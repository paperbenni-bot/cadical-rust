// Ported from legacy/src/analyze.cpp and legacy/src/analyze.hpp

use crate::clause::Clause;
use crate::internal::Internal;

impl Internal {
    pub fn analyze(&mut self) {}

    pub fn analyze_literal(
        &mut self,
        _lit: i32,
        _open: &mut i32,
        _resolvent_size: &mut i32,
        _antecedent_size: &mut i32,
    ) {
        unimplemented!()
    }

    pub fn analyze_reason(
        &mut self,
        _lit: i32,
        _reason: *mut Clause,
        _open: &mut i32,
        _resolvent_size: &mut i32,
        _antecedent_size: &mut i32,
    ) {
        unimplemented!()
    }

    pub fn bump_also_all_reason_literals(&mut self) {
        unimplemented!()
    }

    pub fn bump_also_reason_literal(&mut self, _lit: i32) -> bool {
        unimplemented!()
    }

    pub fn bump_also_reason_literals(&mut self, _lit: i32, _depth_limit: i32, _size_limit: usize) {
        unimplemented!()
    }

    pub fn bump_clause(&mut self, _c: *mut Clause) {
        unimplemented!()
    }

    pub fn bump_queue(&mut self, _idx: i32) {
        unimplemented!()
    }

    pub fn bump_variable(&mut self, _lit: i32) {
        unimplemented!()
    }

    pub fn bump_variable_score(&mut self, _lit: i32) {
        unimplemented!()
    }

    pub fn bump_variable_score_inc(&mut self) {
        unimplemented!()
    }

    pub fn bump_variables(&mut self) {
        unimplemented!()
    }

    pub fn clear_analyzed_levels(&mut self) {
        unimplemented!()
    }

    pub fn clear_analyzed_literals(&mut self) {
        unimplemented!()
    }

    pub fn clear_unit_analyzed_literals(&mut self) {
        unimplemented!()
    }

    pub fn determine_actual_backtrack_level(&mut self, _jump: i32) -> i32 {
        unimplemented!()
    }

    pub fn eagerly_subsume_recently_learned_clauses(&mut self, _c: *mut Clause) {
        unimplemented!()
    }

    pub fn find_conflict_level(&mut self, _forced: &mut i32) -> i32 {
        unimplemented!()
    }

    pub fn fix_trail_levels(&mut self) {
        unimplemented!()
    }

    pub fn iterate(&mut self) {
        unimplemented!()
    }

    pub fn lazy_external_propagator_out_of_order_clause(&mut self, _x: &mut i32) -> bool {
        unimplemented!()
    }

    pub fn learn_empty_clause(&mut self) {
        unimplemented!()
    }

    pub fn learn_unit_clause(&mut self, _lit: i32) {
        unimplemented!()
    }

    pub fn new_driving_clause(&mut self, _glue: i32, _jump: &mut i32, _forced: &mut i32) -> *mut Clause {
        unimplemented!()
    }

    pub fn on_the_fly_strengthen(&mut self, _conflict: *mut Clause, _lit: i32) -> *mut Clause {
        unimplemented!()
    }

    pub fn otfs_find_backtrack_level(&mut self, _forced: &mut i32) -> i32 {
        unimplemented!()
    }

    pub fn otfs_strengthen_clause(
        &mut self,
        _c: *mut Clause,
        _a: i32,
        _b: i32,
        _v: &Vec<i32>,
    ) {
        unimplemented!()
    }

    pub fn otfs_subsume_clause(&mut self, _subsuming: *mut Clause, _subsumed: *mut Clause) {
        unimplemented!()
    }

    pub fn recompute_glue(&mut self, _c: *mut Clause) -> i32 {
        unimplemented!()
    }

    pub fn rescale_variable_scores(&mut self) {
        unimplemented!()
    }

    pub fn update_decision_rate_average(&mut self) {
        unimplemented!()
    }
}
