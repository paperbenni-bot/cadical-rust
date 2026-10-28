// Ported from legacy/src/external_propagate.cpp and legacy/src/external_propagate.hpp

use crate::clause::Clause;
use crate::internal::Internal;

impl Internal {
    pub fn add_observed_var(&mut self, _ilit: i32) {
        unimplemented!()
    }

    pub fn remove_observed_var(&mut self, _ilit: i32) {
        unimplemented!()
    }

    pub fn observed(&self, _ilit: i32) -> bool {
        unimplemented!()
    }

    pub fn set_changed_val(&mut self) {
        unimplemented!()
    }

    pub fn renotify_trail_after_ilb(&mut self) {
        unimplemented!()
    }

    pub fn renotify_trail_after_local_search(&mut self) {
        unimplemented!()
    }

    pub fn renotify_full_trail_between_trail_pos(
        &mut self,
        _start_level: i32,
        _end_level: i32,
        _propagator_level: i32,
        _assigned: &mut Vec<i32>,
        _start_new_level: bool,
    ) {
        unimplemented!()
    }

    pub fn renotify_full_trail(&mut self) {
        unimplemented!()
    }

    pub fn is_decision(&self, _ilit: i32) -> bool {
        unimplemented!()
    }

    pub fn force_backtrack(&mut self, _new_level: i32) {
        unimplemented!()
    }

    pub fn external_propagate(&mut self) -> bool {
        unimplemented!()
    }

    pub fn ask_external_clause(&mut self) -> bool {
        unimplemented!()
    }

    pub fn best_literal_to_watch(&mut self, _ignore: i32, _trail_over_level: bool) -> usize {
        unimplemented!()
    }

    pub fn move_literals_to_watch(&mut self) {
        unimplemented!()
    }

    pub fn add_external_clause(&mut self, _propagated_elit: i32, _no_backtrack: bool) {
        unimplemented!()
    }

    pub fn explain_reason(&mut self, _ilit: i32, _reason: *mut Clause, _open: &mut i32) {
        unimplemented!()
    }

    pub fn explain_external_propagations(&mut self) {
        unimplemented!()
    }

    pub fn handle_external_clause(&mut self, _res: *mut Clause, _new_id: i64) {
        unimplemented!()
    }

    pub fn external_check_solution(&mut self) -> bool {
        unimplemented!()
    }

    pub fn notify_assignments(&mut self) {
        unimplemented!()
    }

    pub fn connect_propagator(&mut self) {
        unimplemented!()
    }

    pub fn notify_decision(&mut self) {
        unimplemented!()
    }

    pub fn notify_backtrack(&mut self, _new_level: usize) {
        unimplemented!()
    }

    pub fn ask_decision(&mut self) -> i32 {
        unimplemented!()
    }

    pub fn is_external_forgettable(&mut self, _id: i64) -> bool {
        unimplemented!()
    }

    pub fn mark_garbage_external_forgettable(&mut self, _id: i64) {
        unimplemented!()
    }

    pub fn check_watched_literal_invariants(&mut self) {
        unimplemented!()
    }

    pub fn get_merged_literals(&mut self, _eq_class: &mut Vec<i32>) -> bool {
        unimplemented!()
    }

    pub fn get_all_fixed_literals(&mut self, _fixed_lits: &mut Vec<i32>) {
        unimplemented!()
    }

    pub fn learn_external_reason_clause(&mut self, _lit: i32, _falsified_elit: i32, _no_backtrack: bool) -> *mut Clause {
        unimplemented!()
    }

    pub fn wrapped_learn_external_reason_clause(&mut self, _lit: i32) -> *mut Clause {
        unimplemented!()
    }

}
