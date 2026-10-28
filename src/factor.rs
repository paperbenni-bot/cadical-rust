// Ported from legacy/src/factor.cpp and legacy/src/factor.hpp

use crate::clause::Clause;
use crate::internal::Internal;

pub struct Quotient {
    pub factor: i32,
    pub id: usize,
    pub bid: i64,
    pub prev: *mut Quotient,
    pub next: *mut Quotient,
    pub qlauses: Vec<*mut Clause>,
    pub matches: Vec<usize>,
    pub matched: usize,
}

impl Quotient {
    pub fn new(factor: i32) -> Self {
        Quotient {
            factor,
            id: 0,
            bid: 0,
            prev: std::ptr::null_mut(),
            next: std::ptr::null_mut(),
            qlauses: Vec::new(),
            matches: Vec::new(),
            matched: 0,
        }
    }
}

pub struct Factoring {
    pub internal: *mut Internal,
    pub limit: i64,
    pub schedule: Vec<usize>,
    pub initial: i32,
    pub bound: i32,
    pub count: Vec<u32>,
    pub fresh: Vec<i32>,
    pub counted: Vec<i32>,
    pub nounted: Vec<i32>,
    pub flauses: Vec<*mut Clause>,
    pub quotients_first: *mut Quotient,
    pub quotients_last: *mut Quotient,
}

impl Factoring {
    pub fn new(internal: *mut Internal, limit: i64) -> Self {
        Factoring {
            internal,
            limit,
            schedule: Vec::new(),
            initial: 0,
            bound: 0,
            count: Vec::new(),
            fresh: Vec::new(),
            counted: Vec::new(),
            nounted: Vec::new(),
            flauses: Vec::new(),
            quotients_first: std::ptr::null_mut(),
            quotients_last: std::ptr::null_mut(),
        }
    }
}

impl Internal {
    pub fn factor_mode(&mut self) {
        unimplemented!()
    }

    pub fn reset_factor_mode(&mut self) {
        unimplemented!()
    }

    pub fn tied_next_factor_score(&mut self, _lit: i32) -> f64 {
        unimplemented!()
    }

    pub fn release_quotients(&mut self, _factoring: &mut Factoring) {
        unimplemented!()
    }

    pub fn first_factor(&mut self, _factoring: &mut Factoring, _factor: i32) -> usize {
        unimplemented!()
    }

    pub fn clear_nounted(&mut self, _nounted: &mut Vec<i32>) {
        unimplemented!()
    }

    pub fn clear_flauses(&mut self, _flauses: &mut Vec<*mut Clause>) {
        unimplemented!()
    }

    pub fn next_factor(&mut self, _factoring: &mut Factoring, _next_count_ptr: *mut u32) -> i32 {
        unimplemented!()
    }

    pub fn factorize_next(
        &mut self,
        _factoring: &mut Factoring,
        _next: i32,
        _expected_next_count: u32,
    ) {
        unimplemented!()
    }

    pub fn resize_factoring(&mut self, _factoring: &mut Factoring, _lit: i32) {
        unimplemented!()
    }

    pub fn flush_unmatched_clauses(&mut self, _q: *mut Quotient) {
        unimplemented!()
    }

    pub fn add_self_subsuming_factor(&mut self, _q: *mut Quotient, _p: *mut Quotient) {
        unimplemented!()
    }

    pub fn self_subsuming_factor(&mut self, _q: *mut Quotient) -> bool {
        unimplemented!()
    }

    pub fn add_factored_divider(&mut self, _q: *mut Quotient, _fresh: i32) {
        unimplemented!()
    }

    pub fn blocked_clause(&mut self, _q: *mut Quotient, _not_fresh: i32) {
        unimplemented!()
    }

    pub fn add_factored_quotient(&mut self, _q: *mut Quotient, _not_fresh: i32) {
        unimplemented!()
    }

    pub fn eagerly_remove_from_occurences(&mut self, _c: *mut Clause) {
        unimplemented!()
    }

    pub fn delete_unfactored(&mut self, _q: *mut Quotient) {
        unimplemented!()
    }

    pub fn update_factored(&mut self, _factoring: &mut Factoring, _q: *mut Quotient) {
        unimplemented!()
    }

    pub fn apply_factoring(&mut self, _factoring: &mut Factoring, _q: *mut Quotient) -> bool {
        unimplemented!()
    }

    pub fn update_factor_candidate(&mut self, _factoring: &mut Factoring, _lit: i32) {
        unimplemented!()
    }

    pub fn schedule_factorization(&mut self, _factoring: &mut Factoring) {
        unimplemented!()
    }

    pub fn adjust_scores_and_phases_of_fresh_variables(&mut self, _factoring: &mut Factoring) {
        unimplemented!()
    }

    pub fn run_factorization(&mut self, _limit: i64) -> bool {
        unimplemented!()
    }

    pub fn get_new_extension_variable(&mut self) -> i32 {
        unimplemented!()
    }

    pub fn factor(&mut self) -> bool {
        unimplemented!()
    }
}