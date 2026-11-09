// FFI bindings for the 'kitten' SAT solver (legacy/src/kitten.h).
//
// The 'kitten' solver is used as a sub-solver by the 'sweeping' phase
// (see 'legacy/src/sweep.cpp').  It is a separate C library which is
// compiled and linked into the final binary by 'build.rs'.  This module
// only contains the raw declarations; the 'sweep' module in 'sweep.rs'
// provides the actual usage.

use std::os::raw::{c_int, c_uint, c_void};

/// Opaque handle of a 'kitten' instance ('kitten' in 'legacy/src/kitten.h').
#[repr(C)]
pub struct Kitten {
    _private: [u8; 0],
}

/// Callback used by 'kitten_traverse_core_clauses_with_id' to traverse the
/// clauses of the clausal core of an unsatisfiable formula.
pub type TraverseCoreClauseFn =
    extern "C" fn(state: *mut c_void, id: c_uint, learned: bool, size: usize, lits: *const c_uint);

/// Callback used by 'kitten_trace_core' to trace the clauses of the clausal
/// core of an unsatisfiable formula together with their antecedents.
pub type TraceCoreClauseFn = extern "C" fn(
    state: *mut c_void,
    cid: c_uint,
    id: c_uint,
    learned: bool,
    size: usize,
    lits: *const c_uint,
    chain_size: usize,
    chain: *const c_uint,
);

/// Callback used by 'kitten_set_terminator' to check for termination.
pub type TerminatorFn = extern "C" fn(data: *mut c_void) -> c_int;

extern "C" {
    pub fn kitten_init() -> *mut Kitten;
    pub fn kitten_clear(kitten: *mut Kitten);
    pub fn kitten_release(kitten: *mut Kitten);
    pub fn kitten_track_antecedents(kitten: *mut Kitten);
    pub fn kitten_randomize_phases(kitten: *mut Kitten);
    pub fn kitten_assume_signed(kitten: *mut Kitten, lit: i32);
    pub fn citten_clause_with_id(kitten: *mut Kitten, id: c_uint, size: usize, lits: *mut i32);
    pub fn kitten_set_ticks_limit(kitten: *mut Kitten, limit: u64);
    pub fn kitten_current_ticks(kitten: *mut Kitten) -> u64;
    pub fn kitten_set_terminator(kitten: *mut Kitten, data: *mut c_void, terminator: TerminatorFn);
    pub fn kitten_solve(kitten: *mut Kitten) -> c_int;
    pub fn kitten_status(kitten: *mut Kitten) -> c_int;
    pub fn kitten_signed_value(kitten: *mut Kitten, lit: i32) -> i8;
    pub fn kitten_fixed_signed(kitten: *mut Kitten, lit: i32) -> i8;
    pub fn kitten_flip_signed_literal(kitten: *mut Kitten, lit: i32) -> bool;
    pub fn kitten_compute_clausal_core(kitten: *mut Kitten, learned: *mut u64) -> c_uint;
    pub fn kitten_traverse_core_clauses_with_id(
        kitten: *mut Kitten,
        state: *mut c_void,
        traverse: TraverseCoreClauseFn,
    );
    pub fn kitten_trace_core(
        kitten: *mut Kitten,
        state: *mut c_void,
        trace: TraceCoreClauseFn,
    );
    pub fn kitten_flip_and_implicant_for_signed_literal(kitten: *mut Kitten, elit: i32) -> c_int;
}
