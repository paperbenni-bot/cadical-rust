// FFI bindings for the 'citten' SAT solver (legacy/src/citten.h, formerly
// 'kitten' in legacy/src/kitten.h; renamed upstream in post-3.1.0).
//
// The 'citten' solver is used as a sub-solver by the 'sweeping' phase
// (see 'legacy/src/sweep.cpp').  It is a separate C library which is
// compiled and linked into the final binary by 'build.rs'.  This module
// only contains the raw declarations; the 'sweep' module in 'sweep.rs'
// provides the actual usage.
//
// The Rust function names keep the historical 'kitten_*' spelling so that
// existing call sites (e.g. in 'src/elim.rs') keep compiling; each item
// carries a 'link_name' attribute pointing at the corresponding
// 'citten_*' symbol exported by 'legacy/src/citten.c'.  The prime-implicant
// API ('kitten_compute_prime_implicant', 'kitten_add_prime_implicant',
// 'kitten_flip_and_implicant_for_signed_literal') was removed upstream and
// is deliberately not declared here.

use std::os::raw::{c_int, c_uint, c_void};

/// Opaque handle of a 'citten' instance ('citten' in 'legacy/src/citten.h').
#[repr(C)]
pub struct Kitten {
    _private: [u8; 0],
}

/// Callback used by 'citten_traverse_core_ids' ('kitten_traverse_core_ids').
pub type TraverseCoreIdsFn = extern "C" fn(state: *mut c_void, id: c_uint);

/// Callback used by 'citten_traverse_core_clauses'
/// ('kitten_traverse_core_clauses').
pub type TraverseCoreClausesFn =
    extern "C" fn(state: *mut c_void, learned: bool, size: usize, lits: *const c_uint);

/// Callback used by 'citten_traverse_core_clauses_with_id' to traverse the
/// clauses of the clausal core of an unsatisfiable formula.
pub type TraverseCoreClauseFn =
    extern "C" fn(state: *mut c_void, id: c_uint, learned: bool, size: usize, lits: *const c_uint);

/// Callback used by 'citten_trace_core' to trace the clauses of the clausal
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

/// Callback used by 'citten_set_terminator' to check for termination.
pub type TerminatorFn = extern "C" fn(data: *mut c_void) -> c_int;

extern "C" {
    #[link_name = "citten_init"]
    pub fn kitten_init() -> *mut Kitten;
    #[link_name = "citten_clear"]
    pub fn kitten_clear(kitten: *mut Kitten);
    #[link_name = "citten_release"]
    pub fn kitten_release(kitten: *mut Kitten);
    /// Only exported by 'citten.c' when compiled with 'LOGGING' defined
    /// (matching the '#ifdef LOGGING' guard in 'citten.h'); declared here
    /// for completeness and currently unused.
    #[link_name = "citten_set_logging"]
    pub fn kitten_set_logging(kitten: *mut Kitten);
    #[link_name = "citten_track_antecedents"]
    pub fn kitten_track_antecedents(kitten: *mut Kitten);
    #[link_name = "citten_shuffle_clauses"]
    pub fn kitten_shuffle_clauses(kitten: *mut Kitten);
    #[link_name = "citten_flip_phases"]
    pub fn kitten_flip_phases(kitten: *mut Kitten);
    #[link_name = "citten_randomize_phases"]
    pub fn kitten_randomize_phases(kitten: *mut Kitten);

    #[link_name = "citten_assume"]
    pub fn kitten_assume(kitten: *mut Kitten, lit: i32);
    #[link_name = "citten_assume_signed"]
    pub fn kitten_assume_signed(kitten: *mut Kitten, lit: i32);

    #[link_name = "citten_unit"]
    pub fn kitten_unit(kitten: *mut Kitten, lit: i32);
    #[link_name = "citten_binary"]
    pub fn kitten_binary(kitten: *mut Kitten, lit: i32, other: i32);

    #[link_name = "citten_clause"]
    pub fn kitten_clause(kitten: *mut Kitten, size: usize, lits: *mut i32);
    // Historical spelling kept for the existing call site in 'src/sweep.rs'
    // (this function already carried the 'citten' prefix in 'kitten.h').
    #[link_name = "citten_clause_with_id"]
    pub fn citten_clause_with_id(kitten: *mut Kitten, id: c_uint, size: usize, lits: *mut i32);
    #[link_name = "citten_clause_with_id"]
    pub fn kitten_clause_with_id(kitten: *mut Kitten, id: c_uint, size: usize, lits: *mut i32);
    #[link_name = "citten_clause_with_id_and_exception"]
    pub fn kitten_clause_with_id_and_exception(
        kitten: *mut Kitten,
        id: c_uint,
        size: usize,
        lits: *const i32,
        except: c_uint,
    );
    #[link_name = "citten_clause_with_id_and_equivalence"]
    pub fn kitten_clause_with_id_and_equivalence(
        kitten: *mut Kitten,
        id: c_uint,
        size: usize,
        lits: *const i32,
        first: c_uint,
        second: c_uint,
    );

    #[link_name = "citten_no_ticks_limit"]
    pub fn kitten_no_ticks_limit(kitten: *mut Kitten);
    #[link_name = "citten_set_ticks_limit"]
    pub fn kitten_set_ticks_limit(kitten: *mut Kitten, limit: u64);
    #[link_name = "citten_current_ticks"]
    pub fn kitten_current_ticks(kitten: *mut Kitten) -> u64;

    #[link_name = "citten_no_terminator"]
    pub fn kitten_no_terminator(kitten: *mut Kitten);
    #[link_name = "citten_set_terminator"]
    pub fn kitten_set_terminator(kitten: *mut Kitten, data: *mut c_void, terminator: TerminatorFn);

    #[link_name = "citten_solve"]
    pub fn kitten_solve(kitten: *mut Kitten) -> c_int;
    #[link_name = "citten_status"]
    pub fn kitten_status(kitten: *mut Kitten) -> c_int;

    #[link_name = "citten_value"]
    pub fn kitten_value(kitten: *mut Kitten, lit: c_uint) -> i8;
    #[link_name = "citten_signed_value"]
    pub fn kitten_signed_value(kitten: *mut Kitten, lit: i32) -> i8;
    #[link_name = "citten_fixed"]
    pub fn kitten_fixed(kitten: *mut Kitten, lit: c_uint) -> i8;
    #[link_name = "citten_fixed_signed"]
    pub fn kitten_fixed_signed(kitten: *mut Kitten, lit: i32) -> i8;
    #[link_name = "citten_failed"]
    pub fn kitten_failed(kitten: *mut Kitten, lit: c_uint) -> bool;
    #[link_name = "citten_flip_literal"]
    pub fn kitten_flip_literal(kitten: *mut Kitten, lit: c_uint) -> bool;
    #[link_name = "citten_flip_signed_literal"]
    pub fn kitten_flip_signed_literal(kitten: *mut Kitten, lit: i32) -> bool;

    #[link_name = "citten_compute_clausal_core"]
    pub fn kitten_compute_clausal_core(kitten: *mut Kitten, learned: *mut u64) -> c_uint;
    #[link_name = "citten_shrink_to_clausal_core"]
    pub fn kitten_shrink_to_clausal_core(kitten: *mut Kitten);

    #[link_name = "citten_traverse_core_ids"]
    pub fn kitten_traverse_core_ids(
        kitten: *mut Kitten,
        state: *mut c_void,
        traverse: TraverseCoreIdsFn,
    );
    #[link_name = "citten_traverse_core_clauses"]
    pub fn kitten_traverse_core_clauses(
        kitten: *mut Kitten,
        state: *mut c_void,
        traverse: TraverseCoreClausesFn,
    );
    #[link_name = "citten_traverse_core_clauses_with_id"]
    pub fn kitten_traverse_core_clauses_with_id(
        kitten: *mut Kitten,
        state: *mut c_void,
        traverse: TraverseCoreClauseFn,
    );
    #[link_name = "citten_trace_core"]
    pub fn kitten_trace_core(
        kitten: *mut Kitten,
        state: *mut c_void,
        trace: TraceCoreClauseFn,
    );
}
