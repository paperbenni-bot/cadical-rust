// Ported from legacy/src/solver.cpp and the 'Solver' declarations in
// legacy/src/cadical.hpp (post-3.1.0 upstream).
//
// The C++ code is split into three layers ('Solver' facade, 'External'
// communication layer, 'Internal' solver).  In this port the 'External'
// layer is merged into 'Internal' (see 'extend.rs'/'restore.rs'): the
// external-to-internal mapping ('e2i'/'i2e'), the external maximum
// variable ('ext_max_var'), assumptions, constraint, extension stacks
// and friends live on 'Internal'.  The 'External' methods used by
// 'solver.cpp' are therefore implemented here as private helpers on
// 'Solver'/'Internal' (named 'solver_*'/'external_*'), following the
// style of the other ported modules.
//
// Deviations from the C++ version:
//  * API-call tracing ('CADICAL_API_TRACE'/'CADICALAPITRACE' in the
//    constructor, 'trace_api_calls' below) and the DIMACS/extension
//    file IO ('read_dimacs', 'write_dimacs', 'write_extension',
//    'read_solution') are ported below, mirroring the upstream
//    'TRACE' call sites in 'solver.cpp' (begin-of-call lines only;
//    upstream writes no result suffixes to the trace file) and the
//    'Parser' in 'parse.cpp'.  Deviations: the 'api_*' statistics
//    counters incremented by the upstream 'TRACE' macro are not
//    kept (the Rust 'Stats' struct has no 'api_*' fields), and
//    the environment is read once per process (cached) instead
//    of in every constructor, so forked 'mobical' children
//    cannot deadlock on the inherited environment lock; the
//    upstream 'FATAL' aborts for the environment-variable
//    single-instance guard and for a failed trace-file open are
//    panics with the upstream messages; the 'FILE*' overload of
//    'trace_api_calls' ('trace_api_calls_file') takes ownership of
//    a 'std::fs::File' (which is therefore closed when the solver
//    is dropped, unlike an upstream user-owned 'FILE*'; every
//    trace line is flushed immediately, and 'mobical.rs' passes a
//    cloned descriptor so its own file stays open across
//    'init'/'reset' cycles); plain (uncompressed) file writing
//    for 'write_dimacs'/'write_extension' (reading understands
//    the usual compressed formats through external helpers, as
//    in 'cadical.rs'); 'read_solution' validates against the
//    current irredundant clauses (the saved 'External::original'
//    list is not kept, see below) and returns the upstream error
//    strings as 'Some(String)' instead of aborting in
//    'External::check_assignment'.
//  * The external-interface connection APIs are ported below
//    ('Terminator'/'Learner'/'FixedAssignmentListener'/
//    'ExternalPropagator' traits, the 'connect_*'/'disconnect_*'
//    methods, 'add_observed_var'/'remove_observed_var'/
//    'reset_observed_vars', 'observed', 'is_decision',
//    'force_backtrack', 'force_unassign' and 'get_propagator'), with
//    these adaptations: callbacks are owned 'Box<dyn Trait>' trait
//    objects stored on 'Internal' (upstream stores raw pointers to
//    user-owned objects), the upstream public fields 'is_lazy' and
//    'are_reasons_forgettable' of 'ExternalPropagator' become
//    accessor methods with 'false' defaults, and a propagator that
//    needs to call back into the solver during a callback must keep
//    a raw solver pointer itself (as C++ users do), because the
//    trait methods receive no solver argument.  Learned-clause
//    export to a connected 'Learner' is reconstructed in
//    'Internal::analyze_wrapper' ('internal.rs') instead of at the
//    upstream call sites in 'analyze.cpp'/'backbone.cpp'; see the
//    note there.
//  * Proof tracing ('trace_proof'/'flush_proof_trace'/
//    'close_proof_trace'/'reserve_ids') is ported below (see the
//    proof-tracing section).  The streamed 'Proof' calls have been
//    completed at the call sites in the other modules
//    (conflict-analysis learned clauses/units/empty clauses in
//    'analyze.rs'/'clause.rs', elimination resolvents via the
//    canonical 'new_resolved_irredundant_clause' in 'clause.rs',
//    called from 'elim.rs'/'elimfast.rs'), so streamed
//    LRAT/FRAT/LIDRUP/IDRUP/VeriPB proofs
//    cover those derivations; as a safety net the DRAT tracer
//    additionally replays clauses present in the internal
//    database at 'report_status' time that were not already
//    streamed (see 'drattracer.rs').
//    Online proof checking ('Internal::check' in 'internal.rs',
//    called from 'transition_to_steady_state' below when 'check'
//    and 'checkproof' are enabled) is ported in
//    'checker.rs'/'lratchecker.rs', with the carrier-feed deviation
//    documented there ('Proof' dispatch in this port only reaches
//    the sealed 'AnyTracer' file tracers, so the checkers are fed
//    through 'FratTracer' carriers instead of being connected to
//    'Proof' directly as upstream).
//  * Congruence soundness in proof mode: 'extract_gates' in
//    'congruence.rs' runs in every proof mode, as upstream: in
//    LRAT/FRAT mode with simulation-verified proof chains, and
//    in pure DRAT mode with the same verified derivations
//    streamed to the DRAT tracer as RUP additions (merges/units
//    that cannot be derived within the simulation bounds are
//    skipped exactly as in LRAT mode; see 'congruence.rs').
//  * Variable activation is deferred, as upstream post-3.1.0: a newly
//    internalized variable is *declared* ('Internal::declare_variable',
//    status 'DECLARED', queued in 'Internal::imports') and only
//    *activated* (marked active, enqueued and pushed to the score
//    heap) by 'Internal::activating_all_new_imported_literals' at the
//    next 'propagate'/'decide'/'solve' entry (or immediately for the
//    external-propagator paths in 'External::add'/'phase'/'unphase'/
//    'add_observed_var').  One deviation remains: internally created
//    extension variables from 'factor.rs' ('init_new_var') are still
//    activated eagerly there, bypassing 'imports'.
//  * The 'varinitswitch'/'varswitchscale' options (the 'ExtToInt'
//    hash-table switch thresholds) exist in 'options.rs', but the
//    mapping here is a plain 'Vec' (the 'ExtToInt' struct in
//    'exttoint.rs' is standalone), so the special-case update in
//    'Solver::set' for "varinitswitch" is a no-op.  Likewise
//    'varkeepname' is not acted on here; internal variables are
//    numbered sequentially in order of first use.  The
//    'varindexorder'/'varprioritizefirst'/'varprioritizeswap' options
//    are acted on in 'activating_all_new_imported_literals'/
//    'init_enqueue' in 'internal.rs'.
//  * 'checkfrozen'/'moltentab' (the 'External' molten-literal table)
//    is kept on 'Solver' itself instead of on 'Internal'.
//  * The external frozen counter ('External::frozentab' in C++) is
//    kept as 'Internal::ext_frozentab', separate from the internal
//    'frozentab', exactly as upstream: API 'freeze'/'melt'/'frozen'
//    (and the observed-variable freeze/melt) update and consult
//    both counters via 'solver_ext_freeze'/'solver_ext_melt', while
//    internal assume/constrain freezes touch only the internal
//    counter and stay invisible to 'Solver::frozen'.
//  * 'External::original' (the saved external clauses used only for
//    'opts.check' witness checking) is not kept; checking is skipped
//    in 'call_external_solve_and_check_results', as in the other
//    ported modules.
//  * Clause ids: added original clauses get their pre-allocated
//    proof id as solver clause id via an explicit
//    'new_clause_with_id' call in 'solver_add_new_original_clause'
//    (upstream 'new_clause (red, glue, new_id)' semantics), so
//    proof ids and internal clause ids agree for originals
//    (including restored clauses).
//  * 'close_proof_trace' flushing for the LIDRUP environment-variable
//    trace in 'solve'/'propagate'/'implied' is skipped (not ported).
//  * 'Solver::statistics'/'resources'/'options' print plain-text
//    versions (no terminal colors) because 'Stats' has no 'print'
//    method and 'Options::print' is an empty stub in this port;
//    'statistics' prints the core counters instead of the full
//    generated table.
//  * 'generate_cubes' externalizes the cube literals properly (the
//    C++ 'External::generate_cubes' discards the externalized values).
//  * 'copy_flags' copies 'ervars' from the source to the target (the
//    C++ line assigns in the opposite direction, which looks like an
//    upstream bug).
//  * 'Internal::check' (enabling online proof checking when leaving
//    the CONFIGURING state with 'check'/'checkproof' set) is ported
//    in 'internal.rs' and called from 'transition_to_steady_state'
//    below, with the carrier-feed deviation described above.
//  * 'Solver::limit' keeps the stubbed 'i32' value type instead of
//    the C++ 'int64_t'.

use crate::config::Config;
use crate::extend::WitnessIterator;
use crate::flags::Flags;
use crate::internal::Internal;
use crate::options::Options;
use crate::queue::Link;
use std::cell::UnsafeCell;
use std::io::Write as _;
use std::sync::atomic::{AtomicBool, Ordering};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(i32)]
pub enum State {
    Initializing = 1,
    Configuring = 2,
    Steady = 4,
    Adding = 8,
    AddingConstraint = 16,
    Solving = 32,
    Satisfied = 64,
    Unsatisfied = 128,
    Deleting = 256,
    Inconclusive = 512,
}

impl State {
    pub const READY: i32 = State::Configuring as i32
        | State::Steady as i32
        | State::Satisfied as i32
        | State::Unsatisfied as i32
        | State::Inconclusive as i32;
    pub const VALID: i32 = Self::READY | State::Adding as i32 | State::AddingConstraint as i32;
    pub const INVALID: i32 = State::Initializing as i32 | State::Deleting as i32;

    pub fn bit(self) -> i32 {
        self as i32
    }
}

/// The 'External' layer of the C++ code is merged into 'Internal' in
/// this port (see the header comment); this empty struct is kept for
/// parity.
pub struct External;

/*========================================================================*/
// External-interface callback traits ('cadical.hpp': 'Terminator',
// 'Learner', 'FixedAssignmentListener' and 'ExternalPropagator').
// Method names and argument patterns mirror upstream; the objects
// are owned by the solver (see the header comment).

/// Connected terminators are checked for termination regularly.  If
/// 'terminate' returns true the solver is terminated as soon as it
/// next calls the terminator (see 'Internal::terminated_asynchronously'
/// in 'internal.rs').
pub trait Terminator {
    fn terminate(&mut self) -> bool;
}

/// Connected learners export learned clauses: 'learning' checks the
/// size of a learned clause and only if it returns true are its
/// literals given to 'learn' one by one, terminated by a zero literal.
pub trait Learner {
    fn learning(&mut self, size: i32) -> bool;
    fn learn(&mut self, lit: i32);
}

/// Connected listeners get notified whenever the truth value of a
/// variable is fixed (for example during inprocessing or due to
/// derived unit clauses).  The argument is the external literal that
/// became true.
pub trait FixedAssignmentListener {
    fn notify_fixed_assignment(&mut self, lit: i32);
}

/// Allows to connect an external propagator to propagate values to
/// variables with an external clause as a reason or to learn new
/// clauses during the CDCL loop (without restart).  Only one
/// propagator can be connected; after connection every related
/// variable must be 'observed' (see 'Solver::add_observed_var').
pub trait ExternalPropagator {
    /// Lazy propagators only check complete assignments
    /// (upstream public field 'is_lazy'; adaptation as a method,
    /// see the header comment).
    fn is_lazy(&self) -> bool {
        false
    }

    /// Whether reason external clauses can be deleted (upstream
    /// public field 'are_reasons_forgettable').
    fn are_reasons_forgettable(&self) -> bool {
        false
    }

    /// Notify about assignments to observed variables (the literals
    /// that became true, as external literals).
    fn notify_assignment(&mut self, lits: &[i32]);

    /// Notify that a new decision level has started.
    fn notify_new_decision_level(&mut self);

    /// Notify a backtrack: keep this many decision levels (see the
    /// upstream comment on the trail/stack view).
    fn notify_backtrack(&mut self, new_level: usize);

    /// Check the found complete solution (after reconstruction).
    /// Returning false requires explaining why, either by providing
    /// an external clause in the following callbacks or by
    /// introducing new observed variables during this call.
    fn cb_check_found_model(&mut self, model: &[i32]) -> bool;

    /// Ask for the next decision literal; 0 lets the solver choose.
    fn cb_decide(&mut self) -> i32 {
        0
    }

    /// Ask whether there is an external propagation to make under
    /// the current assignment; 0 means none.
    fn cb_propagate(&mut self) -> i32 {
        0
    }

    /// Ask for the reason clause of a previous external propagation,
    /// literal by literal, terminated by 0.  The clause must contain
    /// the propagated literal.
    fn cb_add_reason_clause_lit(&mut self, _propagated_lit: i32) -> i32 {
        0
    }

    /// Whether an external clause is available to add (literal by
    /// literal via 'cb_add_external_clause_lit', terminated by 0).
    /// '*is_forgettable' indicates whether the clause may be removed
    /// by the solver during clause database reduction.
    fn cb_has_external_clause(&mut self, is_forgettable: &mut bool) -> bool;

    /// The next literal of the external clause to add, or 0 at the end.
    fn cb_add_external_clause_lit(&mut self) -> i32;
}

/// Allows to traverse all remaining irredundant clauses
/// ('ClauseIterator' in 'cadical.hpp'): if 'clause' returns 'false'
/// traversal aborts early.
pub trait ClauseIterator {
    fn clause(&mut self, clause: &[i32]) -> bool;
}

pub struct Solver {
    pub internal: *mut Internal,
    pub external: usize,
    pub state: State,
    pub adding_clause: bool,
    pub adding_constraint: bool,
    /// Molten literals for the 'checkfrozen' option ('External::moltentab'
    /// in C++), indexed by external variable.
    pub moltentab: Vec<bool>,
    /// Mirror of 'External::checkfrozen' in C++.
    pub checkfrozen: bool,
    /// API-call trace output ('Solver::trace_api_file' in C++):
    /// 'Some' while API tracing is enabled for this instance.
    ///
    /// Interior mutability: 'trace_api_call' takes '&self' (as the
    /// C++ 'TRACE' macro writes through the member in a non-'const'
    /// method that is called from many 'const' ones), but appending to
    /// the file mutates it.  'UnsafeCell' gives that access a
    /// legitimate 'SharedReadWrite' tag under Stacked Borrows instead
    /// of casting '&self' to '*mut Solver' (which Miri rejects).
    pub trace_api_file: UnsafeCell<Option<Box<dyn std::io::Write>>>,
    /// Mirror of 'Solver::close_trace_api_file' in C++: close (drop)
    /// the trace file explicitly in the destructor.
    pub close_trace_api_file: bool,
    /// Whether this instance owns the process-wide
    /// environment-variable API-trace guard (see
    /// 'TRACING_API_VIA_ENV' below).
    pub trace_via_env: bool,
}

/*------------------------------------------------------------------------*/
// API-call tracing through the environment variable
// ('tracing_api_calls_through_environment_variable_method' in
// legacy/src/solver.cpp): a process-wide guard ensuring at most one
// 'Solver' instance traces API calls through 'CADICAL_API_TRACE'
// (falling back to 'CADICALAPITRACE') at a time.

static TRACING_API_VIA_ENV: AtomicBool = AtomicBool::new(false);

/// The trace file path named by the environment, if any (upstream
/// reads 'CADICAL_API_TRACE' first, then 'CADICALAPITRACE'; a
/// present-but-empty value is kept, as upstream 'getenv' would
/// return it and the subsequent open would fail).  Deviation:
/// the environment is read once per process and cached (upstream
/// re-reads it in every constructor); apart from avoiding a
/// 'getenv' per construction, this keeps the forked children of
/// 'mobical.rs' from deadlocking on the inherited libc
/// environment lock when a fork lands while another thread is
/// constructing a solver.
fn solver_api_trace_env_path() -> Option<&'static str> {
    static PATH: std::sync::OnceLock<Option<String>> = std::sync::OnceLock::new();
    PATH.get_or_init(|| {
        std::env::var("CADICAL_API_TRACE")
            .ok()
            .or_else(|| std::env::var("CADICALAPITRACE").ok())
    })
    .as_deref()
}

/*------------------------------------------------------------------------*/
// Private copies of the 'External' layer helpers (see the header
// comment).  These operate on the merged 'Internal'.

/// Whether an external literal is marked in a boolean map (private copy
/// of 'External::marked', as in 'restore.rs'/'extend.rs').
fn solver_marked_ext(map: &[bool], elit: i32) -> bool {
    let a = elit.unsigned_abs() as usize;
    if a == 0 {
        return false;
    }
    let ulit = 2 * (a - 1) + (elit < 0) as usize;
    ulit < map.len() && map[ulit]
}

/// Mark an external literal in a boolean map (private copy of
/// 'External::mark', as in 'restore.rs'/'extend.rs').
fn solver_mark_ext(map: &mut Vec<bool>, elit: i32) {
    let a = elit.unsigned_abs() as usize;
    if a == 0 {
        return;
    }
    let ulit = 2 * (a - 1) + (elit < 0) as usize;
    if ulit >= map.len() {
        map.resize(ulit + 1, false);
    }
    map[ulit] = true;
}

/// The internal variable index for an external variable ('internal_lit'
/// in C++), or 0 if there is no mapping yet.
fn solver_internal_lit_unsigned(internal: &Internal, elit: i32) -> i32 {
    debug_assert!(elit != i32::MIN);
    let eidx = elit.unsigned_abs() as usize;
    if eidx == 0 || eidx >= internal.e2i.len() {
        0
    } else {
        internal.e2i[eidx]
    }
}

/// ('External::reset_extended' in C++.)
fn solver_reset_extended(internal: &mut Internal) {
    internal.extended = false;
}

/// Enqueue a freshly activated variable at the end of the decision
/// queue and push it to the score heap (private copy of the default
/// branch of 'init_enqueue' in legacy/src/queue.cpp, used by the
/// immediate 'solver_reactivate' below; deferred activation uses
/// 'Internal::init_enqueue').
fn solver_enqueue_new_var(internal: &mut Internal, idx: i32) {
    internal.stats.vars_bumped += 1;
    internal.btab[idx as usize] = internal.stats.vars_bumped;
    internal.queue.enqueue(&mut internal.links, idx);
    internal.update_queue_unassigned(internal.queue.last);
    if !internal.scores.contains(idx as u32) {
        // The 'DerefMut' access to 'scores' rebinds the heap comparator
        // to this borrow (see internal.rs).
        internal.scores.push_back(idx as u32);
    }
}

/// ('Internal::declare_variable' in legacy/src/internal.cpp:
/// declare the variable and queue it in 'imports' for deferred
/// activation by 'Internal::activating_all_new_imported_literals'.)
/// Kept as a wrapper for the 'restore.rs' call site.
pub(crate) fn solver_declare_variable(internal: &mut Internal, ilit: i32) {
    internal.declare_variable(ilit);
}

/// ('Internal::reactivate' in legacy/src/flags.cpp.)
pub(crate) fn solver_reactivate(internal: &mut Internal, ilit: i32) {
    let idx = ilit.unsigned_abs() as i32;
    debug_assert!(!internal.active(ilit));
    let status = internal.flags(ilit).status;
    debug_assert!(status != Flags::FIXED);
    debug_assert!(status != Flags::UNUSED);
    match status {
        Flags::ELIMINATED => internal.stats.vars_now_eliminated -= 1,
        Flags::SUBSTITUTED => internal.stats.vars_now_substituted -= 1,
        Flags::PURE => internal.stats.vars_now_pure -= 1,
        _ => {}
    }
    {
        let f = internal.flags_mut(ilit);
        f.status = Flags::ACTIVE;
        f.sweep = false;
    }
    internal.stats.vars_reactivated += 1;
    internal.stats.vars_inactive -= 1;
    internal.stats.vars_active += 1;
    // Re-enqueue only if the variable left the heap (it normally stays
    // in the decision queue while inactive, as in the other modules).
    if !internal.scores.contains(idx as u32) {
        solver_enqueue_new_var(internal, idx);
    }
}

/// ('External::reserve' in legacy/src/external.cpp.)
fn solver_reserve_external(
    internal: &mut Internal,
    moltentab: &mut Vec<bool>,
    checkfrozen: bool,
    new_max_var: i32,
) {
    debug_assert!(internal.ext_max_var < new_max_var);
    // 'internal->reserve_vars (new_max_var)': allocate the internal
    // tables, without changing 'max_var' or activating anything.
    internal.reserve_vars(new_max_var);
    if internal.lrat || internal.frat {
        let need = 2 * new_max_var as usize + 2;
        if internal.ext_units.len() < need {
            internal.ext_units.resize(need, 0);
        }
    }
    if internal.lrat && internal.ext_flags.len() < new_max_var as usize + 1 {
        internal.ext_flags.resize(new_max_var as usize + 1, false);
    }
    if internal.ervars.len() < new_max_var as usize + 1 {
        internal.ervars.resize(new_max_var as usize + 1, false);
    }
    // 'reserve_at_least (internal->i2e, new_max_var + 1)' in C++ only
    // reserves capacity; the length is driven by 'declare_var' below.
    crate::util::reserve_at_least(&mut internal.i2e, new_max_var as usize + 1);
    if checkfrozen && moltentab.len() < new_max_var as usize + 1 {
        moltentab.resize(new_max_var as usize + 1, false);
    }
    internal.ext_max_var = new_max_var;
}

/// ('External::declare_var' in legacy/src/external.cpp.)
fn solver_declare_var(internal: &mut Internal, new_var: i32, extension: bool) -> i32 {
    let mut ilit = solver_internal_lit_unsigned(internal, new_var);
    if ilit == 0 {
        // 'varkeepname' exists in 'options.rs' but is not acted on
        // here (see the header comment); sequential numbering is used.
        ilit = internal.max_var + 1;
        if (ilit as usize) >= internal.i2e.len() {
            internal.i2e.resize(ilit as usize + 1, 0);
        }
        if (new_var as usize) >= internal.e2i.len() {
            internal.e2i.resize(new_var as usize + 1, 0);
        }
        crate::LOG!("new mapping external {} to internal {}", new_var, ilit);
        internal.e2i[new_var as usize] = ilit;
        internal.i2e[ilit as usize] = new_var;
        solver_declare_variable(internal, ilit);
        debug_assert!(internal.max_var >= ilit);
    }
    if extension {
        internal.stats.variables_extension += 1;
    } else {
        internal.stats.variables_original += 1;
    }
    internal.e2i[new_var as usize]
}

/// ('External::init' in legacy/src/external.cpp.)
fn solver_init_external(
    internal: &mut Internal,
    moltentab: &mut Vec<bool>,
    checkfrozen: bool,
    new_max_var: i32,
    extension: bool,
) {
    if new_max_var <= internal.ext_max_var {
        solver_declare_var(internal, new_max_var, extension);
        return;
    }
    solver_reserve_external(internal, moltentab, checkfrozen, new_max_var);
    solver_declare_var(internal, new_max_var, extension);
}

/// ('External::internalize' in legacy/src/external.cpp.)
fn solver_internalize(
    internal: &mut Internal,
    moltentab: &mut Vec<bool>,
    checkfrozen: bool,
    elit: i32,
    extension: bool,
) -> i32 {
    if elit == 0 {
        return 0;
    }
    debug_assert!(elit != i32::MIN);
    let eidx = elit.unsigned_abs() as i32;
    if extension && eidx <= internal.ext_max_var {
        panic!(
            "can not add a definition for an already used variable {}",
            eidx
        );
    }
    if eidx > internal.ext_max_var {
        solver_init_external(internal, moltentab, checkfrozen, eidx, extension);
    }
    if extension {
        if (eidx as usize) >= internal.ervars.len() {
            internal.ervars.resize(eidx as usize + 1, false);
        }
        internal.ervars[eidx as usize] = true;
    }
    let mut ilit_unsigned = solver_internal_lit_unsigned(internal, eidx);
    if ilit_unsigned == 0 {
        ilit_unsigned = solver_declare_var(internal, eidx, false);
    }
    let mut ilit = ilit_unsigned;
    if elit < 0 {
        ilit = -ilit;
    }
    if checkfrozen && (eidx as usize) < moltentab.len() && moltentab[eidx as usize] {
        panic!("can not reuse molten literal {}", eidx);
    }
    let status = internal.flags(ilit).status;
    if status == Flags::UNUSED {
        solver_declare_variable(internal, ilit_unsigned);
    } else if status != Flags::DECLARED
        && status != Flags::ACTIVE
        && status != Flags::FIXED
    {
        // Only eliminated/substituted/pure variables reach this
        // branch ('DECLARED' ones stay queued in 'imports' until the
        // next activation).
        solver_reactivate(internal, ilit_unsigned);
    }
    // 'flags.factored = extension' in C++: the Rust 'Flags' has no
    // plain 'factored' bit (see 'flags.rs'), so only the elimination
    // flag clearing is kept.
    if extension {
        internal.flags_mut(ilit).elim = false;
    }
    if !solver_marked_ext(&internal.tainted, elit) && solver_marked_ext(&internal.witness, -elit) {
        crate::LOG!("marking tainted {}", elit);
        solver_mark_ext(&mut internal.tainted, elit);
    }
    ilit
}

/// Whether the given external literal is a valid input literal
/// ('External::is_valid_input' in C++).
fn solver_is_valid_input(internal: &Internal, elit: i32) -> bool {
    debug_assert!(elit != 0 && elit != i32::MIN);
    let eidx = elit.unsigned_abs() as usize;
    eidx > internal.ext_max_var as usize
        || eidx >= internal.ervars.len()
        || !internal.ervars[eidx]
}

/// ('External::frozen' in legacy/src/external.hpp:302-311, on the
/// separate external frozen counter 'Internal::ext_frozentab' --
/// NOT the internal 'frozentab' consulted by 'Internal::frozen'
/// for assume/constrain freezes, which upstream keeps invisible
/// to this API query.)
fn solver_frozen_elit(internal: &Internal, elit: i32) -> bool {
    debug_assert!(elit != 0 && elit != i32::MIN);
    let eidx = elit.unsigned_abs() as i32;
    if eidx > internal.ext_max_var {
        return false;
    }
    if (eidx as usize) >= internal.ext_frozentab.len() {
        return false;
    }
    internal.ext_frozentab[eidx as usize] > 0
}

/// ('External::freeze' in legacy/src/external.cpp:782-796, external
/// half; the caller has internalized 'elit' to 'ilit' as upstream
/// 'External::freeze' does internally.)  Grows the external table
/// on demand to 'eidx + 1' entries (upstream sizing), saturates at
/// 'u32::MAX', then passes the freeze on to the internal solver,
/// which keeps its own counter.  Unlike the internal
/// 'Internal::freeze' (legacy/src/internal.hpp), there is no
/// 'relevanttab' check here (upstream 'External::freeze' has none;
/// the observed-variable protection lives in 'solver_ext_melt').
fn solver_ext_freeze(internal: &mut Internal, elit: i32, ilit: i32) {
    let eidx = elit.unsigned_abs() as usize;
    if eidx >= internal.ext_frozentab.len() {
        internal.ext_frozentab.resize(eidx + 1, 0);
    }
    {
        let r = &mut internal.ext_frozentab[eidx];
        if *r < u32::MAX {
            *r += 1;
        }
    }
    internal.freeze(ilit);
}

/// ('External::melt' in legacy/src/external.cpp:798-821, external
/// half; the caller has internalized 'elit' to 'ilit'.)  Upstream
/// asserts the external counter exists and is positive (the
/// 'Solver::melt' API contract is enforced by its 'REQUIRE' check
/// before this is reached, and the observed-variable paths keep
/// the counter balanced).  Saturates at 'u32::MAX' (never melts),
/// decrements otherwise, and an observed variable can not be
/// completely molten at the external layer either (its counter
/// is bumped back to 1 when it would reach 0 while observed).
/// The melt is then passed on to the internal solver, whose own
/// counter (with its 'relevanttab' guard) is decremented
/// independently.  Note there is no 'relevanttab' check at this
/// external layer upstream -- only the 'is_observed' check.
fn solver_ext_melt(internal: &mut Internal, elit: i32, ilit: i32) {
    let eidx = elit.unsigned_abs() as usize;
    debug_assert!(eidx < internal.ext_frozentab.len());
    debug_assert!(internal.ext_frozentab[eidx] > 0);
    {
        let r = &mut internal.ext_frozentab[eidx];
        if *r < u32::MAX {
            *r -= 1;
            if *r == 0
                && eidx < internal.is_observed.len()
                && internal.is_observed[eidx]
            {
                *r += 1;
            }
        }
    }
    internal.melt(ilit);
}

/// ('External::fixed' in legacy/src/internal.hpp.)
fn solver_fixed_elit(internal: &Internal, elit: i32) -> i32 {
    debug_assert!(elit != 0 && elit != i32::MIN);
    let eidx = elit.unsigned_abs() as i32;
    if eidx > internal.ext_max_var {
        return 0;
    }
    let ilit_unsigned = solver_internal_lit_unsigned(internal, eidx);
    if ilit_unsigned == 0 {
        return 0;
    }
    let ilit = if elit < 0 {
        -ilit_unsigned
    } else {
        ilit_unsigned
    };
    internal.fixed(ilit)
}

/// ('Internal::phase' in legacy/src/phases.cpp; private copy here, as
/// 'phases.rs' only ports 'copy_phases'.)
fn solver_phase_internal(internal: &mut Internal, lit: i32) {
    let idx = internal.vidx(lit);
    let new_forced_phase = crate::util::sign(lit) as i8;
    if internal.phases.forced[idx as usize] != new_forced_phase {
        internal.phases.forced[idx as usize] = new_forced_phase;
    }
}

/// ('Internal::unphase' in legacy/src/phases.cpp; private copy here.)
fn solver_unphase_internal(internal: &mut Internal, lit: i32) {
    let idx = internal.vidx(lit);
    internal.phases.forced[idx as usize] = 0;
}

/*------------------------------------------------------------------------*/
// Clause addition: private copies of 'Internal::add_original_lit' and
// 'Internal::add_new_original_clause' (legacy/src/internal.cpp and
// legacy/src/clause.cpp), which are not ported as 'Internal' methods
// in this port ('restore.rs' collects clause literals via its
// 'add_original_lit' and finishes restored clauses through
// 'finish_added_clause_with_id', which calls the clause-adding
// helper below).

pub(crate) fn solver_add_new_original_clause(internal: &mut Internal, id: i64) {
    if !internal.from_propagator && internal.level != 0 && internal.opts.ilb == 0 {
        internal.backtrack_without_updating_phases(0);
    } else if internal.changed_val != 0 {
        debug_assert!(internal.val(internal.changed_val) != 0);
        let new_level = internal.var(internal.changed_val).level - 1;
        debug_assert!(new_level >= 0);
        internal.backtrack_without_updating_phases(new_level);
    }
    debug_assert_eq!(internal.changed_val, 0);
    crate::LOG!(internal.original.as_slice(), "original clause");
    debug_assert!(internal.clause.is_empty());
    let mut skip = false;
    let mut learned_levels: Vec<i32> = Vec::new();
    let mut unassigned = 0usize;
    internal.newest_clause = std::ptr::null_mut();
    if internal.unsat {
        crate::LOG!("skipping clause since formula is already inconsistent");
        skip = true;
    } else {
        let original = internal.original.clone();
        for &lit in &original {
            let tmp = internal.marked_lit(lit);
            if tmp > 0 {
                crate::LOG!("removing duplicated literal {}", lit);
            } else if tmp < 0 {
                crate::LOG!("tautological since both {} and {} occur", -lit, lit);
                skip = true;
            } else {
                internal.mark_lit(lit);
                let ftmp = internal.fixed(lit);
                if ftmp < 0 {
                    crate::LOG!("removing falsified literal {}", lit);
                    if internal.lrat {
                        let elit = internal.externalize(lit);
                        let eidx =
                            ((elit > 0) as usize) + 2 * elit.unsigned_abs() as usize;
                        // the external units are handled somewhere else
                        if internal.ext_units.get(eidx).copied().unwrap_or(0) == 0 {
                            let uid = internal.unit_id(-lit);
                            internal.lrat_chain.push(uid);
                        }
                    }
                } else if ftmp > 0 {
                    crate::LOG!("satisfied since literal {} true", lit);
                    skip = true;
                } else {
                    internal.clause.push(lit);
                    debug_assert!(internal.flags(lit).status != Flags::UNUSED);
                    let vtmp = internal.val(lit);
                    if vtmp != 0 {
                        let lev = internal.var(lit).level;
                        if !learned_levels.contains(&lev) {
                            learned_levels.push(lev);
                        }
                    } else {
                        unassigned += 1;
                    }
                }
            }
        }
        for &lit in &original {
            internal.unmark_lit(lit);
        }
    }
    if skip {
        if internal.proof != 0 {
            let proof = internal.proof as *mut crate::proof::Proof;
            let eclause = internal.eclause.clone();
            unsafe {
                (*proof).delete_external_original_clause(id, false, &eclause);
            }
        }
    } else {
        let mut new_id = id;
        let size = internal.clause.len();
        if internal.original.len() > size {
            internal.clause_id += 1;
            new_id = internal.clause_id;
            if internal.proof != 0 {
                let proof = internal.proof as *mut crate::proof::Proof;
                if internal.lrat {
                    internal.lrat_chain.push(id);
                }
                let clause = internal.clause.clone();
                let chain = internal.lrat_chain.clone();
                let eclause = internal.eclause.clone();
                unsafe {
                    (*proof).add_derived_clause_literals(new_id, false, &clause, &chain);
                    (*proof).delete_external_original_clause(id, false, &eclause);
                }
            }
            if internal.from_propagator
                && internal.opts.check != 0
                && internal.is_external_forgettable(id)
            {
                internal.mark_garbage_external_forgettable(id);
            }
        }
        internal.eclause.clear();
        internal.lrat_chain.clear();
        if size == 0 {
            debug_assert!(!internal.unsat);
            internal.unsat = true;
            internal.conflict_id = new_id;
            internal.marked_failed = true;
            internal.conclusion.push(new_id);
        } else if size == 1 {
            internal.handle_external_clause(std::ptr::null_mut(), new_id);
        } else {
            internal.move_literals_to_watch();
            internal.check_watched_literal_invariants();
            let glue = (learned_levels.len() + unassigned) as i32;
            debug_assert!(glue <= size as i32);
            let clause_redundancy = internal.from_propagator && internal.ext_clause_forgettable;
            // Upstream 'add_new_original_clause' passes the
            // pre-allocated original id explicitly to 'new_clause'
            // (the 'new_id' argument); mirror that with
            // 'new_clause_with_id' so the solver clause id always
            // equals the proof id (reserved, shortened and restored
            // clauses alike).  The two-argument 'new_clause'
            // heuristic in 'clause.rs' cannot recover the restored
            // clauses' old id and reused the current 'clause_id' for
            // every restored clause, colliding ids in the proof
            // stream (exposed by the online LRAT checker).
            let c = internal.new_clause_with_id(clause_redundancy, glue, new_id);
            let cid = unsafe { (*c).id };
            internal.original.clear();
            internal.handle_external_clause(c, cid);
            internal.watch_clause(c);
            internal.clause.clear();
            internal.newest_clause = c;
        }
    }
    internal.clause.clear();
    internal.lrat_chain.clear();
}

/// ('Internal::add_original_lit' in legacy/src/internal.cpp; private
/// copy here.  For non-zero literals this delegates to the
/// collecting helper in 'restore.rs', which only collects the
/// literals.)
fn solver_add_original_lit(internal: &mut Internal, lit: i32) {
    debug_assert!(lit == 0 || (lit.unsigned_abs() as i32) <= internal.max_var);
    if lit != 0 {
        internal.add_original_lit(lit);
        return;
    }
    let id = if internal.original_id < internal.reserved_ids {
        internal.original_id += 1;
        internal.original_id
    } else {
        internal.clause_id += 1;
        internal.clause_id
    };
    if internal.proof != 0 {
        // Upstream 'assert (!original.size () || !external->eclause.empty ())'
        // (internal.cpp) is compiled out under 'NDEBUG'; an empty original
        // clause legitimately has neither literal buffer filled.
        debug_assert!(!internal.original.is_empty() || !internal.eclause.is_empty());
        let proof = internal.proof as *mut crate::proof::Proof;
        let eclause = internal.eclause.clone();
        unsafe {
            (*proof).add_external_original_clause(id, false, &eclause, false);
        }
    }
    if internal.opts.check != 0
        && (internal.opts.checkwitness != 0 || internal.opts.checkfailed != 0)
    {
        let forgettable = internal.from_propagator && internal.ext_clause_forgettable;
        if forgettable {
            debug_assert!(!internal.original.is_empty() || !internal.eclause.is_empty());
            let mut saved: Vec<i32> = vec![1];
            saved.extend(internal.eclause.iter().copied());
            internal.forgettable_original.insert(id, saved);
        }
    }
    solver_add_new_original_clause(internal, id);
    internal.original.clear();
}

/*------------------------------------------------------------------------*/
// Traversal helpers for 'copy' (private copies of the C++
// 'ClauseIterator'/'WitnessIterator' based traversals in
// legacy/src/external.cpp and legacy/src/internal.cpp).

#[derive(Default)]
struct SolverWitnessCollector {
    entries: Vec<(Vec<i32>, Vec<i32>, i64)>,
}

impl WitnessIterator for SolverWitnessCollector {
    fn witness(&mut self, clause: &[i32], witness: &[i32], id: i64) -> bool {
        self.entries.push((clause.to_vec(), witness.to_vec(), id));
        true
    }
}

/// Collect the irredundant clauses in external literals ('Solver::
/// traverse_clauses' in legacy/src/solver.cpp: frozen units first,
/// then the internal clauses of 'Internal::traverse_clauses').
fn solver_collect_clauses(internal: &Internal) -> Vec<Vec<i32>> {
    let mut result: Vec<Vec<i32>> = Vec::new();
    if internal.unsat {
        // 'External::traverse_all_frozen_units_as_clauses' returns
        // true without clauses and 'Internal::traverse_clauses'
        // yields the empty clause.
        result.push(Vec::new());
        return result;
    }
    for idx in 1..=internal.ext_max_var {
        if !solver_frozen_elit(internal, idx) {
            continue;
        }
        let tmp = solver_fixed_elit(internal, idx);
        if tmp == 0 {
            continue;
        }
        result.push(vec![if tmp < 0 { -idx } else { idx }]);
    }
    let clauses = internal.clauses.clone();
    for c in clauses {
        if unsafe { (*c).garbage() } || unsafe { (*c).redundant() } {
            continue;
        }
        let mut satisfied = false;
        let mut eclause: Vec<i32> = Vec::new();
        let lits = unsafe { (*c).lits().to_vec() };
        for ilit in lits {
            let tmp = internal.fixed(ilit);
            if tmp > 0 {
                satisfied = true;
                break;
            }
            if tmp < 0 {
                continue;
            }
            if (ilit.unsigned_abs() as usize) < internal.i2e.len()
                && internal.i2e[ilit.unsigned_abs() as usize] != 0
            {
                eclause.push(internal.externalize(ilit));
            }
            // Unmapped internal literals (extension variables without
            // an external name) are skipped here; in C++ they would
            // externalize to 0.
        }
        if !satisfied {
            result.push(eclause);
        }
    }
    result
}

/*------------------------------------------------------------------------*/
// DIMACS / solution input helpers (private copies of the 'File' /
// 'Parser' helpers in legacy/src/file.cpp and legacy/src/parse.cpp,
// following 'cadical.rs', which cannot be reused here as they are
// private to that module).

const SOLVER_FORCED: i32 = 0;
const SOLVER_STRICT: i32 = 2;

fn solver_ch_as_char(ch: i32) -> char {
    if ch <= 0 {
        '\0'
    } else {
        (ch as u8) as char
    }
}

struct SolverInput {
    data: Vec<u8>,
    pos: usize,
    lineno: u64,
    name: String,
}

impl SolverInput {
    fn new(data: Vec<u8>, name: &str) -> Self {
        SolverInput {
            data,
            pos: 0,
            lineno: 1,
            name: name.to_string(),
        }
    }

    fn get(&mut self) -> i32 {
        if self.pos >= self.data.len() {
            -1
        } else {
            let b = self.data[self.pos];
            self.pos += 1;
            if b == b'\n' {
                self.lineno += 1;
            }
            b as i32
        }
    }

    fn perr(&self, msg: String) -> String {
        format!("{}:{}: parse error: {}", self.name, self.lineno, msg)
    }

    fn parse_string(&mut self, s: &str, mut prev: char) -> Result<(), String> {
        for p in s.chars() {
            let ch = self.get();
            if ch == p as i32 {
                prev = p;
            } else if p == ' ' {
                return Err(self.perr(format!("expected space after '{}'", prev)));
            } else {
                return Err(self.perr(format!("expected '{}' after '{}'", p, prev)));
            }
        }
        Ok(())
    }

    fn parse_positive_int(&mut self, ch: &mut i32, name: &str) -> Result<i32, String> {
        debug_assert!(solver_ch_as_char(*ch).is_ascii_digit());
        let mut res: i64 = (*ch - '0' as i32) as i64;
        loop {
            *ch = self.get();
            if !solver_ch_as_char(*ch).is_ascii_digit() {
                break;
            }
            let digit = (*ch - '0' as i32) as i64;
            if (i32::MAX as i64) / 10 < res || (i32::MAX as i64) - digit < 10 * res {
                return Err(self.perr(format!("too large '{}' in header", name)));
            }
            res = 10 * res + digit;
        }
        Ok(res as i32)
    }

    fn parse_positive_u64(&mut self, ch: &mut i32, name: &str) -> Result<u64, String> {
        debug_assert!(solver_ch_as_char(*ch).is_ascii_digit());
        let mut res: u64 = (*ch - '0' as i32) as u64;
        loop {
            *ch = self.get();
            if !solver_ch_as_char(*ch).is_ascii_digit() {
                break;
            }
            let digit = (*ch - '0' as i32) as u64;
            if u64::MAX / 10 < res || u64::MAX - digit < 10 * res {
                return Err(self.perr(format!("too large '{}' in header", name)));
            }
            res = 10 * res + digit;
        }
        Ok(res)
    }

    /// 'Parser::parse_lit'.  The returned error string
    /// "unexpected 'a' in CNF" (the C++ 'cube_token') is not a
    /// 'PER' string, exactly as in 'parse.cpp'.
    fn parse_lit(
        &mut self,
        ch: &mut i32,
        vars: &mut i32,
        strict: i32,
    ) -> Result<i32, String> {
        if *ch == 'a' as i32 {
            return Err("unexpected 'a' in CNF".to_string());
        }
        let sign: i64;
        if *ch == '-' as i32 {
            *ch = self.get();
            if !solver_ch_as_char(*ch).is_ascii_digit() {
                return Err(self.perr("expected digit after '-'".to_string()));
            }
            sign = -1;
        } else if !solver_ch_as_char(*ch).is_ascii_digit() {
            return Err(self.perr("expected digit or '-'".to_string()));
        } else {
            sign = 1;
        }
        let mut lit: i64 = (*ch - '0' as i32) as i64;
        loop {
            *ch = self.get();
            if !solver_ch_as_char(*ch).is_ascii_digit() {
                break;
            }
            let digit = (*ch - '0' as i32) as i64;
            if (i32::MAX as i64) / 10 < lit || (i32::MAX as i64) - digit < 10 * lit {
                return Err(self.perr("literal too large".to_string()));
            }
            lit = 10 * lit + digit;
        }
        if *ch == '\r' as i32 {
            *ch = self.get();
        }
        if *ch != 'c' as i32
            && *ch != ' ' as i32
            && *ch != '\t' as i32
            && *ch != '\n' as i32
            && *ch != -1
        {
            return Err(self.perr(format!(
                "expected white space after '{}'",
                sign * lit
            )));
        }
        if lit > *vars as i64 {
            if strict != SOLVER_FORCED {
                return Err(self.perr(format!(
                    "literal {} exceeds maximum variable {}",
                    sign * lit, vars
                )));
            } else {
                *vars = lit as i32;
            }
        }
        Ok((sign * lit) as i32)
    }
}

fn solver_parser_message(solver: &Solver, text: &str) {
    let internal = solver.internal_ref();
    if internal.opts.quiet != 0 {
        return;
    }
    let prefix = internal.prefix.clone();
    print!("{}{}\n", prefix, text);
    let _ = std::io::stdout().flush();
}

fn solver_decompressor_for(path: &str) -> Option<(&'static str, Vec<&'static str>, &[u8])> {
    if path.ends_with(".xz") {
        Some(("xz", vec!["-c", "-d"], &[0xFD, 0x37, 0x7A, 0x58, 0x00]))
    } else if path.ends_with(".lzma") {
        Some(("lzma", vec!["-c", "-d"], &[0x5D]))
    } else if path.ends_with(".bz2") {
        Some(("bzip2", vec!["-c", "-d"], &[0x42, 0x5A, 0x68]))
    } else if path.ends_with(".gz") {
        Some(("gzip", vec!["-c", "-d"], &[0x1F, 0x8B]))
    } else if path.ends_with(".7z") {
        Some((
            "7z",
            vec!["x", "-so"],
            &[0x37, 0x7A, 0xBC, 0xAF, 0x27, 0x1C],
        ))
    } else {
        None
    }
}

/// Read a whole (possibly compressed) input file; 'error' is the
/// message returned when the plain file cannot be read (the C++
/// 'error_message.init' strings in 'solver.cpp').
fn solver_read_input_bytes(path: &str, error: &str) -> Result<Vec<u8>, String> {
    let plain = std::fs::read(path).map_err(|_| error.to_string())?;
    if let Some((prg, args, sig)) = solver_decompressor_for(path) {
        if plain.len() < sig.len() || &plain[..sig.len()] != sig {
            eprintln!(
                "c warning: file type signature check for '{}' failed",
                path
            );
            return Ok(plain);
        }
        if let Some(found) = crate::file::File::find_program(prg) {
            match std::process::Command::new(&found).args(&args).arg(path).output() {
                Ok(out) if out.status.success() => return Ok(out.stdout),
                _ => {
                    eprintln!("c warning: failed to decompress '{}'", path);
                    return Ok(plain);
                }
            }
        }
        // Program not found: fall back to reading the file plainly.
    }
    Ok(plain)
}

/// Restore weakened clauses before collecting the current
/// irredundant clauses (upstream 'Internal::restore_clauses' in
/// 'Solver::write_dimacs'; the Rust port asserts the preconditions
/// of the direct call, so guard it as in 'cadical.rs').
fn solver_restore_clauses_if_needed(solver: &mut Solver) {
    let needed = {
        let internal = solver.internal_ref();
        internal.opts.restoreall != 0 || !internal.tainted.is_empty()
    };
    if needed {
        let _ = solver.internal_mut().restore_clauses();
    }
}

/// ('External::traverse_all_non_frozen_units_as_witnesses' in
/// legacy/src/external.cpp.)
fn solver_traverse_non_frozen_units(
    internal: &Internal,
    it: &mut dyn WitnessIterator,
) -> bool {
    if internal.unsat {
        return true;
    }
    for idx in 1..=internal.ext_max_var {
        if solver_frozen_elit(internal, idx) {
            continue;
        }
        let tmp = solver_fixed_elit(internal, idx);
        if tmp == 0 {
            continue;
        }
        let unit = if tmp < 0 { -idx } else { idx };
        let ilit_unsigned = solver_internal_lit_unsigned(internal, idx);
        let ilit = if tmp < 0 {
            -ilit_unsigned
        } else {
            ilit_unsigned
        };
        // Heuristically add the external maximum variable to the
        // id to avoid reusing ids (as upstream).
        let id = if internal.lrat {
            internal.unit_id(ilit)
        } else {
            1
        };
        if !it.witness(&[unit], &[unit], id + internal.ext_max_var as i64) {
            return false;
        }
    }
    true
}

/// DIMACS / INCCNF parsing ('Parser::parse_dimacs_non_profiled' in
/// legacy/src/parse.cpp), adding clauses to the solver through its
/// public API (and hence through the API-trace path, as upstream;
/// 'read_dimacs' itself has no 'TRACE' line upstream).
struct SolverDimacsParser<'a> {
    solver: &'a mut Solver,
    input: SolverInput,
    want_incremental: bool,
}

impl<'a> SolverDimacsParser<'a> {
    /// Returns '(vars, incremental, cubes)'.
    fn parse(
        &mut self,
        strict_in: i32,
    ) -> Result<(i32, bool, Vec<i32>), String> {
        let start = crate::resources::absolute_process_time();
        let mut strict = strict_in;
        let mut found_inccnf_header = false;
        let mut vars: i32 = 0;
        let mut declared: i32 = 0;
        let mut clauses_declared: u64 = 0;
        let mut ch: i32;

        // Comments before the header, with embedded options.
        loop {
            ch = self.input.get();
            if strict != SOLVER_STRICT
                && (ch == ' ' as i32
                    || ch == '\n' as i32
                    || ch == '\t' as i32
                    || ch == '\r' as i32)
            {
                continue;
            }
            if ch != 'c' as i32 {
                break;
            }
            let mut buf: Vec<u8> = Vec::new();
            loop {
                ch = self.input.get();
                if ch == '\n' as i32 {
                    break;
                }
                if ch == -1 {
                    return Err(self
                        .input
                        .perr("unexpected end-of-file in header comment".to_string()));
                } else if ch != '\r' as i32 {
                    buf.push(ch as u8);
                }
            }
            let text = String::from_utf8_lossy(&buf).into_owned();
            if let Some(pos) = text.find('-') {
                let _ = self.solver.set_long_option(&text[pos..]);
            }
        }

        if ch != 'p' as i32 {
            return Err(self.input.perr("expected 'c' or 'p'".to_string()));
        }
        ch = self.input.get();
        if strict == SOLVER_STRICT {
            if ch != ' ' as i32 {
                return Err(self.input.perr("expected space after 'p'".to_string()));
            }
            ch = self.input.get();
        } else if ch != ' ' as i32 && ch != '\t' as i32 {
            return Err(self
                .input
                .perr("expected white space after 'p'".to_string()));
        } else {
            loop {
                ch = self.input.get();
                if ch != ' ' as i32 && ch != '\t' as i32 {
                    break;
                }
            }
        }

        if ch == 'c' as i32 {
            if strict == SOLVER_STRICT {
                self.input.parse_string("nf ", 'c')?;
                ch = self.input.get();
                if !solver_ch_as_char(ch).is_ascii_digit() {
                    return Err(self
                        .input
                        .perr("expected digit after 'p cnf '".to_string()));
                }
                vars = self.input.parse_positive_int(&mut ch, "<max-var>")?;
                if ch != ' ' as i32 {
                    return Err(self
                        .input
                        .perr(format!("expected ' ' after 'p cnf {}'", vars)));
                }
                ch = self.input.get();
                if !solver_ch_as_char(ch).is_ascii_digit() {
                    return Err(self
                        .input
                        .perr(format!("expected digit after 'p cnf {} '", vars)));
                }
                clauses_declared =
                    self.input.parse_positive_u64(&mut ch, "<num-clauses>")?;
                if ch != '\n' as i32 {
                    return Err(self.input.perr(format!(
                        "expected new-line after 'p cnf {} {}'",
                        vars, clauses_declared
                    )));
                }
            } else {
                if self.input.get() != 'n' as i32 {
                    return Err(self
                        .input
                        .perr("expected 'n' after 'p c'".to_string()));
                }
                if self.input.get() != 'f' as i32 {
                    return Err(self
                        .input
                        .perr("expected 'f' after 'p cn'".to_string()));
                }
                ch = self.input.get();
                if !solver_ch_as_char(ch).is_whitespace() {
                    return Err(self
                        .input
                        .perr("expected space after 'p cnf'".to_string()));
                }
                loop {
                    ch = self.input.get();
                    if !solver_ch_as_char(ch).is_whitespace() {
                        break;
                    }
                }
                if !solver_ch_as_char(ch).is_ascii_digit() {
                    return Err(self
                        .input
                        .perr("expected digit after 'p cnf '".to_string()));
                }
                vars = self.input.parse_positive_int(&mut ch, "<max-var>")?;
                if !solver_ch_as_char(ch).is_whitespace() {
                    return Err(self
                        .input
                        .perr(format!("expected space after 'p cnf {}'", vars)));
                }
                loop {
                    ch = self.input.get();
                    if !solver_ch_as_char(ch).is_whitespace() {
                        break;
                    }
                }
                if !solver_ch_as_char(ch).is_ascii_digit() {
                    return Err(self
                        .input
                        .perr(format!("expected digit after 'p cnf {} '", vars)));
                }
                clauses_declared =
                    self.input.parse_positive_u64(&mut ch, "<num-clauses>")?;
                while ch != '\n' as i32 {
                    if ch != '\r' as i32 && !solver_ch_as_char(ch).is_whitespace() {
                        return Err(self.input.perr(format!(
                            "expected new-line after 'p cnf {} {}'",
                            vars, clauses_declared
                        )));
                    }
                    ch = self.input.get();
                }
            }

            solver_parser_message(
                self.solver,
                &format!("found 'p cnf {} {}' header", vars, clauses_declared),
            );

            self.solver.transition_to_steady_state();
            if vars != 0 {
                self.solver.resize(vars);
                declared = vars;
            }
            self.solver
                .reserve_ids(clauses_declared.min(i64::MAX as u64) as i64);
        } else if !self.want_incremental {
            return Err(self
                .input
                .perr("expected 'c' or 'i' after 'p '".to_string()));
        } else if ch == 'i' as i32 {
            found_inccnf_header = true;
            self.input.parse_string("nccnf", 'i')?;
            ch = self.input.get();
            if strict == SOLVER_STRICT {
                if ch != '\n' as i32 {
                    return Err(self
                        .input
                        .perr("expected new-line after 'p inccnf'".to_string()));
                }
            } else {
                while ch != '\n' as i32 {
                    if ch != '\r' as i32 && !solver_ch_as_char(ch).is_whitespace() {
                        return Err(self
                            .input
                            .perr("expected new-line after 'p inccnf'".to_string()));
                    }
                    ch = self.input.get();
                }
            }
            solver_parser_message(self.solver, "found 'p inccnf' header");
            // INCCNF is not compatible with factor (parse.cpp; the
            // option is cleared directly on 'Internal', as upstream).
            self.solver.internal_mut().opts.factor = 0;
            strict = SOLVER_FORCED;
        } else {
            return Err(self
                .input
                .perr("expected 'c' or 'i' after 'p '".to_string()));
        }

        // Body of the DIMACS part.
        let mut lit: i32 = 0;
        let mut parsed: u64 = 0;
        loop {
            ch = self.input.get();
            if ch == -1 {
                break;
            }
            if ch == ' ' as i32
                || ch == '\n' as i32
                || ch == '\t' as i32
                || ch == '\r' as i32
            {
                continue;
            }
            if ch == 'c' as i32 {
                loop {
                    ch = self.input.get();
                    if ch == '\n' as i32 || ch == -1 {
                        break;
                    }
                }
                if ch == -1 {
                    break;
                }
                continue;
            }
            if self.solver.internal_mut().terminated_asynchronously() {
                return Err("parsing interrupted by signal".to_string());
            }
            if ch == 'a' as i32 && found_inccnf_header {
                break;
            }
            lit = self.input.parse_lit(&mut ch, &mut vars, strict)?;
            if ch == 'c' as i32 {
                loop {
                    ch = self.input.get();
                    if ch == '\n' as i32 {
                        break;
                    }
                    if ch == -1 {
                        return Err(self
                            .input
                            .perr("unexpected end-of-file in comment".to_string()));
                    }
                }
            }
            if vars > declared {
                debug_assert_eq!(strict, SOLVER_FORCED);
                let more_vars = vars - declared;
                let _start = self.solver.declare_more_variables(more_vars);
                declared = vars;
            }
            self.solver.add(lit);
            if !found_inccnf_header && lit == 0 {
                let too_many = parsed >= clauses_declared;
                parsed += 1;
                if too_many && strict != SOLVER_FORCED {
                    return Err(self.input.perr("too many clauses".to_string()));
                }
            }
        }

        if lit != 0 {
            return Err(self
                .input
                .perr("last clause without terminating '0'".to_string()));
        }
        if !found_inccnf_header && parsed < clauses_declared && strict != SOLVER_FORCED {
            return Err(self.input.perr("clause missing".to_string()));
        }
        {
            let elapsed = crate::resources::absolute_process_time() - start;
            let what = if self.solver.internal_ref().opts.realtime != 0 {
                "real"
            } else {
                "process"
            };
            solver_parser_message(
                self.solver,
                &format!("parsed {} clauses in {:.2} seconds {} time", parsed, elapsed, what),
            );
        }

        // Cubes of an INCCNF file.
        let mut incremental = false;
        let mut cube_literals: Vec<i32> = Vec::new();
        if ch == 'a' as i32 {
            debug_assert!(found_inccnf_header);
            incremental = true;
            let cubes_start = crate::resources::absolute_process_time();
            let mut num_cubes: usize = 0;
            'cubes: loop {
                ch = self.input.get();
                if ch == ' ' as i32
                    || ch == '\n' as i32
                    || ch == '\t' as i32
                    || ch == '\r' as i32
                {
                    continue;
                }
                if ch == 'c' as i32 {
                    loop {
                        ch = self.input.get();
                        if ch == '\n' as i32 || ch == -1 {
                            break;
                        }
                    }
                    if ch == -1 {
                        break 'cubes;
                    }
                    continue;
                }
                if self.solver.internal_mut().terminated_asynchronously() {
                    return Err("parsing interrupted by signal".to_string());
                }
                match self.input.parse_lit(&mut ch, &mut vars, strict) {
                    Ok(v) => lit = v,
                    Err(e) if e == "unexpected 'a' in CNF" => {
                        return Err(self.input.perr("two 'a' in a row".to_string()));
                    }
                    Err(e) => return Err(e),
                }
                if ch == 'c' as i32 {
                    loop {
                        ch = self.input.get();
                        if ch == '\n' as i32 {
                            break;
                        }
                        if ch == -1 {
                            return Err(self
                                .input
                                .perr("unexpected end-of-file in comment".to_string()));
                        }
                    }
                }
                cube_literals.push(lit);
                if lit == 0 {
                    num_cubes += 1;
                    loop {
                        ch = self.input.get();
                        if ch == ' ' as i32
                            || ch == '\n' as i32
                            || ch == '\t' as i32
                            || ch == '\r' as i32
                        {
                            continue;
                        }
                        if ch == 'c' as i32 {
                            loop {
                                ch = self.input.get();
                                if ch == '\n' as i32 || ch == -1 {
                                    break;
                                }
                            }
                            if ch == -1 {
                                break;
                            }
                            continue;
                        }
                        if ch == -1 {
                            break;
                        }
                        if ch != 'a' as i32 {
                            return Err(self.input.perr(
                                "expected 'a' or end-of-file after zero".to_string(),
                            ));
                        }
                        lit = i32::MIN;
                        break;
                    }
                    if ch == -1 {
                        break 'cubes;
                    }
                }
            }
            if lit != 0 {
                return Err(self
                    .input
                    .perr("last cube without terminating '0'".to_string()));
            }
            let elapsed = crate::resources::absolute_process_time() - cubes_start;
            let what = if self.solver.internal_ref().opts.realtime != 0 {
                "real"
            } else {
                "process"
            };
            solver_parser_message(
                self.solver,
                &format!("parsed {} cubes in {:.2} seconds {} time", num_cubes, elapsed, what),
            );
        }

        Ok((vars, incremental, cube_literals))
    }
}

/// ('Solver::write_extension' in legacy/src/solver.cpp.)
struct SolverExtensionWriter {
    text: String,
    witnesses: i64,
}

impl SolverExtensionWriter {
    fn write_entry(&mut self, clause: &[i32], witness: &[i32]) -> bool {
        for &lit in clause {
            self.text.push_str(&format!("{} ", lit));
        }
        self.text.push_str("0 ");
        for &lit in witness {
            self.text.push_str(&format!("{} ", lit));
        }
        self.text.push_str("0\n");
        self.witnesses += 1;
        true
    }
}

impl WitnessIterator for SolverExtensionWriter {
    fn witness(&mut self, clause: &[i32], witness: &[i32], _id: i64) -> bool {
        self.write_entry(clause, witness)
    }
}

/// ('External::copy_flags' in legacy/src/external.cpp; see the header
/// comment for the reversed 'ervars' assignment in C++.)
fn solver_copy_flags(this: &Internal, other: &mut Internal) {
    let limit = std::cmp::min(this.ext_max_var, other.ext_max_var);
    for eidx in 1..=limit {
        let this_ilit = solver_internal_lit_unsigned(this, eidx);
        if this_ilit == 0 {
            continue;
        }
        let other_ilit = solver_internal_lit_unsigned(other, eidx);
        if other_ilit == 0 {
            continue;
        }
        if !this.active(this_ilit) || !other.active(other_ilit) {
            continue;
        }
        let this_flags = *this.flags(this_ilit);
        this_flags.copy(other.flags_mut(other_ilit));
    }
    other.ervars = this.ervars.clone();
}

/*------------------------------------------------------------------------*/
// Proof tracing: private copies of 'Internal::new_proof_on_demand',
// 'Internal::resize_unit_clause_idx', 'Internal::force_lrat',
// 'Internal::connect_proof_tracer (FileTracer *)' and
// 'Internal::trace' from legacy/src/proof.cpp, plus
// 'Internal::reserve_ids' from legacy/src/internal.cpp.  The
// 'Proof' object is a boxed allocation owned by the 'Solver' (freed in
// 'Solver::drop'); the file tracers connected to it are owned by
// 'Proof' itself (see proof.rs), while checker carriers use the legacy
// non-owned 'Proof::connect' path.

fn solver_new_proof_on_demand(internal: *mut Internal) -> *mut crate::proof::Proof {
    // SAFETY: 'internal' is a live solver state for the duration of the
    // call; 'new_proof_on_demand' allocates the proof exactly once.
    unsafe {
        (*internal).new_proof_on_demand();
        (*internal).proof as *mut crate::proof::Proof
    }
}

fn solver_resize_unit_clause_idx(internal: &mut Internal) {
    let new_vsize = if internal.vsize > 0 {
        2 * internal.vsize
    } else {
        1 + internal.max_var.max(0) as usize
    };
    if internal.unit_clauses_idx.len() < 2 * new_vsize {
        internal.unit_clauses_idx.resize(2 * new_vsize, 0);
    }
}

fn solver_force_lrat(internal: &mut Internal) {
    if internal.lrat {
        return;
    }
    debug_assert!(internal.proof != 0);
    internal.lrat = true;
}

/// ('Internal::connect_proof_tracer (FileTracer *)' in
/// legacy/src/proof.cpp.)
fn solver_connect_file_tracer(
    internal_ptr: *mut Internal,
    tracer: crate::tracer::AnyTracer,
    antecedents: bool,
    finalize_clauses: bool,
) -> crate::tracer::TracerKey {
    let proof_ptr = solver_new_proof_on_demand(internal_ptr);
    // SAFETY: 'internal_ptr' is live and 'proof_ptr' is the boxed proof it
    // owns; 'connect_owned' transfers the tracer to the proof.
    unsafe {
        let internal = &mut *internal_ptr;
        if antecedents {
            solver_force_lrat(internal);
        }
        if finalize_clauses {
            internal.frat = true;
        }
        solver_resize_unit_clause_idx(internal);
        // 'tracer->connect_internal (this)' happened at
        // construction in 'solver_trace_proof_output' below.
        let key = (*proof_ptr).connect_owned(tracer);
        internal.file_tracers.push(key);
        key
    }
}

/// ('Internal::trace' in legacy/src/proof.cpp: connect the file
/// tracer selected by the proof-format options.)
fn solver_trace_proof_output(
    internal_ptr: *mut Internal,
    file: *mut crate::tracer::ProofOutput,
) {
    let (binary, veripb, frat, lrat, idrup, lidrup) = unsafe {
        let opts = &(*internal_ptr).opts;
        (
            opts.binary != 0,
            opts.veripb,
            opts.frat,
            opts.lrat,
            opts.idrup,
            opts.lidrup,
        )
    };
    if veripb != 0 {
        crate::LOG!("PROOF connecting VeriPB tracer");
        let antecedents = veripb == 1 || veripb == 2;
        let deletions = veripb == 2 || veripb == 4;
        let tracer = crate::tracer::AnyTracer::Veripb(Box::new(
            crate::veripbtracer::VeripbTracer::new(
                internal_ptr,
                file,
                binary,
                antecedents,
                deletions,
            ),
        ));
        solver_connect_file_tracer(internal_ptr, tracer, antecedents, false);
    } else if frat != 0 {
        crate::LOG!("PROOF connecting FRAT tracer");
        let antecedents = frat == 1;
        let tracer = crate::tracer::AnyTracer::Frat(Box::new(
            crate::frattracer::FratTracer::new(internal_ptr, file, binary, antecedents),
        ));
        solver_connect_file_tracer(internal_ptr, tracer, antecedents, true);
    } else if lrat != 0 {
        crate::LOG!("PROOF connecting LRAT tracer");
        let tracer = crate::tracer::AnyTracer::Lrat(Box::new(
            crate::lrattracer::LratTracer::new(internal_ptr, file, binary),
        ));
        solver_connect_file_tracer(internal_ptr, tracer, true, false);
    } else if idrup != 0 {
        crate::LOG!("PROOF connecting IDRUP tracer");
        let tracer = crate::tracer::AnyTracer::Idrup(Box::new(
            crate::idruptracer::IdrupTracer::new(internal_ptr, file, binary),
        ));
        solver_connect_file_tracer(internal_ptr, tracer, true, false);
    } else if lidrup != 0 {
        crate::LOG!("PROOF connecting LIDRUP tracer");
        let tracer = crate::tracer::AnyTracer::Lidrup(Box::new(
            crate::lidruptracer::LidrupTracer::new(internal_ptr, file, binary),
        ));
        solver_connect_file_tracer(internal_ptr, tracer, true, false);
    } else {
        crate::LOG!("PROOF connecting DRAT tracer");
        let tracer = crate::tracer::AnyTracer::Drat(Box::new(
            crate::drattracer::DratTracer::new(internal_ptr, file, binary),
        ));
        solver_connect_file_tracer(internal_ptr, tracer, false, false);
    }
}

/// Whether the back file tracer exists and is closed.
fn solver_proof_trace_closed(internal: &Internal) -> bool {
    if internal.proof == 0 {
        return false;
    }
    // SAFETY: 'internal.proof' is a live 'Box<Proof>' owned by the solver
    // and only read here; the proof outlives this shared borrow.
    unsafe { (*(internal.proof as *mut crate::proof::Proof)).file_tracer_closed() }
}

impl Default for Solver {
    fn default() -> Self {
        Self::new()
    }
}

impl Solver {
    pub fn new() -> Self {
        // C++ 'Solver::Solver': open the API-trace file named by
        // 'CADICAL_API_TRACE'/'CADICALAPITRACE' (single-instance
        // guard above).  The 'CADICAL_LIDRUP_TRACE' environment
        // handling further below in C++ is not ported (see the
        // header comment).
        let (trace_api_file, close_trace_api_file, trace_via_env) =
            match solver_api_trace_env_path() {
                Some(path) => {
                    if TRACING_API_VIA_ENV
                        .compare_exchange(false, true, Ordering::SeqCst, Ordering::SeqCst)
                        .is_err()
                    {
                        panic!(
                            "can not trace API calls of two solver instances \
                             using environment variable 'CADICAL_API_TRACE'"
                        );
                    }
                    match std::fs::File::create(&path) {
                        Ok(f) => (Some(Box::new(f) as Box<dyn std::io::Write>), true, true),
                        Err(_) => {
                            // Upstream aborts here (FATAL); reset the
                            // guard so this process can continue.
                            TRACING_API_VIA_ENV.store(false, Ordering::SeqCst);
                            panic!(
                                "failed to open file '{}' to trace API calls \
                                 using environment variable 'CADICAL_API_TRACE'",
                                path
                            );
                        }
                    }
                }
                None => {
                    TRACING_API_VIA_ENV.store(false, Ordering::SeqCst);
                    (None, false, false)
                }
            };
        let ptr = Box::into_raw(Box::new(Internal::default()));
        // Back-pointer as in the C++ constructor ('Internal::internal
        // (this)'); the other self-pointers ('opts', 'stats', 'arena',
        // 'profiles') were never read and have been removed.
        unsafe {
            (*ptr).internal = ptr as usize;
            // As in C++ ('external = new External (internal)' in
            // 'Solver::Solver', with 'Internal::external' pointing to it):
            // allocate the extension-stack state eagerly so that
            // 'external != 0' holds for solver-API use and weakened
            // clauses are recorded on the extension stacks (see
            // 'extend.rs').  Internal-only uses with a default
            // 'Internal' keep 'external == 0' and skip the pushes.
            (*ptr).external =
                Box::into_raw(Box::new(crate::extend::ExtendState::default())) as usize;
        }
        let checkfrozen = unsafe { (*ptr).opts.checkfrozen != 0 };
        let solver = Solver {
            internal: ptr,
            external: 0,
            state: State::Configuring,
            adding_clause: false,
            adding_constraint: false,
            moltentab: Vec::new(),
            checkfrozen,
            trace_api_file: UnsafeCell::new(trace_api_file),
            close_trace_api_file,
            trace_via_env,
        };
        // 'TRACE (init, "init")' in the C++ constructor (only writes
        // if the environment enabled tracing for this instance).
        solver.trace_api_call("init");
        solver
    }

    pub fn signature() -> &'static str {
        "cadical-3.1.0"
    }

    pub fn version() -> &'static str {
        "3.1.0"
    }

    /*------------------------------------------------------------------*/
    // API-call tracing ('Solver::trace_api_call'/'trace_api_calls'
    // in legacy/src/solver.cpp).  Every public method that upstream
    // marks with 'TRACE'/'TRACE_LARGE' writes its begin-of-call
    // line here first (external literals, exactly as upstream), and
    // every line is flushed immediately, as upstream.

    /// Write one API-trace line ('Solver::trace_api_call' in C++):
    /// no-op unless tracing is enabled for this instance.  Takes
    /// '&self' as in C++ (the file is written through the pointer);
    /// also used by 'mobical.rs' for the propagator-callback lines
    /// that upstream's external layer traces to the same file.
    pub(crate) fn trace_api_call(&self, line: &str) {
        if self.internal.is_null() {
            return;
        }
        if let Some(f) = self.trace_file_mut() {
            let _ = writeln!(f, "{}", line);
            let _ = f.flush();
        }
    }

    /// Mutable access to the API-trace file through a shared borrow
    /// (the interior-mutability counterpart of the C++ 'FILE *'
    /// member; see 'trace_api_file').
    ///
    /// The returned reference borrows from '&self', so it must not be
    /// held while anything else accesses the same field; every caller
    /// here writes one line and drops it immediately.
    fn trace_file_mut(&self) -> Option<&mut dyn std::io::Write> {
        // SAFETY: the solver is single-threaded and 'trace_api_file' is
        // an 'UnsafeCell', so a '&mut' to its contents is allowed even
        // through '&self'.  No other reference into the cell is alive
        // while the returned reference is used (each caller drops it
        // before returning), so the exclusive borrow is not aliased.
        let file = unsafe { &mut *self.trace_api_file.get() };
        file.as_mut().map(|f| &mut **f as &mut dyn std::io::Write)
    }

    /// Whether API-call tracing is enabled for this instance.
    pub fn is_tracing_api_calls(&self) -> bool {
        // SAFETY: as in 'trace_file_mut'; 'is_some' only reads, and the
        // temporary reference ends within this expression.
        unsafe { (*self.trace_api_file.get()).is_some() }
    }

    fn require_trace_api_calls_not_enabled(&self) {
        assert!(
            !TRACING_API_VIA_ENV.load(Ordering::SeqCst),
            "already tracing API calls using environment variable 'CADICAL_API_TRACE'"
        );
        assert!(!self.is_tracing_api_calls(), "called twice");
    }

    /// Enable API-call tracing to 'path' ('Solver::trace_api_calls
    /// (const char *)' in C++): the file is opened for writing,
    /// owned by the solver (closed on drop), and an 'init' line is
    /// written.  A failed open only warns and enables nothing, as
    /// upstream.
    ///
    ///   require (VALID)
    ///   ensure (VALID)
    pub fn trace_api_calls(&mut self, path: &str) {
        self.require_valid();
        self.require_trace_api_calls_not_enabled();
        match std::fs::File::create(path) {
            Ok(f) => {
                *self.trace_api_file.get_mut() = Some(Box::new(f));
                self.close_trace_api_file = true;
                self.trace_via_env = false;
                self.trace_api_call("init");
            }
            Err(_) => {
                eprintln!("failed to open '{}' to trace API calls", path);
            }
        }
    }

    /// Enable API-call tracing to an already-open file ('Solver::
    /// trace_api_calls (FILE *)' in C++).  Deviation (see the header
    /// comment): the 'File' is owned by the solver.
    ///
    ///   require (VALID)
    ///   ensure (VALID)
    pub fn trace_api_calls_file(&mut self, file: std::fs::File) {
        self.require_valid();
        self.require_trace_api_calls_not_enabled();
        *self.trace_api_file.get_mut() = Some(Box::new(file));
        self.close_trace_api_file = false;
        self.trace_via_env = false;
        self.trace_api_call("init");
    }

    /*------------------------------------------------------------------*/
    // Internal helpers (raw-pointer access to the merged 'Internal').

    fn internal_ref(&self) -> &Internal {
        assert!(!self.internal.is_null());
        unsafe { &*self.internal }
    }

    fn internal_mut(&mut self) -> &mut Internal {
        assert!(!self.internal.is_null());
        let ptr = self.internal;
        unsafe { &mut *ptr }
    }

    /// Raw pointer to the merged `Internal`.
    ///
    /// Upstream declares most `Solver` members non-`const`: they mutate
    /// the solver state.  A few ported methods keep a `&self` receiver
    /// for API compatibility (their callers, often the C ABI wrappers,
    /// only hold a shared borrow), so they mutate through the raw
    /// `Internal` pointer like interior mutability.  This returns the
    /// pointer (not a `&mut` reference) so that every exclusive access
    /// stays a visible, documented `unsafe` dereference at the use site
    /// instead of a `&self -> &mut` helper (`clippy::mut_from_ref`).
    fn internal_ptr(&self) -> *mut Internal {
        assert!(!self.internal.is_null());
        self.internal
    }

    fn state_in(&self, mask: i32) -> bool {
        (self.state.bit() & mask) != 0
    }

    fn set_state(&mut self, state: State) {
        debug_assert!((state.bit() as u32).is_power_of_two());
        if self.state == state {
            return;
        }
        self.state = state;
    }

    // Contract checks ('REQUIRE_*' macros in legacy/src/contract.hpp;
    // they abort in C++, here they are assertions).
    fn require_valid(&self) {
        assert!(!self.internal.is_null(), "internal solver not initialized");
        assert!(
            self.state_in(State::VALID),
            "solver in invalid state"
        );
    }

    fn require_ready(&self) {
        self.require_valid();
        assert!(
            self.state_in(State::READY),
            "add/constrain incomplete (terminating zero not added)"
        );
    }

    fn require_valid_or_solving(&self) {
        assert!(!self.internal.is_null(), "internal solver not initialized");
        assert!(
            self.state_in(State::VALID | State::Solving.bit()),
            "solver neither in valid nor solving state"
        );
    }

    fn require_ready_or_solving(&self) {
        assert!(!self.internal.is_null(), "internal solver not initialized");
        assert!(
            self.state_in(State::READY | State::Solving.bit()),
            "solver neither in ready nor solving state"
        );
    }

    fn require_valid_lit(&self, lit: i32) {
        assert!(
            lit != 0 && lit != i32::MIN,
            "invalid literal '{}'",
            lit
        );
        assert!(
            solver_is_valid_input(self.internal_ref(), lit),
            "extension variable '{}' defined by the solver internally \
             (all user variables have to be declared explicitly \
             if 'factor' is enabled)",
            lit.unsigned_abs()
        );
    }

    fn check_frozen_elit(&self, elit: i32) -> bool {
        if !self.checkfrozen {
            return true;
        }
        let eidx = elit.unsigned_abs() as usize;
        if eidx >= self.moltentab.len() {
            return true;
        }
        !self.moltentab[eidx]
    }

    fn require_valid_molten_lit(&self, lit: i32) {
        self.require_valid_lit(lit);
        assert!(
            self.check_frozen_elit(lit),
            "can not reuse molten literal {}",
            lit
        );
    }

    /*------------------------------------------------------------------*/
    // 'External' reset helpers (merged layer).

    fn reset_extended_external(&mut self) {
        solver_reset_extended(self.internal_mut());
    }

    fn reset_assumptions_external(&mut self) {
        self.internal_mut().reset_assumptions();
    }

    fn reset_concluded_external(&mut self) {
        self.internal_mut().reset_concluded();
    }

    /// ('External::reset_constraint' in legacy/src/external.cpp.)
    fn reset_constraint_external(&mut self) {
        let was_adding_constraint = self.adding_constraint;
        let internal = self.internal_mut();
        if was_adding_constraint {
            if !internal.constraint.is_empty() {
                crate::LOG!("the constraint was not finished");
                // Not finalized yet and thus not frozen: just drop it.
                internal.constraint.clear();
                self.adding_constraint = false;
            }
        } else if !internal.constraint.is_empty() || internal.unsat_constraint {
            internal.reset_constraint();
        }
    }

    /// ('External::update_molten_literals' in legacy/src/external.cpp.)
    fn update_molten_literals(&mut self) {
        if !self.checkfrozen {
            return;
        }
        let ext_max_var = self.internal_ref().ext_max_var;
        if self.moltentab.len() < ext_max_var as usize + 1 {
            self.moltentab.resize(ext_max_var as usize + 1, false);
        }
        for idx in 1..=ext_max_var {
            if self.moltentab[idx as usize] {
                continue;
            }
            if solver_frozen_elit(self.internal_ref(), idx) {
                continue;
            }
            self.moltentab[idx as usize] = true;
        }
    }

    /// The state transition of 'Solver::transition_to_steady_state' in
    /// legacy/src/solver.cpp.
    pub fn transition_to_steady_state(&mut self) {
        if self.state == State::Configuring {
            crate::LOG!("API leaves state CONFIGURING");
            // 'Solver::transition_to_steady_state' in upstream calls
            // 'internal->check()' here when 'check' and 'checkproof'
            // are enabled (online proof checking, see the header
            // comment for the carrier-feed deviation).
            let ptr = self.internal;
            let check = unsafe {
                (*ptr).opts.check != 0 && (*ptr).opts.checkproof != 0
            };
            if check {
                unsafe {
                    (*ptr).check();
                }
            }
        } else if self.state == State::Satisfied
            || self.state == State::Unsatisfied
            || self.state == State::Inconclusive
        {
            crate::LOG!("API leaves state SOLVED");
            self.reset_assumptions_external();
            self.reset_concluded_external();
            self.reset_constraint_external();
            self.reset_extended_external();
        }
        if self.state == State::Adding || self.state == State::AddingConstraint {
            return;
        }
        if self.state != State::Steady {
            self.set_state(State::Steady);
        }
    }

    /*------------------------------------------------------------------*/
    // Clause addition ('External::add').

    fn external_add(&mut self, elit: i32) {
        debug_assert!(elit != i32::MIN);
        self.reset_extended_external();

        let ptr = self.internal;
        let forgettable = {
            let internal = unsafe { &mut *ptr };
            internal.opts.check != 0
                && (internal.opts.checkwitness != 0 || internal.opts.checkfailed != 0)
                && internal.from_propagator
                && internal.ext_clause_forgettable
        };
        // The external 'original' clause list for witness checking is
        // not kept in this port (see the header comment); the internal
        // 'original' list is filled by 'solver_add_original_lit'.

        let ilit = {
            let internal = unsafe { &mut *ptr };
            solver_internalize(
                internal,
                &mut self.moltentab,
                self.checkfrozen,
                elit,
                false,
            )
        };
        let internal = unsafe { &mut *ptr };

        if elit != 0 && (internal.proof != 0 || forgettable) {
            internal.eclause.push(elit);
            if internal.lrat {
                let eidx = ((elit > 0) as usize) + 2 * elit.unsigned_abs() as usize;
                let unit_id = internal.ext_units.get(eidx).copied().unwrap_or(0);
                let a = elit.unsigned_abs() as usize;
                if a >= internal.ext_flags.len() {
                    internal.ext_flags.resize(a + 1, false);
                }
                let added = internal.ext_flags[a];
                if unit_id != 0 && !added {
                    internal.ext_flags[a] = true;
                    internal.lrat_chain.push(unit_id);
                }
            }
        }
        if elit == 0 && internal.proof != 0 && internal.lrat {
            let eclause = internal.eclause.clone();
            for e in eclause {
                let a = e.unsigned_abs() as usize;
                if a < internal.ext_flags.len() {
                    internal.ext_flags[a] = false;
                }
            }
        }
        if elit != 0 {
            crate::LOG!("adding external {} as internal {}", elit, ilit);
        }
        if internal.external_prop {
            internal.activating_all_new_imported_literals();
        }
        solver_add_original_lit(internal, ilit);

        if elit == 0 && (internal.proof != 0 || forgettable) {
            internal.eclause.clear();
        }
    }

    /// Add valid literal to clause or zero to terminate clause.
    pub fn add(&mut self, lit: i32) {
        // Upstream 'TRACE' (legacy/src/solver.cpp) formats the line
        // only when 'trace_api_file' is set; guard before 'format!'
        // so the per-literal call in DIMACS parsing does not allocate.
        if self.is_tracing_api_calls() {
            self.trace_api_call(&format!("add {}", lit));
        }
        assert!(
            self.state_in(State::READY | State::Adding.bit()),
            "state not ready or adding"
        );
        if lit != 0 {
            self.require_valid_molten_lit(lit);
            let internal = self.internal_ref();
            if internal.opts.factor != 0 && internal.opts.factorcheck == 1 {
                assert!(
                    lit.unsigned_abs() as i32 <= internal.ext_max_var,
                    "adding literal '{}' with undeclared variable '{}' \
                     (checking that user variables are declared explicitly failed \
                     as both 'factor' and 'factorcheck' are enabled)",
                    lit,
                    lit.unsigned_abs()
                );
            }
            if internal.opts.factorcheck == 2 {
                assert!(
                    lit.unsigned_abs() as i32 <= internal.ext_max_var,
                    "adding literal '{}' with undeclared variable '{}' \
                     (checking that user variables are declared explicitly failed \
                     as 'factorcheck == 2' even if 'factor' is disabled)",
                    lit,
                    lit.unsigned_abs()
                );
            }
        }
        assert!(!self.adding_constraint);
        self.transition_to_steady_state();
        self.external_add(lit);
        self.adding_clause = lit != 0;
        if self.adding_clause {
            self.set_state(State::Adding);
        } else {
            self.set_state(State::Steady);
        }
    }

    /// Add all literals of 'lits' as one clause ('Solver::clause' with
    /// a literal array in C++).
    pub fn clause(&mut self, lits: &[i32]) {
        for &lit in lits {
            assert!(lit != 0 && lit != i32::MIN, "invalid literal '{}'", lit);
            self.add(lit);
        }
        self.add(0);
    }

    pub fn inconsistent(&self) -> bool {
        self.internal_ref().unsat
    }

    /*------------------------------------------------------------------*/
    // Assumptions and solving.

    pub fn assume(&mut self, lit: i32) {
        self.trace_api_call(&format!("assume {}", lit));
        self.require_ready();
        self.require_valid_molten_lit(lit);
        self.transition_to_steady_state();
        // 'External::assume' in legacy/src/external.cpp.
        self.reset_extended_external();
        let ptr = self.internal;
        {
            let internal = unsafe { &mut *ptr };
            if internal.proof != 0 {
                let proof = internal.proof as *mut crate::proof::Proof;
                unsafe {
                    (*proof).add_assumption(lit);
                }
            }
        }
        let ilit = {
            let internal = unsafe { &mut *ptr };
            solver_internalize(
                internal,
                &mut self.moltentab,
                self.checkfrozen,
                lit,
                false,
            )
        };
        assert!(ilit != 0);
        crate::LOG!("assuming external {} as internal {}", lit, ilit);
        self.internal_mut().assume(ilit);
    }

    /// ('External::solve' in legacy/src/external.cpp, minus the
    /// not-ported result checking.)
    fn external_solve(&mut self, preprocess_only: bool) -> i32 {
        self.reset_extended_external();
        self.update_molten_literals();
        let res = self.internal_mut().solve(preprocess_only);
        self.internal_mut().reset_limits();
        res
    }

    /// ('Solver::call_external_solve_and_check_results' in
    /// legacy/src/solver.cpp.)
    fn call_external_solve_and_check_results(&mut self, preprocess_only: bool) -> i32 {
        self.transition_to_steady_state();
        debug_assert!(self.state_in(State::READY));
        self.set_state(State::Solving);
        let res = self.external_solve(preprocess_only);
        if res == 10 {
            self.set_state(State::Satisfied);
        } else if res == 20 {
            self.set_state(State::Unsatisfied);
        } else {
            self.set_state(State::Inconclusive);
        }
        res
    }

    pub fn solve(&mut self) -> i32 {
        self.trace_api_call("solve");
        self.require_ready();
        self.call_external_solve_and_check_results(false)
    }

    pub fn simplify(&mut self, rounds: i32) -> i32 {
        self.trace_api_call(&format!("simplify {}", rounds));
        self.require_ready();
        assert!(rounds >= 0, "negative number of simplification rounds '{}'", rounds);
        self.internal_mut().limit("preprocessing", rounds);
        let lucky = self.internal_ref().opts.lucky;
        let res = {
            self.internal_mut().opts.lucky = 0;
            let res = self.call_external_solve_and_check_results(true);
            self.internal_mut().opts.lucky = lucky;
            res
        };
        res
    }

    /// ('Solver::propagate' in legacy/src/solver.cpp.)
    pub fn propagate(&mut self) -> i32 {
        self.trace_api_call("propagate_assumptions");
        self.require_ready();
        self.transition_to_steady_state();
        self.set_state(State::Solving);
        // 'External::propagate_assumptions' in legacy/src/external.cpp.
        let res = self.internal_mut().propagate_assumptions();
        if res == 10 && !self.internal_ref().extended {
            self.internal_mut().extend();
        }
        self.internal_mut().reset_limits();
        if res == 10 {
            self.set_state(State::Satisfied);
        } else if res == 20 {
            self.set_state(State::Unsatisfied);
        } else {
            self.set_state(State::Inconclusive);
        }
        res
    }

    /// Collect the literals implied by unit propagation under the
    /// current assumptions ('Solver::implied' in legacy/src/solver.cpp).
    pub fn implied(&mut self, entrailed: &mut Vec<i32>) {
        self.trace_api_call("implied");
        self.require_valid();
        assert!(
            self.state == State::Inconclusive || self.state == State::Satisfied,
            "can only get implied literals only in unknown or satisfied state"
        );
        self.internal_mut().conclude_unknown();
        let ext = self.internal_mut().implied_external();
        entrailed.clear();
        entrailed.extend(ext);
    }

    /// ('Solver::lookahead' in legacy/src/solver.cpp.)
    pub fn lookahead(&mut self) -> i32 {
        self.trace_api_call("lookahead");
        self.require_ready();
        assert!(
            self.state != State::Satisfied && self.state != State::Unsatisfied,
            "cannot call when the problem is already solved"
        );
        self.transition_to_steady_state();
        self.set_state(State::Solving);
        // 'External::lookahead' in legacy/src/external.cpp.
        self.reset_extended_external();
        self.update_molten_literals();
        let mut ilit = 0;
        let res = self.internal_mut().lookahead(&mut ilit);
        let elit = if ilit != 0 && ilit != i32::MIN {
            self.internal_ref().externalize(ilit)
        } else {
            0
        };
        if res == 10 {
            self.set_state(State::Satisfied);
        } else if res == 20 {
            self.set_state(State::Unsatisfied);
        } else {
            self.set_state(State::Inconclusive);
        }
        elit
    }

    /// ('Solver::generate_cubes' in legacy/src/solver.cpp.)
    pub fn generate_cubes(
        &mut self,
        depth: i32,
        min_depth: i32,
    ) -> crate::lookahead::CubesWithStatus {
        self.trace_api_call(&format!("generate_cubes {} {}", depth, min_depth));
        self.require_ready();
        assert!(
            self.state != State::Satisfied && self.state != State::Unsatisfied,
            "cannot call when the problem is already solved"
        );
        self.transition_to_steady_state();
        self.set_state(State::Solving);
        // 'External::generate_cubes' in legacy/src/external.cpp (with
        // the externalization actually applied, see the header).
        self.reset_extended_external();
        self.update_molten_literals();
        let mut cubes = self.internal_mut().solve_and_generate_cubes(depth, min_depth);
        self.internal_mut().reset_limits();
        for cube in cubes.cubes.iter_mut() {
            for lit in cube.iter_mut() {
                if *lit != 0 && *lit != i32::MIN {
                    *lit = self.internal_ref().externalize(*lit);
                }
            }
        }
        if cubes.status == 10 {
            self.set_state(State::Satisfied);
        } else if cubes.status == 20 {
            self.set_state(State::Unsatisfied);
        } else {
            self.set_state(State::Inconclusive);
        }
        cubes
    }

    pub fn reset_assumptions(&mut self) {
        self.trace_api_call("reset_assumptions");
        self.require_ready();
        self.transition_to_steady_state();
        self.reset_assumptions_external();
        self.reset_concluded_external();
        self.reset_constraint_external();
    }

    /*------------------------------------------------------------------*/
    // Model and core accessors.

    pub fn val(&self, lit: i32, use_default: bool) -> i32 {
        self.trace_api_call(&format!("val {} {}", lit, use_default as i32));
        self.require_valid();
        self.require_valid_lit(lit);
        assert!(
            self.state == State::Satisfied,
            "can only get value in satisfied state"
        );
        if !use_default {
            assert!(
                lit < self.internal_ref().ext_max_var,
                "lit of undeclare variable"
            );
        }
        // SAFETY: upstream non-`const` member (`extend`/`conclude_sat`
        // mutate the extension stack) behind the `&self` API the C ABI
        // wrappers expect; no shared borrow of `*self.internal` is live
        // here (the `internal_ref()` reads above end before this point).
        let internal = unsafe { &mut *self.internal_ptr() };
        if !internal.extended {
            internal.extend();
        }
        internal.conclude_sat();
        let res = internal.ext_ival(lit);
        assert!(res == lit || res == -lit);
        res
    }

    pub fn flip(&mut self, lit: i32) -> bool {
        self.trace_api_call(&format!("flip {}", lit));
        self.require_valid();
        self.require_valid_lit(lit);
        assert!(
            self.state == State::Satisfied,
            "can only flip value in satisfied state"
        );
        assert!(
            self.internal_ref().propagator == 0,
            "can only flip when no external propagator is present"
        );
        // 'External::flip' in legacy/src/external.cpp.
        let internal = self.internal_ref();
        let eidx = lit.unsigned_abs() as i32;
        if eidx > internal.ext_max_var {
            return false;
        }
        if solver_marked_ext(&internal.witness, lit) {
            return false;
        }
        let ilit = solver_internal_lit_unsigned(internal, eidx);
        if ilit == 0 {
            return false;
        }
        let internal = self.internal_mut();
        let res = internal.flip(ilit);
        if res && internal.extended {
            internal.extended = false;
        }
        res
    }

    pub fn flippable(&self, lit: i32) -> bool {
        self.trace_api_call(&format!("flippable {}", lit));
        self.require_valid();
        self.require_valid_lit(lit);
        assert!(
            self.state == State::Satisfied,
            "can only flip value in satisfied state"
        );
        assert!(
            self.internal_ref().propagator == 0,
            "can only flip when no external propagator is present"
        );
        // 'External::flippable' in legacy/src/external.cpp.
        let internal = self.internal_ref();
        let eidx = lit.unsigned_abs() as i32;
        if eidx > internal.ext_max_var {
            return false;
        }
        if solver_marked_ext(&internal.witness, lit) {
            return false;
        }
        let ilit = solver_internal_lit_unsigned(internal, eidx);
        if ilit == 0 {
            return false;
        }
        // SAFETY: as in `val`: upstream non-`const` member behind the
        // `&self` API; the shared borrows above have ended.
        unsafe { &mut *self.internal_ptr() }.flippable(ilit)
    }

    pub fn failed(&self, lit: i32) -> bool {
        self.trace_api_call(&format!("failed {}", lit));
        self.require_valid();
        self.require_valid_lit(lit);
        assert!(
            self.state == State::Unsatisfied,
            "can only get failed assumptions in unsatisfied state"
        );
        // 'External::failed' in legacy/src/external.cpp.
        let internal = self.internal_ref();
        let eidx = lit.unsigned_abs() as i32;
        if eidx > internal.ext_max_var {
            return false;
        }
        let ilit_unsigned = solver_internal_lit_unsigned(internal, eidx);
        if ilit_unsigned == 0 {
            return false;
        }
        let ilit = if lit < 0 {
            -ilit_unsigned
        } else {
            ilit_unsigned
        };
        // SAFETY: as in `val`: upstream non-`const` member behind the
        // `&self` API; the shared borrows above have ended.
        let internal = unsafe { &mut *self.internal_ptr() };
        internal.failed(ilit)
    }

    pub fn state(&self) -> State {
        self.state
    }

    pub fn status(&self) -> i32 {
        if self.state == State::Satisfied {
            10
        } else if self.state == State::Unsatisfied {
            20
        } else {
            0
        }
    }

    /*------------------------------------------------------------------*/
    // Variable declaration.

    pub fn vars(&mut self) -> i32 {
        self.trace_api_call("vars");
        self.require_valid_or_solving();
        self.internal_ref().ext_max_var
    }

    pub fn resize(&mut self, min_max_var: i32) {
        self.trace_api_call(&format!("resize {}", min_max_var));
        self.require_valid_or_solving();
        if self.state != State::Solving {
            self.transition_to_steady_state();
        }
        if min_max_var <= self.internal_ref().ext_max_var {
            crate::LOG!("do nothing");
        } else {
            let ptr = self.internal;
            let internal = unsafe { &mut *ptr };
            solver_reserve_external(
                internal,
                &mut self.moltentab,
                self.checkfrozen,
                min_max_var,
            );
        }
    }

    pub fn declare_more_variables(&mut self, number_of_vars: i32) -> i32 {
        self.trace_api_call(&format!("declare_vars {}", number_of_vars));
        self.require_valid_or_solving();
        assert!(
            number_of_vars <= i32::MAX - self.internal_ref().ext_max_var,
            "cannot declare more than 32-bit literals"
        );
        if self.state != State::Solving {
            self.transition_to_steady_state();
        }
        let new_max_var = self.internal_ref().ext_max_var + number_of_vars;
        if number_of_vars != 0 {
            let ptr = self.internal;
            let internal = unsafe { &mut *ptr };
            solver_reserve_external(
                internal,
                &mut self.moltentab,
                self.checkfrozen,
                new_max_var,
            );
        }
        new_max_var
    }

    pub fn declare_one_more_variable(&mut self) -> i32 {
        self.trace_api_call("declare_var");
        self.require_valid_or_solving();
        if self.state != State::Solving {
            self.transition_to_steady_state();
        }
        let new_max_var = self.internal_ref().ext_max_var + 1;
        let ptr = self.internal;
        let internal = unsafe { &mut *ptr };
        solver_init_external(
            internal,
            &mut self.moltentab,
            self.checkfrozen,
            new_max_var,
            false,
        );
        new_max_var
    }

    /*------------------------------------------------------------------*/
    // Options, configurations and limits.

    pub fn is_valid_option(name: &str) -> bool {
        Options::has(name).is_some()
    }

    pub fn is_preprocessing_option(name: &str) -> bool {
        Options::is_preprocessing_option(name)
    }

    pub fn is_valid_long_option(arg: &str) -> bool {
        let mut name = String::new();
        let mut val = 0;
        Options::parse_long_option(arg, &mut name, &mut val)
    }

    pub fn get(&self, name: &str) -> i32 {
        self.require_valid_or_solving();
        // SAFETY: `Options::get` takes `&mut` in this port although it
        // only reads; upstream non-`const` member behind the `&self`
        // API, no shared borrow of `*self.internal` is live here.
        unsafe { &mut *self.internal_ptr() }.opts.get(name)
    }

    pub fn set(&mut self, name: &str, val: i32) -> bool {
        self.trace_api_call(&format!("set {} {}", name, val));
        self.require_valid();
        if name != "log" && name != "quiet" && name != "report" && name != "verbose" {
            assert!(
                self.state == State::Configuring,
                "can only set option 'set (\"{}\", {})' right after initialization",
                name,
                val
            );
        }
        let res = self.internal_mut().opts.set(name, val);
        // These options need to be applied in the first add, so we must
        // update the value immediately (C++ updates
        // 'external->e2i.limit_to_check' for "varinitswitch", which has
        // no counterpart in this port; see the header comment).
        if name == "checkfrozen" {
            self.checkfrozen = val != 0;
            crate::LOG!("updating checkfrozen");
        }
        res
    }

    pub fn set_long_option(&mut self, arg: &str) -> bool {
        self.require_valid();
        assert!(
            self.state == State::Configuring,
            "can only set option '{}' right after initialization",
            arg
        );
        let mut res = false;
        if arg.starts_with("--") {
            let mut name = String::new();
            let mut val = 0;
            res = Options::parse_long_option(arg, &mut name, &mut val);
            if res {
                let name = name.clone();
                self.set(&name, val);
            }
        }
        res
    }

    pub fn optimize(&mut self, val: i32) {
        self.trace_api_call(&format!("optimize {}", val));
        self.require_valid();
        self.internal_mut().opts.optimize(val);
    }

    pub fn limit(&mut self, name: &str, val: i32) -> bool {
        self.trace_api_call(&format!("limit {} {}", name, val));
        self.require_valid();
        assert!(
            name != "preprocessing" || val <= i32::MAX,
            "cannot set preprocessing limit to more than INT32_MAX"
        );
        assert!(
            name != "localsearch" || val <= i32::MAX,
            "cannot set the number of local search before startup to more than INT32_MAX"
        );
        self.internal_mut().limit(name, val)
    }

    pub fn is_valid_limit(name: &str) -> bool {
        Internal::is_valid_limit(name)
    }

    pub fn prefix(&mut self, p: &str) {
        self.require_valid_or_solving();
        self.internal_mut().prefix = p.to_string();
    }

    pub fn is_valid_configuration(name: &str) -> bool {
        Config::has(name)
    }

    pub fn configure(&mut self, name: &str) -> bool {
        self.trace_api_call(&format!("configure {}", name));
        self.require_valid();
        assert!(
            self.state == State::Configuring,
            "can only set configuration '{}' right after initialization",
            name
        );
        Config::set(&mut self.internal_mut().opts, name)
    }

    /*------------------------------------------------------------------*/
    // Termination, constraint and clause-database queries.

    pub fn terminate(&mut self) {
        // Since 'terminate' is asynchronous it should not print
        // anything and has no state requirement (as in C++).
        self.internal_mut().terminate();
    }

    /*------------------------------------------------------------------*/
    // External-interface connection APIs ('Solver::connect_*' /
    // 'disconnect_*' in legacy/src/solver.cpp, with the state
    // requirements documented in 'cadical.hpp').  Deviation (see the
    // header comment): the connected object is an owned
    // 'Box<dyn Trait>', so the upstream "can not connect zero ..."
    // requirements are enforced by the type; connecting a second
    // terminator/learner/fixed listener implicitly disconnects the
    // previous one, as upstream.

    /// Whether an external propagator is currently connected.  Uses
    /// the 'propagator' flag on 'Internal', which (unlike the boxed
    /// trait object) also stays set while a propagator callback is
    /// being invoked.
    pub fn propagator_connected(&self) -> bool {
        if self.internal.is_null() {
            return false;
        }
        let internal = self.internal_ref();
        internal.propagator != 0 || internal.external_propagator.is_some()
    }

    fn require_propagator(&self) {
        assert!(
            self.propagator_connected(),
            "can not observe variables without a connected propagator"
        );
    }

    /// Add a callback which is checked regularly for termination.
    ///
    ///   require (VALID)
    ///   ensure (VALID)  -- upstream does not transition the state
    ///   here (the 'cadical.hpp' ensure states the usual post-state,
    ///   but 'solver.cpp' only stores the pointer)
    pub fn connect_terminator(&mut self, terminator: Box<dyn Terminator>) {
        self.trace_api_call("connect_terminator");
        self.require_valid();
        if self.internal_ref().terminator.is_some() {
            crate::LOG!("connecting new terminator (disconnecting previous one)");
        }
        self.internal_mut().terminator = Some(terminator);
    }

    pub fn disconnect_terminator(&mut self) {
        self.trace_api_call("disconnect_terminator");
        self.require_valid();
        self.internal_mut().terminator = None;
    }

    /// Add a callback which allows to export learned clauses.
    ///
    ///   require (VALID)
    ///   ensure (VALID)
    pub fn connect_learner(&mut self, learner: Box<dyn Learner>) {
        self.trace_api_call("connect_learner");
        self.require_valid();
        self.internal_mut().learner = Some(learner);
    }

    pub fn disconnect_learner(&mut self) {
        self.trace_api_call("disconnect_learner");
        self.require_valid();
        self.internal_mut().learner = None;
    }

    /// Add a callback which allows to observe when a variable is fixed.
    /// Listeners are real-time: previously found fixed assignments
    /// are not sent out on connection (as upstream).
    ///
    ///   require (VALID)
    ///   ensure (VALID)
    pub fn connect_fixed_listener(
        &mut self,
        fixed_listener: Box<dyn FixedAssignmentListener>,
    ) {
        self.trace_api_call("connect_fixed_listener");
        self.require_valid();
        // Upstream explicitly disconnects a previous listener first
        // (nested 'disconnect_fixed_listener' trace line);
        // replacing the boxed object has the same effect.
        if self.internal_ref().fixed_listener.is_some() {
            self.trace_api_call("disconnect_fixed_listener");
        }
        self.internal_mut().fixed_listener = Some(fixed_listener);
    }

    pub fn disconnect_fixed_listener(&mut self) {
        self.trace_api_call("disconnect_fixed_listener");
        self.require_valid();
        self.internal_mut().fixed_listener = None;
    }

    /// Add a callback which allows to learn, propagate and
    /// backtrack based on external constraints.  Only one external
    /// propagator can be connected, and after connection every
    /// related variable must be 'observed' (see 'add_observed_var').
    ///
    ///   require (READY)
    ///   ensure (STEADY)
    pub fn connect_external_propagator(
        &mut self,
        propagator: Box<dyn ExternalPropagator>,
    ) {
        self.trace_api_call("connect_external_propagator");
        self.require_ready();
        assert!(
            !self.propagator_connected(),
            "can not connect more than one propagator"
        );
        self.transition_to_steady_state();
        let is_lazy = propagator.is_lazy();
        let internal = self.internal_mut();
        internal.external_propagator = Some(propagator);
        internal.propagator = 1;
        internal.connect_propagator();
        internal.external_prop = true;
        internal.external_prop_is_lazy = is_lazy;
        assert_eq!(self.state, State::Steady);
    }

    /// Disconnect the external propagator; this resets all observed
    /// variables (see 'reset_observed_vars').
    ///
    ///   require (READY)
    ///   ensure (STEADY)
    pub fn disconnect_external_propagator(&mut self) {
        self.trace_api_call("disconnect_external_propagator");
        self.require_ready();
        assert!(
            self.propagator_connected(),
            "can not disconnect propagator without a connected propagator"
        );
        self.transition_to_steady_state();
        self.external_reset_observed_vars();
        let internal = self.internal_mut();
        internal.external_propagator = None;
        internal.propagator = 0;
        internal.set_changed_val();
        internal.external_prop = false;
        internal.external_prop_is_lazy = true;
        internal.notified = 0;
        assert_eq!(self.state, State::Steady);
    }

    /// ('External::add_observed_var' in legacy/src/external.cpp, on
    /// the merged 'Internal': internalize, freeze, mark in
    /// 'is_observed', internal observed-counter/backtrack, and the
    /// eager fixed-assignment notification for eager propagators.)
    fn external_add_observed_var(&mut self, elit: i32) {
        let eidx = elit.unsigned_abs() as usize;
        {
            let internal = self.internal_mut();
            if eidx >= internal.is_observed.len() {
                internal.is_observed.resize(eidx + 1, false);
            } else if internal.is_observed[eidx] {
                return;
            }
        }
        self.reset_extended_external();
        let ptr = self.internal;
        let (ilit, is_lazy, fixed_tmp) = {
            let internal = unsafe { &mut *ptr };
            let ilit = solver_internalize(
                internal,
                &mut self.moltentab,
                self.checkfrozen,
                elit,
                false,
            );
            // 'External::freeze' upstream: external counter plus the
            // internal freeze.
            solver_ext_freeze(internal, elit, ilit);
            if eidx >= internal.is_observed.len() {
                internal.is_observed.resize(eidx + 1, false);
            }
            internal.is_observed[eidx] = true;
            let is_lazy = internal.external_prop_is_lazy;
            internal.add_observed_var(ilit);
            // 'activating_all_new_imported_literals' at the end of
            // 'Internal::add_observed_var' in legacy/src/extprop.cpp
            // (the ported helper in 'external_propagate.rs' does not
            // declare/activate, so this is done here).
            internal.activating_all_new_imported_literals();
            let fixed_tmp = solver_fixed_elit(internal, elit);
            (ilit, is_lazy, fixed_tmp)
        };
        let _ = ilit;
        if is_lazy || fixed_tmp == 0 {
            return;
        }
        // The internal add had to backtrack to the root level already
        // (asserted upstream).
        debug_assert_eq!(self.internal_ref().level, 0);
        let unit = if fixed_tmp < 0 { -elit } else { elit };
        let assigned = [unit];
        let internal = self.internal_mut();
        // Goes through the callback plumbing so a notification
        // triggered from inside an active callback is queued and
        // delivered after it returns (as C++ does re-entrantly).
        internal.notify_external_assignment(&assigned);
    }

    /// ('External::remove_observed_var' in legacy/src/external.cpp:
    /// internal counter first, then unmark and melt.)
    fn external_remove_observed_var(&mut self, elit: i32) {
        let eidx = elit.unsigned_abs() as i32;
        let ilit_unsigned = {
            let internal = self.internal_ref();
            if eidx > internal.ext_max_var
                || (eidx as usize) >= internal.is_observed.len()
                || !internal.is_observed[eidx as usize]
            {
                return;
            }
            solver_internal_lit_unsigned(internal, eidx)
        };
        if ilit_unsigned == 0 {
            self.internal_mut().is_observed[eidx as usize] = false;
            return;
        }
        let ilit = if elit < 0 {
            -ilit_unsigned
        } else {
            ilit_unsigned
        };
        let internal = self.internal_mut();
        internal.remove_observed_var(ilit);
        internal.is_observed[eidx as usize] = false;
        // 'External::melt' upstream (the observed flag is already
        // cleared, so the external counter can reach zero here).
        solver_ext_melt(internal, elit, ilit);
    }

    /// ('External::reset_observed_vars' in legacy/src/external.cpp.)
    fn external_reset_observed_vars(&mut self) {
        self.reset_extended_external();
        self.internal_mut().notified = 0;
        let ext_max_var = self.internal_ref().ext_max_var;
        for eidx in 1..=ext_max_var {
            if self.internal_ref().is_observed.get(eidx as usize).copied().unwrap_or(false) {
                let ilit_unsigned =
                    solver_internal_lit_unsigned(self.internal_ref(), eidx);
                if ilit_unsigned != 0 {
                    let internal = self.internal_mut();
                    internal.remove_observed_var(ilit_unsigned);
                    internal.is_observed[eidx as usize] = false;
                    // 'External::melt' upstream (see
                    // 'external_remove_observed_var').
                    solver_ext_melt(internal, eidx, ilit_unsigned);
                } else {
                    self.internal_mut().is_observed[eidx as usize] = false;
                }
            }
        }
    }

    /// Mark a variable as 'observed' (relevant to the external
    /// propagator).  Observed variables are "frozen" internally, so
    /// inprocessing will not consider them as candidates for
    /// elimination.  Adds a fresh variable if needed; may also be
    /// called during solving (from a propagator callback).
    ///
    ///   require (VALID || SOLVING)
    ///   ensure (STEADY || ADDING || ADDING_CONSTRAINT || SOLVING)
    pub fn add_observed_var(&mut self, elit: i32) {
        self.trace_api_call(&format!("observe {}", elit));
        self.require_valid_or_solving();
        self.require_valid_molten_lit(elit);
        assert!(
            self.propagator_connected(),
            "can not observe variables without a connected propagator"
        );
        let eidx = elit.unsigned_abs() as i32;
        {
            let internal = self.internal_ref();
            assert!(
                eidx > internal.ext_max_var
                    || (!solver_marked_ext(&internal.witness, eidx)
                        && !solver_marked_ext(&internal.witness, -eidx)),
                "Only clean variables are allowed to be observed."
            );
        }
        if self.state != State::Solving {
            self.transition_to_steady_state();
        }
        self.external_add_observed_var(elit);
    }

    /// Remove the 'observed' flag from a variable.  Only possible
    /// for unassigned variables (see the upstream requirement).
    ///
    ///   require (VALID || SOLVING)
    ///   ensure (STEADY || ADDING || ADDING_CONSTRAINT || SOLVING)
    pub fn remove_observed_var(&mut self, elit: i32) {
        self.trace_api_call(&format!("unobserve {}", elit));
        self.require_valid_or_solving();
        self.require_valid_lit(elit);
        assert!(
            self.propagator_connected(),
            "can not unobserve variables without a connected propagator"
        );
        {
            let internal = self.internal_ref();
            let eidx = elit.unsigned_abs() as i32;
            let ilit_unsigned = if eidx <= internal.ext_max_var {
                solver_internal_lit_unsigned(internal, eidx)
            } else {
                0
            };
            let ilit = if elit < 0 {
                -ilit_unsigned
            } else {
                ilit_unsigned
            };
            let assigned = ilit_unsigned != 0 && internal.val(ilit) != 0;
            let observed = eidx <= internal.ext_max_var
                && (eidx as usize) < internal.is_observed.len()
                && internal.is_observed[eidx as usize];
            assert!(
                internal.level == 0
                    || solver_fixed_elit(internal, elit) != 0
                    || !observed
                    || !assigned
                    || internal.conflict.is_null(),
                "can not unobserve assigned variable during conflict analysis"
            );
        }
        if self.state != State::Solving {
            self.transition_to_steady_state();
        }
        self.external_remove_observed_var(elit);
    }

    /// Remove all 'observed' flags from the variables.
    ///
    ///   require (VALID || SOLVING)
    ///   ensure (STEADY || ADDING || ADDING_CONSTRAINT || SOLVING)
    pub fn reset_observed_vars(&mut self) {
        self.trace_api_call("reset_observed");
        self.require_valid_or_solving();
        assert!(
            self.propagator_connected(),
            "can not reset observed variables without a connected propagator"
        );
        if self.state != State::Solving {
            self.transition_to_steady_state();
        }
        self.external_reset_observed_vars();
    }

    /// ('Solver::observed' in legacy/src/solver.cpp: whether the
    /// external variable is currently observed.)
    pub fn observed(&self, elit: i32) -> bool {
        self.trace_api_call(&format!("observed {}", elit));
        self.require_valid_or_solving();
        self.require_valid_lit(elit);
        let internal = self.internal_ref();
        let eidx = elit.unsigned_abs() as i32;
        eidx <= internal.ext_max_var
            && (eidx as usize) < internal.is_observed.len()
            && internal.is_observed[eidx as usize]
    }

    /// ('Solver::get_propagator' in legacy/src/solver.cpp.)  Note
    /// that this returns 'None' while a propagator callback is
    /// being invoked (the trait object is taken out then); use
    /// 'propagator_connected' for the during-callback presence test.
    pub fn get_propagator(&self) -> Option<&dyn ExternalPropagator> {
        if self.internal.is_null() {
            return None;
        }
        self.internal_ref().external_propagator.as_deref()
    }

    /// Whether the literal is a decision ('External::is_decision'
    /// in legacy/src/external.cpp).
    ///
    ///   require (VALID || SOLVING)
    ///   ensure (VALID || SOLVING)
    pub fn is_decision(&self, elit: i32) -> bool {
        self.trace_api_call(&format!("is_decision {}", elit));
        self.require_valid_or_solving();
        self.require_valid_lit(elit);
        let internal = self.internal_ref();
        let eidx = elit.unsigned_abs() as i32;
        if eidx > internal.ext_max_var {
            return false;
        }
        let ilit_unsigned = solver_internal_lit_unsigned(internal, eidx);
        if ilit_unsigned == 0 {
            return false;
        }
        let ilit = if elit < 0 {
            -ilit_unsigned
        } else {
            ilit_unsigned
        };
        internal.is_decision(ilit)
    }

    /// Force the solver to backtrack to the given decision level.
    /// Only callable during 'cb_decide' and 'cb_check_found_model'
    /// (guarded by 'forced_backt_allowed' on 'Internal').
    ///
    ///   require (SOLVING)
    ///   ensure (SOLVING)
    pub fn force_backtrack(&mut self, new_level: i32) {
        self.trace_api_call(&format!("force_backtrack {}", new_level));
        self.force_backtrack_impl(new_level);
    }

    /// Untraced body of 'force_backtrack' (upstream
    /// 'External::force_backtrack', also used directly by
    /// 'force_unassign' without a nested trace line).
    fn force_backtrack_impl(&mut self, new_level: i32) {
        debug_assert!(
            self.state == State::Solving,
            "can not force backtrack outside of solving"
        );
        debug_assert!(
            self.propagator_connected(),
            "can not force backtrack without a connected propagator"
        );
        let internal = self.internal_ref();
        debug_assert!(
            internal.forced_backt_allowed,
            "not allowed to force backtrack in that state of the solver."
        );
        debug_assert!(
            new_level >= 0,
            "the target level of a forced backtrack must be non-negative."
        );
        debug_assert!(
            new_level < internal.level,
            "the target level of a forced backtrack must be smaller than \
             the current decision level."
        );
        self.internal_mut().force_backtrack(new_level);
    }

    /// Force the solver to unassign the given observed literal by
    /// repeated backtracking.  Returns true if it was already
    /// unassigned, false otherwise (faithful to upstream
    /// 'External::force_unassign', which returns false after having
    /// backtracked, and false if the literal is fixed).
    ///
    ///   require (SOLVING)
    ///   ensure (SOLVING)
    pub fn force_unassign(&mut self, elit: i32) -> bool {
        self.trace_api_call(&format!("force_unassign {}", elit));
        assert!(
            self.state == State::Solving,
            "can not force unassign outside of solving"
        );
        assert!(
            self.propagator_connected(),
            "can not force unassign without a connected propagator"
        );
        self.require_valid_lit(elit);
        // Untraced 'observed' test (upstream checks 'External::
        // observed' directly, without a nested trace line).
        {
            let internal = self.internal_ref();
            let eidx = elit.unsigned_abs() as usize;
            assert!(
                (elit.unsigned_abs() as i32) <= internal.ext_max_var
                    && eidx < internal.is_observed.len()
                    && internal.is_observed[eidx],
                "can only force unassign observed variables"
            );
        }
        assert!(
            !self.internal_ref().force_no_backtrack,
            "can not force unassign during conflict analysis"
        );
        // 'External::force_unassign' in legacy/src/external.cpp.
        let ilit = {
            let internal = self.internal_ref();
            let eidx = elit.unsigned_abs() as i32;
            let ilit_unsigned = solver_internal_lit_unsigned(internal, eidx);
            assert!(ilit_unsigned != 0);
            if elit < 0 {
                -ilit_unsigned
            } else {
                ilit_unsigned
            }
        };
        if self.internal_ref().val(ilit) == 0 {
            return true;
        }
        loop {
            if self.internal_ref().val(ilit) == 0 {
                break;
            }
            let level = self.internal_ref().var(ilit).level;
            if level == 0 {
                return false;
            }
            self.force_backtrack_impl(level - 1);
            self.internal_mut().propagate();
            assert!(self.internal_ref().conflict.is_null());
        }
        self.internal_mut().notify_assignments();
        false
    }

    /// Add literal to the constraint clause ('Solver::constrain' in
    /// legacy/src/solver.cpp; 'External::constrain' in
    /// legacy/src/external.cpp).
    pub fn constrain(&mut self, lit: i32) {
        self.trace_api_call(&format!("constrain {}", lit));
        assert!(
            self.state_in(State::READY | State::AddingConstraint.bit()),
            "state not ready or adding constraint"
        );
        if lit != 0 {
            self.require_valid_molten_lit(lit);
        }
        assert!(!self.adding_clause);
        self.transition_to_steady_state();
        // Replace a previous finished constraint.
        if !self.adding_constraint {
            let internal = self.internal_ref();
            if !internal.constraint.is_empty() || internal.unsat_constraint {
                self.reset_constraint_external();
            }
        }
        self.reset_extended_external();
        let ptr = self.internal;
        let ilit = {
            let internal = unsafe { &mut *ptr };
            solver_internalize(
                internal,
                &mut self.moltentab,
                self.checkfrozen,
                lit,
                false,
            )
        };
        if lit != 0 {
            crate::LOG!(
                "adding external {} as internal {} to constraint",
                lit,
                ilit
            );
        } else {
            let internal = unsafe { &mut *ptr };
            if internal.proof != 0 {
                let proof = internal.proof as *mut crate::proof::Proof;
                let external_constraint: Vec<i32> =
                    internal.constraint.iter().map(|&l| internal.externalize(l)).collect();
                unsafe {
                    (*proof).add_constraint(&external_constraint);
                }
            }
        }
        self.internal_mut().constrain(ilit);
        self.adding_constraint = lit != 0;
        if self.adding_constraint {
            self.set_state(State::AddingConstraint);
        } else {
            self.set_state(State::Steady);
        }
    }

    pub fn constraint_failed(&self) -> bool {
        self.trace_api_call("constraint_failed");
        self.require_valid();
        assert!(
            self.state == State::Unsatisfied,
            "can only determine if constraint failed in unsatisfied state"
        );
        self.internal_ref().failed_constraint()
    }

    pub fn reset_constraint(&mut self) {
        self.require_valid();
        let was_adding_constraint = self.state == State::AddingConstraint;
        self.reset_constraint_external();
        if was_adding_constraint {
            self.set_state(State::Steady);
        }
    }

    pub fn active(&self) -> i32 {
        self.trace_api_call("active");
        self.require_valid();
        self.internal_ref().stats.vars_active as i32
    }

    pub fn redundant(&self) -> i64 {
        self.trace_api_call("redundant");
        self.require_valid();
        self.internal_ref().stats.clauses_now_red
    }

    pub fn irredundant(&self) -> i64 {
        self.trace_api_call("irredundant");
        self.require_valid();
        self.internal_ref().stats.clauses_now_irr
    }

    /*------------------------------------------------------------------*/
    // Freezing, fixing and phases.

    pub fn frozen(&self, lit: i32) -> bool {
        self.trace_api_call(&format!("frozen {}", lit));
        self.require_valid();
        self.require_valid_lit(lit);
        solver_frozen_elit(self.internal_ref(), lit)
    }

    pub fn freeze(&mut self, lit: i32) {
        self.trace_api_call(&format!("freeze {}", lit));
        self.require_ready();
        self.require_valid_molten_lit(lit);
        self.transition_to_steady_state();
        // 'External::freeze' in legacy/src/external.cpp: external
        // counter ('Internal::ext_frozentab') plus internal freeze.
        self.reset_extended_external();
        let ptr = self.internal;
        let ilit = {
            let internal = unsafe { &mut *ptr };
            solver_internalize(
                internal,
                &mut self.moltentab,
                self.checkfrozen,
                lit,
                false,
            )
        };
        solver_ext_freeze(self.internal_mut(), lit, ilit);
    }

    pub fn melt(&mut self, lit: i32) {
        self.trace_api_call(&format!("melt {}", lit));
        self.require_valid();
        self.require_valid_molten_lit(lit);
        assert!(
            solver_frozen_elit(self.internal_ref(), lit),
            "can not melt completely melted literal '{}'",
            lit
        );
        self.transition_to_steady_state();
        self.reset_extended_external();
        let ptr = self.internal;
        let ilit = {
            let internal = unsafe { &mut *ptr };
            solver_internalize(
                internal,
                &mut self.moltentab,
                self.checkfrozen,
                lit,
                false,
            )
        };
        // 'External::melt' in legacy/src/external.cpp: the 'REQUIRE'
        // check above consults the external counter only, so an
        // assume/constrain-only internal freeze does not make this
        // call legal (upstream aborts; the Rust port panics, as at
        // the other API contract checks).
        solver_ext_melt(self.internal_mut(), lit, ilit);
    }

    pub fn fixed(&self, lit: i32) -> i32 {
        self.trace_api_call(&format!("fixed {}", lit));
        self.require_valid_or_solving();
        self.require_valid_lit(lit);
        solver_fixed_elit(self.internal_ref(), lit)
    }

    pub fn phase(&mut self, lit: i32) {
        self.trace_api_call(&format!("phase {}", lit));
        self.require_ready_or_solving();
        self.require_valid_molten_lit(lit);
        if self.state != State::Solving {
            self.transition_to_steady_state();
        }
        // 'External::phase' in legacy/src/external.cpp.
        if lit.unsigned_abs() as i32 > self.internal_ref().ext_max_var {
            self.reset_extended_external();
        }
        let ptr = self.internal;
        let ilit = {
            let internal = unsafe { &mut *ptr };
            solver_internalize(
                internal,
                &mut self.moltentab,
                self.checkfrozen,
                lit,
                false,
            )
        };
        // 'External::phase' in legacy/src/external.cpp: activate any
        // newly imported variables before setting the forced phase.
        {
            let internal = self.internal_mut();
            if !internal.imports.is_empty() {
                if internal.extended {
                    internal.extended = false;
                }
                internal.activating_all_new_imported_literals();
            }
        }
        solver_phase_internal(self.internal_mut(), ilit);
    }

    pub fn unphase(&mut self, lit: i32) {
        self.trace_api_call(&format!("unphase {}", lit));
        self.require_ready_or_solving();
        self.require_valid_molten_lit(lit);
        if self.state != State::Solving {
            self.transition_to_steady_state();
        }
        // 'External::unphase' in legacy/src/external.cpp.
        let internal = self.internal_ref();
        let eidx = lit.unsigned_abs() as i32;
        if eidx > internal.ext_max_var {
            crate::LOG!("resetting forced phase of unused external {} ignored", lit);
            return;
        }
        let ilit_unsigned = solver_internal_lit_unsigned(internal, eidx);
        if ilit_unsigned == 0 {
            crate::LOG!("resetting forced phase of unused external {} ignored", lit);
            return;
        }
        let ilit = if lit < 0 {
            -ilit_unsigned
        } else {
            ilit_unsigned
        };
        // 'External::unphase' in legacy/src/external.cpp: activate
        // newly imported variables before clearing the forced phase.
        {
            let internal = self.internal_mut();
            if !internal.imports.is_empty() {
                if internal.extended {
                    internal.extended = false;
                }
                internal.activating_all_new_imported_literals();
            }
        }
        solver_unphase_internal(self.internal_mut(), ilit);
    }

    /*------------------------------------------------------------------*/
    // Copying, statistics and reporting.

    /// ('Solver::copy' in legacy/src/solver.cpp.)
    pub fn copy(&self, other: &mut Solver) {
        self.trace_api_call("copy");
        self.require_ready();
        assert!(
            other.state_in(State::Configuring.bit()),
            "target solver already modified"
        );
        {
            let this_ptr = self.internal;
            let other_ptr = other.internal;
            unsafe {
                (*this_ptr).opts.copy(&mut (*other_ptr).opts);
            }
        }
        let nvars = self.internal_ref().ext_max_var;
        // Upstream 'other.resize (vars ())': the 'vars' call on
        // 'this' and the 'resize' on 'other' trace on their own
        // instances; the traversals below trace the nested
        // 'traverse_*' lines on 'this'.
        self.trace_api_call("vars");
        other.resize(nvars);
        self.trace_api_call("traverse_clauses");
        let clauses = solver_collect_clauses(self.internal_ref());
        for clause in &clauses {
            for &lit in clause {
                other.add(lit);
            }
            other.add(0);
        }
        // Witnesses forward, including the non-frozen units (as in
        // 'Solver::traverse_witnesses_forward').
        self.trace_api_call("traverse_witnesses_forward");
        let mut collector = SolverWitnessCollector::default();
        // SAFETY: as in `val`: upstream non-`const` member behind the
        // `&self` API (the C++ member is non-`const`); the shared
        // borrows above have ended and `collector` is a separate object.
        unsafe { &mut *self.internal_ptr() }.traverse_witnesses_forward(&mut collector);
        {
            let internal = self.internal_ref();
            if !internal.unsat {
                for idx in 1..=internal.ext_max_var {
                    if solver_frozen_elit(internal, idx) {
                        continue;
                    }
                    let tmp = solver_fixed_elit(internal, idx);
                    if tmp == 0 {
                        continue;
                    }
                    let unit = if tmp < 0 { -idx } else { idx };
                    let ilit_unsigned = solver_internal_lit_unsigned(internal, idx);
                    let ilit = if tmp < 0 {
                        -ilit_unsigned
                    } else {
                        ilit_unsigned
                    };
                    let id = if internal.lrat {
                        internal.unit_id(ilit)
                    } else {
                        1
                    };
                    collector
                        .entries
                        .push((vec![unit], vec![unit], id + internal.ext_max_var as i64));
                }
            }
        }
        for (clause, witness, id) in &collector.entries {
            other
                .internal_mut()
                .push_external_clause_and_witness_on_extension(clause, witness, *id);
        }
        solver_copy_flags(self.internal_ref(), other.internal_mut());
    }

    /// ('Solver::get_statistic_value' in legacy/src/solver.cpp.)
    pub fn get_statistic_value(&self, name: &str) -> i64 {
        let internal = self.internal_ref();
        match name {
            "conflicts" => internal.stats.conflicts,
            "decisions" => internal.stats.decisions,
            "ticks" => internal.stats.ticks_search_unstable + internal.stats.ticks_search_stable,
            "propagations" => internal.stats.propagations_search,
            "clauses" => internal.stats.clauses_now_total,
            "redundant" => internal.stats.clauses_now_red,
            "irredundant" => internal.stats.clauses_now_irr,
            "fixed" => internal.stats.vars_all_fixed,
            "eliminated" => internal.stats.vars_all_elim + internal.stats.vars_all_elim_fast,
            "substituted" => internal.stats.vars_all_substituted,
            _ => -1,
        }
    }

    pub fn usage() {
        Options::usage();
    }

    pub fn configurations() {
        Config::usage();
    }

    /// Print build information ('Solver::build' in legacy/src/solver.cpp,
    /// without terminal colors).
    pub fn build() {
        println!("c Version {}", Self::version());
        let identifier = crate::version::identifier();
        if identifier != "0" && !identifier.is_empty() {
            println!("c {}", identifier);
        }
        let compiler = crate::version::compiler();
        if compiler != "0" && !compiler.is_empty() {
            println!("c {}", compiler);
        }
        let date = crate::version::date();
        if date != "0" && !date.is_empty() {
            println!("c {}", date);
        }
        let flags = crate::version::flags();
        if flags != "0" && !flags.is_empty() {
            println!("c {}", flags);
        }
    }

    pub fn statistics(&mut self) {
        if self.state == State::Deleting {
            return;
        }
        self.trace_api_call("stats");
        self.require_valid_or_solving();
        self.solver_print_statistics();
    }

    /// Plain-text statistics output (see the header comment).
    fn solver_print_statistics(&mut self) {
        let internal = self.internal_mut();
        if internal.opts.quiet != 0 {
            return;
        }
        let verbosity = internal.opts.verbose + internal.opts.stats;
        if verbosity < 0 {
            return;
        }
        let prefix = internal.prefix.clone();
        let stats = &internal.stats;
        println!("{}statistics", prefix);
        // The printed 'ticks' counter is the total 'stats.ticks'
        // (level-0 statistic in upstream 'statistics.hpp'), not the
        // search-tick sum returned by 'get_statistic_value("ticks")'.
        let ticks = stats.ticks;
        let propagations = stats.propagations_search;
        println!("{}searches:               {:15}", prefix, stats.searches);
        println!("{}conflicts:              {:15}", prefix, stats.conflicts);
        println!("{}decisions:              {:15}", prefix, stats.decisions);
        println!("{}propagations:           {:15}", prefix, propagations);
        println!("{}ticks:                  {:15}", prefix, ticks);
        println!("{}restarts:               {:15}", prefix, stats.restart);
        println!("{}variables:              {:15}", prefix, stats.vars);
        println!("{}active variables:       {:15}", prefix, stats.vars_active);
        println!("{}fixed variables:        {:15}", prefix, stats.vars_all_fixed);
        println!("{}eliminated variables:   {:15}", prefix, stats.vars_all_elim + stats.vars_all_elim_fast);
        println!("{}substituted variables:  {:15}", prefix, stats.vars_all_substituted);
        println!("{}clauses:                {:15}", prefix, stats.clauses_now_total);
        println!("{}redundant clauses:      {:15}", prefix, stats.clauses_now_red);
        println!("{}irredundant clauses:    {:15}", prefix, stats.clauses_now_irr);
        println!("{}learned clauses:        {:15}", prefix, stats.learned_clauses);
        println!("{}units:                  {:15}", prefix, stats.learned_units);
        println!("{}garbage clauses:        {:15}", prefix, stats.garbage_clauses);
        println!("{}preprocessings:         {:15}", prefix, stats.preprocessings);
        println!("{}elimination rounds:     {:15}", prefix, stats.eliminations);
        println!("{}probing rounds:         {:15}", prefix, stats.probingrounds);
        println!("{}restorations:           {:15}", prefix, stats.restorations);
        println!("{}restored clauses:       {:15}", prefix, stats.restored_clauses);
        // 'Internal::print_statistics' in upstream also prints the
        // connected stat tracers (the online proof checkers).
        {
            let checkproof = internal.opts.checkproof;
            let mut idx = 0usize;
            if checkproof > 1 && idx < internal.stat_tracers.len() {
                internal.stat_tracers[idx].print_stats();
                idx += 1;
            }
            if (checkproof == 1 || checkproof == 3) && idx < internal.stat_tracers.len() {
                internal.stat_tracers[idx].print_stats();
            }
        }
        println!(
            "{}seconds are measured in {} time for solving",
            prefix,
            if internal.opts.realtime != 0 {
                "real"
            } else {
                "process"
            }
        );
        if verbosity <= 0 {
            return;
        }
        println!("{}glue usage", prefix);
        internal_print_tier_usage(self);
    }

    pub fn resources(&mut self) {
        if self.state == State::Deleting {
            return;
        }
        self.trace_api_call("resources");
        self.require_valid_or_solving();
        // 'Internal::print_resource_usage' in legacy/src/stats.cpp
        // (plain-text copy, see the header comment).
        let internal = self.internal_ref();
        if internal.opts.quiet != 0 {
            return;
        }
        let prefix = internal.prefix.clone();
        let m = crate::resources::maximum_resident_set_size();
        println!("{}resources", prefix);
        println!(
            "{}total process time since initialization: {:12.2}    seconds",
            prefix,
            internal.process_time()
        );
        println!(
            "{}total real time since initialization:    {:12.2}    seconds",
            prefix,
            internal.real_time()
        );
        println!(
            "{}maximum resident set size of process:    {:12.2}    MB",
            prefix,
            m as f64 / ((1u64 << 20) as f64)
        );
    }

    pub fn options(&mut self) {
        self.require_valid();
        // Plain-text version of 'Options::print' (see the header
        // comment).
        let internal = self.internal_mut();
        if internal.opts.quiet != 0 {
            return;
        }
        let prefix = internal.prefix.clone();
        let verbose = internal.opts.verbose != 0;
        let mut different = 0u32;
        for o in crate::options::TABLE.iter() {
            let val = *internal.opts.val(o.index);
            if val != o.def {
                different += 1;
            }
            if verbose || val != o.def {
                let same = val == o.def;
                if o.lo == 0 && o.hi == 1 {
                    println!(
                        "{}  --{}={} ({} default '{}')",
                        prefix,
                        o.name,
                        if val != 0 { "true" } else { "false" },
                        if same { "same as" } else { "different from" },
                        if o.def != 0 { "true" } else { "false" }
                    );
                } else {
                    println!(
                        "{}  --{}={} ({} default '{}')",
                        prefix,
                        o.name,
                        val,
                        if same { "same as" } else { "different from" },
                        o.def
                    );
                }
            }
        }
        if different == 0 {
            println!("{}all options are set to their default value", prefix);
        }
    }

    pub fn conclude(&mut self) {
        self.trace_api_call("conclude");
        self.require_valid();
        assert!(
            self.state == State::Unsatisfied
                || self.state == State::Satisfied
                || self.state == State::Inconclusive,
            "can only conclude in satisfied, unsatisfied or inconclusive state"
        );
        if self.state == State::Unsatisfied {
            self.internal_mut().conclude_unsat();
        } else if self.state == State::Satisfied {
            self.internal_mut().conclude_sat();
        } else if self.state == State::Inconclusive {
            self.internal_mut().conclude_unknown();
        }
        assert!(
            self.state == State::Unsatisfied
                || self.state == State::Satisfied
                || self.state == State::Inconclusive
        );
    }

    /*------------------------------------------------------------------*/
    // Proof tracing ('Solver::trace_proof'/'flush_proof_trace'/
    // 'close_proof_trace' in legacy/src/solver.cpp, delegating to
    // 'Internal::trace'/'flush_trace'/'close_trace' in
    // legacy/src/proof.cpp).  The tracer format is selected by the
    // 'veripb'/'frat'/'lrat'/'idrup'/'lidrup' options (default
    // DRAT) and 'binary' selects the binary encoding, exactly as
    // in 'Internal::trace'.
    //
    // Deviations: there is no 'FILE*' variant (the Rust equivalent
    // of 'trace_proof (stdout, "<stdout>")' is
    // 'trace_proof_stdout'); a failed file open returns 'false'
    // without connecting a tracer (upstream connects a null-file
    // tracer); 'flush_proof_trace'/'close_proof_trace' on an
    // already closed trace are no-ops instead of the upstream
    // 'REQUIRE' abort, so the stand-alone application can close
    // idempotently on all exit paths.

    /// Open 'path' for writing and connect the proof tracer
    /// selected by the proof-format options.  Returns 'false' if
    /// the file cannot be opened.
    pub fn trace_proof(&mut self, path: &str) -> bool {
        self.trace_api_call(&format!("trace_proof {}", path));
        self.require_valid();
        assert!(
            self.state == State::Configuring,
            "can only start proof tracing to '{}' right after initialization",
            path
        );
        assert!(
            self.internal_ref().file_tracers.is_empty()
                || !solver_proof_trace_closed(self.internal_ref()),
            "proof trace already closed"
        );
        let output = match crate::tracer::ProofOutput::new_path(path) {
            Some(o) => o,
            None => return false,
        };
        let file_ptr = Box::into_raw(Box::new(output));
        solver_trace_proof_output(self.internal, file_ptr);
        true
    }

    /// Connect the proof tracer writing to '<stdout>' (the Rust
    /// equivalent of upstream 'trace_proof (stdout, "<stdout>")').
    pub fn trace_proof_stdout(&mut self) -> bool {
        self.trace_api_call("trace_proof <stdout>");
        self.require_valid();
        assert!(
            self.state == State::Configuring,
            "can only start proof tracing to '<stdout>' right after initialization"
        );
        assert!(
            self.internal_ref().file_tracers.is_empty()
                || !solver_proof_trace_closed(self.internal_ref()),
            "proof trace already closed"
        );
        let output = crate::tracer::ProofOutput::new_stdout("<stdout>");
        let file_ptr = Box::into_raw(Box::new(output));
        solver_trace_proof_output(self.internal, file_ptr);
        true
    }

    /// Flush the proof trace file(s) ('Internal::flush_trace').
    /// Can be called multiple times; a no-op if already closed.
    pub fn flush_proof_trace(&mut self, print: bool) {
        self.trace_api_call("flush_proof_trace");
        self.require_valid();
        assert!(
            !self.internal_ref().file_tracers.is_empty(),
            "proof is not traced"
        );
        if solver_proof_trace_closed(self.internal_ref()) {
            return;
        }
        let proof_ptr = self.internal_ref().proof;
        if proof_ptr == 0 {
            return;
        }
        // SAFETY: the solver owns the live 'Box<Proof>' at 'proof_ptr';
        // no other borrow of it is active here.
        unsafe {
            (*(proof_ptr as *mut crate::proof::Proof)).flush_file_tracers(print);
        }
    }

    /// Close the proof trace file(s) ('Internal::close_trace').
    /// A second call is a no-op (see the deviation note above).
    pub fn close_proof_trace(&mut self, print: bool) {
        self.trace_api_call("close_proof_trace");
        self.require_valid();
        assert!(
            !self.internal_ref().file_tracers.is_empty(),
            "proof is not traced"
        );
        if solver_proof_trace_closed(self.internal_ref()) {
            return;
        }
        let proof_ptr = self.internal_ref().proof;
        if proof_ptr == 0 {
            return;
        }
        // SAFETY: the solver owns the live 'Box<Proof>' at 'proof_ptr';
        // no other borrow of it is active here.
        unsafe {
            (*(proof_ptr as *mut crate::proof::Proof)).close_file_tracers(print);
        }
    }

    /// Whether a proof trace is currently connected and not yet
    /// closed (helper for the stand-alone application).
    pub fn proof_trace_open(&self) -> bool {
        !self.internal.is_null()
            && !self.internal_ref().file_tracers.is_empty()
            && !solver_proof_trace_closed(self.internal_ref())
    }

    /// ('Internal::reserve_ids' in legacy/src/internal.cpp: reserve
    /// clause ids 1..='number' for the original clauses and notify
    /// the tracers with 'begin_proof'.)  Called by the DIMACS
    /// parser after reading the 'p cnf' header, as upstream.
    pub fn reserve_ids(&mut self, number: i64) {
        self.require_valid();
        assert!(number >= 0, "reserving {} ids", number);
        let internal = self.internal_mut();
        assert_eq!(internal.clause_id, 0);
        assert_eq!(internal.reserved_ids, 0);
        assert_eq!(internal.original_id, 0);
        internal.clause_id = number;
        internal.reserved_ids = number;
        if internal.proof != 0 {
            let proof = internal.proof as *mut crate::proof::Proof;
            unsafe {
                (*proof).begin_proof(number);
            }
        }
    }

    /*------------------------------------------------------------------*/
    // Traversal, dumping and file IO ('Solver::traverse_*',
    // 'dump_cnf', 'is_witness', 'read_dimacs', 'write_dimacs',
    // 'write_extension' and 'read_solution' in
    // legacy/src/solver.cpp).  The 'read_dimacs' methods return
    // 'None' on success and the upstream error message as
    // 'Some(String)' otherwise (the C++ 'const char *' return);
    // 'strict' is 0 (forced), 1 (relaxed, the upstream default of
    // the two-argument overload) or 2 (strict).

    /// Traverse irredundant clauses in external literals
    /// ('Solver::traverse_clauses' in legacy/src/solver.cpp: frozen
    /// units first, then the internal clauses; a falsified literal
    /// is skipped and satisfied clauses are not traversed).
    ///
    ///   require (VALID)
    ///   ensure (VALID)
    pub fn traverse_clauses(&self, it: &mut dyn ClauseIterator) -> bool {
        self.trace_api_call("traverse_clauses");
        self.require_valid();
        for clause in solver_collect_clauses(self.internal_ref()) {
            if !it.clause(&clause) {
                return false;
            }
        }
        true
    }

    /// Traverse the constraint clause ('Solver::
    /// traverse_constraint' in legacy/src/solver.cpp).
    ///
    ///   require (VALID)
    ///   ensure (VALID)
    pub fn traverse_constraint(&self, it: &mut dyn ClauseIterator) -> bool {
        self.trace_api_call("traverse_constraint");
        self.require_valid();
        let internal = self.internal_ref();
        if internal.constraint.is_empty() && !internal.unsat_constraint {
            return true;
        }
        if internal.unsat {
            return it.clause(&[]);
        }
        let mut satisfied = false;
        let mut eclause: Vec<i32> = Vec::new();
        for &ilit in &internal.constraint {
            let tmp = internal.fixed(ilit);
            if tmp > 0 {
                satisfied = true;
                break;
            }
            if tmp < 0 {
                continue;
            }
            eclause.push(internal.externalize(ilit));
        }
        if !satisfied && !it.clause(&eclause) {
            return false;
        }
        true
    }

    /// Traverse extension-stack witnesses backward, including the
    /// non-frozen units first ('Solver::
    /// traverse_witnesses_backward' in legacy/src/solver.cpp).
    ///
    ///   require (VALID)
    ///   ensure (VALID)
    pub fn traverse_witnesses_backward(
        &self,
        it: &mut dyn WitnessIterator,
    ) -> bool {
        self.trace_api_call("traverse_witnesses_backward");
        self.require_valid();
        if !solver_traverse_non_frozen_units(self.internal_ref(), it) {
            return false;
        }
        // SAFETY: as in `val`: upstream non-`const` member behind the
        // `&self` API; the shared borrow above has ended.
        unsafe { &mut *self.internal_ptr() }.traverse_witnesses_backward(it)
    }

    /// Traverse extension-stack witnesses forward, including the
    /// non-frozen units last ('Solver::
    /// traverse_witnesses_forward' in legacy/src/solver.cpp).
    ///
    ///   require (VALID)
    ///   ensure (VALID)
    pub fn traverse_witnesses_forward(
        &self,
        it: &mut dyn WitnessIterator,
    ) -> bool {
        self.trace_api_call("traverse_witnesses_forward");
        self.require_valid();
        // SAFETY: as in `val`: upstream non-`const` member behind the
        // `&self` API; no shared borrow of `*self.internal` is live.
        if !unsafe { &mut *self.internal_ptr() }.traverse_witnesses_forward(it) {
            return false;
        }
        solver_traverse_non_frozen_units(self.internal_ref(), it)
    }

    /// Print the internal CNF to stdout ('Solver::dump_cnf' /
    /// 'Internal::dump' in legacy/src/solver.cpp/internal.cpp).
    pub fn dump_cnf(&self) {
        self.trace_api_call("dump");
        assert!(
            self.state != State::Initializing && self.state != State::Deleting,
            "solver not initialized"
        );
        let internal = self.internal_ref();
        let mut out = String::new();
        let mut m = internal.assumptions.len() as i64;
        let mut fixed_units: Vec<i32> = Vec::new();
        for idx in 1..=internal.max_var {
            let tmp = internal.fixed(idx);
            if tmp != 0 {
                m += 1;
                fixed_units.push(if tmp < 0 { -idx } else { idx });
            }
        }
        let mut clause_lines: Vec<String> = Vec::new();
        for c in internal.clauses.clone() {
            let clause = unsafe { &*c };
            if clause.garbage() {
                continue;
            }
            m += 1;
            let mut line = String::new();
            for lit in clause.lits() {
                line.push_str(&format!("{} ", lit));
            }
            line.push_str("0\n");
            clause_lines.push(line);
        }
        out.push_str(&format!("p cnf {} {}\n", internal.max_var, m));
        for u in fixed_units {
            out.push_str(&format!("{} 0\n", u));
        }
        for l in clause_lines {
            out.push_str(&l);
        }
        for a in &internal.assumptions {
            out.push_str(&format!("{} 0\n", a));
        }
        print!("{}", out);
        let _ = std::io::stdout().flush();
    }

    /// Whether the external literal is a witness on the extension
    /// stack ('Solver::is_witness' in legacy/src/solver.cpp).
    ///
    ///   require (VALID || SOLVING)
    ///   ensure (VALID || SOLVING)
    pub fn is_witness(&self, elit: i32) -> bool {
        self.trace_api_call(&format!("is_witness {}", elit));
        self.require_valid_or_solving();
        self.require_valid_lit(elit);
        let internal = self.internal_ref();
        let eidx = elit.unsigned_abs() as i32;
        eidx <= internal.ext_max_var
            && (solver_marked_ext(&internal.witness, elit)
                || solver_marked_ext(&internal.witness, -elit))
    }

    fn read_dimacs_impl(
        &mut self,
        path: &str,
        vars: &mut i32,
        strict: i32,
        mut incremental_out: Option<(&mut bool, &mut Vec<i32>)>,
    ) -> Option<String> {
        self.require_valid();
        debug_assert!(
            self.state == State::Configuring,
            "can only read DIMACS file right after initialization"
        );
        let data = match solver_read_input_bytes(
            path,
            &format!("failed to read DIMACS file '{}'", path),
        ) {
            Ok(d) => d,
            Err(e) => return Some(e),
        };
        let want_incremental = incremental_out.is_some();
        if let Some((inc, _)) = incremental_out.as_mut() {
            **inc = false;
        }
        let mut parser = SolverDimacsParser {
            solver: self,
            input: SolverInput::new(data, path),
            want_incremental,
        };
        match parser.parse(strict) {
            Ok((v, incremental, cubes)) => {
                *vars = v;
                if let Some((inc, out)) = incremental_out {
                    *inc = incremental;
                    out.extend(cubes);
                }
                None
            }
            Err(e) => Some(e),
        }
    }

    /// Read a DIMACS file, adding its clauses through 'add'
    /// ('Solver::read_dimacs (const char *, int &, int)' in
    /// legacy/src/solver.cpp).  Returns 'None' on success and the
    /// error message otherwise; '*vars' receives the declared
    /// (or, when forced, the actual) maximum variable.
    ///
    ///   require (CONFIGURING)
    ///   ensure (VALID)
    pub fn read_dimacs(
        &mut self,
        path: &str,
        vars: &mut i32,
        strict: i32,
    ) -> Option<String> {
        self.read_dimacs_impl(path, vars, strict, None)
    }

    /// As 'read_dimacs', but also parse 'p inccnf' files: returns
    /// the cubes (each terminated by zero) and whether the input
    /// was incremental ('Solver::read_dimacs' with 'incremental'
    /// and 'cubes' out-parameters in legacy/src/solver.cpp).
    pub fn read_dimacs_incremental(
        &mut self,
        path: &str,
        vars: &mut i32,
        strict: i32,
        incremental: &mut bool,
        cubes: &mut Vec<i32>,
    ) -> Option<String> {
        self.read_dimacs_impl(path, vars, strict, Some((incremental, cubes)))
    }

    /// Write the current irredundant clauses (restoring weakened
    /// clauses first) in DIMACS format ('Solver::write_dimacs' in
    /// legacy/src/solver.cpp).  Returns 'None' on success and the
    /// error message otherwise.
    ///
    ///   require (READY)
    ///   ensure (VALID)
    pub fn write_dimacs(&mut self, path: &str, min_max_var: i32) -> Option<String> {
        self.trace_api_call(&format!("write_dimacs {} {}", path, min_max_var));
        self.require_ready();
        let start = crate::resources::absolute_process_time();
        solver_restore_clauses_if_needed(self);
        // Upstream traverses twice (a 'ClauseCounter', then the
        // 'ClauseWriter'); both traversals trace on 'this'.
        self.trace_api_call("traverse_clauses");
        let clauses = solver_collect_clauses(self.internal_ref());
        let mut counter_vars: i32 = 0;
        for clause in &clauses {
            for &lit in clause {
                counter_vars = counter_vars.max(lit.unsigned_abs() as i32);
            }
        }
        self.trace_api_call("traverse_clauses");
        let actual_max_vars = min_max_var.max(counter_vars);
        solver_parser_message(
            self,
            &format!(
                "writing 'p cnf {} {}' header",
                actual_max_vars,
                clauses.len()
            ),
        );
        let mut text = format!("p cnf {} {}\n", actual_max_vars, clauses.len());
        for clause in &clauses {
            for &lit in clause {
                text.push_str(&format!("{} ", lit));
            }
            text.push_str("0\n");
        }
        match std::fs::write(path, &text) {
            Ok(()) => {
                let elapsed = crate::resources::absolute_process_time() - start;
                let what = if self.internal_ref().opts.realtime != 0 {
                    "real"
                } else {
                    "process"
                };
                solver_parser_message(
                    self,
                    &format!(
                        "wrote {} clauses in {:.2} seconds {} time",
                        clauses.len(),
                        elapsed,
                        what
                    ),
                );
                None
            }
            Err(_) => Some(format!(
                "failed to open DIMACS file '{}' for writing",
                path
            )),
        }
    }

    /// Write the extension stack (backward witness traversal) to
    /// 'path' ('Solver::write_extension' in
    /// legacy/src/solver.cpp).  Returns 'None' on success and the
    /// error message otherwise.
    ///
    ///   require (VALID)
    ///   ensure (VALID)
    pub fn write_extension(&mut self, path: &str) -> Option<String> {
        self.trace_api_call(&format!("write_extension {}", path));
        self.require_valid();
        let start = crate::resources::absolute_process_time();
        self.trace_api_call("traverse_witnesses_backward");
        let mut writer = SolverExtensionWriter {
            text: String::new(),
            witnesses: 0,
        };
        if !solver_traverse_non_frozen_units(self.internal_ref(), &mut writer) {
            return Some(format!("writing to DIMACS file '{}' failed", path));
        }
        if !self
            .internal_mut()
            .traverse_witnesses_backward(&mut writer)
        {
            return Some(format!("writing to DIMACS file '{}' failed", path));
        }
        match std::fs::write(path, &writer.text) {
            Ok(()) => {
                let elapsed = crate::resources::absolute_process_time() - start;
                let what = if self.internal_ref().opts.realtime != 0 {
                    "real"
                } else {
                    "process"
                };
                solver_parser_message(
                    self,
                    &format!(
                        "wrote {} witnesses in {:.2} seconds {} time",
                        writer.witnesses,
                        elapsed,
                        what
                    ),
                );
                None
            }
            Err(_) => Some(format!(
                "failed to open extension file '{}' for writing",
                path
            )),
        }
    }

    /// Read a solution in competition format, store it in
    /// 'Internal::solution' and validate it ('Solver::
    /// read_solution' + 'Parser::parse_solution_non_profiled' +
    /// 'External::check_assignment (&External::sol)' in
    /// legacy/src/solver.cpp/parse.cpp/external.cpp).  Returns
    /// 'None' on success and the error message otherwise
    /// (upstream aborts on a validation failure; see the header
    /// comment for the validated clause set).
    ///
    ///   require (VALID)
    ///   ensure (VALID)
    pub fn read_solution(&mut self, path: &str) -> Option<String> {
        self.trace_api_call(&format!("read_solution {}", path));
        self.require_valid();
        let ext_max_var = self.internal_ref().ext_max_var;
        let data = match solver_read_input_bytes(
            path,
            &format!("failed to read solution file '{}'", path),
        ) {
            Ok(d) => d,
            Err(e) => return Some(e),
        };
        let mut input = SolverInput::new(data, path);
        let mut solution: Vec<i8> = vec![0; (ext_max_var.max(0) as usize) + 1];
        let mut vars = ext_max_var;
        let mut ch: i32;

        loop {
            if self.internal_mut().terminated_asynchronously() {
                return Some("parsing solution interrupted by signal".to_string());
            }
            ch = input.get();
            if ch == -1 {
                return Some(input.perr("missing 's' line".to_string()));
            } else if ch == 'c' as i32 {
                loop {
                    ch = input.get();
                    if ch == '\n' as i32 {
                        break;
                    }
                    if ch == -1 {
                        return Some(input
                            .perr("unexpected end-of-file in comment".to_string()));
                    }
                }
            } else if ch == 's' as i32 {
                break;
            } else {
                return Some(input.perr("expected 'c' or 's'".to_string()));
            }
        }
        if let Err(e) = input.parse_string(" SATISFIABLE", 's') {
            return Some(e);
        }
        ch = input.get();
        if ch == '\r' as i32 {
            ch = input.get();
        }
        if ch != '\n' as i32 {
            return Some(input
                .perr("expected new-line after 's SATISFIABLE'".to_string()));
        }
        let mut count: i32 = 0;
        'lines: loop {
            ch = input.get();
            if ch != 'v' as i32 {
                return Some(input.perr("expected 'v' at start-of-line".to_string()));
            }
            if input.get() != ' ' as i32 {
                return Some(input.perr(format!(
                    "expected ' ' after 'v', got '{}' instead",
                    solver_ch_as_char(ch)
                )));
            }
            let mut lit: i32;
            ch = input.get();
            loop {
                if ch == ' ' as i32 || ch == '\t' as i32 {
                    ch = input.get();
                    continue;
                }
                // 'parse.cpp' passes 'strict == false' (FORCED)
                // here, so 'vars' may grow; grow the solution
                // table with it instead of overflowing it as in C++.
                match input.parse_lit(&mut ch, &mut vars, SOLVER_FORCED) {
                    Ok(v) => lit = v,
                    Err(e) => return Some(e),
                }
                if (lit.unsigned_abs() as usize) >= solution.len() {
                    solution.resize(lit.unsigned_abs() as usize + 1, 0);
                }
                if ch == 'c' as i32 {
                    return Some(input.perr("unexpected comment".to_string()));
                }
                if lit == 0 {
                    break;
                }
                let idx = lit.unsigned_abs() as usize;
                if solution[idx] != 0 {
                    return Some(input
                        .perr(format!("variable {} occurs twice", lit.unsigned_abs())));
                }
                solution[idx] = if lit > 0 { 1 } else { -1 };
                count += 1;
                if ch == '\r' as i32 {
                    ch = input.get();
                }
                if ch == '\n' as i32 {
                    break;
                }
                if ch == -1 {
                    return Some(
                        input.perr("expected 'v' at start-of-line".to_string())
                    );
                }
            }
            if lit == 0 {
                break 'lines;
            }
        }
        solver_parser_message(
            self,
            &format!(
                "parsed {} values {:.2}%",
                count,
                crate::util::percent(count as f64, ext_max_var as f64)
            ),
        );

        {
            let internal = self.internal_mut();
            internal.solution = solution;
            internal.solution_size = ext_max_var;
        }

        // 'External::check_assignment (&External::sol)': every
        // variable assigned, and every clause satisfied.  The
        // saved original clause list is not kept in this port
        // (see the header comment), so the current irredundant
        // clauses (after restoring weakened ones) are checked.
        solver_restore_clauses_if_needed(self);
        {
            let internal = self.internal_ref();
            for idx in 1..=ext_max_var {
                if internal.sol(idx) == 0 {
                    return Some(format!("unassigned variable: {}", idx));
                }
            }
        }
        for clause in solver_collect_clauses(self.internal_ref()) {
            let internal = self.internal_ref();
            let satisfied = clause.iter().any(|&lit| internal.sol(lit) == lit);
            if !satisfied {
                let mut text = String::from("unsatisfied clause:\n");
                for lit in &clause {
                    text.push_str(&format!("{} ", lit));
                }
                text.push('0');
                return Some(text);
            }
        }
        None
    }
}

/// Call 'Internal::print_tier_usage_statistics' through a helper so
/// that 'Solver::solver_print_statistics' does not hold a reference
/// into 'Internal' while calling it.
fn internal_print_tier_usage(solver: &mut Solver) {
    solver.internal_mut().print_tier_usage_statistics();
}

impl Drop for Solver {
    fn drop(&mut self) {
        // 'TRACE (reset, "reset")' in 'Solver::~Solver' (C++),
        // while the trace file is still open.
        self.trace_api_call("reset");
        self.state = State::Deleting;
        if self.internal.is_null() {
            if self.trace_via_env {
                self.trace_via_env = false;
                TRACING_API_VIA_ENV.store(false, Ordering::SeqCst);
            }
            *self.trace_api_file.get_mut() = None;
            return;
        }
        let ptr = self.internal;
        self.internal = std::ptr::null_mut();
        unsafe {
            let internal = &mut *ptr;
            // As in 'Internal::~Internal' in C++: delete all clauses.
            // Clauses copied by the arena garbage collector live in
            // arena memory: there is nothing to drop (literals are
            // inline) and the arena buffer itself is freed below via
            // 'Internal' drop; never free such a slot directly.
            // Heap clauses are freed with their recorded 'cap' layout.
            for c in internal.clauses.drain(..) {
                if !c.is_null()
                    && !internal
                        .arena
                        .contains(c as *const std::ffi::c_void)
                {
                    crate::clause::Clause::free_alloc(c);
                }
            }
            // The lazily allocated fake binary clause used by
            // 'try_to_subsume_clause' (see 'dummy_binary_clause' in
            // 'subsume.rs') is a standalone heap allocation that is not
            // part of 'internal.clauses', so free it here as well.
            if !internal.dummy_binary.is_null() {
                let dummy = internal.dummy_binary;
                internal.dummy_binary = std::ptr::null_mut();
                if !internal
                    .arena
                    .contains(dummy as *const std::ffi::c_void)
                {
                    crate::clause::Clause::free_alloc(dummy);
                }
            }
            if internal.external != 0 {
                drop(Box::from_raw(
                    internal.external as *mut crate::extend::ExtendState,
                ));
                internal.external = 0;
            }
            // Drop the proof object.  'Proof' is the single owner of the
            // file tracers opened by 'trace_proof': its Drop closes any
            // still-open proof file and frees the tracer boxes.  Only the
            // non-owned tracer boxes connected through the raw legacy API
            // (the online checker carriers) are freed here, exactly once.
            if internal.proof != 0 {
                let proof_ptr = internal.proof as *mut crate::proof::Proof;
                internal.proof = 0;
                for key in (*proof_ptr).take_tracers() {
                    if !key.is_null() {
                        // SAFETY: the key was transferred to the proof by
                        // 'connect' and is not owned by anything else.
                        drop(key.into_box());
                    }
                }
                internal.file_tracers.clear();
                drop(Box::from_raw(proof_ptr));
            }
            // The online proof checkers are owned by
            // 'Internal::stat_tracers' and dropped together with 'ptr'
            // below (their Drop removes the carrier temp files).
        }
        unsafe {
            drop(Box::from_raw(ptr));
        }
        // Close the API-trace file (and release the
        // environment-variable guard if this instance owned it), as
        // in 'Solver::~Solver' in C++.
        if self.trace_via_env {
            self.trace_via_env = false;
            TRACING_API_VIA_ENV.store(false, Ordering::SeqCst);
        }
        self.close_trace_api_file = false;
        *self.trace_api_file.get_mut() = None;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_version_and_signature() {
        assert_eq!(Solver::version(), "3.1.0");
        assert_eq!(Solver::signature(), "cadical-3.1.0");
    }

    #[test]
    fn test_empty_formula_is_sat() {
        let mut solver = Solver::new();
        assert_eq!(solver.solve(), 10);
        assert_eq!(solver.state(), State::Satisfied);
        assert_eq!(solver.status(), 10);
    }

    #[test]
    fn test_add_solve_sat_and_val() {
        let mut solver = Solver::new();
        // (-1 2), (1 2), (-1 -2): only 1=false, 2=true satisfies this.
        solver.clause(&[-1, 2]);
        solver.clause(&[1, 2]);
        solver.clause(&[-1, -2]);
        assert_eq!(solver.vars(), 2);
        assert_eq!(solver.solve(), 10);
        assert_eq!(solver.state(), State::Satisfied);
        assert_eq!(solver.val(1, true), -1);
        assert_eq!(solver.val(2, true), 2);
        assert_eq!(solver.val(-1, true), -1);
        // IPASIR semantics: 'val' returns the literal that is true
        // under the assignment, i.e. 'val (-2) == 2' here.
        assert_eq!(solver.val(-2, true), 2);
        assert!(!solver.inconsistent());
        assert!(solver.get_statistic_value("conflicts") >= 0);
        assert_eq!(solver.get_statistic_value("nosuchstat"), -1);
    }

    #[test]
    fn test_unit_clauses() {
        let mut solver = Solver::new();
        solver.add(1);
        assert_eq!(solver.state(), State::Adding);
        solver.add(0);
        assert_eq!(solver.state(), State::Steady);
        solver.clause(&[-1, 2]);
        assert_eq!(solver.solve(), 10);
        assert_eq!(solver.val(1, true), 1);
        assert_eq!(solver.val(2, true), 2);
        assert_eq!(solver.fixed(1), 1);
        assert_eq!(solver.fixed(-2), -1);
    }

    #[test]
    fn test_solve_unsat_without_assumptions() {
        let mut solver = Solver::new();
        solver.clause(&[1, 2]);
        solver.clause(&[-1, 2]);
        solver.clause(&[1, -2]);
        solver.clause(&[-1, -2]);
        assert_eq!(solver.solve(), 20);
        assert_eq!(solver.state(), State::Unsatisfied);
        assert_eq!(solver.status(), 20);
        assert!(solver.inconsistent());
    }

    #[test]
    fn test_assumptions_and_failed() {
        let mut solver = Solver::new();
        solver.clause(&[-1, 2]);
        solver.clause(&[1, 2]);
        solver.clause(&[-1, -2]);
        solver.assume(1);
        assert_eq!(solver.solve(), 20);
        assert_eq!(solver.state(), State::Unsatisfied);
        // Variable 1 was assumed true, which is the (only) reason.
        assert!(solver.failed(1));
        assert!(!solver.failed(-1));
        // Variable 2 was not assumed, so it cannot be in the core.
        assert!(!solver.failed(2));
        // A fresh attempt with the opposite assumption works.
        solver.assume(-1);
        assert_eq!(solver.solve(), 10);
        assert_eq!(solver.val(1, true), -1);
        assert_eq!(solver.val(2, true), 2);
    }

    #[test]
    fn test_declare_variables() {
        let mut solver = Solver::new();
        solver.resize(5);
        assert_eq!(solver.vars(), 5);
        assert_eq!(solver.declare_more_variables(2), 7);
        assert_eq!(solver.vars(), 7);
        assert_eq!(solver.declare_one_more_variable(), 8);
        assert_eq!(solver.vars(), 8);
        solver.clause(&[8]);
        assert_eq!(solver.solve(), 10);
        assert_eq!(solver.val(8, true), 8);
        // Declared but unused variables take their default value.
        assert_eq!(solver.val(3, true), -3);
    }

    #[test]
    fn test_deferred_activation_before_after_solve() {
        // Variables used in clauses are only *declared* (queued in
        // 'imports') until 'solve' is entered; activation happens at
        // 'solve'/'propagate'/'decide' entry, as upstream.
        let mut solver = Solver::new();
        solver.clause(&[1, 2]);
        solver.clause(&[-1, 2]);
        assert_eq!(solver.vars(), 2);
        let internal = solver.internal_ref();
        assert_eq!(internal.imports, vec![1, 2]);
        assert!(internal.flags(1).declared());
        assert!(internal.flags(2).declared());
        assert_eq!(internal.stats.vars_declared, 2);
        assert_eq!(internal.stats.vars_active, 0);
        assert_eq!(internal.stats.vars, 0);
        assert_eq!(solver.active(), 0);

        assert_eq!(solver.solve(), 10);
        let internal = solver.internal_ref();
        assert!(internal.imports.is_empty());
        assert_eq!(internal.stats.vars_declared, 0);
        assert_eq!(internal.stats.vars_active, 2);
        assert_eq!(internal.stats.vars, 2);
        assert!(internal.flags(1).active() || internal.flags(2).active());
        assert_eq!(solver.val(2, true), 2);
    }

    #[test]
    fn test_deferred_activation_at_propagate_entry() {
        // 'propagate' (via 'propagate_assumptions') activates newly
        // imported variables at entry, before propagating.
        let mut solver = Solver::new();
        solver.clause(&[1, 2]);
        solver.clause(&[-1, 2]);
        assert_eq!(solver.internal_ref().imports, vec![1, 2]);
        assert_eq!(solver.active(), 0);

        assert_eq!(solver.propagate(), 0);
        let internal = solver.internal_ref();
        assert!(internal.imports.is_empty());
        assert_eq!(internal.stats.vars_declared, 0);
        assert_eq!(internal.stats.vars_active, 2);
        assert_eq!(internal.stats.vars, 2);

        assert_eq!(solver.solve(), 10);
        assert_eq!(solver.val(2, true), 2);
    }

    #[test]
    fn test_deferred_activation_at_propagate_and_unit_fixed() {
        // A unit clause assigns its (still declared) variable fixed
        // before activation; the root-level propagation triggered by
        // the unit assignment then activates (and skips) it.  The
        // second clause loses its falsified literal -1 on addition
        // and becomes the unit [2], so both variables are already
        // fixed (and activated/skipped) before 'propagate' is called.
        let mut solver = Solver::new();
        solver.clause(&[1]);
        solver.clause(&[-1, 2]);
        let internal = solver.internal_ref();
        assert!(internal.imports.is_empty());
        assert!(internal.flags(1).fixed());
        assert!(internal.flags(2).fixed());
        assert_eq!(internal.stats.vars_now_fixed, 2);
        assert_eq!(internal.stats.vars_active, 0);
        assert_eq!(internal.stats.vars_declared, 0);
        assert_eq!(internal.stats.vars, 2);

        // 'propagate' (via 'propagate_assumptions') finds both
        // variables already assigned at the root level.
        assert_eq!(solver.propagate(), 10);
        let internal = solver.internal_ref();
        assert!(internal.imports.is_empty());
        assert_eq!(internal.stats.vars_active, 0);
        assert_eq!(internal.stats.vars_now_fixed, 2);
        assert_eq!(internal.stats.vars, 2);

        assert_eq!(solver.solve(), 10);
        assert_eq!(solver.val(1, true), 1);
        assert_eq!(solver.val(2, true), 2);
    }

    #[test]
    fn test_declare_variables_without_clauses() {
        // Declaring variables without adding any clause: they stay
        // 'DECLARED' until solving activates (and assigns) them.
        let mut solver = Solver::new();
        assert_eq!(solver.declare_one_more_variable(), 1);
        assert_eq!(solver.declare_one_more_variable(), 2);
        assert_eq!(solver.declare_more_variables(2), 4);
        assert_eq!(solver.vars(), 4);
        // Only the two explicitly initialized variables were
        // declared; 'declare_more_variables' only reserves.
        assert_eq!(solver.internal_ref().imports.len(), 2);
        assert_eq!(solver.active(), 0);
        solver.clause(&[3, -4]);
        assert_eq!(solver.internal_ref().imports.len(), 4);
        assert_eq!(solver.active(), 0);

        assert_eq!(solver.solve(), 10);
        assert!(solver.internal_ref().imports.is_empty());
        assert_eq!(solver.active(), 4);
        for lit in 1..=4 {
            let value = solver.val(lit, true);
            assert!(value == lit || value == -lit);
        }
        assert!(solver.val(3, true) == 3 || solver.val(-4, true) == -4);
    }

    #[test]
    fn test_incremental_add_after_solve_new_vars() {
        let mut solver = Solver::new();
        solver.clause(&[1, 2]);
        assert_eq!(solver.solve(), 10);
        assert_eq!(solver.active(), 2);

        // New variables introduced after a successful solve are
        // declared but not yet activated.
        solver.clause(&[-1, 3]);
        solver.clause(&[-3, 4]);
        let internal = solver.internal_ref();
        assert_eq!(internal.imports.len(), 2);
        assert_eq!(internal.stats.vars_declared, 2);
        assert_eq!(solver.active(), 2);

        assert_eq!(solver.solve(), 10);
        assert!(solver.internal_ref().imports.is_empty());
        assert_eq!(solver.internal_ref().stats.vars_declared, 0);
        // The model satisfies all clauses, including over the new vars.
        for clause in [[1, 2], [-1, 3], [-3, 4]] {
            assert!(
                clause.iter().any(|&lit| solver.val(lit, true) == lit),
                "model falsifies {:?}",
                clause
            );
        }

        // Incremental units over old and new variables: (1 2) with
        // both literals falsified is unsatisfiable.
        solver.clause(&[-1]);
        solver.clause(&[-2]);
        assert_eq!(solver.solve(), 20);
        assert!(solver.inconsistent());
    }

    #[test]
    fn test_reserve_vars_large_jump() {
        // 'reserve_vars' only allocates the tables; 'declare_variable'
        // on a far-away index accounts for the whole gap as unused.
        let mut solver = Solver::new();
        solver.resize(100_000);
        assert_eq!(solver.vars(), 100_000);
        {
            let internal = solver.internal_mut();
            internal.reserve_vars(100_000);
            assert!(internal.vsize > 100_000);
            assert_eq!(internal.max_var, 0);
            internal.declare_variable(100_000);
            assert_eq!(internal.max_var, 100_000);
            assert_eq!(internal.imports, vec![100_000]);
            assert!(internal.flags(100_000).declared());
            assert_eq!(internal.stats.vars_declared, 1);
            assert_eq!(internal.stats.vars_unused, 99_999);
            assert_eq!(internal.stats.vars_inactive, 100_000);
            assert_eq!(internal.stats.vars_active, 0);

            internal.activating_all_new_imported_literals();
            assert!(internal.imports.is_empty());
            assert!(internal.flags(100_000).active());
            assert_eq!(internal.stats.vars_declared, 0);
            assert_eq!(internal.stats.vars_unused, 99_999);
            assert_eq!(internal.stats.vars_inactive, 99_999);
            assert_eq!(internal.stats.vars_active, 1);
            assert_eq!(internal.stats.vars, 1);
            internal.check_var_stats();
        }
    }

    #[test]
    fn test_options_get_set_configure_limit() {
        assert!(Solver::is_valid_option("elim"));
        assert!(!Solver::is_valid_option("nosuchoption"));
        assert!(Solver::is_preprocessing_option("elim"));
        assert!(Solver::is_valid_long_option("--elim"));
        assert!(Solver::is_valid_long_option("--no-elim"));
        assert!(!Solver::is_valid_long_option("--nosuchoption"));
        assert!(Solver::is_valid_configuration("plain"));
        assert!(!Solver::is_valid_configuration("nosuch"));

        let mut solver = Solver::new();
        assert_eq!(solver.get("elim"), 1);
        assert_eq!(solver.get("nosuchoption"), 0);
        assert!(solver.set("elim", 0));
        assert_eq!(solver.get("elim"), 0);
        assert!(!solver.set("nosuchoption", 1));
        assert!(solver.set_long_option("--elim=1"));
        assert_eq!(solver.get("elim"), 1);
        assert!(!solver.set_long_option("elim"));
        assert!(solver.configure("sat"));
        assert!(solver.limit("conflicts", 100));
        assert!(!solver.limit("nosuchlimit", 1));
        assert!(Solver::is_valid_limit("conflicts"));
        assert!(!Solver::is_valid_limit("nosuchlimit"));
        solver.optimize(1);
        solver.prefix("c solver-test ");
        // Reporting calls must not panic.
        solver.statistics();
        solver.resources();
        solver.options();
        Solver::usage();
        Solver::configurations();
        Solver::build();
    }

    #[test]
    fn test_simplify_unsat_and_propagate_unknown() {
        let mut solver = Solver::new();
        // Keep 'inprobing' off here to isolate 'simplify' to
        // elimination (inprobe would also run).
        assert!(solver.set("inprobing", 0));
        solver.clause(&[1, 2]);
        solver.clause(&[-1, 2]);
        solver.clause(&[1, -2]);
        solver.clause(&[-1, -2]);
        assert_eq!(solver.simplify(2), 20);
        assert_eq!(solver.state(), State::Unsatisfied);
        assert!(solver.inconsistent());

        let mut solver = Solver::new();
        solver.clause(&[1, 2]);
        solver.clause(&[-1, 2]);
        // No unit propagation at the root level: unknown, no implicates.
        assert_eq!(solver.propagate(), 0);
        assert_eq!(solver.state(), State::Inconclusive);
        let mut implied: Vec<i32> = Vec::new();
        solver.implied(&mut implied);
        assert!(implied.is_empty());
        assert_eq!(solver.solve(), 10);
        assert_eq!(solver.val(2, true), 2);
    }

    #[test]
    fn test_constrain_freeze_phase() {
        let mut solver = Solver::new();
        solver.phase(1);
        solver.clause(&[1, 2]);
        solver.clause(&[-1, 2]);
        solver.clause(&[1, -2]);
        solver.constrain(-1);
        assert_eq!(solver.state(), State::AddingConstraint);
        solver.constrain(-2);
        solver.constrain(0);
        assert_eq!(solver.state(), State::Steady);
        // The constraint (-1 -2) excludes the remaining models.
        assert_eq!(solver.solve(), 20);
        assert!(solver.constraint_failed());

        let mut solver = Solver::new();
        solver.freeze(1);
        assert!(solver.frozen(1));
        assert!(solver.frozen(-1));
        solver.melt(1);
        assert!(!solver.frozen(1));
        solver.clause(&[1, 2]);
        assert_eq!(solver.solve(), 10);
        assert_eq!(solver.val(1, true), 1);
    }

    #[test]
    fn test_external_frozen_separate_from_internal_assume() {
        // Upstream 'External::frozen' consults only the external
        // counter: an internal freeze from 'assume' must not be
        // visible through the API (fuzzapi finding F1).
        let mut solver = Solver::new();
        solver.assume(5);
        assert!(!solver.frozen(5), "assume-only freeze leaked into API");
        // ... although the variable is internally frozen.
        let ilit = solver.internal_ref().e2i[5];
        assert!(ilit != 0);
        assert!(solver.internal_ref().frozen(ilit));

        // API freeze/melt now drives the external counter only.
        solver.freeze(5);
        assert!(solver.frozen(5));
        assert!(solver.frozen(-5));
        solver.melt(5);
        assert!(!solver.frozen(5), "balanced freeze/melt must melt");
        // The internal assume freeze is untouched by all of this.
        assert!(solver.internal_ref().frozen(ilit));
        assert_eq!(solver.internal_ref().ext_frozentab[5], 0);
    }

    #[test]
    fn test_external_frozen_separate_from_internal_constrain() {
        // Finishing a 'constrain' freezes its literals internally
        // only (fuzzapi finding F1, seed 770 repro).
        let mut solver = Solver::new();
        solver.constrain(-4);
        solver.constrain(0);
        assert!(!solver.frozen(4), "constrain-only freeze leaked into API");
        assert!(!solver.frozen(-4));
        let ilit = solver.internal_ref().e2i[4];
        assert!(ilit != 0);
        assert!(solver.internal_ref().frozen(ilit));

        // API freeze + balanced melt leaves the API unfrozen while
        // the internal constrain freeze remains (fuzzapi repro
        // 'freeze 8; constrain 8; constrain 0; melt 8; frozen 8').
        solver.freeze(4);
        assert!(solver.frozen(4));
        solver.melt(4);
        assert!(!solver.frozen(4));
        assert!(solver.internal_ref().frozen(ilit));
    }

    #[test]
    fn test_melt_without_external_freeze_after_assume_panics() {
        // Upstream 'Solver::melt' REQUIREs an externally frozen
        // literal and aborts otherwise (fuzzapi finding F1); the
        // Rust port panics at the same contract check, and the
        // internal assume freeze must not be disturbed.
        let mut solver = Solver::new();
        solver.assume(5);
        let ilit = solver.internal_ref().e2i[5];
        assert!(ilit != 0);
        assert!(solver.internal_ref().frozen(ilit));
        let internal_count = solver.internal_ref().frozentab[ilit as usize];
        assert!(internal_count > 0);

        let melted = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            solver.melt(5);
        }));
        assert!(melted.is_err(), "melt after assume-only freeze must abort");

        // Internal freeze undisturbed, external counter still zero.
        assert!(solver.internal_ref().frozen(ilit));
        assert_eq!(
            solver.internal_ref().frozentab[ilit as usize],
            internal_count
        );
        assert!(!solver.frozen(5));
        // The solver is still usable and the assumption still holds.
        assert_eq!(solver.solve(), 10);
        assert_eq!(solver.val(5, true), 5);
    }

    #[test]
    fn test_copy() {
        let mut solver = Solver::new();
        solver.clause(&[-1, 2]);
        solver.clause(&[1, 2]);
        solver.clause(&[-1, -2]);
        assert_eq!(solver.solve(), 10);

        let mut other = Solver::new();
        solver.copy(&mut other);
        assert_eq!(other.vars(), 2);
        assert_eq!(other.solve(), 10);
        // The model of the copy satisfies every original clause.
        for clause in [[-1, 2], [1, 2], [-1, -2]] {
            assert!(clause.iter().any(|&lit| other.val(lit, true) == lit));
        }
    }

    #[test]
    fn test_sparse_and_out_of_order_variables() {
        // Variables used out of order and with gaps: the external to
        // internal mapping is not the identity here.
        let mut solver = Solver::new();
        solver.clause(&[5, -3]);
        solver.clause(&[-5, 3]);
        solver.clause(&[5, 3]);
        assert_eq!(solver.vars(), 5);
        assert_eq!(solver.solve(), 10);
        // (5 -3), (-5 3), (5 3) force 5 and 3 true under the model.
        assert_eq!(solver.val(5, true), 5);
        assert_eq!(solver.val(3, true), 3);
        // Declared by the gap (reserve) but never used internally.
        assert_eq!(solver.val(4, true), -4);
        assert_eq!(solver.fixed(4), 0);
    }

    #[test]
    fn test_incremental_clause_addition() {
        let mut solver = Solver::new();
        solver.clause(&[1, 2]);
        assert_eq!(solver.solve(), 10);
        // Adding clauses after a satisfying call destroys the model
        // state and the next solve sees the extended formula.
        solver.clause(&[-1, 2]);
        solver.clause(&[1, -2]);
        solver.clause(&[-1, -2]);
        assert_eq!(solver.state(), State::Steady);
        assert_eq!(solver.solve(), 20);
        assert!(solver.inconsistent());
    }

    #[test]
    fn test_random_formulas_against_brute_force() {
        // Deterministic mini random 3-SAT instances, checked against
        // exhaustive enumeration (including model validation).
        let mut rng: u64 = 0x9e3779b97f4a7c15;
        let mut next = move || {
            rng = rng
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (rng >> 33) as u32
        };
        for _trial in 0..24 {
            let nvars = 7i32;
            let nclauses = 25;
            let mut clauses: Vec<Vec<i32>> = Vec::new();
            for _ in 0..nclauses {
                let mut clause: Vec<i32> = Vec::new();
                for _ in 0..3 {
                    let var = 1 + (next() % nvars as u32) as i32;
                    let lit = if next() % 2 == 0 { var } else { -var };
                    if !clause.contains(&lit) && !clause.contains(&-lit) {
                        clause.push(lit);
                    }
                }
                if !clause.is_empty() {
                    clauses.push(clause);
                }
            }
            // Brute force satisfiability.
            let mut brute_sat = false;
            for mask in 0..(1u32 << nvars) {
                let value = |lit: i32| {
                    let bit = (mask >> (lit.unsigned_abs() - 1)) & 1 == 1;
                    if lit > 0 {
                        bit
                    } else {
                        !bit
                    }
                };
                if clauses.iter().all(|c| c.iter().any(|&l| value(l))) {
                    brute_sat = true;
                    break;
                }
            }
            let mut solver = Solver::new();
            for clause in &clauses {
                solver.clause(clause);
            }
            let res = solver.solve();
            if brute_sat {
                assert_eq!(res, 10, "clauses: {:?}", clauses);
                // Validate the returned model on every clause.
                for clause in &clauses {
                    assert!(
                        clause.iter().any(|&lit| solver.val(lit, true) == lit),
                        "model falsifies clause {:?}",
                        clause
                    );
                }
            } else {
                assert_eq!(res, 20, "clauses: {:?}", clauses);
            }
        }
    }

    #[test]
    fn test_pigeonhole_unsat() {
        // 5 pigeons, 4 holes: x(p,h) = 4*p + h + 1.
        let mut solver = Solver::new();
        let npigeons = 5i32;
        let nholes = 4i32;
        let var = |p: i32, h: i32| p * nholes + h + 1;
        for p in 0..npigeons {
            let clause: Vec<i32> = (0..nholes).map(|h| var(p, h)).collect();
            solver.clause(&clause);
        }
        for h in 0..nholes {
            for p in 0..npigeons {
                for q in (p + 1)..npigeons {
                    solver.clause(&[-var(p, h), -var(q, h)]);
                }
            }
        }
        assert_eq!(solver.solve(), 20);
        assert_eq!(solver.state(), State::Unsatisfied);
    }

    #[test]
    fn test_pigeonhole_drop_after_arena_gc() {
        // Regression test: solving ph6 (here nm 6 pigeons, 5 holes is
        // too slow in a unit test, so 7 pigeons / 6 holes with a
        // conflict budget removed) used to abort in 'Solver::drop'
        // with "free(): invalid pointer": the arena garbage
        // collector copies live clauses into arena memory, but the
        // drop code 'Box::from_raw'ed every clause pointer.  Force
        // arenas by reducing with a small clause limit, then drop.
        let mut solver = Solver::new();
        assert!(solver.set("reduce", 1));
        let npigeons = 8i32;
        let nholes = 7i32;
        let var = |p: i32, h: i32| p * nholes + h + 1;
        for p in 0..npigeons {
            let clause: Vec<i32> = (0..nholes).map(|h| var(p, h)).collect();
            solver.clause(&clause);
        }
        for h in 0..nholes {
            for p in 0..npigeons {
                for q in (p + 1)..npigeons {
                    solver.clause(&[-var(p, h), -var(q, h)]);
                }
            }
        }
        assert_eq!(solver.solve(), 20);
        // Dropping here previously aborted the process.
        drop(solver);
    }

    #[test]
    fn test_propagate_conflict_keeps_remaining_watches() {
        // Regression test (mobical-shrunk reg0048): the second solve
        // must be UNSAT.  Previously, a conflict break in
        // 'propagate' truncated the rest of the current watch list
        // (the Rust port had moved 'ws.truncate(j)' outside the
        // 'if j != i' guard, unlike legacy 'propagate.cpp'), losing
        // watches; a later lucky assignment then falsified clause
        // [4, -1, 2] without propagation noticing.  The formula
        // below has the unique model [-1, -2, 3, -4, 5, -6], and
        // adding the unit [6] makes it unsatisfiable (both checked
        // against brute force).
        let clauses: Vec<Vec<i32>> = vec![
            vec![1, 4, -2],
            vec![4, -1, 2],
            vec![3, -1, -2],
            vec![-3, 5],
            vec![-3, 2, -1],
            vec![-5, 1, -3, -6],
            vec![-2, -3],
            vec![3, 2, 1],
            vec![2, -4],
            vec![-4, -2],
        ];
        let mut solver = Solver::new();
        for clause in &clauses {
            solver.clause(clause);
        }
        assert_eq!(solver.solve(), 10);
        let expected = [-1, -2, 3, -4, 5, -6];
        for (i, &lit) in expected.iter().enumerate() {
            assert_eq!(solver.val((i + 1) as i32, true), lit);
        }
        for clause in &clauses {
            assert!(clause.iter().any(|&lit| solver.val(lit, true) == lit));
        }
        solver.clause(&[6]);
        assert_eq!(solver.solve(), 20);
    }

    #[test]
    fn test_elim_extension_assigns_eliminated_variable() {
        // Regression test: bounded variable elimination of variable 1
        // replaces (1 2) and (-1 3) by the resolvent (2 3).  With the
        // forced phases -2 and 3, the resolvent is satisfied, so the
        // internal model need not assign the eliminated variable 1;
        // the extension stack must assign it (to true, to satisfy
        // (1 2) since 2 is false).  Variables 2 and 3 are frozen so
        // that only variable 1 is eliminated.  (Assumptions cannot
        // be used here since they do not survive 'simplify'.)
        let mut solver = Solver::new();
        assert!(solver.set("inprobing", 0));
        assert!(solver.set("lucky", 0));
        assert!(solver.set("walk", 0));
        solver.clause(&[1, 2]);
        solver.clause(&[-1, 3]);
        solver.freeze(2);
        solver.freeze(3);
        solver.phase(-2);
        solver.phase(3);
        // Force the eliminated variable itself to false as well, so
        // that a missing extension flip cannot be masked by the
        // default decision phase assigning it to true.
        solver.phase(-1);
        // Preprocessing (elimination) only.
        assert_eq!(solver.simplify(1), 0);
        assert!(
            solver.internal_ref().stats.vars_all_elim
                + solver.internal_ref().stats.vars_all_elim_fast
                > 0,
            "variable 1 was not eliminated during preprocessing"
        );
        assert_eq!(solver.solve(), 10);
        assert_eq!(solver.val(2, true), -2);
        assert_eq!(solver.val(3, true), 3);
        assert_eq!(solver.val(1, true), 1);
        for clause in [&[1, 2][..], &[-1, 3][..]] {
            assert!(clause.iter().any(|&lit| solver.val(lit, true) == lit));
        }
    }

    #[test]
    fn test_elim_restore_before_incremental_solve() {
        // Regression test for restoring weakened clauses before an
        // incremental solve: after eliminating variable 1 (replacing
        // (1 2), (-1 3) by (2 3)), adding the units (1) and (-3)
        // taints the witness -1, so (-1 3) must be restored before
        // the next solve.  The extended formula is unsatisfiable
        // (1 true and 3 false falsify (-1 3)); without restore the
        // solver would wrongly report SAT from the resolvent.
        let mut solver = Solver::new();
        assert!(solver.set("inprobing", 0));
        solver.clause(&[1, 2]);
        solver.clause(&[-1, 3]);
        assert_eq!(solver.simplify(1), 0);
        assert!(
            solver.internal_ref().stats.vars_all_elim
                + solver.internal_ref().stats.vars_all_elim_fast
                > 0,
            "variable 1 was not eliminated during preprocessing"
        );
        assert_eq!(solver.solve(), 10);
        solver.clause(&[1]);
        solver.clause(&[-3]);
        assert_eq!(solver.solve(), 20);
    }

    // Id-aware LRAT validation for the tests below: original
    // clauses are implicitly numbered 1..=cnf.len() (reserved ids);
    // every derived line must use a fresh id, every chain id must
    // reference an earlier clause, and every derived clause must
    // be RUP/RAT.  With 'chain_restricted' the RUP/RAT check uses
    // only the clauses named in the line's chain (LRAT chain
    // semantics, as used by the restore test); otherwise it uses
    // all clauses known so far (as in the 'clause.rs' LRAT tests),
    // which is what the decompose equivalence chains require.
    // Deletion lines are checked for known ids but do not remove
    // clauses from the known set: restored original clauses are
    // re-added silently (the LRAT tracer ignores original-clause
    // notifications), so a restored clause may be referenced by
    // later chains even if an earlier deletion named it.  If
    // 'expect_chain_id' is set, some chain must reference that id.
    fn lrat_check_ids(
        cnf: &[Vec<i32>],
        text: &str,
        chain_restricted: bool,
        expect_chain_id: Option<i64>,
    ) {
        use std::collections::HashMap;
        let mut clauses: HashMap<i64, Vec<i32>> = HashMap::new();
        for (i, c) in cnf.iter().enumerate() {
            clauses.insert(i as i64 + 1, c.clone());
        }
        let mut derived = 0usize;
        let mut empty = 0usize;
        let mut chain_refs_restored = false;
        for line in text.lines() {
            let line = line.trim();
            if line.is_empty() {
                continue;
            }
            let toks: Vec<&str> = line.split_whitespace().collect();
            if toks.len() > 1 && toks[1] == "d" {
                for t in &toks[2..] {
                    let id: i64 = t.parse().unwrap();
                    if id == 0 {
                        break;
                    }
                    assert!(
                        clauses.contains_key(&id),
                        "LRAT deletion of unknown id {}: {}\nfull proof:\n{}",
                        id,
                        line,
                        text
                    );
                }
                continue;
            }
            if toks[0] == "d" {
                for t in &toks[1..] {
                    let id: i64 = t.parse().unwrap();
                    if id == 0 {
                        break;
                    }
                    assert!(
                        clauses.contains_key(&id),
                        "LRAT deletion of unknown id {}: {}\nfull proof:\n{}",
                        id,
                        line,
                        text
                    );
                }
                continue;
            }
            let nums: Vec<i64> = toks
                .iter()
                .map(|t| t.parse::<i64>().expect("bad LRAT token"))
                .collect();
            let id = nums[0];
            assert!(id > 0, "non-positive LRAT id: {}", line);
            assert!(
                !clauses.contains_key(&id),
                "duplicate LRAT id {} (internal clause id differs \
                 from proof id): {}\nfull proof:\n{}",
                id,
                line,
                text
            );
            let z = nums[1..]
                .iter()
                .position(|&v| v == 0)
                .expect("LRAT line lacks clause terminator")
                + 1;
            let clause: Vec<i32> = nums[1..z].iter().map(|&v| v as i32).collect();
            assert_eq!(nums.last(), Some(&0), "LRAT line lacks final 0: {}", line);
            let chain: &[i64] = if nums.len() > z + 1 {
                &nums[z + 1..nums.len() - 1]
            } else {
                &[]
            };
            for &ch in chain {
                assert!(
                    clauses.contains_key(&ch.abs()),
                    "LRAT chain id {} unknown: {}\nfull proof:\n{}",
                    ch,
                    line,
                    text
                );
                if Some(ch.abs()) == expect_chain_id {
                    chain_refs_restored = true;
                }
            }
            let check_clauses: Vec<Vec<i32>> = if chain_restricted {
                chain
                    .iter()
                    .map(|&ch| clauses[&ch.abs()].clone())
                    .collect()
            } else {
                clauses.values().cloned().collect()
            };
            assert!(
                drat_rup(&check_clauses, &clause) || drat_rat(&check_clauses, &clause),
                "LRAT clause {} {:?} not RUP/RAT w.r.t. {} {:?}\nfull proof:\n{}",
                id,
                clause,
                if chain_restricted { "chain" } else { "known clauses" },
                chain,
                text
            );
            if clause.is_empty() {
                empty += 1;
            }
            clauses.insert(id, clause);
            derived += 1;
        }
        assert!(derived > 1, "LRAT proof not streamed: {:?}", text);
        assert_eq!(empty, 1, "expected exactly one empty clause: {:?}", text);
        if let Some(cid) = expect_chain_id {
            assert!(
                chain_refs_restored,
                "no LRAT chain references clause id {}: {:?}",
                cid,
                text
            );
        }
    }

    #[test]
    fn test_restore_clause_lrat_ids() {
        // Non-shortened restore: after eliminating variable 1, adding
        // (1 4) taints the witness -1 without falsifying any literal
        // of (-1 3), so the clause is restored unchanged.  Upstream
        // 'finish_added_clause_with_id(id, restore=true)' semantics
        // require the new internal clause to carry the restored
        // (original) id 2, matching the proof id; adding the units
        // (1) and (-3) afterwards then derives the empty clause with
        // a chain referencing id 2, and the whole LRAT proof must
        // validate with consistent ids.
        let cnf: Vec<Vec<i32>> = vec![
            vec![1, 2],
            vec![-1, 3],
            vec![1, 4],
            vec![1],
            vec![-3],
        ];
        let path = proof_tmp_path("restore_lrat_ids");
        let _ = std::fs::remove_file(&path);
        let path_str = path.to_str().unwrap().to_string();

        let mut solver = Solver::new();
        assert!(solver.set("inprobing", 0));
        assert!(solver.set("binary", 0));
        assert!(solver.set("lrat", 1));
        assert!(solver.trace_proof(&path_str));
        solver.reserve_ids(cnf.len() as i64);
        solver.clause(&[1, 2]);
        solver.clause(&[-1, 3]);
        assert_eq!(solver.simplify(1), 0);
        assert!(
            solver.internal_ref().stats.vars_all_elim
                + solver.internal_ref().stats.vars_all_elim_fast
                > 0,
            "variable 1 was not eliminated during preprocessing"
        );
        assert_eq!(solver.solve(), 10);
        // Taints the witness -1 of (-1 3) without falsifying it.
        solver.clause(&[1, 4]);
        assert_eq!(solver.solve(), 10);
        // Proof-id assertion: the restored clause (-1 3), if still
        // present as a live clause, must carry its original id 2.
        for &c in solver.internal_ref().clauses.clone().iter() {
            if unsafe { (*c).garbage() } {
                continue;
            }
            let mut literals = unsafe { (*c).lits().to_vec() };
            literals.sort_unstable();
            if literals == vec![-1, 3] {
                assert_eq!(
                    unsafe { (*c).id },
                    2,
                    "restored clause (-1 3) carries wrong internal id"
                );
            }
        }
        solver.clause(&[1]);
        solver.clause(&[-3]);
        assert_eq!(solver.solve(), 20);
        solver.close_proof_trace(false);
        let text = std::fs::read_to_string(&path).unwrap();
        let _ = std::fs::remove_file(&path);
        lrat_check_ids(&cnf, &text, true, Some(2));
    }

    #[test]
    fn test_decompose_frozen_literal_lrat() {
        // Solver-level version of the decompose frozen-literal
        // branch: variable 2 is frozen through the Solver API, the
        // SCC {1,2,3} is decomposed during simplification, and the
        // resulting LRAT proof (including the real gate clauses for
        // the frozen literal and the rewritten clause (1 4)) must
        // validate with consistent ids once the formula is made
        // unsatisfiable by the units (-1) and (-4).
        let cnf: Vec<Vec<i32>> = vec![
            vec![-1, 2],
            vec![-2, 3],
            vec![-3, 1],
            vec![2, 4],
            vec![-1],
            vec![-4],
        ];
        let path = proof_tmp_path("decompose_frozen_lrat");
        let _ = std::fs::remove_file(&path);
        let path_str = path.to_str().unwrap().to_string();

        let mut solver = Solver::new();
        assert!(solver.set("inprobing", 0));
        assert!(solver.set("preprocesslight", 0));
        assert!(solver.set("quiet", 1));
        assert!(solver.set("binary", 0));
        assert!(solver.set("lrat", 1));
        assert!(solver.trace_proof(&path_str));
        solver.reserve_ids(cnf.len() as i64);
        solver.clause(&[-1, 2]);
        solver.clause(&[-2, 3]);
        solver.clause(&[-3, 1]);
        solver.clause(&[2, 4]);
        solver.freeze(2);
        // Activate the imported variables with a first (SAT) solve
        // ('simplify' does not run 'decompose' for this formula:
        // light preprocessing only decomposes after gate extraction
        // or sweeping, and both are off here), then run one
        // decomposition round directly on the internal state.
        assert_eq!(solver.solve(), 10);
        // The SAT solve leaves the internal decision level at the
        // model; 'decompose_round' requires level 0.
        solver.internal_mut().backtrack_without_updating_phases(0);
        assert!(solver.internal_mut().decompose_round());
        assert_eq!(solver.internal_ref().stats.decompositions, 1);
        solver.clause(&[-1]);
        solver.clause(&[-4]);
        assert_eq!(solver.solve(), 20);
        solver.close_proof_trace(false);
        let text = std::fs::read_to_string(&path).unwrap();
        let _ = std::fs::remove_file(&path);
        lrat_check_ids(&cnf, &text, false, None);
    }

    /*------------------------------------------------------------------*/
    // Proof tracing tests.  The DRAT checker below is a small
    // independent RUP/RAT checker (not part of the solver): it
    // starts from the CNF clauses, applies proof additions
    // (a clause must be RUP, or RAT on one of its literals) and
    // deletions ('d' lines), and requires a derived empty clause.

    fn drat_rup(clauses: &[Vec<i32>], clause: &[i32]) -> bool {
        // Assume all literals of 'clause' are false, unit-propagate.
        let mut assign: Vec<i8> = vec![0; 1024];
        let idx = |lit: i32| lit.unsigned_abs() as usize;
        for &lit in clause {
            let i = idx(lit);
            if i >= assign.len() {
                assign.resize(i + 1, 0);
            }
            assign[i] = if lit > 0 { -1 } else { 1 };
        }
        loop {
            let mut changed = false;
            for c in clauses {
                let mut unassigned: Vec<i32> = Vec::new();
                let mut all_false = true;
                for &lit in c {
                    let i = idx(lit);
                    let v = if i < assign.len() { assign[i] } else { 0 };
                    let lit_val = if lit > 0 { v } else { -v };
                    if lit_val > 0 {
                        all_false = false;
                        break;
                    } else if lit_val == 0 {
                        all_false = false;
                        unassigned.push(lit);
                    }
                }
                if all_false {
                    return true; // conflict
                }
                if unassigned.len() == 1 {
                    let lit = unassigned[0];
                    let i = idx(lit);
                    if i >= assign.len() {
                        assign.resize(i + 1, 0);
                    }
                    assign[i] = if lit > 0 { 1 } else { -1 };
                    changed = true;
                }
            }
            if !changed {
                return false;
            }
        }
    }

    fn drat_rat(clauses: &[Vec<i32>], clause: &[i32]) -> bool {
        if drat_rup(clauses, clause) {
            return true;
        }
        for &lit in clause {
            let mut ok = true;
            for d in clauses {
                if !d.contains(&-lit) {
                    continue;
                }
                let mut resolvent: Vec<i32> = clause
                    .iter()
                    .copied()
                    .filter(|&l| l != lit)
                    .collect();
                for &l in d.iter().filter(|&&l| l != -lit) {
                    if !resolvent.contains(&l) {
                        resolvent.push(l);
                    }
                }
                let taut = resolvent.iter().any(|&l| resolvent.contains(&-l));
                if !taut && !drat_rup(clauses, &resolvent) {
                    ok = false;
                    break;
                }
            }
            if ok {
                return true;
            }
        }
        false
    }

    fn drat_check(cnf: &[Vec<i32>], proof: &str) -> bool {
        let mut clauses: Vec<Vec<i32>> = cnf.to_vec();
        let mut derived_empty = false;
        for line in proof.lines() {
            let line = line.trim();
            if line.is_empty() {
                continue;
            }
            let (is_delete, rest) = if let Some(r) = line.strip_prefix("d ") {
                (true, r)
            } else {
                (false, line)
            };
            let nums: Vec<i32> = rest
                .split_whitespace()
                .map(|t| t.parse::<i32>().expect("bad DRAT token"))
                .collect();
            assert_eq!(nums.last(), Some(&0), "proof line lacks 0: {}", line);
            let clause = &nums[..nums.len() - 1];
            if is_delete {
                if let Some(pos) = clauses.iter().position(|c| {
                    c.len() == clause.len()
                        && clause.iter().all(|l| c.contains(l))
                }) {
                    clauses.remove(pos);
                }
            } else {
                if clause.is_empty() {
                    derived_empty = drat_rat(&clauses, clause);
                } else if !drat_rat(&clauses, clause) {
                    return false;
                }
                clauses.push(clause.to_vec());
            }
        }
        derived_empty
    }

    fn proof_tmp_path(tag: &str) -> std::path::PathBuf {
        std::env::temp_dir().join(format!(
            "cadical_solver_proof_{}_{}.drat",
            tag,
            std::process::id()
        ))
    }

    #[test]
    fn test_trace_proof_drat_units_conflict() {
        let path = proof_tmp_path("units");
        let _ = std::fs::remove_file(&path);
        let mut solver = Solver::new();
        assert!(solver.set("binary", 0));
        assert!(solver.trace_proof(path.to_str().unwrap()));
        assert!(solver.proof_trace_open());
        solver.clause(&[1]);
        solver.clause(&[-1]);
        assert_eq!(solver.solve(), 20);
        // Flushing multiple times and closing (twice) is allowed
        // by this port's 'close_proof_trace' (upstream aborts on a
        // second close; see the deviation note in 'trace_proof').
        solver.flush_proof_trace(false);
        solver.flush_proof_trace(false);
        solver.close_proof_trace(false);
        solver.close_proof_trace(false);
        assert!(!solver.proof_trace_open());
        let text = std::fs::read_to_string(&path).unwrap();
        let last = text.lines().filter(|l| !l.trim().is_empty()).last().unwrap();
        assert_eq!(last.trim(), "0", "proof: {:?}", text);
        assert!(
            drat_check(&[vec![1], vec![-1]], &text),
            "DRAT proof does not check: {:?}",
            text
        );
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn test_trace_proof_drat_pigeonhole3() {
        // 3 pigeons, 2 holes: x(p,h) = 2*p + h + 1.
        let path = proof_tmp_path("php32");
        let _ = std::fs::remove_file(&path);
        let npigeons = 3i32;
        let nholes = 2i32;
        let var = |p: i32, h: i32| p * nholes + h + 1;
        let mut cnf: Vec<Vec<i32>> = Vec::new();
        for p in 0..npigeons {
            cnf.push((0..nholes).map(|h| var(p, h)).collect());
        }
        for h in 0..nholes {
            for p in 0..npigeons {
                for q in (p + 1)..npigeons {
                    cnf.push(vec![-var(p, h), -var(q, h)]);
                }
            }
        }
        let mut solver = Solver::new();
        assert!(solver.set("binary", 0));
        assert!(solver.trace_proof(path.to_str().unwrap()));
        for clause in &cnf {
            solver.clause(clause);
        }
        assert_eq!(solver.solve(), 20);
        solver.close_proof_trace(false);
        let text = std::fs::read_to_string(&path).unwrap();
        let last = text.lines().filter(|l| !l.trim().is_empty()).last().unwrap();
        assert_eq!(last.trim(), "0", "proof: {:?}", text);
        assert!(
            drat_check(&cnf, &text),
            "DRAT proof does not check: {:?}",
            text
        );
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn test_trace_proof_open_failure() {
        let mut solver = Solver::new();
        assert!(!solver.trace_proof("/nonexistent-dir-proof-xyz/x.drat"));
        assert!(!solver.proof_trace_open());
        solver.clause(&[1]);
        solver.clause(&[-1]);
        assert_eq!(solver.solve(), 20);
    }

    #[test]
    fn test_trace_proof_lrat_structure_units_conflict() {
        // Structural check only (see the LRAT gap notes in
        // 'lrattracer.rs'): every line is '<id> <lits> 0 <chain> 0',
        // ids are positive, and the last line derives the empty
        // clause.  Original clauses are implicit in LRAT.
        let path = proof_tmp_path("lrat_units");
        let _ = std::fs::remove_file(&path);
        let path_str = {
            let p = path.to_str().unwrap().to_string();
            p
        };
        let mut solver = Solver::new();
        assert!(solver.set("binary", 0));
        assert!(solver.set("lrat", 1));
        assert!(solver.trace_proof(&path_str));
        solver.clause(&[1]);
        solver.clause(&[-1]);
        assert_eq!(solver.solve(), 20);
        solver.close_proof_trace(false);
        let text = std::fs::read_to_string(&path).unwrap();
        assert!(!text.trim().is_empty(), "empty LRAT proof");
        for line in text.lines() {
            let line = line.trim();
            if line.is_empty() {
                continue;
            }
            let nums: Vec<i64> = line
                .split_whitespace()
                .map(|t| t.parse::<i64>().expect("bad LRAT token"))
                .collect();
            assert!(nums.len() >= 4, "LRAT line too short: {}", line);
            assert!(nums[0] > 0, "LRAT id not positive: {}", line);
            // Find the clause-terminating 0 after the id.
            let zpos = nums[1..]
                .iter()
                .position(|&v| v == 0)
                .expect("LRAT line lacks clause 0")
                + 1;
            assert_eq!(nums.last(), Some(&0), "LRAT line lacks final 0");
            let _ = zpos;
        }
        let last = text.lines().filter(|l| !l.trim().is_empty()).last().unwrap();
        let nums: Vec<i64> = last
            .split_whitespace()
            .map(|t| t.parse::<i64>().unwrap())
            .collect();
        // Empty clause: '<id> 0 ... 0'.
        assert_eq!(nums[1], 0, "last LRAT line not empty clause: {}", last);
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn test_flip_and_flippable() {
        let mut solver = Solver::new();
        // Only (1 2): both assignments of the model can be flipped
        // independently because both literals are true.
        solver.clause(&[1, 2]);
        assert_eq!(solver.solve(), 10);
        let v1 = solver.val(1, true);
        let v2 = solver.val(2, true);
        assert_eq!((v1, v2), (1, 2));
        assert!(solver.flippable(1));
        assert!(solver.flip(1));
        assert_eq!(solver.val(1, true), -1);
        assert_eq!(solver.val(2, true), 2);
        assert!(solver.flip(-1));
        assert_eq!(solver.val(1, true), 1);
        // Now flip 2: with 1 true, 2 can be flipped as well.
        assert!(solver.flip(2));
        assert_eq!(solver.val(1, true), 1);
        assert_eq!(solver.val(2, true), -2);
        // 1 can no longer be flipped because (1 2) would be falsified.
        assert!(!solver.flippable(1));
    }

    /*------------------------------------------------------------------*/
    // External-interface (connect_*) tests.

    struct CountingTerminator {
        calls: std::rc::Rc<std::cell::Cell<usize>>,
        fire: bool,
    }

    impl Terminator for CountingTerminator {
        fn terminate(&mut self) -> bool {
            self.calls.set(self.calls.get() + 1);
            self.fire
        }
    }

    fn pigeonhole_clauses(npigeons: i32, nholes: i32) -> Vec<Vec<i32>> {
        let var = |p: i32, h: i32| p * nholes + h + 1;
        let mut clauses = Vec::new();
        for p in 0..npigeons {
            clauses.push((0..nholes).map(|h| var(p, h)).collect());
        }
        for h in 0..nholes {
            for p in 0..npigeons {
                for q in (p + 1)..npigeons {
                    clauses.push(vec![-var(p, h), -var(q, h)]);
                }
            }
        }
        clauses
    }

    fn solve_with_checkproof(cnf: &[Vec<i32>], checkproof: i32) -> i32 {
        let mut solver = Solver::new();
        assert!(solver.set("check", 1));
        assert!(solver.set("checkproof", checkproof));
        for clause in cnf {
            solver.clause(clause);
        }
        let res = solver.solve();
        // The checkers must have been connected on leaving the
        // CONFIGURING state and freed without aborting on drop.
        assert!(!solver.internal_ref().stat_tracers.is_empty());
        res
    }

    #[test]
    fn test_online_proof_checking_pigeonhole_all_modes() {
        // Online proof checking ('check' + 'checkproof') in all
        // three modes (1=DRAT checker, 2=LRAT checker, 3=both) on
        // UNSAT pigeonhole instances: the correct UNSAT result must
        // be returned and no checker may abort.  A SAT pigeonhole
        // instance is checked too.
        for checkproof in [1, 2, 3] {
            assert_eq!(
                solve_with_checkproof(&pigeonhole_clauses(5, 4), checkproof),
                20,
                "checkproof={}",
                checkproof
            );
            assert_eq!(
                solve_with_checkproof(&pigeonhole_clauses(4, 3), checkproof),
                20,
                "checkproof={}",
                checkproof
            );
        }
        assert_eq!(solve_with_checkproof(&pigeonhole_clauses(3, 3), 3), 10);
    }

    #[test]
    fn test_online_proof_checking_elim_and_congruence_gates() {
        // Gate-rich UNSAT instance: three AND gates with the same
        // inputs (x=1, y=2; outputs z=3, w=4, u=5) plus units
        // forcing a contradiction.  Preprocessing (gate extraction
        // and congruence in 'preprocess_quickly', fast elimination
        // in the pigeonhole test above) streams derived clauses
        // with proof chains into the checkers.
        let cnf = vec![
            vec![-3, 1],
            vec![-3, 2],
            vec![-1, -2, 3],
            vec![-4, 1],
            vec![-4, 2],
            vec![-1, -2, 4],
            vec![-5, 1],
            vec![-5, 2],
            vec![-1, -2, 5],
            vec![1],
            vec![2],
            vec![3],
            vec![-4],
            vec![-5],
        ];
        assert_eq!(solve_with_checkproof(&cnf, 3), 20);
        assert_eq!(solve_with_checkproof(&cnf, 1), 20);
        assert_eq!(solve_with_checkproof(&cnf, 2), 20);
        // Small UNSAT instance whose middle variable has bounded
        // resolvents (elimination in preprocessing).
        let elim = vec![vec![1, 2], vec![-1, 2], vec![1, -2], vec![-1, -2]];
        assert_eq!(solve_with_checkproof(&elim, 3), 20);
    }

    #[test]
    fn test_online_proof_checking_only_with_check_and_checkproof() {
        // Without 'check' (or without 'checkproof') no checker is
        // connected and solving is unchanged.
        let mut solver = Solver::new();
        assert!(solver.set("checkproof", 3));
        for clause in pigeonhole_clauses(4, 3) {
            solver.clause(&clause);
        }
        assert!(solver.internal_ref().stat_tracers.is_empty());
        assert_eq!(solver.solve(), 20);

        let mut solver = Solver::new();
        assert!(solver.set("check", 1));
        assert!(solver.set("checkproof", 0));
        for clause in pigeonhole_clauses(4, 3) {
            solver.clause(&clause);
        }
        assert!(solver.internal_ref().stat_tracers.is_empty());
        assert_eq!(solver.solve(), 20);
    }

    #[test]
    fn test_online_proof_checking_incremental() {
        // The checkers persist across solves: SAT first, then add a
        // fourth pigeon (variables 10..12 for holes 0..2 in the
        // 'pigeonhole_clauses' numbering with 3 holes) to make the
        // instance UNSAT and solve again.
        let mut solver = Solver::new();
        assert!(solver.set("check", 1));
        assert!(solver.set("checkproof", 3));
        for clause in pigeonhole_clauses(3, 3) {
            solver.clause(&clause);
        }
        assert_eq!(solver.solve(), 10);
        let var = |p: i32, h: i32| p * 3 + h + 1;
        solver.clause(&[var(3, 0), var(3, 1), var(3, 2)]);
        for h in 0..3 {
            for p in 0..3 {
                solver.clause(&[-var(3, h), -var(p, h)]);
            }
        }
        assert_eq!(solver.solve(), 20);
    }

    #[test]
    fn test_terminator_forces_unknown() {
        let calls = std::rc::Rc::new(std::cell::Cell::new(0usize));
        let mut solver = Solver::new();
        assert!(solver.configure("plain"));
        solver.connect_terminator(Box::new(CountingTerminator {
            calls: calls.clone(),
            fire: true,
        }));
        for clause in pigeonhole_clauses(4, 3) {
            solver.clause(&clause);
        }
        // The always-firing terminator must interrupt the search.
        assert_eq!(solver.solve(), 0);
        assert_eq!(solver.state(), State::Inconclusive);
        assert!(calls.get() > 0, "terminator was never consulted");
        // After disconnecting, the same (UNSAT) formula solves.
        solver.disconnect_terminator();
        assert_eq!(solver.solve(), 20);
    }

    #[derive(Default)]
    struct LearnerRecord {
        sizes: Vec<i32>,
        clauses: Vec<Vec<i32>>,
        current: Vec<i32>,
    }

    struct RecordingLearner {
        rec: std::rc::Rc<std::cell::RefCell<LearnerRecord>>,
    }

    impl Learner for RecordingLearner {
        fn learning(&mut self, size: i32) -> bool {
            self.rec.borrow_mut().sizes.push(size);
            true
        }

        fn learn(&mut self, lit: i32) {
            let mut rec = self.rec.borrow_mut();
            if lit == 0 {
                let clause = std::mem::take(&mut rec.current);
                rec.clauses.push(clause);
            } else {
                rec.current.push(lit);
            }
        }
    }

    #[test]
    fn test_learner_receives_learned_clauses_on_unsat() {
        let rec = std::rc::Rc::new(std::cell::RefCell::new(LearnerRecord::default()));
        let mut solver = Solver::new();
        assert!(solver.configure("plain"));
        // Keep lucky phases/local search out: they call 'analyze'
        // directly (in 'lucky.rs'/'walk.rs'), bypassing the
        // wrapper-based export in 'Internal::analyze_wrapper'.
        assert!(solver.set("lucky", 0));
        assert!(solver.set("walk", 0));
        solver.connect_learner(Box::new(RecordingLearner { rec: rec.clone() }));
        solver.clause(&[1, 2]);
        solver.clause(&[-1, 2]);
        solver.clause(&[1, -2]);
        solver.clause(&[-1, -2]);
        assert_eq!(solver.solve(), 20);
        // Learned clauses (at least the final empty clause, whose
        // upstream export is 'export_learned_empty_clause') must
        // have been exported.
        {
            let rec = rec.borrow();
            assert!(!rec.clauses.is_empty(), "no learned clauses exported");
            assert!(
                rec.clauses.iter().any(|c| c.is_empty()),
                "learned empty clause not exported: {:?}",
                rec.clauses
            );
            assert!(rec.sizes.contains(&0));
        }
        // Disconnecting stops further exports.
        solver.disconnect_learner();
        let exported = rec.borrow().clauses.len();
        assert_eq!(solver.solve(), 20);
        assert_eq!(rec.borrow().clauses.len(), exported);
    }

    struct RecordingFixedListener {
        rec: std::rc::Rc<std::cell::RefCell<Vec<i32>>>,
    }

    impl FixedAssignmentListener for RecordingFixedListener {
        fn notify_fixed_assignment(&mut self, lit: i32) {
            self.rec.borrow_mut().push(lit);
        }
    }

    #[test]
    fn test_fixed_listener_notified_on_root_units() {
        let rec = std::rc::Rc::new(std::cell::RefCell::new(Vec::new()));
        let mut solver = Solver::new();
        solver.connect_fixed_listener(Box::new(RecordingFixedListener {
            rec: rec.clone(),
        }));
        // Root units (1) and then (-1 2) fix 1 and 2 at clause-add
        // time; both must be notified, in this order.
        solver.clause(&[1]);
        solver.clause(&[-1, 2]);
        assert_eq!(*rec.borrow(), vec![1, 2]);
        solver.disconnect_fixed_listener();
        solver.clause(&[3]);
        assert_eq!(*rec.borrow(), vec![1, 2], "notified after disconnect");
        assert_eq!(solver.solve(), 10);
        assert_eq!(solver.val(3, true), 3);
    }

    #[derive(Default)]
    struct PropagatorRecord {
        batches: Vec<Vec<i32>>,
        propagated: Vec<i32>,
        reason_calls: usize,
        backtracks: Vec<usize>,
        new_levels: usize,
        model_checks: Vec<Vec<i32>>,
    }

    /// Toy propagator for the rule "1 true propagates 2" with
    /// reason clause [-1, 2], tracking the observed trail per
    /// decision level like the mobical mock propagator.
    struct ToyPropagator {
        rec: std::rc::Rc<std::cell::RefCell<PropagatorRecord>>,
        trail: Vec<Vec<i32>>,
        reason_idx: usize,
    }

    impl ToyPropagator {
        fn value(&self, elit: i32) -> Option<bool> {
            for level in &self.trail {
                for &lit in level {
                    if lit == elit {
                        return Some(true);
                    }
                    if lit == -elit {
                        return Some(false);
                    }
                }
            }
            None
        }
    }

    impl ExternalPropagator for ToyPropagator {
        fn notify_assignment(&mut self, lits: &[i32]) {
            self.rec.borrow_mut().batches.push(lits.to_vec());
            self.trail.last_mut().unwrap().extend_from_slice(lits);
        }

        fn notify_new_decision_level(&mut self) {
            self.rec.borrow_mut().new_levels += 1;
            self.trail.push(Vec::new());
        }

        fn notify_backtrack(&mut self, new_level: usize) {
            self.rec.borrow_mut().backtracks.push(new_level);
            while self.trail.len() > new_level + 1 {
                self.trail.pop();
            }
        }

        fn cb_check_found_model(&mut self, model: &[i32]) -> bool {
            self.rec.borrow_mut().model_checks.push(model.to_vec());
            // Approve everything except 1=true with 2=false.
            !(model.contains(&1) && !model.contains(&2))
        }

        fn cb_propagate(&mut self) -> i32 {
            if self.value(1) == Some(true) && self.value(2) != Some(true) {
                self.rec.borrow_mut().propagated.push(2);
                2
            } else {
                0
            }
        }

        fn cb_add_reason_clause_lit(&mut self, propagated_lit: i32) -> i32 {
            self.rec.borrow_mut().reason_calls += 1;
            if propagated_lit != 2 {
                return 0;
            }
            let reason = [-1, 2];
            let lit = if self.reason_idx < reason.len() {
                let lit = reason[self.reason_idx];
                self.reason_idx += 1;
                lit
            } else {
                self.reason_idx = 0;
                0
            };
            lit
        }

        fn cb_has_external_clause(&mut self, is_forgettable: &mut bool) -> bool {
            *is_forgettable = false;
            false
        }

        fn cb_add_external_clause_lit(&mut self) -> i32 {
            0
        }
    }

    fn toy_propagator(
        rec: &std::rc::Rc<std::cell::RefCell<PropagatorRecord>>,
    ) -> ToyPropagator {
        ToyPropagator {
            rec: rec.clone(),
            trail: vec![Vec::new()],
            reason_idx: 0,
        }
    }

    #[test]
    fn test_external_propagator_propagates_unit() {
        // Control without a propagator: under assumption 1 and
        // forced phase -2, variable 2 stays false.
        let mut control = Solver::new();
        assert!(control.configure("plain"));
        assert!(control.set("lucky", 0));
        assert!(control.set("walk", 0));
        control.clause(&[-1, 2, 3]);
        control.phase(-2);
        control.assume(1);
        assert_eq!(control.solve(), 10);
        assert_eq!(control.val(2, true), -2);

        let rec =
            std::rc::Rc::new(std::cell::RefCell::new(PropagatorRecord::default()));
        let mut solver = Solver::new();
        assert!(solver.configure("plain"));
        assert!(solver.set("lucky", 0));
        assert!(solver.set("walk", 0));
        solver.connect_external_propagator(Box::new(toy_propagator(&rec)));
        assert!(solver.propagator_connected());
        assert!(solver.get_propagator().is_some());
        solver.add_observed_var(1);
        solver.add_observed_var(2);
        assert!(solver.observed(1));
        assert!(solver.observed(-2));
        assert!(solver.frozen(1), "observed variables are frozen");
        solver.clause(&[-1, 2, 3]);
        solver.phase(-2);
        solver.assume(1);
        assert_eq!(solver.solve(), 10);
        // The propagator forced 2 (against its phase), and the
        // assignment of the assumption literal 1 was notified.
        assert_eq!(solver.val(1, true), 1);
        assert_eq!(solver.val(2, true), 2);
        {
            let rec = rec.borrow();
            assert!(rec.propagated.contains(&2), "no external propagation: {:?}", rec.propagated);
            assert!(
                rec.batches.iter().any(|b| b.contains(&1)),
                "assignment of 1 was not notified: {:?}",
                rec.batches
            );
            assert!(
                rec.batches.iter().any(|b| b.contains(&2)),
                "external propagation of 2 was not notified: {:?}",
                rec.batches
            );
        }

        // Disconnecting resets the observed variables (and melts).
        solver.disconnect_external_propagator();
        assert!(!solver.propagator_connected());
        assert!(solver.get_propagator().is_none());
        assert!(!solver.observed(1));
        assert!(!solver.frozen(1));
    }

    #[test]
    fn test_external_propagator_clash_is_unsat() {
        // Control without a propagator is SAT.
        let mut control = Solver::new();
        control.clause(&[1]);
        control.clause(&[-2]);
        assert_eq!(control.solve(), 10);

        let rec =
            std::rc::Rc::new(std::cell::RefCell::new(PropagatorRecord::default()));
        let mut solver = Solver::new();
        assert!(solver.configure("plain"));
        solver.connect_external_propagator(Box::new(toy_propagator(&rec)));
        solver.add_observed_var(1);
        solver.add_observed_var(2);
        solver.clause(&[1]);
        solver.clause(&[-2]);
        // The propagator propagates 2 at the root; its reason
        // clause [-1, 2] clashes with the fixed assignments, so
        // the formula becomes unsatisfiable.
        assert_eq!(solver.solve(), 20);
        let rec = rec.borrow();
        assert!(rec.propagated.contains(&2));
        assert!(
            rec.batches.iter().any(|b| b.contains(&1)),
            "root assignment of 1 was not notified: {:?}",
            rec.batches
        );
        assert!(
            rec.reason_calls >= 3,
            "reason clause [-1, 2, 0] was not read ({} calls)",
            rec.reason_calls
        );
    }

    /*------------------------------------------------------------------*/
    // API-trace and DIMACS/extension/solution IO tests.

    fn io_tmp_path(tag: &str, ext: &str) -> std::path::PathBuf {
        std::env::temp_dir().join(format!(
            "cadical_solver_io_{}_{}.{}",
            tag,
            std::process::id(),
            ext
        ))
    }

    #[test]
    fn test_api_trace_env_session() {
        // 'CADICAL_API_TRACE' (checked in a child process, so the
        // process-wide environment-variable guard and the trace
        // file of this single solver do not race the other tests
        // running in this process): the constructor opens the
        // trace file and writes 'init', every API call traces its
        // upstream begin-of-call line, and the destructor writes
        // 'reset'.
        if std::env::var_os("CADICAL_TEST_API_TRACE_CHILD").is_none() {
            let path = io_tmp_path("api_trace_env", "trace");
            let _ = std::fs::remove_file(&path);
            let exe = std::env::current_exe().unwrap();
            let out = std::process::Command::new(exe)
                .arg("test_api_trace_env_session")
                .env("CADICAL_API_TRACE", &path)
                .env("CADICAL_TEST_API_TRACE_CHILD", "1")
                .output()
                .unwrap();
            assert!(
                out.status.success(),
                "child trace session failed:\n{}",
                String::from_utf8_lossy(&out.stderr)
            );
            let text = std::fs::read_to_string(&path).unwrap();
            let _ = std::fs::remove_file(&path);
            let lines: Vec<&str> = text.lines().collect();
            assert_eq!(
                lines,
                [
                    "init", "set elim 0", "add 1", "add 0", "solve", "val 1 1",
                    "reset"
                ]
            );
        } else {
            let mut solver = Solver::new();
            assert!(solver.set("elim", 0));
            solver.add(1);
            solver.add(0);
            assert_eq!(solver.solve(), 10);
            assert_eq!(solver.val(1, true), 1);
            drop(solver);
        }
    }

    #[test]
    fn test_trace_api_calls_path() {
        // Explicit 'trace_api_calls (path)': writes 'init' when
        // enabled and 'reset' on destruction; a second enable
        // attempt is rejected ('called twice').
        let path = io_tmp_path("trace_api_calls", "trace");
        let _ = std::fs::remove_file(&path);
        let mut solver = Solver::new();
        solver.trace_api_calls(path.to_str().unwrap());
        assert!(solver.is_tracing_api_calls());
        let twice = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            solver.trace_api_calls(path.to_str().unwrap());
        }));
        assert!(twice.is_err(), "second 'trace_api_calls' did not abort");
        solver.clause(&[1, 2]);
        assert_eq!(solver.solve(), 10);
        assert_eq!(solver.val(2, true), 2);
        drop(solver);
        let text = std::fs::read_to_string(&path).unwrap();
        let _ = std::fs::remove_file(&path);
        let lines: Vec<&str> = text.lines().collect();
        assert_eq!(
            lines,
            [
                "init", "add 1", "add 2", "add 0", "solve", "val 2 1", "reset"
            ]
        );
    }

    #[test]
    fn test_read_dimacs_then_solve() {
        let path = io_tmp_path("read_dimacs", "cnf");
        std::fs::write(&path, "p cnf 2 3\n1 2 0\n-1 2 0\n1 -2 0\n").unwrap();
        let mut solver = Solver::new();
        let mut vars = -1;
        assert_eq!(solver.read_dimacs(path.to_str().unwrap(), &mut vars, 1), None);
        assert_eq!(vars, 2);
        assert_eq!(solver.solve(), 10);
        assert_eq!(solver.val(1, true), 1);
        assert_eq!(solver.val(2, true), 2);
        let _ = std::fs::remove_file(&path);

        // A missing file reports the upstream error message.
        let mut solver = Solver::new();
        let mut vars = -1;
        let missing = io_tmp_path("read_dimacs_missing", "cnf");
        let err = solver
            .read_dimacs(missing.to_str().unwrap(), &mut vars, 1)
            .unwrap();
        assert!(
            err.contains("failed to read DIMACS file"),
            "unexpected error: {}",
            err
        );

        // A strict-mode clause-count mismatch is a parse error.
        let path = io_tmp_path("read_dimacs_bad", "cnf");
        std::fs::write(&path, "p cnf 1 2\n1 0\n").unwrap();
        let mut solver = Solver::new();
        let err = solver
            .read_dimacs(path.to_str().unwrap(), &mut vars, 2)
            .unwrap();
        assert!(err.contains("clause missing"), "unexpected error: {}", err);
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn test_write_dimacs_round_trip() {
        // The unit clauses are all four binary clauses over two
        // variables: unsatisfiable.  'write_dimacs' output must
        // re-read to the same verdict in a fresh solver.
        let mut solver = Solver::new();
        for clause in [[1, 2], [-1, 2], [1, -2], [-1, -2]] {
            solver.clause(&clause);
        }
        let path = io_tmp_path("write_dimacs", "cnf");
        assert_eq!(solver.write_dimacs(path.to_str().unwrap(), 0), None);
        let text = std::fs::read_to_string(&path).unwrap();
        assert!(
            text.starts_with("p cnf 2 4\n"),
            "unexpected DIMACS header: {:?}",
            text
        );
        assert_eq!(solver.solve(), 20);

        let mut other = Solver::new();
        let mut vars = -1;
        assert_eq!(other.read_dimacs(path.to_str().unwrap(), &mut vars, 1), None);
        assert_eq!(vars, 2);
        assert_eq!(other.solve(), 20);
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn test_write_extension_and_read_solution() {
        // Eliminating variable 1 from (1 2), (-1 3) leaves a
        // witness on the extension stack.
        let mut solver = Solver::new();
        assert!(solver.set("inprobing", 0));
        assert!(solver.set("quiet", 1));
        solver.clause(&[1, 2]);
        solver.clause(&[-1, 3]);
        assert_eq!(solver.simplify(1), 0);
        assert!(
            solver.internal_ref().stats.vars_all_elim
                + solver.internal_ref().stats.vars_all_elim_fast
                > 0,
            "variable 1 was not eliminated during preprocessing"
        );
        let path = io_tmp_path("write_extension", "txt");
        assert_eq!(solver.write_extension(path.to_str().unwrap()), None);
        let text = std::fs::read_to_string(&path).unwrap();
        let _ = std::fs::remove_file(&path);
        assert!(
            text.lines().any(|l| l.contains(" 0 ")),
            "no witness lines in extension file: {:?}",
            text
        );

        // 'read_solution': a satisfying assignment is stored in
        // 'Internal::solution' ('sol' reads it back) and accepted;
        // a falsifying assignment is rejected.
        let mut solver = Solver::new();
        assert!(solver.set("quiet", 1));
        solver.clause(&[1, 2]);
        solver.clause(&[-1, 2]);
        let good = io_tmp_path("solution_good", "sol");
        std::fs::write(&good, "s SATISFIABLE\nv 1 2 0\n").unwrap();
        assert_eq!(solver.read_solution(good.to_str().unwrap()), None);
        assert_eq!(solver.internal_ref().sol(1), 1);
        assert_eq!(solver.internal_ref().sol(2), 2);
        // 'sol' returns the literal that is true under the stored
        // assignment, for either sign of the query.
        assert_eq!(solver.internal_ref().sol(-1), 1);
        assert_eq!(solver.internal_ref().sol(-2), 2);
        let _ = std::fs::remove_file(&good);

        let bad = io_tmp_path("solution_bad", "sol");
        std::fs::write(&bad, "s SATISFIABLE\nv -1 -2 0\n").unwrap();
        let err = solver.read_solution(bad.to_str().unwrap()).unwrap();
        assert!(
            err.contains("unsatisfied clause"),
            "unexpected error: {}",
            err
        );
        let _ = std::fs::remove_file(&bad);

        // An incomplete assignment is rejected as well.
        let partial = io_tmp_path("solution_partial", "sol");
        std::fs::write(&partial, "s SATISFIABLE\nv 1 0\n").unwrap();
        let err = solver.read_solution(partial.to_str().unwrap()).unwrap();
        assert!(
            err.contains("unassigned variable: 2"),
            "unexpected error: {}",
            err
        );
        let _ = std::fs::remove_file(&partial);
    }
}
