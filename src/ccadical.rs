// Ported from legacy/src/ccadical.cpp and legacy/src/ccadical.h
// (the older CaDiCaL C API: 'ccadical_init'/'release'/'add'/
// 'assume'/'solve'/'val'/'failed' plus the non-IPASIR-conformant
// extensions 'constrain'/'set_option'/'options'/'limit'/
// 'print_statistics'/'active'/'irredundant'/'fixed'/'trace_proof'/
// 'close_proof'/'conclude'/'terminate'/'freeze'/'frozen'/'melt'/
// 'simplify'/'vars'/'declare_*'/'phase'/'unphase' and the callback
// setters 'set_terminate'/'set_learn'/'set_learn2'/
// 'set_fixed_listener').
//
// The C++ implementation is a thin layer: a 'Wrapper' struct (which
// implements 'Terminator', 'Learner' and 'FixedAssignmentListener'
// and stores the C callbacks) owns a 'Solver', and each 'ccadical_*'
// function forwards one call to that solver.  This port mirrors that
// with 'CcWrapper' behind the opaque 'CCaDiCaL' handle.  As in
// 'src/ipasir2.rs' (whose adapter structs this file duplicates in
// miniature, since 'ipasir2.rs' must not be edited and its adapters
// are private), the connected solver objects are small owned adapter
// structs holding copies of the state/callback pointers, passed to
// 'Solver::connect_terminator'/'connect_learner'/
// 'connect_fixed_listener' (or the disconnect methods for a null
// callback), exactly as upstream.
//
// Deviations from upstream 'ccadical.cpp':
//  * A null wrapper (or a null/invalid option name or proof path)
//    is a defensive no-op returning 0/null instead of dereferencing
//    null; 'ccadical_release' of null is a no-op, mirroring C++
//    'delete nullptr'.  'ccadical_options' ignores the wrapper
//    argument, exactly as upstream (its body never uses it).
//  * 'Wrapper::learner2' in 'ccadical.cpp' passes the length read
//    from the *wrong* buffer ('learner.end_clause -
//    learner.begin_clause'): 0 whenever only 'set_learn2' is
//    installed, and including the terminating zero when both
//    learners are installed.  Here the 'set_learn2' length is the
//    number of literals of the clause on the correct buffer,
//    excluding the terminating zero (the documented behaviour, and
//    the same fix as in 'ipasir2.rs').  The 'set_learn' clause
//    pointer is zero-terminated, as upstream.  Likewise, upstream
//    'set_learn (null)'/'set_learn2 (null)' disconnects the solver
//    learner even if the other callback is still installed; here
//    the connection is recomputed from both stored callbacks.
//  * 'max_length' handling is faithful ('size <= max_length' with
//    no '-1 means unlimited' special case, which only the IPASIR-2
//    header documents).
//  * 'ccadical_limit' takes an 'int64_t' upstream but the Rust
//    'Solver::limit' takes an 'i32'; the value is clamped to the
//    'i32' range instead of wrapping.
//  * 'ccadical_trace_proof' has no 'FILE*' variant in the Rust
//    'Solver' (its 'trace_proof' opens the path itself), so the
//    'FILE*' argument is ignored: a '<stdout>' name or a file whose
//    descriptor is 1 selects 'trace_proof_stdout', otherwise the
//    file at 'path' is (re)opened.  A non-UTF-8 path returns 0.
//  * 'ccadical_close_proof' is a no-op when no proof trace is open
//    or already closed; upstream 'close_proof_trace' REQUIRES a
//    traced, not-yet-closed proof (and aborts otherwise).
//  * 'ccadical_options' allocates a fresh, leaked array on every
//    call, mirroring upstream 'new COption[...]' (which is never
//    freed); the option names are leaked 'CString's instead of the
//    upstream static strings.
//  * State-contract violations panic inside 'Solver' (aborting
//    across the FFI boundary), mirroring the upstream 'REQUIRE'
//    aborts; bool results are returned as 1/0.
//  * 'ccadical_reset'/'ccadical_sat'/'ccadical_deref' are provided
//    as real symbols in addition to being header macros upstream.
//  * 'ccadical_val' uses the C++ default
//    'use_default_value_for_declared_but_not_used_variable = true'
//    and 'ccadical_simplify' the C++ default of 3 rounds
//    ('cadical.hpp').

use crate::options::TABLE;
use crate::solver::{FixedAssignmentListener, Learner, Solver, Terminator};
use std::ffi::{c_char, c_int, c_void, CStr, CString};
use std::sync::OnceLock;

/*========================================================================*/
// Types of 'ccadical.h'.

/// Opaque solver handle ('CCaDiCaL' in 'ccadical.h').
#[allow(dead_code)]
pub type CCaDiCaL = CcWrapper;

/// One option ('COption' in 'ccadical.h').
#[repr(C)]
pub struct COption {
    pub name: *const c_char,
    pub def: c_int,
    pub lo: c_int,
    pub hi: c_int,
}

/// Terminate callback: "int terminate(void *state)".
pub type CcTerminateCallback = extern "C" fn(state: *mut c_void) -> c_int;
/// Learned-clause callback ('ccadical_set_learn'): the clause is a
/// zero-terminated 'int' array.
pub type CcLearnCallback = extern "C" fn(state: *mut c_void, clause: *mut c_int);
/// Learned-clause callback ('ccadical_set_learn2').
pub type CcLearn2Callback =
    extern "C" fn(state: *mut c_void, clause: *const i32, len: i32, proofmeta: *mut c_void);
/// Fixed-assignment callback ('ccadical_set_fixed_listener').
pub type CcFixedCallback = extern "C" fn(state: *mut c_void, fixed: i32);

/*========================================================================*/
// The wrapper behind the opaque handle (the C++ 'Wrapper' of
// 'ccadical.cpp').

pub struct CcWrapper {
    pub solver: Solver,

    pub terminator_state: *mut c_void,
    pub terminator: Option<CcTerminateCallback>,

    pub learner_state: *mut c_void,
    pub learner_max_length: c_int,
    pub learner: Option<CcLearnCallback>,
    /// Buffer accumulating one clause for 'set_learn', terminated
    /// by a zero literal ('Wrapper::learner' in 'ccadical.cpp').
    pub learner_buffer: Vec<i32>,

    pub learner2_state: *mut c_void,
    pub learner2_max_length: c_int,
    pub learner2: Option<CcLearn2Callback>,
    /// Buffer accumulating one clause for 'set_learn2'
    /// ('Wrapper::learner2' in 'ccadical.cpp').
    pub learner2_buffer: Vec<i32>,

    pub fixed_state: *mut c_void,
    pub fixed_listener: Option<CcFixedCallback>,
}

// The 'Wrapper::' helper methods below are exercised by the unit
// tests (and mirror the upstream callback entry points).
#[allow(dead_code)]
impl CcWrapper {
    /// Create a wrapper with a fresh 'Solver' ('new Wrapper()' /
    /// 'new Solver()' upstream; no options are changed).
    pub fn new() -> Self {
        CcWrapper {
            solver: Solver::new(),
            terminator_state: std::ptr::null_mut(),
            terminator: None,
            learner_state: std::ptr::null_mut(),
            learner_max_length: 0,
            learner: None,
            learner_buffer: Vec::new(),
            learner2_state: std::ptr::null_mut(),
            learner2_max_length: 0,
            learner2: None,
            learner2_buffer: Vec::new(),
            fixed_state: std::ptr::null_mut(),
            fixed_listener: None,
        }
    }

    /// 'Wrapper::terminate' of 'ccadical.cpp': call the installed
    /// terminator, if any.
    pub fn terminate_requested(&self) -> bool {
        match self.terminator {
            None => false,
            Some(callback) => callback(self.terminator_state) != 0,
        }
    }

    /// 'Wrapper::learning' of 'ccadical.cpp': may a learned clause
    /// of the given size be exported?  Faithful upstream rule: the
    /// 'set_learn' limit wins when that callback is installed.
    pub fn learning(&self, size: i32) -> bool {
        if self.learner.is_some() {
            size <= self.learner_max_length
        } else if self.learner2.is_some() {
            size <= self.learner2_max_length
        } else {
            false
        }
    }

    /// 'Wrapper::learn' of 'ccadical.cpp': feed one literal (with
    /// the terminating zero) to each installed learner callback.
    /// The 'set_learn2' length excludes the terminator (see the
    /// header comment).
    pub fn learn_lit(&mut self, lit: i32) {
        if let Some(callback) = self.learner {
            self.learner_buffer.push(lit);
            if lit == 0 {
                let clause = self.learner_buffer.as_mut_ptr();
                let state = self.learner_state;
                callback(state, clause);
                self.learner_buffer.clear();
            }
        }
        if let Some(callback) = self.learner2 {
            self.learner2_buffer.push(lit);
            if lit == 0 {
                let len = (self.learner2_buffer.len() - 1) as i32;
                let clause = self.learner2_buffer.as_ptr();
                let state = self.learner2_state;
                callback(state, clause, len, std::ptr::null_mut());
                self.learner2_buffer.clear();
            }
        }
    }

    /// 'Wrapper::notify_fixed_assignment' of 'ccadical.cpp'.
    pub fn notify_fixed(&self, lit: i32) {
        if let Some(callback) = self.fixed_listener {
            callback(self.fixed_state, lit);
        }
    }

    /// (Re)connect the stored learner callbacks to the solver, or
    /// disconnect when neither is installed (see the header
    /// comment).  Mirrors the connect/disconnect calls of
    /// 'ccadical_set_learn'/'ccadical_set_learn2' upstream.
    fn sync_learner_connection(&mut self) {
        if self.learner.is_some() || self.learner2.is_some() {
            let adapter = CcLearner {
                learner_state: self.learner_state,
                learner_max_length: self.learner_max_length,
                learner: self.learner,
                learner_buffer: Vec::new(),
                learner2_state: self.learner2_state,
                learner2_max_length: self.learner2_max_length,
                learner2: self.learner2,
                learner2_buffer: Vec::new(),
            };
            self.solver.connect_learner(Box::new(adapter));
        } else {
            self.solver.disconnect_learner();
        }
    }
}

impl Default for CcWrapper {
    fn default() -> Self {
        Self::new()
    }
}

/*========================================================================*/
// Owned adapter objects implementing the 'solver.rs' callback
// traits for the C callbacks (the role of the C++ 'Wrapper', which
// implements all three traits and is itself connected).  One
// learner adapter covers both 'set_learn' and 'set_learn2', as the
// single upstream 'Wrapper::learn' feeds both buffers.

struct CcTerminator {
    state: *mut c_void,
    callback: CcTerminateCallback,
}

impl Terminator for CcTerminator {
    fn terminate(&mut self) -> bool {
        (self.callback)(self.state) != 0
    }
}

struct CcLearner {
    learner_state: *mut c_void,
    learner_max_length: c_int,
    learner: Option<CcLearnCallback>,
    learner_buffer: Vec<i32>,
    learner2_state: *mut c_void,
    learner2_max_length: c_int,
    learner2: Option<CcLearn2Callback>,
    learner2_buffer: Vec<i32>,
}

impl Learner for CcLearner {
    fn learning(&mut self, size: i32) -> bool {
        if self.learner.is_some() {
            size <= self.learner_max_length
        } else if self.learner2.is_some() {
            size <= self.learner2_max_length
        } else {
            false
        }
    }

    fn learn(&mut self, lit: i32) {
        if let Some(callback) = self.learner {
            self.learner_buffer.push(lit);
            if lit == 0 {
                let clause = self.learner_buffer.as_mut_ptr();
                let state = self.learner_state;
                callback(state, clause);
                self.learner_buffer.clear();
            }
        }
        if let Some(callback) = self.learner2 {
            self.learner2_buffer.push(lit);
            if lit == 0 {
                let len = (self.learner2_buffer.len() - 1) as i32;
                let clause = self.learner2_buffer.as_ptr();
                let state = self.learner2_state;
                callback(state, clause, len, std::ptr::null_mut());
                self.learner2_buffer.clear();
            }
        }
    }
}

struct CcFixedListener {
    state: *mut c_void,
    callback: CcFixedCallback,
}

impl FixedAssignmentListener for CcFixedListener {
    fn notify_fixed_assignment(&mut self, lit: i32) {
        (self.callback)(self.state, lit);
    }
}

unsafe fn wrapper_mut<'a>(ptr: *mut CcWrapper) -> Option<&'a mut CcWrapper> {
    if ptr.is_null() {
        None
    } else {
        Some(unsafe { &mut *ptr })
    }
}

unsafe fn wrapper_ref<'a>(ptr: *const CcWrapper) -> Option<&'a CcWrapper> {
    if ptr.is_null() {
        None
    } else {
        Some(unsafe { &*ptr })
    }
}

/// Read a C string argument as an owned Rust string; null or
/// non-UTF-8 input becomes 'None' (see the header comment).
fn c_string(ptr: *const c_char) -> Option<String> {
    if ptr.is_null() {
        return None;
    }
    match unsafe { CStr::from_ptr(ptr) }.to_str() {
        Ok(s) => Some(s.to_owned()),
        Err(_) => None,
    }
}

/// NUL-terminated signature string ('Solver::signature' upstream;
/// cached in a static, as in 'ipasir2.rs').
static SIGNATURE: OnceLock<CString> = OnceLock::new();

fn signature_cstring() -> &'static CString {
    SIGNATURE.get_or_init(|| CString::new(Solver::signature()).unwrap_or_default())
}

extern "C" {
    /// POSIX 'fileno' (only used to recognize a stdout proof file).
    fn fileno(file: *mut c_void) -> c_int;
}

/*========================================================================*/
// The ccadical C API ('ccadical.h' / 'ccadical.cpp').

/// 'ccadical_signature': 'Solver::signature()'.
#[no_mangle]
pub extern "C" fn ccadical_signature() -> *const c_char {
    signature_cstring().as_ptr()
}

/// 'ccadical_init': create a wrapper with a fresh solver.
#[no_mangle]
pub extern "C" fn ccadical_init() -> *mut CcWrapper {
    Box::into_raw(Box::new(CcWrapper::new()))
}

/// 'ccadical_release' ('ccadical_reset' macro): release a wrapper.
/// Null is a no-op, mirroring 'delete nullptr'.
#[no_mangle]
pub extern "C" fn ccadical_release(wrapper: *mut CcWrapper) {
    if !wrapper.is_null() {
        drop(unsafe { Box::from_raw(wrapper) });
    }
}

/// Additive alias for the header macro 'ccadical_reset'.
#[no_mangle]
pub extern "C" fn ccadical_reset(wrapper: *mut CcWrapper) {
    ccadical_release(wrapper);
}

/// 'ccadical_add': 'Solver::add'.
#[no_mangle]
pub extern "C" fn ccadical_add(wrapper: *mut CcWrapper, lit: c_int) {
    if let Some(w) = unsafe { wrapper_mut(wrapper) } {
        w.solver.add(lit);
    }
}

/// 'ccadical_assume': 'Solver::assume'.
#[no_mangle]
pub extern "C" fn ccadical_assume(wrapper: *mut CcWrapper, lit: c_int) {
    if let Some(w) = unsafe { wrapper_mut(wrapper) } {
        w.solver.assume(lit);
    }
}

/// 'ccadical_solve' ('ccadical_sat' macro): 'Solver::solve'.
#[no_mangle]
pub extern "C" fn ccadical_solve(wrapper: *mut CcWrapper) -> c_int {
    match unsafe { wrapper_mut(wrapper) } {
        Some(w) => w.solver.solve(),
        None => 0,
    }
}

/// Additive alias for the header macro 'ccadical_sat'.
#[no_mangle]
pub extern "C" fn ccadical_sat(wrapper: *mut CcWrapper) -> c_int {
    ccadical_solve(wrapper)
}

/// 'ccadical_val' ('ccadical_deref' macro): 'Solver::val' with the
/// C++ default 'use_default = true'.
#[no_mangle]
pub extern "C" fn ccadical_val(wrapper: *mut CcWrapper, lit: c_int) -> c_int {
    match unsafe { wrapper_ref(wrapper) } {
        Some(w) => w.solver.val(lit, true),
        None => 0,
    }
}

/// Additive alias for the header macro 'ccadical_deref'.
#[no_mangle]
pub extern "C" fn ccadical_deref(wrapper: *mut CcWrapper, lit: c_int) -> c_int {
    ccadical_val(wrapper, lit)
}

/// 'ccadical_failed': 'Solver::failed' as 1/0.
#[no_mangle]
pub extern "C" fn ccadical_failed(wrapper: *mut CcWrapper, lit: c_int) -> c_int {
    match unsafe { wrapper_ref(wrapper) } {
        Some(w) => {
            if w.solver.failed(lit) {
                1
            } else {
                0
            }
        }
        None => 0,
    }
}

/// 'ccadical_constrain': 'Solver::constrain'.
#[no_mangle]
pub extern "C" fn ccadical_constrain(wrapper: *mut CcWrapper, lit: c_int) {
    if let Some(w) = unsafe { wrapper_mut(wrapper) } {
        w.solver.constrain(lit);
    }
}

/// 'ccadical_constraint_failed': 'Solver::constraint_failed' as 1/0.
#[no_mangle]
pub extern "C" fn ccadical_constraint_failed(wrapper: *mut CcWrapper) -> c_int {
    match unsafe { wrapper_ref(wrapper) } {
        Some(w) => {
            if w.solver.constraint_failed() {
                1
            } else {
                0
            }
        }
        None => 0,
    }
}

/// 'ccadical_set_option': 'Solver::set' (the bool result is dropped,
/// as upstream 'ccadical_set_option' returns void).
#[no_mangle]
pub extern "C" fn ccadical_set_option(
    wrapper: *mut CcWrapper,
    name: *const c_char,
    val: c_int,
) {
    let (w, name) = match (unsafe { wrapper_mut(wrapper) }, c_string(name)) {
        (Some(w), Some(name)) => (w, name),
        _ => return,
    };
    w.solver.set(&name, val);
}

/// 'ccadical_options': a fresh leaked array with one entry per
/// 'crate::options::TABLE' option (upstream ignores the wrapper
/// and leaks its 'new COption[...]' likewise; see the header
/// comment).  '*len' receives the number of entries when non-null.
#[no_mangle]
pub extern "C" fn ccadical_options(
    _wrapper: *mut CcWrapper,
    len: *mut usize,
) -> *mut COption {
    let names: Vec<CString> = TABLE
        .iter()
        .map(|entry| CString::new(entry.name).unwrap_or_default())
        .collect();
    let names: &'static mut Vec<CString> = Box::leak(Box::new(names));
    let options: Vec<COption> = TABLE
        .iter()
        .zip(names.iter())
        .map(|(entry, cname)| COption {
            name: cname.as_ptr(),
            def: entry.def,
            lo: entry.lo,
            hi: entry.hi,
        })
        .collect();
    let count = options.len();
    let ptr = Box::leak(options.into_boxed_slice()).as_mut_ptr();
    if !len.is_null() {
        unsafe {
            *len = count;
        }
    }
    ptr
}

/// 'ccadical_limit': 'Solver::limit' with the 'int64_t' value
/// clamped to 'i32' (see the header comment).
#[no_mangle]
pub extern "C" fn ccadical_limit(
    wrapper: *mut CcWrapper,
    name: *const c_char,
    limit: i64,
) {
    let (w, name) = match (unsafe { wrapper_mut(wrapper) }, c_string(name)) {
        (Some(w), Some(name)) => (w, name),
        _ => return,
    };
    let clamped = limit.clamp(i32::MIN as i64, i32::MAX as i64) as c_int;
    w.solver.limit(&name, clamped);
}

/// 'ccadical_get_option': 'Solver::get'.
#[no_mangle]
pub extern "C" fn ccadical_get_option(
    wrapper: *mut CcWrapper,
    name: *const c_char,
) -> c_int {
    let (w, name) = match (unsafe { wrapper_ref(wrapper) }, c_string(name)) {
        (Some(w), Some(name)) => (w, name),
        _ => return 0,
    };
    w.solver.get(&name)
}

/// 'ccadical_print_statistics': 'Solver::statistics'.
#[no_mangle]
pub extern "C" fn ccadical_print_statistics(wrapper: *mut CcWrapper) {
    if let Some(w) = unsafe { wrapper_mut(wrapper) } {
        w.solver.statistics();
    }
}

/// 'ccadical_active': 'Solver::active' widened to 'int64_t'.
#[no_mangle]
pub extern "C" fn ccadical_active(wrapper: *mut CcWrapper) -> i64 {
    match unsafe { wrapper_ref(wrapper) } {
        Some(w) => w.solver.active() as i64,
        None => 0,
    }
}

/// 'ccadical_irredundant': 'Solver::irredundant'.
#[no_mangle]
pub extern "C" fn ccadical_irredundant(wrapper: *mut CcWrapper) -> i64 {
    match unsafe { wrapper_ref(wrapper) } {
        Some(w) => w.solver.irredundant(),
        None => 0,
    }
}

/// 'ccadical_fixed': 'Solver::fixed'.
#[no_mangle]
pub extern "C" fn ccadical_fixed(wrapper: *mut CcWrapper, lit: c_int) -> c_int {
    match unsafe { wrapper_ref(wrapper) } {
        Some(w) => w.solver.fixed(lit),
        None => 0,
    }
}

/// 'ccadical_set_terminate': store the callback and connect it on
/// the solver, or disconnect for a null callback.
#[no_mangle]
pub extern "C" fn ccadical_set_terminate(
    wrapper: *mut CcWrapper,
    state: *mut c_void,
    terminate: Option<CcTerminateCallback>,
) {
    let w = match unsafe { wrapper_mut(wrapper) } {
        Some(w) => w,
        None => return,
    };
    w.terminator_state = state;
    w.terminator = terminate;
    match terminate {
        Some(callback) => {
            w.solver.connect_terminator(Box::new(CcTerminator { state, callback }));
        }
        None => w.solver.disconnect_terminator(),
    }
}

/// 'ccadical_set_learn': store the callback and connect it on the
/// solver, or recompute the connection for a null callback (see
/// the header comment).
#[no_mangle]
pub extern "C" fn ccadical_set_learn(
    wrapper: *mut CcWrapper,
    state: *mut c_void,
    max_length: c_int,
    learn: Option<CcLearnCallback>,
) {
    let w = match unsafe { wrapper_mut(wrapper) } {
        Some(w) => w,
        None => return,
    };
    w.learner_state = state;
    w.learner_max_length = max_length;
    w.learner = learn;
    w.learner_buffer.clear();
    w.sync_learner_connection();
}

/// 'ccadical_set_learn2': like 'ccadical_set_learn' for the
/// length-carrying callback.
#[no_mangle]
pub extern "C" fn ccadical_set_learn2(
    wrapper: *mut CcWrapper,
    state: *mut c_void,
    max_length: c_int,
    learn: Option<CcLearn2Callback>,
) {
    let w = match unsafe { wrapper_mut(wrapper) } {
        Some(w) => w,
        None => return,
    };
    w.learner2_state = state;
    w.learner2_max_length = max_length;
    w.learner2 = learn;
    w.learner2_buffer.clear();
    w.sync_learner_connection();
}

/// 'ccadical_set_fixed_listener': store the callback and connect
/// it on the solver, or disconnect for a null callback.
#[no_mangle]
pub extern "C" fn ccadical_set_fixed_listener(
    wrapper: *mut CcWrapper,
    state: *mut c_void,
    fixed: Option<CcFixedCallback>,
) {
    let w = match unsafe { wrapper_mut(wrapper) } {
        Some(w) => w,
        None => return,
    };
    w.fixed_state = state;
    w.fixed_listener = fixed;
    match fixed {
        Some(callback) => {
            w.solver
                .connect_fixed_listener(Box::new(CcFixedListener { state, callback }));
        }
        None => w.solver.disconnect_fixed_listener(),
    }
}

/// 'ccadical_freeze': 'Solver::freeze'.
#[no_mangle]
pub extern "C" fn ccadical_freeze(wrapper: *mut CcWrapper, lit: c_int) {
    if let Some(w) = unsafe { wrapper_mut(wrapper) } {
        w.solver.freeze(lit);
    }
}

/// 'ccadical_frozen': 'Solver::frozen' as 1/0.
#[no_mangle]
pub extern "C" fn ccadical_frozen(wrapper: *mut CcWrapper, lit: c_int) -> c_int {
    match unsafe { wrapper_ref(wrapper) } {
        Some(w) => {
            if w.solver.frozen(lit) {
                1
            } else {
                0
            }
        }
        None => 0,
    }
}

/// 'ccadical_melt': 'Solver::melt'.
#[no_mangle]
pub extern "C" fn ccadical_melt(wrapper: *mut CcWrapper, lit: c_int) {
    if let Some(w) = unsafe { wrapper_mut(wrapper) } {
        w.solver.melt(lit);
    }
}

/// 'ccadical_trace_proof': 'Solver::trace_proof' (no 'FILE*'
/// variant exists in the Rust solver; see the header comment).
/// Returns 1 on success, 0 otherwise.
#[no_mangle]
pub extern "C" fn ccadical_trace_proof(
    wrapper: *mut CcWrapper,
    file: *mut c_void,
    path: *const c_char,
) -> c_int {
    let (w, path) = match (unsafe { wrapper_mut(wrapper) }, c_string(path)) {
        (Some(w), Some(path)) => (w, path),
        _ => return 0,
    };
    let to_stdout = path == "<stdout>"
        || (!file.is_null() && unsafe { fileno(file) } == 1);
    let ok = if to_stdout {
        w.solver.trace_proof_stdout()
    } else {
        w.solver.trace_proof(&path)
    };
    if ok {
        1
    } else {
        0
    }
}

/// 'ccadical_close_proof': 'Solver::close_proof_trace' with
/// 'print = false' (the C++ default), guarded so a missing or
/// already closed trace is a no-op (see the header comment).
#[no_mangle]
pub extern "C" fn ccadical_close_proof(wrapper: *mut CcWrapper) {
    if let Some(w) = unsafe { wrapper_mut(wrapper) } {
        if w.solver.proof_trace_open() {
            w.solver.close_proof_trace(false);
        }
    }
}

/// 'ccadical_conclude': 'Solver::conclude'.
#[no_mangle]
pub extern "C" fn ccadical_conclude(wrapper: *mut CcWrapper) {
    if let Some(w) = unsafe { wrapper_mut(wrapper) } {
        w.solver.conclude();
    }
}

/// 'ccadical_terminate': 'Solver::terminate'.
#[no_mangle]
pub extern "C" fn ccadical_terminate(wrapper: *mut CcWrapper) {
    if let Some(w) = unsafe { wrapper_mut(wrapper) } {
        w.solver.terminate();
    }
}

/// 'ccadical_simplify': 'Solver::simplify' with the C++ default
/// of 3 rounds.
#[no_mangle]
pub extern "C" fn ccadical_simplify(wrapper: *mut CcWrapper) -> c_int {
    match unsafe { wrapper_mut(wrapper) } {
        Some(w) => w.solver.simplify(3),
        None => 0,
    }
}

/// 'ccadical_vars': 'Solver::vars'.
#[no_mangle]
pub extern "C" fn ccadical_vars(wrapper: *mut CcWrapper) -> c_int {
    match unsafe { wrapper_mut(wrapper) } {
        Some(w) => w.solver.vars(),
        None => 0,
    }
}

/// 'ccadical_declare_more_variables':
/// 'Solver::declare_more_variables'.
#[no_mangle]
pub extern "C" fn ccadical_declare_more_variables(
    wrapper: *mut CcWrapper,
    number_of_vars: c_int,
) -> c_int {
    match unsafe { wrapper_mut(wrapper) } {
        Some(w) => w.solver.declare_more_variables(number_of_vars),
        None => 0,
    }
}

/// 'ccadical_declare_one_more_variable':
/// 'Solver::declare_one_more_variable'.
#[no_mangle]
pub extern "C" fn ccadical_declare_one_more_variable(
    wrapper: *mut CcWrapper,
) -> c_int {
    match unsafe { wrapper_mut(wrapper) } {
        Some(w) => w.solver.declare_one_more_variable(),
        None => 0,
    }
}

/// 'ccadical_phase': 'Solver::phase'.
#[no_mangle]
pub extern "C" fn ccadical_phase(wrapper: *mut CcWrapper, lit: c_int) {
    if let Some(w) = unsafe { wrapper_mut(wrapper) } {
        w.solver.phase(lit);
    }
}

/// 'ccadical_unphase': 'Solver::unphase'.
#[no_mangle]
pub extern "C" fn ccadical_unphase(wrapper: *mut CcWrapper, lit: c_int) {
    if let Some(w) = unsafe { wrapper_mut(wrapper) } {
        w.solver.unphase(lit);
    }
}

/*========================================================================*/

#[cfg(test)]
mod tests {
    use super::*;

    fn init() -> *mut CcWrapper {
        let w = ccadical_init();
        assert!(!w.is_null());
        w
    }

    fn release(w: *mut CcWrapper) {
        ccadical_release(w);
    }

    fn add_clause(w: *mut CcWrapper, lits: &[i32]) {
        for &lit in lits {
            ccadical_add(w, lit);
        }
        ccadical_add(w, 0);
    }

    fn cname(s: &str) -> CString {
        CString::new(s).unwrap()
    }

    extern "C" fn flag_terminate(state: *mut c_void) -> c_int {
        unsafe { *(state as *const c_int) }
    }

    extern "C" fn always_terminate(_state: *mut c_void) -> c_int {
        1
    }

    #[repr(C)]
    struct LearnRecord {
        count: i32,
        len: i32,
        first: i32,
        second: i32,
    }

    impl LearnRecord {
        fn new() -> Self {
            LearnRecord {
                count: 0,
                len: -1,
                first: 0,
                second: 0,
            }
        }
    }

    extern "C" fn record_learn(state: *mut c_void, clause: *mut c_int) {
        // Zero-terminated clause ('set_learn' interface).
        unsafe {
            let rec = &mut *(state as *mut LearnRecord);
            rec.count += 1;
            rec.len = 0;
            let mut p = clause;
            loop {
                let lit = *p;
                if lit == 0 {
                    break;
                }
                if rec.len == 0 {
                    rec.first = lit;
                } else if rec.len == 1 {
                    rec.second = lit;
                }
                rec.len += 1;
                p = p.add(1);
            }
        }
    }

    extern "C" fn record_learn2(
        state: *mut c_void,
        clause: *const i32,
        len: i32,
        proofmeta: *mut c_void,
    ) {
        assert!(proofmeta.is_null());
        unsafe {
            let rec = &mut *(state as *mut LearnRecord);
            rec.count += 1;
            rec.len = len;
            rec.first = if len > 0 { *clause } else { 0 };
            rec.second = if len > 1 { *clause.add(1) } else { 0 };
        }
    }

    extern "C" fn record_fixed(state: *mut c_void, fixed: i32) {
        unsafe {
            *(state as *mut i32) = fixed;
        }
    }

    fn count_learner(state: *mut c_void, _clause: *mut c_int) {
        unsafe {
            *(state as *mut i32) += 1;
        }
    }

    extern "C" fn counting_learn(state: *mut c_void, clause: *mut c_int) {
        count_learner(state, clause);
    }

    #[test]
    fn test_signature_and_null_safety() {
        let sig = ccadical_signature();
        assert!(!sig.is_null());
        let s = unsafe { CStr::from_ptr(sig) }.to_str().unwrap();
        assert_eq!(s, Solver::signature());

        // Release of null mirrors 'delete nullptr'.
        ccadical_release(std::ptr::null_mut());
        ccadical_reset(std::ptr::null_mut());

        // Null wrapper: defensive no-ops / zeroes (see header note).
        assert_eq!(ccadical_solve(std::ptr::null_mut()), 0);
        assert_eq!(ccadical_val(std::ptr::null_mut(), 1), 0);
        assert_eq!(ccadical_failed(std::ptr::null_mut(), 1), 0);
        assert_eq!(ccadical_get_option(std::ptr::null_mut(), cname("quiet").as_ptr()), 0);
        assert_eq!(ccadical_active(std::ptr::null_mut()), 0);
        assert_eq!(ccadical_irredundant(std::ptr::null_mut()), 0);
        ccadical_add(std::ptr::null_mut(), 1);
        ccadical_assume(std::ptr::null_mut(), 1);
        ccadical_constrain(std::ptr::null_mut(), 1);
        ccadical_set_option(std::ptr::null_mut(), cname("quiet").as_ptr(), 1);
        ccadical_limit(std::ptr::null_mut(), cname("conflicts").as_ptr(), 1);
        ccadical_set_terminate(std::ptr::null_mut(), std::ptr::null_mut(), None);
        ccadical_close_proof(std::ptr::null_mut());
        ccadical_terminate(std::ptr::null_mut());
        ccadical_print_statistics(std::ptr::null_mut());
    }

    #[test]
    fn test_solve_sat_and_values() {
        let w = init();
        // (1) (-1 2): SAT with x1 = x2 = true.
        add_clause(w, &[1]);
        add_clause(w, &[-1, 2]);
        assert_eq!(ccadical_solve(w), 10);
        assert_eq!(ccadical_val(w, 1), 1);
        assert_eq!(ccadical_val(w, 2), 2);
        // Upstream IPASIR 'ival' semantics: 'val(lit) == val(-lit)',
        // the true literal under the assignment ('external.hpp').
        assert_eq!(ccadical_val(w, -1), 1);
        assert_eq!(ccadical_val(w, -2), 2);
        assert_eq!(ccadical_deref(w, 2), 2); // macro alias
        ccadical_conclude(w);
        release(w);
    }

    #[test]
    fn test_solve_unsat_and_failed_assumptions() {
        let w = init();
        // (1) (2): assuming -1 contradicts the first unit, the
        // assumption 2 is in the core resp. not.
        add_clause(w, &[1]);
        add_clause(w, &[2]);
        ccadical_assume(w, -1);
        ccadical_assume(w, 2);
        assert_eq!(ccadical_solve(w), 20);
        assert_eq!(ccadical_failed(w, -1), 1);
        assert_eq!(ccadical_failed(w, 2), 0);
        ccadical_conclude(w);
        release(w);

        // Plain UNSAT without assumptions.
        let w = init();
        add_clause(w, &[1]);
        add_clause(w, &[-1]);
        assert_eq!(ccadical_sat(w), 20); // macro alias
        release(w);
    }

    #[test]
    fn test_set_and_get_option_and_limit() {
        let w = init();
        let quiet = cname("quiet");
        ccadical_set_option(w, quiet.as_ptr(), 1);
        assert_eq!(ccadical_get_option(w, quiet.as_ptr()), 1);
        ccadical_set_option(w, quiet.as_ptr(), 0);
        assert_eq!(ccadical_get_option(w, quiet.as_ptr()), 0);
        // Invalid names: get yields 0, set/limit are no-ops.
        let bogus = cname("no-such-option");
        assert_eq!(ccadical_get_option(w, bogus.as_ptr()), 0);
        ccadical_set_option(w, bogus.as_ptr(), 1);
        let conflicts = cname("conflicts");
        ccadical_limit(w, conflicts.as_ptr(), 10);
        ccadical_limit(w, bogus.as_ptr(), 10);
        ccadical_limit(w, conflicts.as_ptr(), i64::MAX); // clamped
        ccadical_limit(w, conflicts.as_ptr(), -1); // back to unlimited
        // Null name.
        assert_eq!(ccadical_get_option(w, std::ptr::null()), 0);
        ccadical_set_option(w, std::ptr::null(), 1);
        ccadical_limit(w, std::ptr::null(), 1);
        release(w);
    }

    #[test]
    fn test_options_array() {
        let w = init();
        let mut len: usize = 0;
        let opts = ccadical_options(w, &mut len);
        assert!(!opts.is_null());
        assert_eq!(len, TABLE.len());
        let slice = unsafe { std::slice::from_raw_parts(opts, len) };
        let quiet_entry = TABLE.iter().find(|e| e.name == "quiet").unwrap();
        let quiet = slice
            .iter()
            .find(|o| {
                unsafe { CStr::from_ptr(o.name) }.to_str() == Ok("quiet")
            })
            .expect("quiet option");
        assert_eq!(quiet.def, quiet_entry.def);
        assert_eq!(quiet.lo, quiet_entry.lo);
        assert_eq!(quiet.hi, quiet_entry.hi);
        // Every entry's fields match the static table, in order.
        for (opt, entry) in slice.iter().zip(TABLE.iter()) {
            assert_eq!(
                unsafe { CStr::from_ptr(opt.name) }.to_str(),
                Ok(entry.name)
            );
            assert_eq!((opt.def, opt.lo, opt.hi), (entry.def, entry.lo, entry.hi));
        }
        // Upstream ignores the wrapper: null works too, and a null
        // length pointer is tolerated here.
        let mut len2: usize = 0;
        assert!(!ccadical_options(std::ptr::null_mut(), &mut len2).is_null());
        assert_eq!(len2, TABLE.len());
        assert!(!ccadical_options(w, std::ptr::null_mut()).is_null());
        release(w);
    }

    #[test]
    fn test_terminate_callback_is_effective() {
        // Pigeonhole 4 pigeons / 3 holes (UNSAT), via the C API.
        let w = init();
        ccadical_set_option(w, cname("quiet").as_ptr(), 1);
        let npigeons = 4i32;
        let nholes = 3i32;
        let var = |p: i32, h: i32| p * nholes + h + 1;
        for p in 0..npigeons {
            let clause: Vec<i32> = (0..nholes).map(|h| var(p, h)).collect();
            add_clause(w, &clause);
        }
        for h in 0..nholes {
            for p in 0..npigeons {
                for q in (p + 1)..npigeons {
                    add_clause(w, &[-var(p, h), -var(q, h)]);
                }
            }
        }
        // Always-true terminator connected through the solver
        // interrupts the solve (result 0).
        ccadical_set_terminate(w, std::ptr::null_mut(), Some(always_terminate));
        assert_eq!(ccadical_solve(w), 0, "terminate callback was not effective");
        // Disconnected (null), the same formula is UNSAT (20).
        ccadical_set_terminate(w, std::ptr::null_mut(), None);
        assert_eq!(ccadical_solve(w), 20);
        release(w);
    }

    #[test]
    fn test_learner_and_fixed_adapters_directly() {
        // Wrapper helpers mirror 'Wrapper::learn'/'learning'/
        // 'notify_fixed_assignment' of 'ccadical.cpp'.
        let w = init();
        let wrapper = unsafe { &mut *w };

        // Terminate storage.
        let mut flag: c_int = 0;
        ccadical_set_terminate(
            w,
            &mut flag as *mut c_int as *mut c_void,
            Some(flag_terminate),
        );
        assert!(!wrapper.terminate_requested());
        flag = 1;
        assert!(wrapper.terminate_requested());
        ccadical_set_terminate(w, std::ptr::null_mut(), None);
        assert!(!wrapper.terminate_requested());

        // set_learn: zero-terminated clause, size filter faithful.
        let mut rec = LearnRecord::new();
        let recp = &mut rec as *mut LearnRecord as *mut c_void;
        ccadical_set_learn(w, recp, 3, Some(record_learn));
        assert!(wrapper.learning(3));
        assert!(!wrapper.learning(4));
        wrapper.learn_lit(5);
        wrapper.learn_lit(-6);
        assert_eq!(rec.count, 0); // not yet terminated by 0
        wrapper.learn_lit(0);
        assert_eq!((rec.count, rec.len, rec.first, rec.second), (1, 2, 5, -6));

        // set_learn2 additionally: length excludes the terminator.
        let mut rec2 = LearnRecord::new();
        let rec2p = &mut rec2 as *mut LearnRecord as *mut c_void;
        ccadical_set_learn2(w, rec2p, 10, Some(record_learn2));
        wrapper.learn_lit(7);
        wrapper.learn_lit(0);
        assert_eq!((rec2.count, rec2.len, rec2.first), (1, 1, 7));
        // Both callbacks saw the clause (upstream feeds both).
        assert_eq!(rec.count, 2);

        // Disconnecting only learner2 keeps learner connected
        // (recomputed connection; see the header comment).
        ccadical_set_learn2(w, std::ptr::null_mut(), 0, None);
        wrapper.learn_lit(9);
        wrapper.learn_lit(0);
        assert_eq!(rec.count, 3);
        assert_eq!(rec2.count, 1);
        ccadical_set_learn(w, std::ptr::null_mut(), 0, None);
        assert!(!wrapper.learning(1));
        wrapper.learn_lit(4);
        wrapper.learn_lit(0);
        assert_eq!(rec.count, 3);

        // Fixed listener storage/helper.
        let mut fixed_slot: i32 = 0;
        ccadical_set_fixed_listener(
            w,
            &mut fixed_slot as *mut i32 as *mut c_void,
            Some(record_fixed),
        );
        wrapper.notify_fixed(-7);
        assert_eq!(fixed_slot, -7);
        ccadical_set_fixed_listener(w, std::ptr::null_mut(), None);
        wrapper.notify_fixed(3);
        assert_eq!(fixed_slot, -7);

        release(w);
    }

    #[test]
    fn test_learner_callback_during_solve() {
        // The connected learner (not just the wrapper helper) must
        // be invoked by the solver on a formula requiring search.
        let w = init();
        ccadical_set_option(w, cname("quiet").as_ptr(), 1);
        let mut learned: i32 = 0;
        ccadical_set_learn(
            w,
            &mut learned as *mut i32 as *mut c_void,
            1000,
            Some(counting_learn),
        );
        // Pigeonhole 4/3 again (UNSAT; needs learned clauses or at
        // least solver-internal learning activity to export).
        let nholes = 3i32;
        let var = |p: i32, h: i32| p * nholes + h + 1;
        for p in 0..4 {
            let clause: Vec<i32> = (0..nholes).map(|h| var(p, h)).collect();
            add_clause(w, &clause);
        }
        for h in 0..nholes {
            for p in 0..4 {
                for q in (p + 1)..4 {
                    add_clause(w, &[-var(p, h), -var(q, h)]);
                }
            }
        }
        assert_eq!(ccadical_solve(w), 20);
        assert!(learned > 0, "learner callback never invoked during solve");
        ccadical_set_learn(w, std::ptr::null_mut(), 0, None);
        release(w);
    }

    #[test]
    fn test_constrain_and_constraint_failed() {
        let w = init();
        // The formula's only model is (1, 2); the constraint clause
        // (-1 -2), which exists only for the next solve, excludes
        // it ('cadical.hpp': constrain has 'add' functionality).
        add_clause(w, &[1, 2]);
        add_clause(w, &[-1, 2]);
        add_clause(w, &[1, -2]);
        ccadical_constrain(w, -1);
        ccadical_constrain(w, -2);
        ccadical_constrain(w, 0);
        assert_eq!(ccadical_solve(w), 20);
        assert_eq!(ccadical_constraint_failed(w), 1);
        release(w);
    }

    #[test]
    fn test_freeze_frozen_melt_fixed_and_phases() {
        let w = init();
        add_clause(w, &[1]);
        // A unit added at the top level fixes the variable.
        assert_eq!(ccadical_fixed(w, 1), 1);
        add_clause(w, &[-1, 2, 3]);
        assert_eq!(ccadical_frozen(w, 2), 0);
        ccadical_freeze(w, 2);
        assert_eq!(ccadical_frozen(w, 2), 1);
        ccadical_melt(w, 2);
        assert_eq!(ccadical_frozen(w, 2), 0);
        ccadical_phase(w, -3);
        ccadical_unphase(w, -3);
        assert_eq!(ccadical_solve(w), 10);
        assert_eq!(ccadical_val(w, 1), 1);
        release(w);
    }

    #[test]
    fn test_vars_declare_and_counts() {
        let w = init();
        assert_eq!(ccadical_declare_one_more_variable(w), 1);
        assert_eq!(ccadical_declare_more_variables(w, 2), 3);
        assert_eq!(ccadical_vars(w), 3);
        add_clause(w, &[1, 2, 3]);
        add_clause(w, &[-1]);
        assert!(ccadical_active(w) >= 0);
        assert!(ccadical_irredundant(w) >= 0);
        assert_eq!(ccadical_solve(w), 10);
        let val1 = ccadical_val(w, 1);
        assert!(val1 == 1 || val1 == -1);
        release(w);
    }

    #[test]
    fn test_simplify_statistics_and_terminate() {
        let w = init();
        ccadical_set_option(w, cname("quiet").as_ptr(), 1);
        add_clause(w, &[1]);
        add_clause(w, &[-1, 2]);
        // Preprocessing-only simplification does not decide this
        // formula (inconclusive 0), but must not report UNSAT.
        let res = ccadical_simplify(w);
        assert!(res == 0 || res == 10, "unexpected simplify result {}", res);
        assert_eq!(ccadical_solve(w), 10);
        ccadical_print_statistics(w); // quiet: prints nothing, no crash
        ccadical_terminate(w); // asynchronous flag only
        release(w);
    }

    #[test]
    fn test_trace_and_close_proof() {
        let w = init();
        let mut path = std::env::temp_dir();
        path.push(format!(
            "cadical-ccadical-test-{}.proof",
            std::process::id()
        ));
        let cpath = CString::new(path.to_str().unwrap()).unwrap();
        // Must be called right after initialization (CONFIGURING).
        assert_eq!(
            ccadical_trace_proof(w, std::ptr::null_mut(), cpath.as_ptr()),
            1
        );
        add_clause(w, &[1]);
        add_clause(w, &[-1]);
        assert_eq!(ccadical_solve(w), 20);
        ccadical_close_proof(w);
        // Second close is a no-op.
        ccadical_close_proof(w);
        let content = std::fs::read_to_string(&path).unwrap_or_default();
        assert!(!content.is_empty(), "proof file is empty");
        let _ = std::fs::remove_file(&path);
        release(w);

        // Null path / null wrapper fail cleanly.
        let w = init();
        assert_eq!(
            ccadical_trace_proof(w, std::ptr::null_mut(), std::ptr::null()),
            0
        );
        assert_eq!(
            ccadical_trace_proof(
                std::ptr::null_mut(),
                std::ptr::null_mut(),
                cpath.as_ptr()
            ),
            0
        );
        // Close without tracing: no-op (upstream would abort).
        ccadical_close_proof(w);
        release(w);
    }
}
