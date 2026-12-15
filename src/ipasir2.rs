// Ported from legacy/src/ipasir2.cpp and legacy/src/ipasir2.h
// (the IPASIR-2 re-entrant incremental SAT solver C API), on top of
// the 'ccadical' C wrapper layer of 'legacy/src/ccadical.cpp' /
// 'ccadical.h' (whose Rust port in 'src/ccadical.rs' is still a stub).
//
// The C++ implementation is a thin layer over the 'ccadical_*'
// functions, which in turn forward to the C++ 'Solver' API
// ('add'/'assume'/'solve'/'val'/'failed'/'set' plus the internal
// 'Wrapper' holding the terminator/learner/fixed-listener
// callbacks).  This port therefore wraps 'crate::solver::Solver'
// directly and keeps an equivalent wrapper object ('Ipasir2Solver',
// the analogue of the C++ 'Wrapper'/'CCaDiCaL') behind the opaque
// 'void *' solver handles.
//
// Deviations from the C++ code:
//  * The terminate/export/fixed callbacks are both *stored* in the
//    wrapper (with the 'ccadical.cpp' 'Wrapper' helper methods
//    'terminate_requested'/'learning'/'learn_lit'/'notify_fixed'
//    ported here, as in 'ccadical.cpp') and connected to the
//    'Solver' through the 'connect_terminator'/'connect_learner'/
//    'connect_fixed_listener' methods of 'solver.rs' (or
//    disconnected for a null callback), exactly as
//    'ccadical_set_terminate'/'ccadical_set_learn2'/
//    'ccadical_set_fixed_listener' do upstream.  The connected
//    objects are the small owned adapter structs below (holding
//    copies of the state/callback pointers), mirroring the C++
//    'Wrapper' object that implements the three callback traits.
//  * The C++ 'ipasir2_options' returns a pointer to a local
//    'std::vector' that is destroyed on return (dangling pointer),
//    preceded by two zero-initialized 'extra' slots and with a count
//    that does not match the array layout; it also leaks the
//    'ccadical_options' array.  Those bugs are not reproduced: the
//    options array (one entry per 'crate::options::TABLE' option,
//    with the same min/max/max_state/tunable/indexed rules as in
//    C++) is built once and owned by the wrapper, and its entries
//    have NUL-terminated names.  The 'handle' field of each option
//    holds a pointer to the same trampoline function the C++ code
//    stores there (a function pointer cast to 'void const *').
//  * Null/out-of-range arguments return 'IPASIR2_E_INVALID_ARGUMENT'
//    (and the state machine of 'ipasir2.h' is tracked in the
//    wrapper: CONFIG < INPUT = SAT = UNSAT < SOLVING, with
//    'ipasir2_solve' reporting 'IPASIR2_E_INVALID_STATE' while
//    SOLVING, 'ipasir2_value' requiring SAT, 'ipasir2_failed'
//    requiring UNSAT and an assumption of the last solve, and
//    'ipasir2_set_option' checking the option's range and
//    'max_state').  The C++ implementation performs none of these
//    checks and always returns 'IPASIR2_E_OK' (except
//    'ipasir2_set_import', which always returns
//    'IPASIR2_E_UNSUPPORTED', faithfully kept below); the checks
//    follow the documented header contract instead of crashing on
//    null pointers.  'ipasir2_release' of a null solver returns
//    'IPASIR2_E_OK', mirroring C++ 'delete nullptr'.
//  * 'ipasir2.h' declares 'ipasir2_value' but 'ipasir2.cpp' defines
//    'ipasir2_val'; both names are provided here (the latter as in
//    the C++ implementation, the former as in the header).
//    'ipasir2_set_delete' is declared in the header but has no C++
//    implementation (there is no delete-callback support in the
//    'ccadical' layer); it is provided here and returns
//    'IPASIR2_E_UNSUPPORTED' when a callback is given.
//  * 'forgetable' clause arguments and proof metadata are ignored,
//    as in the C++ implementation (the corresponding parameters are
//    unnamed there).  'Wrapper::learn' in 'ccadical.cpp' passes the
//    terminating zero as part of the exported clause length (and
//    reads the length from the wrong learner buffer); here the
//    length excludes the terminator, as documented in 'ipasir2.h',
//    and 'max_length == -1' exports clauses of every size, also as
//    documented (the C++ 'learning' check 'size <= max_length'
//    would reject everything for -1).

use crate::options::TABLE;
use crate::solver::{FixedAssignmentListener, Learner, Solver, Terminator};
use std::ffi::{c_char, c_int, c_void, CStr, CString};
use std::sync::OnceLock;

/*========================================================================*/
// Types of 'ipasir2.h'.

/// IPASIR-2 error codes ('ipasir2_errorcode').
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(i32)]
pub enum Ipasir2ErrorCode {
    Ok = 0,
    Unknown = 1,
    Unsupported = 2,
    UnsupportedArgument = 3,
    UnsupportedOption = 4,
    InvalidState = 5,
    InvalidArgument = 6,
    InvalidOptionValue = 7,
}

pub const IPASIR2_E_OK: Ipasir2ErrorCode = Ipasir2ErrorCode::Ok;
pub const IPASIR2_E_UNKNOWN: Ipasir2ErrorCode = Ipasir2ErrorCode::Unknown;
pub const IPASIR2_E_UNSUPPORTED: Ipasir2ErrorCode = Ipasir2ErrorCode::Unsupported;
pub const IPASIR2_E_UNSUPPORTED_ARGUMENT: Ipasir2ErrorCode =
    Ipasir2ErrorCode::UnsupportedArgument;
pub const IPASIR2_E_UNSUPPORTED_OPTION: Ipasir2ErrorCode =
    Ipasir2ErrorCode::UnsupportedOption;
pub const IPASIR2_E_INVALID_STATE: Ipasir2ErrorCode = Ipasir2ErrorCode::InvalidState;
pub const IPASIR2_E_INVALID_ARGUMENT: Ipasir2ErrorCode =
    Ipasir2ErrorCode::InvalidArgument;
pub const IPASIR2_E_INVALID_OPTION_VALUE: Ipasir2ErrorCode =
    Ipasir2ErrorCode::InvalidOptionValue;

/// States of the IPASIR-2 state machine ('ipasir2_state'), ordered
/// CONFIG < INPUT = SAT = UNSAT < SOLVING.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(i32)]
pub enum Ipasir2State {
    Config = 0,
    Input = 1,
    Sat = 2,
    Unsat = 3,
    Solving = 4,
}

pub const IPASIR2_S_CONFIG: Ipasir2State = Ipasir2State::Config;
pub const IPASIR2_S_INPUT: Ipasir2State = Ipasir2State::Input;
pub const IPASIR2_S_SAT: Ipasir2State = Ipasir2State::Sat;
pub const IPASIR2_S_UNSAT: Ipasir2State = Ipasir2State::Unsat;
pub const IPASIR2_S_SOLVING: Ipasir2State = Ipasir2State::Solving;

impl Ipasir2State {
    /// Rank in the partial order CONFIG < INPUT = SAT = UNSAT <
    /// SOLVING of 'ipasir2.h'.
    pub fn rank(&self) -> i32 {
        match self {
            Ipasir2State::Config => 0,
            Ipasir2State::Input | Ipasir2State::Sat | Ipasir2State::Unsat => 1,
            Ipasir2State::Solving => 2,
        }
    }
}

/// One configuration option ('ipasir2_option' in 'ipasir2.h').
/// 'handle' (in the C++ code a function pointer cast to
/// 'void const *') points to the option-setter trampoline below;
/// 'ipasir2_set_option' itself uses the option entry (the 'handle'
/// argument of the C API) and reads its 'name'.
#[repr(C)]
pub struct Ipasir2Option {
    pub name: *const c_char,
    pub min: i64,
    pub max: i64,
    pub max_state: Ipasir2State,
    pub tunable: c_int,
    pub indexed: c_int,
    pub handle: *const c_void,
}

/// Terminate callback: "int terminate(void *data)".
pub type Ipasir2TerminateCallback = extern "C" fn(data: *mut c_void) -> c_int;
/// Learned-clause export callback ('ipasir2_set_export').
pub type Ipasir2ExportCallback =
    extern "C" fn(data: *mut c_void, clause: *const i32, len: i32, proofmeta: *mut c_void);
/// Deleted-clause callback ('ipasir2_set_delete', header only).
pub type Ipasir2DeleteCallback =
    extern "C" fn(data: *mut c_void, clause: *const i32, len: i32, proofmeta: *mut c_void);
/// Clause import callback ('ipasir2_set_import').
pub type Ipasir2ImportCallback = extern "C" fn(data: *mut c_void);
/// Fixed-assignment callback ('ipasir2_set_fixed').
pub type Ipasir2FixedCallback = extern "C" fn(data: *mut c_void, fixed: i32);

/*========================================================================*/
// The wrapper behind the opaque solver handle (the C++ 'Wrapper' of
// 'ccadical.cpp' plus the IPASIR-2 state machine).

pub struct Ipasir2Solver {
    pub solver: Solver,
    pub state: Ipasir2State,
    /// Options array, built lazily by 'ipasir2_options' and owned by
    /// the wrapper (see the header comment).
    pub options: Box<[Ipasir2Option]>,
    /// Storage keeping the option names alive; their heap buffers
    /// (pointed to by 'options[i].name') outlive the 'Vec'.
    pub option_names: Vec<CString>,
    /// Assumptions of the last 'ipasir2_solve' call (for the
    /// 'ipasir2_failed' membership check of 'ipasir2.h').
    pub last_assumptions: Vec<i32>,

    pub terminator_state: *mut c_void,
    pub terminator: Option<Ipasir2TerminateCallback>,

    pub learner_state: *mut c_void,
    pub learner_max_length: c_int,
    pub learner: Option<Ipasir2ExportCallback>,
    /// Buffer accumulating one exported learned clause, terminated
    /// by a zero literal ('Wrapper::learner2' in 'ccadical.cpp').
    pub learner_buffer: Vec<i32>,

    pub fixed_state: *mut c_void,
    pub fixed_listener: Option<Ipasir2FixedCallback>,
}

impl Ipasir2Solver {
    /// Create a wrapper with a fresh 'Solver'.  Note that, unlike
    /// 'ipasir2_init', this does not set the 'factor' option.
    pub fn new() -> Self {
        Ipasir2Solver {
            solver: Solver::new(),
            state: Ipasir2State::Config,
            options: Box::default(),
            option_names: Vec::new(),
            last_assumptions: Vec::new(),
            terminator_state: std::ptr::null_mut(),
            terminator: None,
            learner_state: std::ptr::null_mut(),
            learner_max_length: 0,
            learner: None,
            learner_buffer: Vec::new(),
            fixed_state: std::ptr::null_mut(),
            fixed_listener: None,
        }
    }

    /// 'Wrapper::terminate' of 'ccadical.cpp': call the installed
    /// terminator, if any.
    pub fn terminate_requested(&self) -> bool {
        match self.terminator {
            None => false,
            Some(callback) => unsafe { callback(self.terminator_state) != 0 },
        }
    }

    /// 'Wrapper::learning' of 'ccadical.cpp': may a learned clause of
    /// the given size be exported?  A 'learner_max_length' of -1
    /// exports clauses of every size (see the header comment).
    pub fn learning(&self, size: i32) -> bool {
        match self.learner {
            None => false,
            Some(_) => {
                self.learner_max_length < 0 || size <= self.learner_max_length
            }
        }
    }

    /// 'Wrapper::learn' of 'ccadical.cpp' (learner2/export
    /// interface): accumulate literals until the terminating zero,
    /// then invoke the export callback with the clause (without the
    /// terminator in the length) and clear the buffer.
    pub fn learn_lit(&mut self, lit: i32) {
        if let Some(callback) = self.learner {
            self.learner_buffer.push(lit);
            if lit == 0 {
                let len = (self.learner_buffer.len() - 1) as i32;
                let clause = self.learner_buffer.as_ptr();
                let state = self.learner_state;
                unsafe {
                    callback(state, clause, len, std::ptr::null_mut());
                }
                self.learner_buffer.clear();
            }
        }
    }

    /// 'Wrapper::notify_fixed_assignment' of 'ccadical.cpp'.
    pub fn notify_fixed(&self, lit: i32) {
        if let Some(callback) = self.fixed_listener {
            unsafe {
                callback(self.fixed_state, lit);
            }
        }
    }

    /// Build the options array if it does not exist yet and return
    /// it.  Mirrors 'ipasir2_options' in 'ipasir2.cpp' (including
    /// the 'log'/'quiet'/'report'/'verbose' max_state exception and
    /// the setter trampoline as 'handle'), without its lifetime
    /// bugs (see the header comment).
    pub fn ensure_options(&mut self) -> &[Ipasir2Option] {
        if self.options.is_empty() {
            let mut options: Vec<Ipasir2Option> = Vec::with_capacity(TABLE.len());
            for entry in TABLE.iter() {
                // Option names in the static table are Rust strings
                // (not NUL-terminated); keep 'CString' storage alive
                // in the wrapper so 'name' stays valid.
                let cname = CString::new(entry.name).unwrap_or_default();
                self.option_names.push(cname);
                let name_ptr = self.option_names.last().unwrap().as_ptr();
                let max_state = match entry.name {
                    "log" | "quiet" | "report" | "verbose" => Ipasir2State::Solving,
                    _ => Ipasir2State::Config,
                };
                options.push(Ipasir2Option {
                    name: name_ptr,
                    min: entry.lo as i64,
                    max: entry.hi as i64,
                    max_state,
                    tunable: 1,
                    indexed: 0,
                    handle: ipasir2_option_setter as *const c_void,
                });
            }
            self.options = options.into_boxed_slice();
        }
        &self.options
    }
}

impl Default for Ipasir2Solver {
    fn default() -> Self {
        Self::new()
    }
}

/*========================================================================*/
// Owned adapter objects implementing the 'solver.rs' callback
// traits for the C callbacks stored in the wrapper (the role of
// the C++ 'Wrapper' struct in 'ccadical.cpp', which implements
// 'Terminator', 'Learner' and 'FixedAssignmentListener' and is
// itself passed to the connect methods).

struct Ipasir2Terminator {
    state: *mut c_void,
    callback: Ipasir2TerminateCallback,
}

impl Terminator for Ipasir2Terminator {
    fn terminate(&mut self) -> bool {
        (self.callback)(self.state) != 0
    }
}

struct Ipasir2Learner {
    state: *mut c_void,
    max_length: c_int,
    callback: Ipasir2ExportCallback,
    buffer: Vec<i32>,
}

impl Learner for Ipasir2Learner {
    fn learning(&mut self, size: i32) -> bool {
        // '-1' exports clauses of every size (see the header comment).
        self.max_length < 0 || size <= self.max_length
    }

    fn learn(&mut self, lit: i32) {
        self.buffer.push(lit);
        if lit == 0 {
            let len = (self.buffer.len() - 1) as i32;
            let clause = self.buffer.as_ptr();
            let state = self.state;
            let callback = self.callback;
            callback(state, clause, len, std::ptr::null_mut());
            self.buffer.clear();
        }
    }
}

struct Ipasir2FixedListener {
    state: *mut c_void,
    callback: Ipasir2FixedCallback,
}

impl FixedAssignmentListener for Ipasir2FixedListener {
    fn notify_fixed_assignment(&mut self, lit: i32) {
        (self.callback)(self.state, lit);
    }
}

/// The setter trampoline stored in every option's 'handle' field,
/// mirroring the C++ lambda converted to a function pointer:
/// 'ccadical_set_option (solver, opt->name, value)'.
extern "C" fn ipasir2_option_setter(
    solver: *mut c_void,
    opt: *const Ipasir2Option,
    value: i64,
) {
    let _ = ipasir2_set_option(solver, opt, value, 0);
}

unsafe fn wrapper_mut<'a>(solver: *mut c_void) -> Option<&'a mut Ipasir2Solver> {
    if solver.is_null() {
        None
    } else {
        Some(unsafe { &mut *(solver as *mut Ipasir2Solver) })
    }
}

unsafe fn wrapper_ref<'a>(solver: *const c_void) -> Option<&'a Ipasir2Solver> {
    if solver.is_null() {
        None
    } else {
        Some(unsafe { &*(solver as *const Ipasir2Solver) })
    }
}

/// NUL-terminated signature string ('Solver::signature()'; Rust
/// 'str' values are not NUL-terminated, so a cached 'CString' is
/// leaked into a static).
static SIGNATURE: OnceLock<CString> = OnceLock::new();

fn signature_cstring() -> &'static CString {
    SIGNATURE.get_or_init(|| CString::new(Solver::signature()).unwrap_or_default())
}

/*========================================================================*/
// The IPASIR-2 C API ('ipasir2.h' / 'ipasir2.cpp').

/// 'ipasir2_signature': '*signature' receives the library name and
/// version string.
#[no_mangle]
pub extern "C" fn ipasir2_signature(
    signature: *mut *const c_char,
) -> Ipasir2ErrorCode {
    if signature.is_null() {
        return IPASIR2_E_INVALID_ARGUMENT;
    }
    unsafe {
        *signature = signature_cstring().as_ptr();
    }
    IPASIR2_E_OK
}

/// 'ipasir2_init': create a solver (state CONFIG) and set the
/// 'factor' option to 0, as in the C++ implementation.
#[no_mangle]
pub extern "C" fn ipasir2_init(solver: *mut *mut c_void) -> Ipasir2ErrorCode {
    if solver.is_null() {
        return IPASIR2_E_INVALID_ARGUMENT;
    }
    let mut wrapper = Box::new(Ipasir2Solver::new());
    // 'ccadical_set_option (cadical, "factor", 0)' in C++.
    wrapper.solver.set("factor", 0);
    let ptr = Box::into_raw(wrapper) as *mut c_void;
    unsafe {
        *solver = ptr;
    }
    IPASIR2_E_OK
}

/// 'ipasir2_release': release all solver resources.  A null solver
/// is accepted, mirroring C++ 'delete nullptr' (see the header
/// comment); releasing while SOLVING is rejected per 'ipasir2.h'.
#[no_mangle]
pub extern "C" fn ipasir2_release(solver: *mut c_void) -> Ipasir2ErrorCode {
    if solver.is_null() {
        return IPASIR2_E_OK;
    }
    let wrapper = match unsafe { wrapper_ref(solver) } {
        Some(w) => w,
        None => return IPASIR2_E_INVALID_ARGUMENT,
    };
    if wrapper.state == Ipasir2State::Solving {
        return IPASIR2_E_INVALID_STATE;
    }
    drop(unsafe { Box::from_raw(solver as *mut Ipasir2Solver) });
    IPASIR2_E_OK
}

/// 'ipasir2_options': '*options' receives the (wrapper-owned) array
/// of supported options and '*count' its length.
#[no_mangle]
pub extern "C" fn ipasir2_options(
    solver: *mut c_void,
    options: *mut *const Ipasir2Option,
    count: *mut c_int,
) -> Ipasir2ErrorCode {
    if solver.is_null() || options.is_null() || count.is_null() {
        return IPASIR2_E_INVALID_ARGUMENT;
    }
    let wrapper = match unsafe { wrapper_mut(solver) } {
        Some(w) => w,
        None => return IPASIR2_E_INVALID_ARGUMENT,
    };
    let opts = wrapper.ensure_options();
    unsafe {
        *count = opts.len() as c_int;
        *options = opts.as_ptr();
    }
    IPASIR2_E_OK
}

/// 'ipasir2_get_option_handle' (an 'inline' function in
/// 'ipasir2.h'): find the option with the given name in the array
/// returned by 'ipasir2_options'.
#[no_mangle]
pub extern "C" fn ipasir2_get_option_handle(
    solver: *mut c_void,
    name: *const c_char,
    handle: *mut *const Ipasir2Option,
) -> Ipasir2ErrorCode {
    if solver.is_null() || name.is_null() || handle.is_null() {
        return IPASIR2_E_INVALID_ARGUMENT;
    }
    let wanted = match unsafe { CStr::from_ptr(name) }.to_str() {
        Ok(s) => s,
        Err(_) => return IPASIR2_E_INVALID_ARGUMENT,
    };
    let mut options: *const Ipasir2Option = std::ptr::null();
    let mut count: c_int = 0;
    let err = ipasir2_options(solver, &mut options, &mut count);
    if err != IPASIR2_E_OK {
        return err;
    }
    let slice = unsafe { std::slice::from_raw_parts(options, count as usize) };
    for opt in slice {
        let opt_name = unsafe { CStr::from_ptr(opt.name) };
        if opt_name.to_str() == Ok(wanted) {
            unsafe {
                *handle = opt;
            }
            return IPASIR2_E_OK;
        }
    }
    IPASIR2_E_UNSUPPORTED_OPTION
}

/// 'ipasir2_set_option': set the value of the option identified by
/// 'handle' (a pointer to an 'Ipasir2Option' entry).  The 'index'
/// argument is ignored, as in the C++ implementation (none of the
/// exposed options is indexed).  The range/state checks follow
/// 'ipasir2.h'.
#[no_mangle]
pub extern "C" fn ipasir2_set_option(
    solver: *mut c_void,
    handle: *const Ipasir2Option,
    value: i64,
    _index: i64,
) -> Ipasir2ErrorCode {
    if solver.is_null() || handle.is_null() || unsafe { (*handle).name }.is_null() {
        return IPASIR2_E_INVALID_ARGUMENT;
    }
    let wrapper = match unsafe { wrapper_mut(solver) } {
        Some(w) => w,
        None => return IPASIR2_E_INVALID_ARGUMENT,
    };
    let opt = unsafe { &*handle };
    if wrapper.state.rank() > opt.max_state.rank() {
        return IPASIR2_E_INVALID_STATE;
    }
    if value < opt.min || value > opt.max {
        return IPASIR2_E_INVALID_OPTION_VALUE;
    }
    let name = match unsafe { CStr::from_ptr(opt.name) }.to_str() {
        Ok(s) => s.to_owned(),
        Err(_) => return IPASIR2_E_INVALID_ARGUMENT,
    };
    // 'ccadical_set_option (solver, handle->name, value)' in C++,
    // with the C++ 'int' parameter truncation.
    wrapper.solver.set(&name, value as i32);
    IPASIR2_E_OK
}

/// 'ipasir2_add': add the clause given by the 'len' literals in
/// 'clause', terminated by an implicit zero literal passed to the
/// solver, exactly as in 'ipasir2.cpp'.  'forgettable' and
/// 'proofmeta' are ignored, as there.  The state becomes INPUT
/// (unless already SOLVING).
#[no_mangle]
pub extern "C" fn ipasir2_add(
    solver: *mut c_void,
    clause: *const i32,
    len: i32,
    _forgettable: i32,
    _proofmeta: *mut c_void,
) -> Ipasir2ErrorCode {
    if solver.is_null() || len < 0 || (clause.is_null() && len > 0) {
        return IPASIR2_E_INVALID_ARGUMENT;
    }
    let wrapper = match unsafe { wrapper_mut(solver) } {
        Some(w) => w,
        None => return IPASIR2_E_INVALID_ARGUMENT,
    };
    if len > 0 {
        let lits = unsafe { std::slice::from_raw_parts(clause, len as usize) };
        for &lit in lits {
            wrapper.solver.add(lit);
        }
    }
    wrapper.solver.add(0);
    if wrapper.state != Ipasir2State::Solving {
        wrapper.state = Ipasir2State::Input;
    }
    IPASIR2_E_OK
}

/// 'ipasir2_solve': assume the 'len' literals in 'literals' (each
/// via 'Solver::assume', as 'ccadical_assume' in C++) and solve.
/// '*result' becomes 10 (SAT), 20 (UNSAT) or 0 (interrupted), and
/// the state becomes SAT, UNSAT or INPUT respectively; during the
/// call the state is SOLVING.
#[no_mangle]
pub extern "C" fn ipasir2_solve(
    solver: *mut c_void,
    result: *mut c_int,
    literals: *const i32,
    len: i32,
) -> Ipasir2ErrorCode {
    if solver.is_null()
        || result.is_null()
        || len < 0
        || (literals.is_null() && len > 0)
    {
        return IPASIR2_E_INVALID_ARGUMENT;
    }
    let wrapper = match unsafe { wrapper_mut(solver) } {
        Some(w) => w,
        None => return IPASIR2_E_INVALID_ARGUMENT,
    };
    if wrapper.state == Ipasir2State::Solving {
        return IPASIR2_E_INVALID_STATE;
    }
    let assumptions: Vec<i32> = if len > 0 {
        unsafe { std::slice::from_raw_parts(literals, len as usize) }.to_vec()
    } else {
        Vec::new()
    };
    wrapper.state = Ipasir2State::Solving;
    for &lit in &assumptions {
        wrapper.solver.assume(lit);
    }
    wrapper.last_assumptions = assumptions;
    let res = wrapper.solver.solve();
    wrapper.state = match res {
        10 => Ipasir2State::Sat,
        20 => Ipasir2State::Unsat,
        _ => Ipasir2State::Input,
    };
    unsafe {
        *result = res;
    }
    IPASIR2_E_OK
}

/// Common implementation of 'ipasir2_value' ('ipasir2.h') and
/// 'ipasir2_val' ('ipasir2.cpp'): '*result' receives the truth
/// value of 'lit' in the satisfying assignment (the literal itself
/// if satisfied, its negation if not), via 'Solver::val' with the
/// C++ default 'use_default_value_for_declared_but_not_used_variable
/// = true'.  Requires state SAT per 'ipasir2.h'.
fn ipasir2_value_impl(
    solver: *mut c_void,
    lit: i32,
    result: *mut i32,
) -> Ipasir2ErrorCode {
    if solver.is_null() || result.is_null() || lit == 0 {
        return IPASIR2_E_INVALID_ARGUMENT;
    }
    let wrapper = match unsafe { wrapper_ref(solver) } {
        Some(w) => w,
        None => return IPASIR2_E_INVALID_ARGUMENT,
    };
    if wrapper.state != Ipasir2State::Sat {
        return IPASIR2_E_INVALID_STATE;
    }
    let val = wrapper.solver.val(lit, true);
    unsafe {
        *result = val;
    }
    IPASIR2_E_OK
}

/// 'ipasir2_value' as declared in 'ipasir2.h'.
#[no_mangle]
pub extern "C" fn ipasir2_value(
    solver: *mut c_void,
    lit: i32,
    result: *mut i32,
) -> Ipasir2ErrorCode {
    ipasir2_value_impl(solver, lit, result)
}

/// 'ipasir2_val' as defined in 'ipasir2.cpp' (see the header
/// comment on the name mismatch).
#[no_mangle]
pub extern "C" fn ipasir2_val(
    solver: *mut c_void,
    lit: i32,
    result: *mut i32,
) -> Ipasir2ErrorCode {
    ipasir2_value_impl(solver, lit, result)
}

/// 'ipasir2_failed': '*result' becomes 1 iff 'lit' (one of the
/// assumptions of the last solve) is in the unsatisfiable core,
/// via 'Solver::failed' as 'ccadical_failed' in C++.  Requires
/// state UNSAT per 'ipasir2.h'.
#[no_mangle]
pub extern "C" fn ipasir2_failed(
    solver: *mut c_void,
    lit: i32,
    result: *mut c_int,
) -> Ipasir2ErrorCode {
    if solver.is_null() || result.is_null() || lit == 0 {
        return IPASIR2_E_INVALID_ARGUMENT;
    }
    let wrapper = match unsafe { wrapper_ref(solver) } {
        Some(w) => w,
        None => return IPASIR2_E_INVALID_ARGUMENT,
    };
    if wrapper.state != Ipasir2State::Unsat {
        return IPASIR2_E_INVALID_STATE;
    }
    if !wrapper.last_assumptions.contains(&lit) {
        return IPASIR2_E_INVALID_ARGUMENT;
    }
    let failed = wrapper.solver.failed(lit);
    unsafe {
        *result = if failed { 1 } else { 0 };
    }
    IPASIR2_E_OK
}

/// 'ipasir2_set_terminate': install (or, with a null callback,
/// disable) the termination callback, via 'ccadical_set_terminate'
/// in C++ (store the callback in the wrapper and connect/disconnect
/// it on the solver; a null callback disconnects).
#[no_mangle]
pub extern "C" fn ipasir2_set_terminate(
    solver: *mut c_void,
    data: *mut c_void,
    callback: Option<Ipasir2TerminateCallback>,
) -> Ipasir2ErrorCode {
    let wrapper = match unsafe { wrapper_mut(solver) } {
        Some(w) => w,
        None => return IPASIR2_E_INVALID_ARGUMENT,
    };
    wrapper.terminator_state = data;
    wrapper.terminator = callback;
    match callback {
        Some(callback) => {
            wrapper.solver.connect_terminator(Box::new(Ipasir2Terminator {
                state: data,
                callback,
            }));
        }
        None => wrapper.solver.disconnect_terminator(),
    }
    IPASIR2_E_OK
}

/// 'ipasir2_set_export': install (or disable, with a null callback)
/// the learned-clause export callback with its maximum clause
/// length, via 'ccadical_set_learn2' in C++.
#[no_mangle]
pub extern "C" fn ipasir2_set_export(
    solver: *mut c_void,
    data: *mut c_void,
    max_length: c_int,
    callback: Option<Ipasir2ExportCallback>,
) -> Ipasir2ErrorCode {
    let wrapper = match unsafe { wrapper_mut(solver) } {
        Some(w) => w,
        None => return IPASIR2_E_INVALID_ARGUMENT,
    };
    wrapper.learner_state = data;
    wrapper.learner_max_length = max_length;
    wrapper.learner = callback;
    wrapper.learner_buffer.clear();
    match callback {
        Some(callback) => {
            wrapper.solver.connect_learner(Box::new(Ipasir2Learner {
                state: data,
                max_length,
                callback,
                buffer: Vec::new(),
            }));
        }
        None => wrapper.solver.disconnect_learner(),
    }
    IPASIR2_E_OK
}

/// 'ipasir2_set_delete': declared in 'ipasir2.h' but not implemented
/// in 'ipasir2.cpp' (no delete-callback support in the C++
/// 'ccadical' layer).  Returns 'IPASIR2_E_UNSUPPORTED' when a
/// callback is given and 'IPASIR2_E_OK' for disabling (null).
#[no_mangle]
pub extern "C" fn ipasir2_set_delete(
    solver: *mut c_void,
    _data: *mut c_void,
    callback: Option<Ipasir2DeleteCallback>,
) -> Ipasir2ErrorCode {
    if solver.is_null() {
        return IPASIR2_E_INVALID_ARGUMENT;
    }
    match callback {
        None => IPASIR2_E_OK,
        Some(_) => IPASIR2_E_UNSUPPORTED,
    }
}

/// 'ipasir2_set_import': not supported, exactly as in 'ipasir2.cpp'
/// (always 'IPASIR2_E_UNSUPPORTED').
#[no_mangle]
pub extern "C" fn ipasir2_set_import(
    _solver: *mut c_void,
    _data: *mut c_void,
    _callback: Option<Ipasir2ImportCallback>,
) -> Ipasir2ErrorCode {
    IPASIR2_E_UNSUPPORTED
}

/// 'ipasir2_set_fixed': install (or disable, with a null callback)
/// the fixed-assignment callback, via 'ccadical_set_fixed_listener'
/// in C++.
#[no_mangle]
pub extern "C" fn ipasir2_set_fixed(
    solver: *mut c_void,
    data: *mut c_void,
    callback: Option<Ipasir2FixedCallback>,
) -> Ipasir2ErrorCode {
    let wrapper = match unsafe { wrapper_mut(solver) } {
        Some(w) => w,
        None => return IPASIR2_E_INVALID_ARGUMENT,
    };
    wrapper.fixed_state = data;
    wrapper.fixed_listener = callback;
    match callback {
        Some(callback) => {
            wrapper
                .solver
                .connect_fixed_listener(Box::new(Ipasir2FixedListener {
                    state: data,
                    callback,
                }));
        }
        None => wrapper.solver.disconnect_fixed_listener(),
    }
    IPASIR2_E_OK
}

/*========================================================================*/

#[cfg(test)]
mod tests {
    use super::*;

    // NOTE: tests exercise the wrapper, state machine, options and
    // callback storage; paths that would call into the solver are
    // only taken after the checks that reject them in 'ipasir2.h'
    // order.

    extern "C" fn dummy_terminate(data: *mut c_void) -> c_int {
        unsafe { *(data as *const c_int) }
    }

    extern "C" fn dummy_export(
        data: *mut c_void,
        clause: *const i32,
        len: i32,
        _proofmeta: *mut c_void,
    ) {
        // Record (count, length, first literal) through 'data'.
        unsafe {
            let rec = &mut *(data as *mut (i32, i32, i32));
            rec.0 += 1;
            rec.1 = len;
            rec.2 = if len > 0 { *clause } else { 0 };
        }
    }

    extern "C" fn dummy_fixed(data: *mut c_void, fixed: i32) {
        unsafe {
            let slot = &mut *(data as *mut i32);
            *slot = fixed;
        }
    }

    extern "C" fn dummy_delete(
        _data: *mut c_void,
        _clause: *const i32,
        _len: i32,
        _proofmeta: *mut c_void,
    ) {
    }

    fn boxed_wrapper() -> *mut c_void {
        Box::into_raw(Box::new(Ipasir2Solver::new())) as *mut c_void
    }

    fn release(wrapper: *mut c_void) {
        assert_eq!(ipasir2_release(wrapper), IPASIR2_E_OK);
    }

    #[test]
    fn test_error_and_state_codes() {
        assert_eq!(IPASIR2_E_OK as i32, 0);
        assert_eq!(IPASIR2_E_UNKNOWN as i32, 1);
        assert_eq!(IPASIR2_E_UNSUPPORTED as i32, 2);
        assert_eq!(IPASIR2_E_UNSUPPORTED_ARGUMENT as i32, 3);
        assert_eq!(IPASIR2_E_UNSUPPORTED_OPTION as i32, 4);
        assert_eq!(IPASIR2_E_INVALID_STATE as i32, 5);
        assert_eq!(IPASIR2_E_INVALID_ARGUMENT as i32, 6);
        assert_eq!(IPASIR2_E_INVALID_OPTION_VALUE as i32, 7);

        assert_eq!(IPASIR2_S_CONFIG as i32, 0);
        assert_eq!(IPASIR2_S_INPUT as i32, 1);
        assert_eq!(IPASIR2_S_SAT as i32, 2);
        assert_eq!(IPASIR2_S_UNSAT as i32, 3);
        assert_eq!(IPASIR2_S_SOLVING as i32, 4);

        // CONFIG < INPUT = SAT = UNSAT < SOLVING.
        assert!(IPASIR2_S_CONFIG.rank() < IPASIR2_S_INPUT.rank());
        assert_eq!(IPASIR2_S_INPUT.rank(), IPASIR2_S_SAT.rank());
        assert_eq!(IPASIR2_S_SAT.rank(), IPASIR2_S_UNSAT.rank());
        assert!(IPASIR2_S_UNSAT.rank() < IPASIR2_S_SOLVING.rank());
    }

    #[test]
    fn test_signature_and_null_arguments() {
        let mut sig: *const c_char = std::ptr::null();
        assert_eq!(ipasir2_signature(&mut sig), IPASIR2_E_OK);
        assert!(!sig.is_null());
        let s = unsafe { CStr::from_ptr(sig) }.to_str().unwrap();
        assert_eq!(s, Solver::signature());
        assert_eq!(
            ipasir2_signature(std::ptr::null_mut()),
            IPASIR2_E_INVALID_ARGUMENT
        );

        assert_eq!(
            ipasir2_init(std::ptr::null_mut()),
            IPASIR2_E_INVALID_ARGUMENT
        );
        // Mirrors C++ 'delete nullptr'.
        assert_eq!(ipasir2_release(std::ptr::null_mut()), IPASIR2_E_OK);
    }

    #[test]
    fn test_options_and_get_option_handle() {
        let solver = boxed_wrapper();
        let mut options: *const Ipasir2Option = std::ptr::null();
        let mut count: c_int = 0;
        assert_eq!(
            ipasir2_options(solver, &mut options, &mut count),
            IPASIR2_E_OK
        );
        assert_eq!(count as usize, TABLE.len());
        let opts = unsafe { std::slice::from_raw_parts(options, count as usize) };

        let find = |name: &str| {
            opts.iter()
                .find(|o| unsafe { CStr::from_ptr(o.name) }.to_str() == Ok(name))
        };
        let quiet = find("quiet").expect("quiet option");
        assert_eq!(quiet.max_state, Ipasir2State::Solving);
        let verbose = find("verbose").expect("verbose option");
        assert_eq!(verbose.max_state, Ipasir2State::Solving);
        let factor = find("factor").expect("factor option");
        assert_eq!(factor.min, 0);
        assert_eq!(factor.max, 1);
        assert_eq!(factor.max_state, Ipasir2State::Config);
        assert_eq!(factor.tunable, 1);
        assert_eq!(factor.indexed, 0);
        assert!(!factor.handle.is_null());

        // The array is stable across calls (owned by the wrapper).
        let mut options2: *const Ipasir2Option = std::ptr::null();
        let mut count2: c_int = 0;
        assert_eq!(
            ipasir2_options(solver, &mut options2, &mut count2),
            IPASIR2_E_OK
        );
        assert_eq!(options, options2);
        assert_eq!(count, count2);

        // 'ipasir2_get_option_handle' convenience lookup.
        let mut handle: *const Ipasir2Option = std::ptr::null();
        let name = CString::new("factor").unwrap();
        assert_eq!(
            ipasir2_get_option_handle(solver, name.as_ptr(), &mut handle),
            IPASIR2_E_OK
        );
        assert_eq!(handle, find("factor").unwrap() as *const Ipasir2Option);
        let bogus = CString::new("no-such-option").unwrap();
        assert_eq!(
            ipasir2_get_option_handle(solver, bogus.as_ptr(), &mut handle),
            IPASIR2_E_UNSUPPORTED_OPTION
        );

        release(solver);
    }

    #[test]
    fn test_set_option_checks_without_calling_solver() {
        let solver = boxed_wrapper();
        let mut handle: *const Ipasir2Option = std::ptr::null();
        let name = CString::new("factor").unwrap();
        assert_eq!(
            ipasir2_get_option_handle(solver, name.as_ptr(), &mut handle),
            IPASIR2_E_OK
        );
        // Out-of-range values are rejected before 'Solver::set'.
        assert_eq!(
            ipasir2_set_option(solver, handle, 2, 0),
            IPASIR2_E_INVALID_OPTION_VALUE
        );
        assert_eq!(
            ipasir2_set_option(solver, handle, -1, 0),
            IPASIR2_E_INVALID_OPTION_VALUE
        );
        // In SOLVING state a CONFIG-only option is rejected first.
        unsafe { (*(solver as *mut Ipasir2Solver)).state = Ipasir2State::Solving };
        assert_eq!(
            ipasir2_set_option(solver, handle, 0, 0),
            IPASIR2_E_INVALID_STATE
        );
        // Null handle / solver.
        assert_eq!(
            ipasir2_set_option(solver, std::ptr::null(), 0, 0),
            IPASIR2_E_INVALID_ARGUMENT
        );
        assert_eq!(
            ipasir2_set_option(std::ptr::null_mut(), handle, 0, 0),
            IPASIR2_E_INVALID_ARGUMENT
        );
        unsafe { (*(solver as *mut Ipasir2Solver)).state = Ipasir2State::Config };
        release(solver);
    }

    #[test]
    fn test_state_guards() {
        let solver = boxed_wrapper();
        let mut result: i32 = 0;
        // 'val'/'value' require SAT.
        assert_eq!(ipasir2_val(solver, 1, &mut result), IPASIR2_E_INVALID_STATE);
        assert_eq!(
            ipasir2_value(solver, 1, &mut result),
            IPASIR2_E_INVALID_STATE
        );
        assert_eq!(
            ipasir2_val(solver, 0, &mut result),
            IPASIR2_E_INVALID_ARGUMENT
        );
        // 'failed' requires UNSAT.
        let mut failed: c_int = 0;
        assert_eq!(
            ipasir2_failed(solver, 1, &mut failed),
            IPASIR2_E_INVALID_STATE
        );
        // 'solve' while SOLVING is rejected before touching the
        // solver.
        unsafe { (*(solver as *mut Ipasir2Solver)).state = Ipasir2State::Solving };
        let mut solve_result: c_int = 0;
        assert_eq!(
            ipasir2_solve(solver, &mut solve_result, std::ptr::null(), 0),
            IPASIR2_E_INVALID_STATE
        );
        // 'release' while SOLVING is rejected as well.
        assert_eq!(ipasir2_release(solver), IPASIR2_E_INVALID_STATE);
        unsafe { (*(solver as *mut Ipasir2Solver)).state = Ipasir2State::Config };

        // Null-argument guards on the remaining entry points.
        assert_eq!(
            ipasir2_add(std::ptr::null_mut(), std::ptr::null(), 0, 0, std::ptr::null_mut()),
            IPASIR2_E_INVALID_ARGUMENT
        );
        assert_eq!(
            ipasir2_add(solver, std::ptr::null(), 1, 0, std::ptr::null_mut()),
            IPASIR2_E_INVALID_ARGUMENT
        );
        assert_eq!(
            ipasir2_solve(solver, std::ptr::null_mut(), std::ptr::null(), 0),
            IPASIR2_E_INVALID_ARGUMENT
        );
        release(solver);
    }

    #[test]
    fn test_callbacks_are_stored_and_wrapper_helpers_work() {
        let solver = boxed_wrapper();
        let wrapper = unsafe { &mut *(solver as *mut Ipasir2Solver) };

        // Terminate: stored and callable through the wrapper helper
        // (mirrors 'ccadical.cpp' 'Wrapper::terminate').
        let mut terminate_flag: c_int = 0;
        assert_eq!(
            ipasir2_set_terminate(
                solver,
                &mut terminate_flag as *mut c_int as *mut c_void,
                Some(dummy_terminate),
            ),
            IPASIR2_E_OK
        );
        assert!(!wrapper.terminate_requested());
        terminate_flag = 1;
        assert!(wrapper.terminate_requested());
        assert_eq!(
            ipasir2_set_terminate(solver, std::ptr::null_mut(), None),
            IPASIR2_E_OK
        );
        assert!(!wrapper.terminate_requested());

        // Export/learner: size filter and clause buffering with the
        // terminating zero.
        let mut record: (i32, i32, i32) = (0, 0, 0);
        assert_eq!(
            ipasir2_set_export(
                solver,
                &mut record as *mut (i32, i32, i32) as *mut c_void,
                3,
                Some(dummy_export),
            ),
            IPASIR2_E_OK
        );
        assert!(wrapper.learning(3));
        assert!(!wrapper.learning(4));
        wrapper.learn_lit(5);
        wrapper.learn_lit(-6);
        assert_eq!(record.0, 0); // not yet terminated by 0
        wrapper.learn_lit(0);
        assert_eq!(record, (1, 2, 5)); // clause [5, -6]
        assert!(wrapper.learner_buffer.is_empty());
        // max_length == -1 exports everything.
        wrapper.learner_max_length = -1;
        assert!(wrapper.learning(1000));

        // Fixed listener.
        let mut fixed_slot: i32 = 0;
        assert_eq!(
            ipasir2_set_fixed(
                solver,
                &mut fixed_slot as *mut i32 as *mut c_void,
                Some(dummy_fixed),
            ),
            IPASIR2_E_OK
        );
        wrapper.notify_fixed(-7);
        assert_eq!(fixed_slot, -7);

        // Import is always unsupported (as in 'ipasir2.cpp');
        // delete is unsupported with a callback and a no-op when
        // disabling (header only, no C++ implementation).
        assert_eq!(
            ipasir2_set_import(solver, std::ptr::null_mut(), None),
            IPASIR2_E_UNSUPPORTED
        );
        assert_eq!(
            ipasir2_set_delete(solver, std::ptr::null_mut(), Some(dummy_delete)),
            IPASIR2_E_UNSUPPORTED
        );
        assert_eq!(
            ipasir2_set_delete(solver, std::ptr::null_mut(), None),
            IPASIR2_E_OK
        );

        release(solver);
    }

    extern "C" fn always_terminate(_data: *mut c_void) -> c_int {
        1
    }

    #[test]
    fn test_terminate_callback_is_effective() {
        // Pigeonhole 4 pigeons / 3 holes (UNSAT), via the C API.
        let mut solver: *mut c_void = std::ptr::null_mut();
        assert_eq!(ipasir2_init(&mut solver), IPASIR2_E_OK);
        let npigeons = 4i32;
        let nholes = 3i32;
        let var = |p: i32, h: i32| p * nholes + h + 1;
        let mut clauses: Vec<Vec<i32>> = Vec::new();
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
        for clause in &clauses {
            assert_eq!(
                ipasir2_add(
                    solver,
                    clause.as_ptr(),
                    clause.len() as i32,
                    0,
                    std::ptr::null_mut(),
                ),
                IPASIR2_E_OK
            );
        }
        // With an always-true terminate callback connected through
        // the solver, the solve is interrupted (result 0).
        assert_eq!(
            ipasir2_set_terminate(solver, std::ptr::null_mut(), Some(always_terminate)),
            IPASIR2_E_OK
        );
        let mut result: c_int = -1;
        assert_eq!(
            ipasir2_solve(solver, &mut result, std::ptr::null(), 0),
            IPASIR2_E_OK
        );
        assert_eq!(result, 0, "terminate callback was not effective");
        // With the callback disconnected (null), the same formula
        // is UNSAT (20).
        assert_eq!(
            ipasir2_set_terminate(solver, std::ptr::null_mut(), None),
            IPASIR2_E_OK
        );
        assert_eq!(
            ipasir2_solve(solver, &mut result, std::ptr::null(), 0),
            IPASIR2_E_OK
        );
        assert_eq!(result, 20);
        release(solver);
    }
}
