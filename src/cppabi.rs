// C++ ABI glue: Itanium-mangled `CaDiCaL::Solver` (and a few
// `File`/`Internal`/profile/tracer) symbols exported from Rust so
// that upstream's C++ API tests (`test/api/*.cpp`, compiled against
// `legacy/src/cadical.hpp`) link against `libcadical.a`.
//
// Object layout (from `legacy/src/cadical.hpp`, verified with a
// probe compiled with the test flags `-DNDEBUG`, i.e. tracing
// fields present, `sizeof(Solver) == 40`):
//
//   offset  0  bool           adding_clause
//   offset  1  bool           adding_constraint
//   offset  4  State (int)    _state        (2 = CONFIGURING)
//   offset  8  Internal*      internal
//   offset 16  External*      external
//   offset 24  bool           close_trace_api_file   (!NTRACING)
//   offset 32  FILE*          trace_api_file         (!NTRACING)
//
// The constructor stores the `ccadical_init` handle (`CcWrapper*`)
// in the `internal` slot (offset 8); every member function reads
// it back and delegates to the corresponding `ccadical_*` function
// (or, where `ccadical_*` has no equivalent / drops a result the
// C++ signature returns, to the same-id `Solver` method in
// `solver.rs` on the wrapped solver).  After each delegated call
// the header-inline state accessors (`state()`/`status()` read
// `_state` directly in C++ code) are kept in sync from the Rust
// solver's state.  Only the first 24 bytes (present in both the
// tracing and `NTRACING` layouts) are written unconditionally by
// the constructor; the trace-file slots at 24/32 are only touched
// for solvers registered in the traced set, which can only happen
// through `trace_api_calls` (absent under `NTRACING`) or the
// `CADICAL_API_TRACE` environment variable in the constructor.
//
// Callback bridges (`Learner`, `Terminator`,
// `FixedAssignmentListener`, `ExternalPropagator`,
// `ClauseIterator`, `WitnessIterator`) call the C++ virtual
// functions through the object's vtable.  Itanium vtable slots
// (verified by probing): index 0 = complete destructor (D1),
// 1 = deleting destructor (D0), then the virtuals in declaration
// order.  `std::vector<int>` arguments are materialised as the
// libstdc++ layout `{begin, end, capacity_end}` (24 bytes).
//
// Deviations / shims:
//  * `connect_proof_tracer`/`disconnect_proof_tracer` are no-ops
//    (disconnect returns true for a non-null tracer): the Rust
//    solver's proof tracing is driven by `trace_proof`, and
//    externally connected C++ tracers are not invoked.  The
//    `Checker`/`LratChecker`/`LratTracer`/`FratTracer`
//    constructors therefore only install a dummy vtable (with a
//    freeing deleting-destructor, so C++ `delete` through a base
//    pointer works) plus the `internal`/`file` fields.
//  * `File::close` ignores its `print` argument (upstream prints
//    through `internal->opts`, which is not a real `Internal`
//    here) and otherwise closes/detaches the `FILE*` exactly as
//    upstream (`fclose` for plain files, `pclose` for pipes).
//    The `File` object layout used is the one compiled by the
//    tests (`-DNDEBUG`, no `QUIET`): internal@0, writing@8,
//    close_file@12, file@16, _name@24, _lineno@32, _bytes@40.
//  * `Internal::Internal` zeroes the object (12112 bytes, the
//    size under the test flags); the `parcompwrite` test only
//    stores option fields in it and hands it to `File`.
//  * `ResumeProfile`/`PauseProfile` start/stop profiling are
//    no-ops (profiling state lives in the caller's profile
//    objects, whose `active` flag stays false).
//  * API-call tracing (`trace_api_calls`, `CADICAL_API_TRACE`)
//    writes simple mobical-style lines (`init`, `add <lit>`, ...)
//    for the common calls; it is not byte-identical to upstream.
//  * `Solver::build(FILE*, prefix)` prints a minimal version
//    banner to the given file; `read_dimacs` is not exported.

use crate::ccadical::{
    ccadical_active, ccadical_add, ccadical_assume, ccadical_close_proof, ccadical_conclude,
    ccadical_constrain, ccadical_constraint_failed, ccadical_declare_more_variables,
    ccadical_declare_one_more_variable, ccadical_failed, ccadical_fixed, ccadical_freeze,
    ccadical_frozen, ccadical_get_option, ccadical_init, ccadical_irredundant, ccadical_melt,
    ccadical_phase, ccadical_print_statistics, ccadical_release, ccadical_set_option,
    ccadical_signature, ccadical_solve, ccadical_terminate, ccadical_trace_proof,
    ccadical_unphase, ccadical_val, ccadical_vars, CcWrapper,
};
use crate::extend::WitnessIterator as RustWitnessIterator;
use crate::internal::Internal;
use crate::solver::{
    ExternalPropagator as RustExternalPropagator, FixedAssignmentListener as RustFixedListener,
    Learner as RustLearner, Solver as RustSolver, Terminator as RustTerminator,
};
use std::collections::HashSet;
use std::ffi::{c_char, c_int, c_void, CStr, CString};
use std::sync::{Mutex, Once, OnceLock};

/*========================================================================*/
// `Solver` object layout offsets (see the header comment).

const OFF_ADDING_CLAUSE: usize = 0;
const OFF_ADDING_CONSTRAINT: usize = 1;
const OFF_STATE: usize = 4;
const OFF_INTERNAL: usize = 8;
const OFF_EXTERNAL: usize = 16;
const OFF_CLOSE_TRACE: usize = 24;
const OFF_TRACE_FILE: usize = 32;
const STATE_CONFIGURING: i32 = 2;
const STATE_DELETING: i32 = 256;

extern "C" {
    fn fprintf(file: *mut c_void, fmt: *const c_char, ...) -> c_int;
    fn fflush(file: *mut c_void) -> c_int;
    fn fopen(path: *const c_char, mode: *const c_char) -> *mut c_void;
    fn fclose(file: *mut c_void) -> c_int;
    fn getenv(name: *const c_char) -> *mut c_char;
    fn malloc(size: usize) -> *mut c_void;
    fn free(ptr: *mut c_void);
    fn strdup(s: *const c_char) -> *mut c_char;
    fn popen(cmd: *const c_char, mode: *const c_char) -> *mut c_void;
    fn pclose(file: *mut c_void) -> c_int;
    fn fgetc(file: *mut c_void) -> c_int;
    #[link_name = "_ZdlPv"]
    fn operator_delete(ptr: *mut c_void);
}

/*========================================================================*/
// Small helpers.

unsafe fn read_ptr(this: *const c_void, off: usize) -> *mut c_void {
    unsafe { *((this as *const u8).add(off) as *const *mut c_void) }
}

unsafe fn write_ptr(this: *mut c_void, off: usize, val: *mut c_void) {
    unsafe {
        *((this as *mut u8).add(off) as *mut *mut c_void) = val;
    }
}

unsafe fn write_i32(this: *mut c_void, off: usize, val: i32) {
    unsafe {
        *((this as *mut u8).add(off) as *mut i32) = val;
    }
}

unsafe fn write_bool(this: *mut c_void, off: usize, val: bool) {
    unsafe {
        *((this as *mut u8).add(off) as *mut bool) = val;
    }
}

unsafe fn read_bool(this: *const c_void, off: usize) -> bool {
    unsafe { *((this as *const u8).add(off) as *const bool) }
}

/// The `ccadical` handle stored in the `internal` slot.
unsafe fn handle(this: *const c_void) -> *mut CcWrapper {
    if this.is_null() {
        std::ptr::null_mut()
    } else {
        unsafe { read_ptr(this, OFF_INTERNAL) as *mut CcWrapper }
    }
}

unsafe fn wrapper_mut<'a>(this: *const c_void) -> Option<&'a mut CcWrapper> {
    let h = unsafe { handle(this) };
    if h.is_null() {
        None
    } else {
        Some(unsafe { &mut *h })
    }
}

unsafe fn wrapper_ref<'a>(this: *const c_void) -> Option<&'a CcWrapper> {
    let h = unsafe { handle(this) };
    if h.is_null() {
        None
    } else {
        Some(unsafe { &*h })
    }
}

/// Keep the C++-visible `_state`/`adding_*` fields in sync (the
/// header-inline `state()`/`status()` read `_state` directly).
unsafe fn sync_state(this: *mut c_void) {
    if this.is_null() {
        return;
    }
    if let Some(w) = unsafe { wrapper_ref(this) } {
        let (state, adding_clause, adding_constraint) = (
            w.solver.state.bit(),
            w.solver.adding_clause,
            w.solver.adding_constraint,
        );
        unsafe {
            write_i32(this, OFF_STATE, state);
            write_bool(this, OFF_ADDING_CLAUSE, adding_clause);
            write_bool(this, OFF_ADDING_CONSTRAINT, adding_constraint);
        }
    }
}

fn c_string(ptr: *const c_char) -> Option<String> {
    if ptr.is_null() {
        return None;
    }
    match unsafe { CStr::from_ptr(ptr) }.to_str() {
        Ok(s) => Some(s.to_owned()),
        Err(_) => None,
    }
}

fn error_string(msg: String) -> *const c_char {
    match CString::new(msg) {
        Ok(s) => s.into_raw(),
        Err(_) => std::ptr::null(),
    }
}

/*========================================================================*/
// API-call tracing (`Solver::trace_api_calls`, `CADICAL_API_TRACE`).
// Only solvers registered in `TRACED` have their trace slots
// (offsets 24/32, present in the default layout) written/read.

static TRACED: OnceLock<Mutex<HashSet<usize>>> = OnceLock::new();

fn traced_set() -> &'static Mutex<HashSet<usize>> {
    TRACED.get_or_init(|| Mutex::new(HashSet::new()))
}

fn trace_register(this: *mut c_void) {
    if let Ok(mut set) = traced_set().lock() {
        set.insert(this as usize);
    }
}

fn trace_unregister(this: *mut c_void) -> bool {
    match traced_set().lock() {
        Ok(mut set) => set.remove(&(this as usize)),
        Err(_) => false,
    }
}

fn trace_line(this: *mut c_void, line: &str) {
    if this.is_null() {
        return;
    }
    let registered = match traced_set().lock() {
        Ok(set) => set.contains(&(this as usize)),
        Err(_) => false,
    };
    if !registered {
        return;
    }
    let file: *mut c_void = unsafe { read_ptr(this, OFF_TRACE_FILE) };
    if file.is_null() {
        return;
    }
    let c_line = match CString::new(line) {
        Ok(s) => s,
        Err(_) => return,
    };
    let fmt = CString::new("%s\n").unwrap();
    unsafe {
        fprintf(file, fmt.as_ptr(), c_line.as_ptr());
        fflush(file);
    }
}

fn trace_open_env(this: *mut c_void) {
    let name = match CString::new("CADICAL_API_TRACE") {
        Ok(s) => s,
        Err(_) => return,
    };
    let path_ptr = unsafe { getenv(name.as_ptr()) };
    if path_ptr.is_null() {
        return;
    }
    let mode = CString::new("w").unwrap();
    let file = unsafe { fopen(path_ptr, mode.as_ptr()) };
    if file.is_null() {
        return;
    }
    unsafe {
        write_bool(this, OFF_CLOSE_TRACE, true);
        write_ptr(this, OFF_TRACE_FILE, file);
    }
    trace_register(this);
}

/*========================================================================*/
// libstdc++ `std::vector<int>` layout helpers.

#[repr(C)]
struct CppVec {
    begin: *mut i32,
    end: *mut i32,
    cap: *mut i32,
}

unsafe fn cpp_vec_slice<'a>(ptr: *const c_void) -> &'a [i32] {
    if ptr.is_null() {
        return &[];
    }
    unsafe {
        let v = &*(ptr as *const CppVec);
        if v.begin.is_null() || v.end.is_null() {
            return &[];
        }
        let len = (v.end as usize).saturating_sub(v.begin as usize) / 4;
        std::slice::from_raw_parts(v.begin, len)
    }
}

/// Replace the contents of a C++ `std::vector<int>&` (frees the old
/// buffer, allocates a fresh one with `malloc` -- compatible with
/// the C++ allocator's `free` on destruction).
unsafe fn cpp_vec_assign(ptr: *mut c_void, data: &[i32]) {
    if ptr.is_null() {
        return;
    }
    unsafe {
        let v = &mut *(ptr as *mut CppVec);
        if !v.begin.is_null() {
            free(v.begin as *mut c_void);
        }
        if data.is_empty() {
            v.begin = std::ptr::null_mut();
            v.end = std::ptr::null_mut();
            v.cap = std::ptr::null_mut();
            return;
        }
        let buf = malloc(4 * data.len()) as *mut i32;
        if buf.is_null() {
            v.begin = std::ptr::null_mut();
            v.end = std::ptr::null_mut();
            v.cap = std::ptr::null_mut();
            return;
        }
        std::ptr::copy_nonoverlapping(data.as_ptr(), buf, data.len());
        v.begin = buf;
        v.end = buf.add(data.len());
        v.cap = buf.add(data.len());
    }
}

/// Call `f` with `data` materialised as a libstdc++ vector.
fn with_cpp_vec<R>(data: &[i32], f: impl FnOnce(*const CppVec) -> R) -> R {
    let mut owned: Vec<i32> = data.to_vec();
    let begin = owned.as_mut_ptr();
    let len = owned.len();
    let cap = owned.capacity();
    let cv = CppVec {
        begin,
        end: unsafe { begin.add(len) },
        cap: unsafe { begin.add(cap) },
    };
    let res = f(&cv);
    // `begin` is only borrowed for the duration of the call (the
    // API contract for iterator/propagator callbacks); reclaim.
    drop(owned);
    res
}

unsafe fn vtable_slot(obj: *const c_void, slot: usize) -> usize {
    unsafe {
        let vptr = *(obj as *const *const usize);
        *vptr.add(slot)
    }
}

/*========================================================================*/
// Callback adapters: Rust traits implemented over C++ objects.

struct CppLearner {
    obj: *mut c_void,
}

impl RustLearner for CppLearner {
    fn learning(&mut self, size: i32) -> bool {
        if self.obj.is_null() {
            return false;
        }
        let f: extern "C" fn(*mut c_void, i32) -> bool =
            unsafe { std::mem::transmute(vtable_slot(self.obj, 2)) };
        f(self.obj, size)
    }

    fn learn(&mut self, lit: i32) {
        if self.obj.is_null() {
            return;
        }
        let f: extern "C" fn(*mut c_void, i32) =
            unsafe { std::mem::transmute(vtable_slot(self.obj, 3)) };
        f(self.obj, lit);
    }
}

struct CppTerminator {
    obj: *mut c_void,
}

impl RustTerminator for CppTerminator {
    fn terminate(&mut self) -> bool {
        if self.obj.is_null() {
            return false;
        }
        let f: extern "C" fn(*mut c_void) -> bool =
            unsafe { std::mem::transmute(vtable_slot(self.obj, 2)) };
        f(self.obj)
    }
}

struct CppFixedListener {
    obj: *mut c_void,
}

impl RustFixedListener for CppFixedListener {
    fn notify_fixed_assignment(&mut self, lit: i32) {
        if self.obj.is_null() {
            return;
        }
        let f: extern "C" fn(*mut c_void, i32) =
            unsafe { std::mem::transmute(vtable_slot(self.obj, 2)) };
        f(self.obj, lit);
    }
}

struct CppPropagator {
    obj: *mut c_void,
}

impl RustExternalPropagator for CppPropagator {
    fn is_lazy(&self) -> bool {
        // `bool is_lazy` data member right after the vptr.
        !self.obj.is_null() && unsafe { read_bool(self.obj, 8) }
    }

    fn are_reasons_forgettable(&self) -> bool {
        !self.obj.is_null() && unsafe { read_bool(self.obj, 9) }
    }

    fn notify_assignment(&mut self, lits: &[i32]) {
        if self.obj.is_null() {
            return;
        }
        let f: extern "C" fn(*mut c_void, *const CppVec) =
            unsafe { std::mem::transmute(vtable_slot(self.obj, 2)) };
        let obj = self.obj;
        with_cpp_vec(lits, |v| f(obj, v));
    }

    fn notify_new_decision_level(&mut self) {
        if self.obj.is_null() {
            return;
        }
        let f: extern "C" fn(*mut c_void) =
            unsafe { std::mem::transmute(vtable_slot(self.obj, 3)) };
        f(self.obj);
    }

    fn notify_backtrack(&mut self, new_level: usize) {
        if self.obj.is_null() {
            return;
        }
        let f: extern "C" fn(*mut c_void, usize) =
            unsafe { std::mem::transmute(vtable_slot(self.obj, 4)) };
        f(self.obj, new_level);
    }

    fn cb_check_found_model(&mut self, model: &[i32]) -> bool {
        if self.obj.is_null() {
            return true;
        }
        let f: extern "C" fn(*mut c_void, *const CppVec) -> bool =
            unsafe { std::mem::transmute(vtable_slot(self.obj, 5)) };
        let obj = self.obj;
        with_cpp_vec(model, |v| f(obj, v))
    }

    fn cb_decide(&mut self) -> i32 {
        if self.obj.is_null() {
            return 0;
        }
        let f: extern "C" fn(*mut c_void) -> i32 =
            unsafe { std::mem::transmute(vtable_slot(self.obj, 6)) };
        f(self.obj)
    }

    fn cb_propagate(&mut self) -> i32 {
        if self.obj.is_null() {
            return 0;
        }
        let f: extern "C" fn(*mut c_void) -> i32 =
            unsafe { std::mem::transmute(vtable_slot(self.obj, 7)) };
        f(self.obj)
    }

    fn cb_add_reason_clause_lit(&mut self, propagated_lit: i32) -> i32 {
        if self.obj.is_null() {
            return 0;
        }
        let f: extern "C" fn(*mut c_void, i32) -> i32 =
            unsafe { std::mem::transmute(vtable_slot(self.obj, 8)) };
        f(self.obj, propagated_lit)
    }

    fn cb_has_external_clause(&mut self, is_forgettable: &mut bool) -> bool {
        if self.obj.is_null() {
            return false;
        }
        let f: extern "C" fn(*mut c_void, *mut bool) -> bool =
            unsafe { std::mem::transmute(vtable_slot(self.obj, 9)) };
        let mut flag = *is_forgettable;
        let res = f(self.obj, &mut flag);
        *is_forgettable = flag;
        res
    }

    fn cb_add_external_clause_lit(&mut self) -> i32 {
        if self.obj.is_null() {
            return 0;
        }
        let f: extern "C" fn(*mut c_void) -> i32 =
            unsafe { std::mem::transmute(vtable_slot(self.obj, 10)) };
        f(self.obj)
    }
}

/// Call a C++ `ClauseIterator::clause(const std::vector<int>&)`.
unsafe fn call_clause_iterator(obj: *mut c_void, clause: &[i32]) -> bool {
    if obj.is_null() {
        return true;
    }
    let f: extern "C" fn(*mut c_void, *const CppVec) -> bool =
        unsafe { std::mem::transmute(vtable_slot(obj, 2)) };
    with_cpp_vec(clause, |v| f(obj, v))
}

struct CppWitnessIterator {
    obj: *mut c_void,
}

impl RustWitnessIterator for CppWitnessIterator {
    fn witness(&mut self, clause: &[i32], witness: &[i32], id: i64) -> bool {
        if self.obj.is_null() {
            return true;
        }
        let f: extern "C" fn(*mut c_void, *const CppVec, *const CppVec, i64) -> bool =
            unsafe { std::mem::transmute(vtable_slot(self.obj, 2)) };
        let obj = self.obj;
        // Materialise both vectors; neither is retained by the
        // callee beyond the call.
        with_cpp_vec(clause, |cv| with_cpp_vec(witness, |wv| f(obj, cv, wv, id)))
    }
}

/*========================================================================*/
// Clause collection for `traverse_clauses`/`write_dimacs`
// (mirrors `solver_collect_clauses` in `solver.rs` /
// `collect_irredundant_clauses` in `cadical.rs`).

fn elit_internal(internal: &Internal, elit: i32) -> i32 {
    let idx = elit.unsigned_abs() as usize;
    if idx == 0 || idx >= internal.e2i.len() {
        0
    } else {
        internal.e2i[idx]
    }
}

fn elit_frozen(internal: &Internal, elit: i32) -> bool {
    if elit == 0 || elit.unsigned_abs() as i32 > internal.ext_max_var {
        return false;
    }
    let ilit = elit_internal(internal, elit);
    ilit != 0 && internal.frozen(ilit)
}

fn elit_fixed(internal: &Internal, elit: i32) -> i32 {
    if elit == 0 || elit.unsigned_abs() as i32 > internal.ext_max_var {
        return 0;
    }
    let iunsigned = elit_internal(internal, elit);
    if iunsigned == 0 {
        return 0;
    }
    let ilit = if elit < 0 { -iunsigned } else { iunsigned };
    internal.fixed(ilit)
}

fn collect_clauses(internal: &Internal) -> Vec<Vec<i32>> {
    let mut result: Vec<Vec<i32>> = Vec::new();
    if internal.unsat {
        result.push(Vec::new());
        return result;
    }
    for idx in 1..=internal.ext_max_var {
        if !elit_frozen(internal, idx) {
            continue;
        }
        let tmp = elit_fixed(internal, idx);
        if tmp == 0 {
            continue;
        }
        result.push(vec![if tmp < 0 { -idx } else { idx }]);
    }
    let clause_ptrs: Vec<*mut crate::clause::Clause> = internal.clauses.clone();
    for c in clause_ptrs {
        if c.is_null() {
            continue;
        }
        let clause = unsafe { &*c };
        if clause.garbage() || clause.redundant() {
            continue;
        }
        let mut satisfied = false;
        let mut eclause: Vec<i32> = Vec::new();
        for &ilit in clause.lits() {
            let tmp = internal.fixed(ilit);
            if tmp > 0 {
                satisfied = true;
                break;
            }
            if tmp < 0 {
                continue;
            }
            let idx = ilit.unsigned_abs() as usize;
            if idx < internal.i2e.len() && internal.i2e[idx] != 0 {
                eclause.push(internal.externalize(ilit));
            }
        }
        if !satisfied {
            result.push(eclause);
        }
    }
    result
}

/// External units of non-frozen fixed variables
/// (`External::traverse_all_non_frozen_units_as_witnesses`).
fn non_frozen_units(internal: &Internal) -> Vec<i32> {
    let mut units = Vec::new();
    if internal.unsat {
        return units;
    }
    for idx in 1..=internal.ext_max_var {
        if elit_frozen(internal, idx) {
            continue;
        }
        let tmp = elit_fixed(internal, idx);
        if tmp == 0 {
            continue;
        }
        units.push(if tmp < 0 { -idx } else { idx });
    }
    units
}

unsafe fn internal_of(this: *const c_void) -> Option<*mut Internal> {
    match unsafe { wrapper_ref(this) } {
        Some(w) => {
            let p = w.solver.internal;
            if p.is_null() {
                None
            } else {
                Some(p)
            }
        }
        None => None,
    }
}

/*========================================================================*/
// `CaDiCaL::Solver` construction / destruction.

fn solver_ctor_impl(this: *mut c_void) -> *mut c_void {
    if this.is_null() {
        return this;
    }
    // Zero the fields present in every layout (up to `external`),
    // then set the state and store the ccadical handle.
    unsafe {
        std::ptr::write_bytes(this as *mut u8, 0, 24);
        write_i32(this, OFF_STATE, STATE_CONFIGURING);
        let h = ccadical_init();
        write_ptr(this, OFF_INTERNAL, h as *mut c_void);
        write_ptr(this, OFF_EXTERNAL, std::ptr::null_mut());
    }
    trace_open_env(this);
    this
}

fn solver_dtor_impl(this: *mut c_void) {
    if this.is_null() {
        return;
    }
    if trace_unregister(this) {
        unsafe {
            if read_bool(this, OFF_CLOSE_TRACE) {
                let file = read_ptr(this, OFF_TRACE_FILE);
                if !file.is_null() {
                    fclose(file);
                }
            }
            write_bool(this, OFF_CLOSE_TRACE, false);
            write_ptr(this, OFF_TRACE_FILE, std::ptr::null_mut());
        }
    }
    let h = unsafe { handle(this) };
    if !h.is_null() {
        ccadical_release(h);
    }
    unsafe {
        write_ptr(this, OFF_INTERNAL, std::ptr::null_mut());
        write_i32(this, OFF_STATE, STATE_DELETING);
    }
}

/// `CaDiCaL::Solver::Solver()` (complete-object constructor).
#[export_name = "_ZN7CaDiCaL6SolverC1Ev"]
pub extern "C" fn solver_ctor_c1(this: *mut c_void) -> *mut c_void {
    solver_ctor_impl(this)
}

/// `CaDiCaL::Solver::Solver()` (base-object constructor).
#[export_name = "_ZN7CaDiCaL6SolverC2Ev"]
pub extern "C" fn solver_ctor_c2(this: *mut c_void) -> *mut c_void {
    solver_ctor_impl(this)
}

/// `CaDiCaL::Solver::~Solver()` (complete destructor).
#[export_name = "_ZN7CaDiCaL6SolverD1Ev"]
pub extern "C" fn solver_dtor_d1(this: *mut c_void) {
    solver_dtor_impl(this);
}

/// `CaDiCaL::Solver::~Solver()` (base destructor).
#[export_name = "_ZN7CaDiCaL6SolverD2Ev"]
pub extern "C" fn solver_dtor_d2(this: *mut c_void) {
    solver_dtor_impl(this);
}

/// `CaDiCaL::Solver::signature()`.
#[export_name = "_ZN7CaDiCaL6Solver9signatureEv"]
pub extern "C" fn solver_signature() -> *const c_char {
    ccadical_signature()
}

static VERSION_STR: OnceLock<CString> = OnceLock::new();

/// `CaDiCaL::Solver::version()`.
#[export_name = "_ZN7CaDiCaL6Solver7versionEv"]
pub extern "C" fn solver_version() -> *const c_char {
    VERSION_STR
        .get_or_init(|| CString::new(RustSolver::version()).unwrap_or_default())
        .as_ptr()
}

/*========================================================================*/
// `CaDiCaL::Solver` core (IPASIR) functions.

/// `CaDiCaL::Solver::add(int)`.
#[export_name = "_ZN7CaDiCaL6Solver3addEi"]
pub extern "C" fn solver_add(this: *mut c_void, lit: c_int) {
    trace_line(this, &format!("add {}", lit));
    ccadical_add(unsafe { handle(this) }, lit);
    unsafe { sync_state(this) };
}

/// `CaDiCaL::Solver::clause(int)` (unit clause).
#[export_name = "_ZN7CaDiCaL6Solver6clauseEi"]
pub extern "C" fn solver_clause_1(this: *mut c_void, a: c_int) {
    ccadical_add(unsafe { handle(this) }, a);
    ccadical_add(unsafe { handle(this) }, 0);
    unsafe { sync_state(this) };
}

/// `CaDiCaL::Solver::clause(int, int)`.
#[export_name = "_ZN7CaDiCaL6Solver6clauseEii"]
pub extern "C" fn solver_clause_2(this: *mut c_void, a: c_int, b: c_int) {
    let h = unsafe { handle(this) };
    ccadical_add(h, a);
    ccadical_add(h, b);
    ccadical_add(h, 0);
    unsafe { sync_state(this) };
}

/// `CaDiCaL::Solver::clause(int, int, int)`.
#[export_name = "_ZN7CaDiCaL6Solver6clauseEiii"]
pub extern "C" fn solver_clause_3(this: *mut c_void, a: c_int, b: c_int, c: c_int) {
    let h = unsafe { handle(this) };
    ccadical_add(h, a);
    ccadical_add(h, b);
    ccadical_add(h, c);
    ccadical_add(h, 0);
    unsafe { sync_state(this) };
}

/// `CaDiCaL::Solver::clause(int, int, int, int)`.
#[export_name = "_ZN7CaDiCaL6Solver6clauseEiiii"]
pub extern "C" fn solver_clause_4(this: *mut c_void, a: c_int, b: c_int, c: c_int, d: c_int) {
    let h = unsafe { handle(this) };
    for lit in [a, b, c, d, 0] {
        ccadical_add(h, lit);
    }
    unsafe { sync_state(this) };
}

/// `CaDiCaL::Solver::clause(int, int, int, int, int)`.
#[export_name = "_ZN7CaDiCaL6Solver6clauseEiiiii"]
pub extern "C" fn solver_clause_5(
    this: *mut c_void,
    a: c_int,
    b: c_int,
    c: c_int,
    d: c_int,
    e: c_int,
) {
    let h = unsafe { handle(this) };
    for lit in [a, b, c, d, e, 0] {
        ccadical_add(h, lit);
    }
    unsafe { sync_state(this) };
}

/// `CaDiCaL::Solver::clause(std::vector<int> const&)`.
#[export_name = "_ZN7CaDiCaL6Solver6clauseERKSt6vectorIiSaIiEE"]
pub extern "C" fn solver_clause_vec(this: *mut c_void, lits: *const c_void) {
    let slice: Vec<i32> = unsafe { cpp_vec_slice(lits) }.to_vec();
    if let Some(w) = unsafe { wrapper_mut(this) } {
        w.solver.clause(&slice);
    }
    unsafe { sync_state(this) };
}

/// `CaDiCaL::Solver::clause(int const*, unsigned long)`.
#[export_name = "_ZN7CaDiCaL6Solver6clauseEPKim"]
pub extern "C" fn solver_clause_ptr(this: *mut c_void, lits: *const c_int, size: usize) {
    let slice: Vec<i32> = if lits.is_null() {
        Vec::new()
    } else {
        unsafe { std::slice::from_raw_parts(lits, size) }.to_vec()
    };
    if let Some(w) = unsafe { wrapper_mut(this) } {
        w.solver.clause(&slice);
    }
    unsafe { sync_state(this) };
}

/// `CaDiCaL::Solver::inconsistent()`.
#[export_name = "_ZN7CaDiCaL6Solver12inconsistentEv"]
pub extern "C" fn solver_inconsistent(this: *mut c_void) -> bool {
    match unsafe { wrapper_ref(this) } {
        Some(w) => w.solver.inconsistent(),
        None => false,
    }
}

/// `CaDiCaL::Solver::assume(int)`.
#[export_name = "_ZN7CaDiCaL6Solver6assumeEi"]
pub extern "C" fn solver_assume(this: *mut c_void, lit: c_int) {
    trace_line(this, &format!("assume {}", lit));
    ccadical_assume(unsafe { handle(this) }, lit);
    unsafe { sync_state(this) };
}

/// `CaDiCaL::Solver::solve()`.
#[export_name = "_ZN7CaDiCaL6Solver5solveEv"]
pub extern "C" fn solver_solve(this: *mut c_void) -> c_int {
    trace_line(this, "solve");
    let res = ccadical_solve(unsafe { handle(this) });
    unsafe { sync_state(this) };
    res
}

/// `CaDiCaL::Solver::val(int, bool)`.
#[export_name = "_ZN7CaDiCaL6Solver3valEib"]
pub extern "C" fn solver_val(this: *mut c_void, lit: c_int, use_default: bool) -> c_int {
    // Direct call: `ccadical_val` hard-codes `use_default = true`.
    match unsafe { wrapper_ref(this) } {
        Some(w) => w.solver.val(lit, use_default),
        None => 0,
    }
}

/// `CaDiCaL::Solver::flip(int)`.
#[export_name = "_ZN7CaDiCaL6Solver4flipEi"]
pub extern "C" fn solver_flip(this: *mut c_void, lit: c_int) -> bool {
    match unsafe { wrapper_mut(this) } {
        Some(w) => {
            let r = w.solver.flip(lit);
            r
        }
        None => false,
    }
}

/// `CaDiCaL::Solver::flippable(int)`.
#[export_name = "_ZN7CaDiCaL6Solver9flippableEi"]
pub extern "C" fn solver_flippable(this: *const c_void, lit: c_int) -> bool {
    match unsafe { wrapper_ref(this) } {
        Some(w) => w.solver.flippable(lit),
        None => false,
    }
}

/// `CaDiCaL::Solver::failed(int)`.
#[export_name = "_ZN7CaDiCaL6Solver6failedEi"]
pub extern "C" fn solver_failed(this: *mut c_void, lit: c_int) -> bool {
    ccadical_failed(unsafe { handle(this) }, lit) != 0
}

/*========================================================================*/
// Connection functions.

/// `CaDiCaL::Solver::connect_terminator(CaDiCaL::Terminator*)`.
#[export_name = "_ZN7CaDiCaL6Solver18connect_terminatorEPNS_10TerminatorE"]
pub extern "C" fn solver_connect_terminator(this: *mut c_void, terminator: *mut c_void) {
    if let Some(w) = unsafe { wrapper_mut(this) } {
        if terminator.is_null() {
            w.solver.disconnect_terminator();
        } else {
            w.solver
                .connect_terminator(Box::new(CppTerminator { obj: terminator }));
        }
    }
    unsafe { sync_state(this) };
}

/// `CaDiCaL::Solver::disconnect_terminator()`.
#[export_name = "_ZN7CaDiCaL6Solver21disconnect_terminatorEv"]
pub extern "C" fn solver_disconnect_terminator(this: *mut c_void) {
    if let Some(w) = unsafe { wrapper_mut(this) } {
        w.solver.disconnect_terminator();
    }
    unsafe { sync_state(this) };
}

/// `CaDiCaL::Solver::connect_learner(CaDiCaL::Learner*)`.
#[export_name = "_ZN7CaDiCaL6Solver15connect_learnerEPNS_7LearnerE"]
pub extern "C" fn solver_connect_learner(this: *mut c_void, learner: *mut c_void) {
    if let Some(w) = unsafe { wrapper_mut(this) } {
        if learner.is_null() {
            w.solver.disconnect_learner();
        } else {
            w.solver.connect_learner(Box::new(CppLearner { obj: learner }));
        }
    }
    unsafe { sync_state(this) };
}

/// `CaDiCaL::Solver::disconnect_learner()`.
#[export_name = "_ZN7CaDiCaL6Solver18disconnect_learnerEv"]
pub extern "C" fn solver_disconnect_learner(this: *mut c_void) {
    trace_line(this, "disconnect_learner");
    if let Some(w) = unsafe { wrapper_mut(this) } {
        w.solver.disconnect_learner();
    }
    unsafe { sync_state(this) };
}

/// `CaDiCaL::Solver::connect_fixed_listener(CaDiCaL::FixedAssignmentListener*)`.
#[export_name = "_ZN7CaDiCaL6Solver22connect_fixed_listenerEPNS_23FixedAssignmentListenerE"]
pub extern "C" fn solver_connect_fixed_listener(this: *mut c_void, listener: *mut c_void) {
    if let Some(w) = unsafe { wrapper_mut(this) } {
        if listener.is_null() {
            w.solver.disconnect_fixed_listener();
        } else {
            w.solver
                .connect_fixed_listener(Box::new(CppFixedListener { obj: listener }));
        }
    }
    unsafe { sync_state(this) };
}

/// `CaDiCaL::Solver::disconnect_fixed_listener()`.
#[export_name = "_ZN7CaDiCaL6Solver25disconnect_fixed_listenerEv"]
pub extern "C" fn solver_disconnect_fixed_listener(this: *mut c_void) {
    if let Some(w) = unsafe { wrapper_mut(this) } {
        w.solver.disconnect_fixed_listener();
    }
    unsafe { sync_state(this) };
}

/// `CaDiCaL::Solver::connect_external_propagator(CaDiCaL::ExternalPropagator*)`.
#[export_name = "_ZN7CaDiCaL6Solver27connect_external_propagatorEPNS_18ExternalPropagatorE"]
pub extern "C" fn solver_connect_external_propagator(this: *mut c_void, propagator: *mut c_void) {
    if propagator.is_null() {
        return;
    }
    if let Some(w) = unsafe { wrapper_mut(this) } {
        w.solver
            .connect_external_propagator(Box::new(CppPropagator { obj: propagator }));
    }
    unsafe { sync_state(this) };
}

/// `CaDiCaL::Solver::disconnect_external_propagator()`.
#[export_name = "_ZN7CaDiCaL6Solver30disconnect_external_propagatorEv"]
pub extern "C" fn solver_disconnect_external_propagator(this: *mut c_void) {
    if let Some(w) = unsafe { wrapper_mut(this) } {
        w.solver.disconnect_external_propagator();
    }
    unsafe { sync_state(this) };
}

/// `CaDiCaL::Solver::add_observed_var(int)`.
#[export_name = "_ZN7CaDiCaL6Solver16add_observed_varEi"]
pub extern "C" fn solver_add_observed_var(this: *mut c_void, var: c_int) {
    if let Some(w) = unsafe { wrapper_mut(this) } {
        w.solver.add_observed_var(var);
    }
    unsafe { sync_state(this) };
}

/// `CaDiCaL::Solver::remove_observed_var(int)`.
#[export_name = "_ZN7CaDiCaL6Solver19remove_observed_varEi"]
pub extern "C" fn solver_remove_observed_var(this: *mut c_void, var: c_int) {
    if let Some(w) = unsafe { wrapper_mut(this) } {
        w.solver.remove_observed_var(var);
    }
    unsafe { sync_state(this) };
}

/// `CaDiCaL::Solver::reset_observed_vars()`.
#[export_name = "_ZN7CaDiCaL6Solver19reset_observed_varsEv"]
pub extern "C" fn solver_reset_observed_vars(this: *mut c_void) {
    if let Some(w) = unsafe { wrapper_mut(this) } {
        w.solver.reset_observed_vars();
    }
    unsafe { sync_state(this) };
}

/// `CaDiCaL::Solver::is_decision(int)`.
#[export_name = "_ZN7CaDiCaL6Solver11is_decisionEi"]
pub extern "C" fn solver_is_decision(this: *const c_void, lit: c_int) -> bool {
    match unsafe { wrapper_ref(this) } {
        Some(w) => w.solver.is_decision(lit),
        None => false,
    }
}

/// `CaDiCaL::Solver::force_backtrack(int)`.
#[export_name = "_ZN7CaDiCaL6Solver15force_backtrackEi"]
pub extern "C" fn solver_force_backtrack(this: *mut c_void, new_level: c_int) {
    if let Some(w) = unsafe { wrapper_mut(this) } {
        w.solver.force_backtrack(new_level);
    }
}

/// `CaDiCaL::Solver::force_unassign(int)`.
#[export_name = "_ZN7CaDiCaL6Solver14force_unassignEi"]
pub extern "C" fn solver_force_unassign(this: *mut c_void, lit: c_int) -> bool {
    match unsafe { wrapper_mut(this) } {
        Some(w) => w.solver.force_unassign(lit),
        None => false,
    }
}

/// `CaDiCaL::Solver::observed(int)` (private in the header, used
/// by mobical; exported for completeness).
#[export_name = "_ZN7CaDiCaL6Solver8observedEi"]
pub extern "C" fn solver_observed(this: *const c_void, lit: c_int) -> bool {
    match unsafe { wrapper_ref(this) } {
        Some(w) => w.solver.observed(lit),
        None => false,
    }
}

/*========================================================================*/
// Constraint / propagation / lookahead functions.

/// `CaDiCaL::Solver::constrain(int)`.
#[export_name = "_ZN7CaDiCaL6Solver9constrainEi"]
pub extern "C" fn solver_constrain(this: *mut c_void, lit: c_int) {
    trace_line(this, &format!("constrain {}", lit));
    ccadical_constrain(unsafe { handle(this) }, lit);
    unsafe { sync_state(this) };
}

/// `CaDiCaL::Solver::constraint_failed()`.
#[export_name = "_ZN7CaDiCaL6Solver17constraint_failedEv"]
pub extern "C" fn solver_constraint_failed(this: *mut c_void) -> bool {
    ccadical_constraint_failed(unsafe { handle(this) }) != 0
}

/// `CaDiCaL::Solver::reset_constraint()` (not declared in the
/// shipped header, but present in upstream builds / the task list).
#[export_name = "_ZN7CaDiCaL6Solver16reset_constraintEv"]
pub extern "C" fn solver_reset_constraint(this: *mut c_void) {
    if let Some(w) = unsafe { wrapper_mut(this) } {
        w.solver.reset_constraint();
    }
    unsafe { sync_state(this) };
}

/// `CaDiCaL::Solver::propagate()`.
#[export_name = "_ZN7CaDiCaL6Solver9propagateEv"]
pub extern "C" fn solver_propagate(this: *mut c_void) -> c_int {
    trace_line(this, "propagate");
    let res = match unsafe { wrapper_mut(this) } {
        Some(w) => w.solver.propagate(),
        None => 0,
    };
    unsafe { sync_state(this) };
    res
}

/// `CaDiCaL::Solver::implied(std::vector<int>&)`.
#[export_name = "_ZN7CaDiCaL6Solver7impliedERSt6vectorIiSaIiEE"]
pub extern "C" fn solver_implied(this: *mut c_void, implicates: *mut c_void) {
    let mut collected: Vec<i32> = Vec::new();
    if let Some(w) = unsafe { wrapper_mut(this) } {
        w.solver.implied(&mut collected);
    }
    unsafe { sync_state(this) };
    unsafe { cpp_vec_assign(implicates, &collected) };
}

/// `CaDiCaL::Solver::lookahead()`.
#[export_name = "_ZN7CaDiCaL6Solver9lookaheadEv"]
pub extern "C" fn solver_lookahead(this: *mut c_void) -> c_int {
    let res = match unsafe { wrapper_mut(this) } {
        Some(w) => w.solver.lookahead(),
        None => 0,
    };
    unsafe { sync_state(this) };
    res
}

/// `CaDiCaL::Solver::generate_cubes(int, int)`: returns
/// `CubesWithStatus` by value (hidden SysV sret pointer first):
/// `{ int status; std::vector<std::vector<int>> cubes; }` with
/// the vector at offset 8 (libstdc++ layout; the allocations are
/// `malloc`ed so the C++ caller's destructor can free them).
#[export_name = "_ZN7CaDiCaL6Solver14generate_cubesEii"]
pub extern "C" fn solver_generate_cubes(
    ret: *mut u8,
    this: *mut c_void,
    depth: c_int,
    min_depth: c_int,
) {
    if ret.is_null() {
        return;
    }
    let (status, cubes) = match unsafe { wrapper_mut(this) } {
        Some(w) => {
            let c = w.solver.generate_cubes(depth, min_depth);
            (c.status, c.cubes)
        }
        None => (0, Vec::new()),
    };
    unsafe { sync_state(this) };
    unsafe {
        // Build the inner vectors.
        let mut outer: Vec<CppVec> = Vec::with_capacity(cubes.len());
        for cube in &cubes {
            if cube.is_empty() {
                outer.push(CppVec {
                    begin: std::ptr::null_mut(),
                    end: std::ptr::null_mut(),
                    cap: std::ptr::null_mut(),
                });
            } else {
                let buf = malloc(4 * cube.len()) as *mut i32;
                if buf.is_null() {
                    outer.push(CppVec {
                        begin: std::ptr::null_mut(),
                        end: std::ptr::null_mut(),
                        cap: std::ptr::null_mut(),
                    });
                } else {
                    std::ptr::copy_nonoverlapping(cube.as_ptr(), buf, cube.len());
                    outer.push(CppVec {
                        begin: buf,
                        end: buf.add(cube.len()),
                        cap: buf.add(cube.len()),
                    });
                }
            }
        }
        let (obegin, oend, ocap) = if outer.is_empty() {
            (
                std::ptr::null_mut(),
                std::ptr::null_mut(),
                std::ptr::null_mut(),
            )
        } else {
            let buf = malloc(24 * outer.len()) as *mut CppVec;
            std::ptr::copy_nonoverlapping(outer.as_ptr(), buf, outer.len());
            (buf, buf.add(outer.len()), buf.add(outer.len()))
        };
        std::ptr::write_bytes(ret, 0, 32);
        *(ret as *mut i32) = status;
        *((ret.add(8)) as *mut *mut i32) = obegin as *mut i32;
        *((ret.add(16)) as *mut *mut i32) = oend as *mut i32;
        *((ret.add(24)) as *mut *mut i32) = ocap as *mut i32;
    }
}

/// `CaDiCaL::Solver::reset_assumptions()`.
#[export_name = "_ZN7CaDiCaL6Solver17reset_assumptionsEv"]
pub extern "C" fn solver_reset_assumptions(this: *mut c_void) {
    if let Some(w) = unsafe { wrapper_mut(this) } {
        w.solver.reset_assumptions();
    }
    unsafe { sync_state(this) };
}

/*========================================================================*/
// Variable management.

/// `CaDiCaL::Solver::copy(CaDiCaL::Solver&) const`.
#[export_name = "_ZNK7CaDiCaL6Solver4copyERS0_"]
pub extern "C" fn solver_copy(this: *const c_void, other: *mut c_void) {
    let src = unsafe { handle(this) };
    let dst = unsafe { handle(other) };
    if src.is_null() || dst.is_null() {
        return;
    }
    let src_w = unsafe { &*src };
    let dst_w = unsafe { &mut *dst };
    src_w.solver.copy(&mut dst_w.solver);
    unsafe { sync_state(this as *mut c_void) };
    unsafe { sync_state(other) };
}

/// `CaDiCaL::Solver::vars() const`.
#[export_name = "_ZNK7CaDiCaL6Solver4varsEv"]
pub extern "C" fn solver_vars(this: *mut c_void) -> c_int {
    ccadical_vars(unsafe { handle(this) })
}

/// Non-const `vars()` mangling (present in some upstream builds).
#[export_name = "_ZN7CaDiCaL6Solver4varsEv"]
pub extern "C" fn solver_vars_nonconst(this: *mut c_void) -> c_int {
    ccadical_vars(unsafe { handle(this) })
}

/// `CaDiCaL::Solver::resize(int)`.
#[export_name = "_ZN7CaDiCaL6Solver6resizeEi"]
pub extern "C" fn solver_resize(this: *mut c_void, min_max_var: c_int) {
    if let Some(w) = unsafe { wrapper_mut(this) } {
        w.solver.resize(min_max_var);
    }
    unsafe { sync_state(this) };
}

/// `CaDiCaL::Solver::declare_more_variables(int)`.
#[export_name = "_ZN7CaDiCaL6Solver22declare_more_variablesEi"]
pub extern "C" fn solver_declare_more_variables(this: *mut c_void, n: c_int) -> c_int {
    trace_line(this, &format!("declare_more_variables {}", n));
    let r = ccadical_declare_more_variables(unsafe { handle(this) }, n);
    unsafe { sync_state(this) };
    r
}

/// `CaDiCaL::Solver::declare_one_more_variable()`.
#[export_name = "_ZN7CaDiCaL6Solver25declare_one_more_variableEv"]
pub extern "C" fn solver_declare_one_more_variable(this: *mut c_void) -> c_int {
    let r = ccadical_declare_one_more_variable(unsafe { handle(this) });
    unsafe { sync_state(this) };
    trace_line(this, &format!("declare_one_more_variable -> {}", r));
    r
}

/// `CaDiCaL::Solver::get_statistic_value(char const*) const`.
#[export_name = "_ZNK7CaDiCaL6Solver19get_statistic_valueEPKc"]
pub extern "C" fn solver_get_statistic_value(this: *const c_void, name: *const c_char) -> i64 {
    let name = match c_string(name) {
        Some(n) => n,
        None => return -1,
    };
    match unsafe { wrapper_ref(this) } {
        Some(w) => w.solver.get_statistic_value(&name),
        None => -1,
    }
}

/*========================================================================*/
// API-call tracing entry points.

/// `CaDiCaL::Solver::trace_api_calls(FILE*)`.
#[export_name = "_ZN7CaDiCaL6Solver15trace_api_callsEP8_IO_FILE"]
pub extern "C" fn solver_trace_api_calls_file(this: *mut c_void, file: *mut c_void) {
    if this.is_null() || file.is_null() {
        return;
    }
    unsafe {
        write_bool(this, OFF_CLOSE_TRACE, false);
        write_ptr(this, OFF_TRACE_FILE, file);
    }
    trace_register(this);
    trace_line(this, "init");
}

/// `CaDiCaL::Solver::trace_api_calls(char const*)`.
#[export_name = "_ZN7CaDiCaL6Solver15trace_api_callsEPKc"]
pub extern "C" fn solver_trace_api_calls_path(this: *mut c_void, path: *const c_char) {
    if this.is_null() || path.is_null() {
        return;
    }
    let mode = CString::new("w").unwrap();
    let file = unsafe { fopen(path, mode.as_ptr()) };
    if file.is_null() {
        return;
    }
    unsafe {
        write_bool(this, OFF_CLOSE_TRACE, true);
        write_ptr(this, OFF_TRACE_FILE, file);
    }
    trace_register(this);
    trace_line(this, "init");
}

/*========================================================================*/
// Options, configurations and limits.

/// `CaDiCaL::Solver::is_valid_option(char const*)` (static).
#[export_name = "_ZN7CaDiCaL6Solver15is_valid_optionEPKc"]
pub extern "C" fn solver_is_valid_option(name: *const c_char) -> bool {
    match c_string(name) {
        Some(n) => RustSolver::is_valid_option(&n),
        None => false,
    }
}

/// `CaDiCaL::Solver::is_preprocessing_option(char const*)` (static).
#[export_name = "_ZN7CaDiCaL6Solver23is_preprocessing_optionEPKc"]
pub extern "C" fn solver_is_preprocessing_option(name: *const c_char) -> bool {
    match c_string(name) {
        Some(n) => RustSolver::is_preprocessing_option(&n),
        None => false,
    }
}

/// `CaDiCaL::Solver::is_valid_long_option(char const*)` (static).
#[export_name = "_ZN7CaDiCaL6Solver20is_valid_long_optionEPKc"]
pub extern "C" fn solver_is_valid_long_option(arg: *const c_char) -> bool {
    match c_string(arg) {
        Some(n) => RustSolver::is_valid_long_option(&n),
        None => false,
    }
}

/// `CaDiCaL::Solver::is_valid_configuration(char const*)` (static).
#[export_name = "_ZN7CaDiCaL6Solver22is_valid_configurationEPKc"]
pub extern "C" fn solver_is_valid_configuration(name: *const c_char) -> bool {
    match c_string(name) {
        Some(n) => RustSolver::is_valid_configuration(&n),
        None => false,
    }
}

/// `CaDiCaL::Solver::get(char const*)`.
#[export_name = "_ZN7CaDiCaL6Solver3getEPKc"]
pub extern "C" fn solver_get(this: *mut c_void, name: *const c_char) -> c_int {
    ccadical_get_option(unsafe { handle(this) }, name)
}

/// `CaDiCaL::Solver::prefix(char const*)`.
#[export_name = "_ZN7CaDiCaL6Solver6prefixEPKc"]
pub extern "C" fn solver_prefix(this: *mut c_void, prefix: *const c_char) {
    let prefix = match c_string(prefix) {
        Some(p) => p,
        None => return,
    };
    if let Some(w) = unsafe { wrapper_mut(this) } {
        w.solver.prefix(&prefix);
    }
}

/// `CaDiCaL::Solver::set(char const*, int)`.
#[export_name = "_ZN7CaDiCaL6Solver3setEPKci"]
pub extern "C" fn solver_set(this: *mut c_void, name: *const c_char, val: c_int) -> bool {
    trace_line(
        this,
        &format!(
            "set {} {}",
            c_string(name).unwrap_or_default(),
            val
        ),
    );
    // Direct call (keeps the bool result `ccadical_set_option`
    // drops); an invalid name yields false as upstream.
    let name = match c_string(name) {
        Some(n) => n,
        None => return false,
    };
    let res = match unsafe { wrapper_mut(this) } {
        Some(w) => w.solver.set(&name, val),
        None => false,
    };
    unsafe { sync_state(this) };
    res
}

/// `CaDiCaL::Solver::set_long_option(char const*)`.
#[export_name = "_ZN7CaDiCaL6Solver15set_long_optionEPKc"]
pub extern "C" fn solver_set_long_option(this: *mut c_void, arg: *const c_char) -> bool {
    let arg = match c_string(arg) {
        Some(a) => a,
        None => return false,
    };
    let res = match unsafe { wrapper_mut(this) } {
        Some(w) => w.solver.set_long_option(&arg),
        None => false,
    };
    unsafe { sync_state(this) };
    res
}

/// `CaDiCaL::Solver::configure(char const*)`.
#[export_name = "_ZN7CaDiCaL6Solver9configureEPKc"]
pub extern "C" fn solver_configure(this: *mut c_void, name: *const c_char) -> bool {
    trace_line(this, &format!("configure {}", c_string(name).unwrap_or_default()));
    let name = match c_string(name) {
        Some(n) => n,
        None => return false,
    };
    let res = match unsafe { wrapper_mut(this) } {
        Some(w) => w.solver.configure(&name),
        None => false,
    };
    unsafe { sync_state(this) };
    res
}

/// `CaDiCaL::Solver::optimize(int)`.
#[export_name = "_ZN7CaDiCaL6Solver8optimizeEi"]
pub extern "C" fn solver_optimize(this: *mut c_void, val: c_int) {
    if let Some(w) = unsafe { wrapper_mut(this) } {
        w.solver.optimize(val);
    }
    unsafe { sync_state(this) };
}

fn solver_limit_impl(this: *mut c_void, name: *const c_char, val: i64) -> bool {
    let name = match c_string(name) {
        Some(n) => n,
        None => return false,
    };
    let clamped = val.clamp(i32::MIN as i64, i32::MAX as i64) as c_int;
    let res = match unsafe { wrapper_mut(this) } {
        Some(w) => w.solver.limit(&name, clamped),
        None => false,
    };
    unsafe { sync_state(this) };
    res
}

/// `CaDiCaL::Solver::limit(char const*, long)` (`int64_t`).
#[export_name = "_ZN7CaDiCaL6Solver5limitEPKcl"]
pub extern "C" fn solver_limit(this: *mut c_void, name: *const c_char, val: i64) -> bool {
    solver_limit_impl(this, name, val)
}

/// `limit(char const*, int)` mangling (some upstream builds).
#[export_name = "_ZN7CaDiCaL6Solver5limitEPKci"]
pub extern "C" fn solver_limit_int(this: *mut c_void, name: *const c_char, val: c_int) -> bool {
    solver_limit_impl(this, name, val as i64)
}

/// `CaDiCaL::Solver::is_valid_limit(char const*)`.
#[export_name = "_ZN7CaDiCaL6Solver14is_valid_limitEPKc"]
pub extern "C" fn solver_is_valid_limit(_this: *mut c_void, name: *const c_char) -> bool {
    match c_string(name) {
        Some(n) => RustSolver::is_valid_limit(&n),
        None => false,
    }
}

/// `CaDiCaL::Solver::active() const`.
#[export_name = "_ZNK7CaDiCaL6Solver6activeEv"]
pub extern "C" fn solver_active(this: *mut c_void) -> c_int {
    ccadical_active(unsafe { handle(this) }) as c_int
}

/// `CaDiCaL::Solver::redundant() const`.
#[export_name = "_ZNK7CaDiCaL6Solver9redundantEv"]
pub extern "C" fn solver_redundant(this: *const c_void) -> i64 {
    match unsafe { wrapper_ref(this) } {
        Some(w) => w.solver.redundant(),
        None => 0,
    }
}

/// `CaDiCaL::Solver::irredundant() const`.
#[export_name = "_ZNK7CaDiCaL6Solver11irredundantEv"]
pub extern "C" fn solver_irredundant(this: *mut c_void) -> i64 {
    ccadical_irredundant(unsafe { handle(this) })
}

/*========================================================================*/
// Simplification, termination, freezing, phases.

/// `CaDiCaL::Solver::simplify(int)`.
#[export_name = "_ZN7CaDiCaL6Solver8simplifyEi"]
pub extern "C" fn solver_simplify(this: *mut c_void, rounds: c_int) -> c_int {
    trace_line(this, &format!("simplify {}", rounds));
    let res = match unsafe { wrapper_mut(this) } {
        Some(w) => w.solver.simplify(rounds),
        None => 0,
    };
    unsafe { sync_state(this) };
    res
}

/// `CaDiCaL::Solver::terminate()`.
#[export_name = "_ZN7CaDiCaL6Solver9terminateEv"]
pub extern "C" fn solver_terminate(this: *mut c_void) {
    ccadical_terminate(unsafe { handle(this) });
}

/// `CaDiCaL::Solver::frozen(int) const`.
#[export_name = "_ZNK7CaDiCaL6Solver6frozenEi"]
pub extern "C" fn solver_frozen(this: *mut c_void, lit: c_int) -> bool {
    ccadical_frozen(unsafe { handle(this) }, lit) != 0
}

/// `CaDiCaL::Solver::freeze(int)`.
#[export_name = "_ZN7CaDiCaL6Solver6freezeEi"]
pub extern "C" fn solver_freeze(this: *mut c_void, lit: c_int) {
    trace_line(this, &format!("freeze {}", lit));
    ccadical_freeze(unsafe { handle(this) }, lit);
    unsafe { sync_state(this) };
}

/// `CaDiCaL::Solver::melt(int)`.
#[export_name = "_ZN7CaDiCaL6Solver4meltEi"]
pub extern "C" fn solver_melt(this: *mut c_void, lit: c_int) {
    ccadical_melt(unsafe { handle(this) }, lit);
    unsafe { sync_state(this) };
}

/// `CaDiCaL::Solver::fixed(int) const`.
#[export_name = "_ZNK7CaDiCaL6Solver5fixedEi"]
pub extern "C" fn solver_fixed(this: *mut c_void, lit: c_int) -> c_int {
    ccadical_fixed(unsafe { handle(this) }, lit)
}

/// `CaDiCaL::Solver::phase(int)`.
#[export_name = "_ZN7CaDiCaL6Solver5phaseEi"]
pub extern "C" fn solver_phase(this: *mut c_void, lit: c_int) {
    ccadical_phase(unsafe { handle(this) }, lit);
    unsafe { sync_state(this) };
}

/// `CaDiCaL::Solver::unphase(int)`.
#[export_name = "_ZN7CaDiCaL6Solver7unphaseEi"]
pub extern "C" fn solver_unphase(this: *mut c_void, lit: c_int) {
    ccadical_unphase(unsafe { handle(this) }, lit);
    unsafe { sync_state(this) };
}

/*========================================================================*/
// Proof tracing (via `trace_proof`; externally connected C++
// tracers are no-op shims, see the header comment).

/// `CaDiCaL::Solver::trace_proof(char const*)`.
#[export_name = "_ZN7CaDiCaL6Solver11trace_proofEPKc"]
pub extern "C" fn solver_trace_proof_path(this: *mut c_void, path: *const c_char) -> bool {
    let r = ccadical_trace_proof(unsafe { handle(this) }, std::ptr::null_mut(), path) != 0;
    unsafe { sync_state(this) };
    r
}

/// `CaDiCaL::Solver::trace_proof(FILE*, char const*)`.
#[export_name = "_ZN7CaDiCaL6Solver11trace_proofEP8_IO_FILEPKc"]
pub extern "C" fn solver_trace_proof_file(
    this: *mut c_void,
    file: *mut c_void,
    name: *const c_char,
) -> bool {
    let r = ccadical_trace_proof(unsafe { handle(this) }, file, name) != 0;
    unsafe { sync_state(this) };
    r
}

/// `CaDiCaL::Solver::flush_proof_trace(bool)`.
#[export_name = "_ZN7CaDiCaL6Solver17flush_proof_traceEb"]
pub extern "C" fn solver_flush_proof_trace(this: *mut c_void, print: bool) {
    if let Some(w) = unsafe { wrapper_mut(this) } {
        if w.solver.proof_trace_open() {
            w.solver.flush_proof_trace(print);
        }
    }
}

/// `CaDiCaL::Solver::close_proof_trace(bool)`.
#[export_name = "_ZN7CaDiCaL6Solver17close_proof_traceEb"]
pub extern "C" fn solver_close_proof_trace(this: *mut c_void, print: bool) {
    if let Some(w) = unsafe { wrapper_mut(this) } {
        if w.solver.proof_trace_open() {
            w.solver.close_proof_trace(print);
        }
    }
    unsafe { sync_state(this) };
}

/// `CaDiCaL::Solver::conclude()`.
#[export_name = "_ZN7CaDiCaL6Solver8concludeEv"]
pub extern "C" fn solver_conclude(this: *mut c_void) {
    trace_line(this, "conclude");
    ccadical_conclude(unsafe { handle(this) });
    unsafe { sync_state(this) };
}

// `connect_proof_tracer` overloads: no-op shims (see header).

/// `CaDiCaL::Solver::connect_proof_tracer(CaDiCaL::Tracer*, bool, bool)`.
#[export_name = "_ZN7CaDiCaL6Solver20connect_proof_tracerEPNS_6TracerEbb"]
pub extern "C" fn solver_connect_proof_tracer_tracer(
    _this: *mut c_void,
    _tracer: *mut c_void,
    _antecedents: bool,
    _finalize: bool,
) {
}

/// `CaDiCaL::Solver::connect_proof_tracer(CaDiCaL::InternalTracer*, bool, bool)`.
#[export_name = "_ZN7CaDiCaL6Solver20connect_proof_tracerEPNS_14InternalTracerEbb"]
pub extern "C" fn solver_connect_proof_tracer_internal(
    _this: *mut c_void,
    _tracer: *mut c_void,
    _antecedents: bool,
    _finalize: bool,
) {
}

/// `CaDiCaL::Solver::connect_proof_tracer(CaDiCaL::StatTracer*, bool, bool)`.
#[export_name = "_ZN7CaDiCaL6Solver20connect_proof_tracerEPNS_10StatTracerEbb"]
pub extern "C" fn solver_connect_proof_tracer_stat(
    _this: *mut c_void,
    _tracer: *mut c_void,
    _antecedents: bool,
    _finalize: bool,
) {
}

/// `CaDiCaL::Solver::connect_proof_tracer(CaDiCaL::FileTracer*, bool, bool)`.
#[export_name = "_ZN7CaDiCaL6Solver20connect_proof_tracerEPNS_10FileTracerEbb"]
pub extern "C" fn solver_connect_proof_tracer_file(
    _this: *mut c_void,
    _tracer: *mut c_void,
    _antecedents: bool,
    _finalize: bool,
) {
}

/// `CaDiCaL::Solver::disconnect_proof_tracer(CaDiCaL::Tracer*)`.
#[export_name = "_ZN7CaDiCaL6Solver23disconnect_proof_tracerEPNS_6TracerE"]
pub extern "C" fn solver_disconnect_proof_tracer_tracer(
    _this: *mut c_void,
    tracer: *mut c_void,
) -> bool {
    !tracer.is_null()
}

/// `CaDiCaL::Solver::disconnect_proof_tracer(CaDiCaL::StatTracer*)`.
#[export_name = "_ZN7CaDiCaL6Solver23disconnect_proof_tracerEPNS_10StatTracerE"]
pub extern "C" fn solver_disconnect_proof_tracer_stat(
    _this: *mut c_void,
    tracer: *mut c_void,
) -> bool {
    !tracer.is_null()
}

/// `CaDiCaL::Solver::disconnect_proof_tracer(CaDiCaL::FileTracer*)`.
#[export_name = "_ZN7CaDiCaL6Solver23disconnect_proof_tracerEPNS_10FileTracerE"]
pub extern "C" fn solver_disconnect_proof_tracer_file(
    _this: *mut c_void,
    tracer: *mut c_void,
) -> bool {
    !tracer.is_null()
}

/*========================================================================*/
// Statistics / resources / options printing, usage, build.

/// `CaDiCaL::Solver::statistics()`.
#[export_name = "_ZN7CaDiCaL6Solver10statisticsEv"]
pub extern "C" fn solver_statistics(this: *mut c_void) {
    ccadical_print_statistics(unsafe { handle(this) });
}

/// `CaDiCaL::Solver::resources()`.
#[export_name = "_ZN7CaDiCaL6Solver9resourcesEv"]
pub extern "C" fn solver_resources(this: *mut c_void) {
    if let Some(w) = unsafe { wrapper_mut(this) } {
        w.solver.resources();
    }
}

/// `CaDiCaL::Solver::options()`.
#[export_name = "_ZN7CaDiCaL6Solver7optionsEv"]
pub extern "C" fn solver_options(this: *mut c_void) {
    if let Some(w) = unsafe { wrapper_mut(this) } {
        w.solver.options();
    }
}

/// `CaDiCaL::Solver::usage()` (static).
#[export_name = "_ZN7CaDiCaL6Solver5usageEv"]
pub extern "C" fn solver_usage() {
    RustSolver::usage();
}

/// `CaDiCaL::Solver::configurations()` (static).
#[export_name = "_ZN7CaDiCaL6Solver14configurationsEv"]
pub extern "C" fn solver_configurations() {
    RustSolver::configurations();
}

/// `CaDiCaL::Solver::build(FILE*, char const*)` (static): minimal
/// banner to the given file (see the header comment).
#[export_name = "_ZN7CaDiCaL6Solver5buildEP8_IO_FILEPKc"]
pub extern "C" fn solver_build(file: *mut c_void, prefix: *const c_char) {
    if file.is_null() {
        RustSolver::build();
        return;
    }
    let pfx = c_string(prefix).unwrap_or_else(|| "c ".to_string());
    let fmt = CString::new(format!("{}Version %s\n", pfx)).unwrap_or_default();
    let ver = CString::new(RustSolver::version()).unwrap_or_default();
    unsafe {
        fprintf(file, fmt.as_ptr(), ver.as_ptr());
        fflush(file);
    }
}

/*========================================================================*/
// Traversal and DIMACS/extension writing.

/// `CaDiCaL::Solver::traverse_clauses(CaDiCaL::ClauseIterator&) const`.
#[export_name = "_ZNK7CaDiCaL6Solver16traverse_clausesERNS_14ClauseIteratorE"]
pub extern "C" fn solver_traverse_clauses(this: *mut c_void, it: *mut c_void) -> bool {
    let internal = match unsafe { internal_of(this) } {
        Some(p) => p,
        None => return true,
    };
    let clauses = collect_clauses(unsafe { &*internal });
    for clause in &clauses {
        if !unsafe { call_clause_iterator(it, clause) } {
            return false;
        }
    }
    true
}

/// `CaDiCaL::Solver::traverse_constraint(CaDiCaL::ClauseIterator&) const`.
#[export_name = "_ZNK7CaDiCaL6Solver19traverse_constraintERNS_14ClauseIteratorE"]
pub extern "C" fn solver_traverse_constraint(this: *mut c_void, it: *mut c_void) -> bool {
    let internal = match unsafe { internal_of(this) } {
        Some(p) => p,
        None => return true,
    };
    let internal_ref = unsafe { &*internal };
    if internal_ref.constraint.is_empty() && !internal_ref.unsat_constraint {
        return true;
    }
    if internal_ref.unsat {
        return unsafe { call_clause_iterator(it, &[]) };
    }
    let mut eclause: Vec<i32> = Vec::new();
    let mut satisfied = false;
    for &ilit in &internal_ref.constraint.clone() {
        let tmp = internal_ref.fixed(ilit);
        if tmp > 0 {
            satisfied = true;
            break;
        }
        if tmp < 0 {
            continue;
        }
        eclause.push(internal_ref.externalize(ilit));
    }
    if satisfied {
        return true;
    }
    unsafe { call_clause_iterator(it, &eclause) }
}

fn traverse_witnesses_impl(this: *mut c_void, it: *mut c_void, backward: bool) -> bool {
    let internal_ptr = match unsafe { internal_of(this) } {
        Some(p) => p,
        None => return true,
    };
    let mut adapter = CppWitnessIterator { obj: it };
    let units = non_frozen_units(unsafe { &*internal_ptr });
    let emit_units = |adapter: &mut CppWitnessIterator| -> bool {
        for &unit in &units {
            if !adapter.witness(&[unit], &[unit], 1) {
                return false;
            }
        }
        true
    };
    if backward {
        if !emit_units(&mut adapter) {
            return false;
        }
        unsafe { &mut *internal_ptr }.traverse_witnesses_backward(&mut adapter)
    } else {
        let internal_ref = unsafe { &mut *internal_ptr };
        if !internal_ref.traverse_witnesses_forward(&mut adapter) {
            return false;
        }
        emit_units(&mut adapter)
    }
}

/// `CaDiCaL::Solver::traverse_witnesses_backward(CaDiCaL::WitnessIterator&) const`.
#[export_name = "_ZNK7CaDiCaL6Solver27traverse_witnesses_backwardERNS_15WitnessIteratorE"]
pub extern "C" fn solver_traverse_witnesses_backward(this: *mut c_void, it: *mut c_void) -> bool {
    traverse_witnesses_impl(this, it, true)
}

/// `CaDiCaL::Solver::traverse_witnesses_forward(CaDiCaL::WitnessIterator&) const`.
#[export_name = "_ZNK7CaDiCaL6Solver26traverse_witnesses_forwardERNS_15WitnessIteratorE"]
pub extern "C" fn solver_traverse_witnesses_forward(this: *mut c_void, it: *mut c_void) -> bool {
    traverse_witnesses_impl(this, it, false)
}

/// `CaDiCaL::Solver::write_dimacs(char const*, int)`: returns null
/// on success, an error string otherwise.
#[export_name = "_ZN7CaDiCaL6Solver12write_dimacsEPKci"]
pub extern "C" fn solver_write_dimacs(
    this: *mut c_void,
    path: *const c_char,
    min_max_var: c_int,
) -> *const c_char {
    let path_str = match c_string(path) {
        Some(p) => p,
        None => return error_string("failed to open DIMACS file '?' for writing".to_string()),
    };
    let internal_ptr = match unsafe { internal_of(this) } {
        Some(p) => p,
        None => {
            return error_string(format!(
                "failed to open DIMACS file '{}' for writing",
                path_str
            ))
        }
    };
    // `Solver::write_dimacs` restores clauses first; mirror the
    // guard used by `cadical.rs` (the Rust `restore_clauses`
    // asserts its precondition).
    {
        let internal = unsafe { &mut *internal_ptr };
        if internal.opts.restoreall != 0 || !internal.tainted.is_empty() {
            let _ = internal.restore_clauses();
        }
    }
    let clauses = collect_clauses(unsafe { &*internal_ptr });
    let mut counter_vars: i32 = 0;
    for clause in &clauses {
        for &lit in clause {
            counter_vars = counter_vars.max(lit.abs());
        }
    }
    let actual_max_vars = min_max_var.max(counter_vars);
    let mut text = format!("p cnf {} {}\n", actual_max_vars, clauses.len());
    for clause in &clauses {
        for &lit in clause {
            text.push_str(&format!("{} ", lit));
        }
        text.push_str("0\n");
    }
    match std::fs::write(&path_str, text) {
        Ok(()) => std::ptr::null(),
        Err(_) => error_string(format!(
            "failed to open DIMACS file '{}' for writing",
            path_str
        )),
    }
}

struct WitnessCollector {
    entries: Vec<(Vec<i32>, Vec<i32>)>,
}

impl RustWitnessIterator for WitnessCollector {
    fn witness(&mut self, clause: &[i32], witness: &[i32], _id: i64) -> bool {
        self.entries.push((clause.to_vec(), witness.to_vec()));
        true
    }
}

/// `CaDiCaL::Solver::write_extension(char const*)`.
#[export_name = "_ZN7CaDiCaL6Solver15write_extensionEPKc"]
pub extern "C" fn solver_write_extension(
    this: *mut c_void,
    path: *const c_char,
) -> *const c_char {
    let path_str = match c_string(path) {
        Some(p) => p,
        None => {
            return error_string("failed to open extension file '?' for writing".to_string())
        }
    };
    let internal_ptr = match unsafe { internal_of(this) } {
        Some(p) => p,
        None => {
            return error_string(format!(
                "failed to open extension file '{}' for writing",
                path_str
            ))
        }
    };
    let mut collector = WitnessCollector {
        entries: Vec::new(),
    };
    for &unit in &non_frozen_units(unsafe { &*internal_ptr }) {
        collector.entries.push((vec![unit], vec![unit]));
    }
    let _ = unsafe { &mut *internal_ptr }.traverse_witnesses_backward(&mut collector);
    let mut text = String::new();
    for (clause, witness) in &collector.entries {
        for &lit in clause {
            text.push_str(&format!("{} ", lit));
        }
        text.push_str("0 ");
        for &lit in witness {
            text.push_str(&format!("{} ", lit));
        }
        text.push_str("0\n");
    }
    match std::fs::write(&path_str, text) {
        Ok(()) => std::ptr::null(),
        Err(_) => error_string(format!(
            "failed to open extension file '{}' for writing",
            path_str
        )),
    }
}

/// `CaDiCaL::Solver::transition_to_steady_state()` (private in
/// the header; exported for completeness).
#[export_name = "_ZN7CaDiCaL6Solver26transition_to_steady_stateEv"]
pub extern "C" fn solver_transition_to_steady(this: *mut c_void) {
    if let Some(w) = unsafe { wrapper_mut(this) } {
        w.solver.transition_to_steady_state();
    }
    unsafe { sync_state(this) };
}

/*========================================================================*/
// `CaDiCaL::File` shims (layout in the header comment above).

const FILE_SIZE: usize = 48;
const FILE_OFF_CLOSE_FILE: usize = 12;
const FILE_OFF_FILE: usize = 16;
const FILE_OFF_NAME: usize = 24;
const FILE_OFF_LINENO: usize = 32;
const FILE_OFF_BYTES: usize = 40;

unsafe fn make_file(
    internal: *mut c_void,
    writing: bool,
    close_file: i32,
    file: *mut c_void,
    name: &str,
) -> *mut c_void {
    unsafe {
        let p = malloc(FILE_SIZE);
        if p.is_null() {
            return std::ptr::null_mut();
        }
        std::ptr::write_bytes(p as *mut u8, 0, FILE_SIZE);
        write_ptr(p, 0, internal);
        write_bool(p, 8, writing);
        write_i32(p, FILE_OFF_CLOSE_FILE, close_file);
        write_ptr(p, FILE_OFF_FILE, file);
        let cname = CString::new(name).unwrap_or_default();
        let dup = strdup(cname.as_ptr());
        write_ptr(p, FILE_OFF_NAME, dup as *mut c_void);
        *((p as *mut u8).add(FILE_OFF_LINENO) as *mut u64) = 1;
        *((p as *mut u8).add(FILE_OFF_BYTES) as *mut u64) = 0;
        p
    }
}

fn file_close_impl(this: *mut c_void) {
    if this.is_null() {
        return;
    }
    unsafe {
        let file = read_ptr(this, FILE_OFF_FILE);
        if file.is_null() {
            return;
        }
        let close_file = *((this as *const u8).add(FILE_OFF_CLOSE_FILE) as *const i32);
        match close_file {
            1 => {
                fclose(file);
            }
            2 => {
                pclose(file);
            }
            _ => {}
        }
        write_ptr(this, FILE_OFF_FILE, std::ptr::null_mut());
    }
}

fn file_magic_matches(path: &str, magic: &[u8]) -> bool {
    let cpath = match CString::new(path) {
        Ok(s) => s,
        Err(_) => return false,
    };
    let mode = CString::new("rb").unwrap();
    let f = unsafe { fopen(cpath.as_ptr(), mode.as_ptr()) };
    if f.is_null() {
        return false;
    }
    let mut ok = true;
    for &byte in magic {
        if unsafe { fgetc(f) } != byte as i32 {
            ok = false;
            break;
        }
    }
    unsafe { fclose(f) };
    ok
}

/// `CaDiCaL::File::write(CaDiCaL::Internal*, char const*)`.
#[export_name = "_ZN7CaDiCaL4File5writeEPNS_8InternalEPKc"]
pub extern "C" fn file_write_path(internal: *mut c_void, path: *const c_char) -> *mut c_void {
    let path_str = match c_string(path) {
        Some(p) => p,
        None => return std::ptr::null_mut(),
    };
    if path_str == "<stdout>" {
        extern "C" {
            static mut stdout: *mut c_void;
        }
        let out = unsafe { stdout };
        return unsafe { make_file(internal, true, 0, out, &path_str) };
    }
    if path_str == "<stderr>" {
        extern "C" {
            static mut stderr: *mut c_void;
        }
        let out = unsafe { stderr };
        return unsafe { make_file(internal, true, 0, out, &path_str) };
    }
    let cpath = match CString::new(path_str.clone()) {
        Ok(s) => s,
        Err(_) => return std::ptr::null_mut(),
    };
    let mode = CString::new("wb").unwrap();
    let f = unsafe { fopen(cpath.as_ptr(), mode.as_ptr()) };
    if f.is_null() {
        return std::ptr::null_mut();
    }
    unsafe { make_file(internal, true, 1, f, &path_str) }
}

/// `CaDiCaL::File::write(CaDiCaL::Internal*, FILE*, char const*)`.
#[export_name = "_ZN7CaDiCaL4File5writeEPNS_8InternalEP8_IO_FILEPKc"]
pub extern "C" fn file_write_file(
    internal: *mut c_void,
    file: *mut c_void,
    name: *const c_char,
) -> *mut c_void {
    let name_str = c_string(name).unwrap_or_default();
    unsafe { make_file(internal, true, 0, file, &name_str) }
}

/// `CaDiCaL::File::read(CaDiCaL::Internal*, char const*)`.
#[export_name = "_ZN7CaDiCaL4File4readEPNS_8InternalEPKc"]
pub extern "C" fn file_read_path(internal: *mut c_void, path: *const c_char) -> *mut c_void {
    let path_str = match c_string(path) {
        Some(p) => p,
        None => return std::ptr::null_mut(),
    };
    // Compressed suffixes with a matching magic signature go
    // through a decompression pipe (close_file = 2), anything
    // else is read plainly (close_file = 1) -- mirroring
    // `File::read` in `legacy/src/file.cpp`.
    let pipe_cmd: Option<String> = if path_str.ends_with(".gz") && file_magic_matches(&path_str, &[0x1F, 0x8B]) {
        Some(format!("gzip -c -d {}", path_str))
    } else if path_str.ends_with(".xz")
        && file_magic_matches(&path_str, &[0xFD, 0x37, 0x7A, 0x58, 0x5A, 0x00])
    {
        Some(format!("xz -c -d {}", path_str))
    } else if path_str.ends_with(".bz2")
        && file_magic_matches(&path_str, &[0x42, 0x5A, 0x68])
    {
        Some(format!("bzip2 -c -d {}", path_str))
    } else if path_str.ends_with(".lzma") && file_magic_matches(&path_str, &[0x5D]) {
        Some(format!("lzma -c -d {}", path_str))
    } else if path_str.ends_with(".7z")
        && file_magic_matches(&path_str, &[0x37, 0x7A, 0xBC, 0xAF, 0x27, 0x1C])
    {
        Some(format!("7z x -so {} 2>/dev/null", path_str))
    } else {
        None
    };
    if let Some(cmd) = pipe_cmd {
        if let Ok(c_cmd) = CString::new(cmd) {
            let mode = CString::new("r").unwrap();
            let f = unsafe { popen(c_cmd.as_ptr(), mode.as_ptr()) };
            if !f.is_null() {
                return unsafe { make_file(internal, false, 2, f, &path_str) };
            }
        }
    }
    let cpath = match CString::new(path_str.clone()) {
        Ok(s) => s,
        Err(_) => return std::ptr::null_mut(),
    };
    let mode = CString::new("r").unwrap();
    let f = unsafe { fopen(cpath.as_ptr(), mode.as_ptr()) };
    if f.is_null() {
        return std::ptr::null_mut();
    }
    unsafe { make_file(internal, false, 1, f, &path_str) }
}

/// `CaDiCaL::File::read(CaDiCaL::Internal*, FILE*, char const*)`.
#[export_name = "_ZN7CaDiCaL4File4readEPNS_8InternalEP8_IO_FILEPKc"]
pub extern "C" fn file_read_file(
    internal: *mut c_void,
    file: *mut c_void,
    name: *const c_char,
) -> *mut c_void {
    let name_str = c_string(name).unwrap_or_default();
    unsafe { make_file(internal, false, 0, file, &name_str) }
}

/// `CaDiCaL::File::close(bool)` (`print` ignored, see header).
#[export_name = "_ZN7CaDiCaL4File5closeEb"]
pub extern "C" fn file_close(this: *mut c_void, _print: bool) {
    file_close_impl(this);
}

/// `CaDiCaL::File::flush()`.
#[export_name = "_ZN7CaDiCaL4File5flushEv"]
pub extern "C" fn file_flush(this: *mut c_void) {
    if this.is_null() {
        return;
    }
    let f = unsafe { read_ptr(this, FILE_OFF_FILE) };
    if !f.is_null() {
        unsafe { fflush(f) };
    }
}

fn file_dtor_impl(this: *mut c_void) {
    if this.is_null() {
        return;
    }
    file_close_impl(this);
    unsafe {
        let name = read_ptr(this, FILE_OFF_NAME);
        if !name.is_null() {
            free(name);
            write_ptr(this, FILE_OFF_NAME, std::ptr::null_mut());
        }
    }
}

/// `CaDiCaL::File::~File()` (complete).
#[export_name = "_ZN7CaDiCaL4FileD1Ev"]
pub extern "C" fn file_dtor_d1(this: *mut c_void) {
    file_dtor_impl(this);
}

/// `CaDiCaL::File::~File()` (base).
#[export_name = "_ZN7CaDiCaL4FileD2Ev"]
pub extern "C" fn file_dtor_d2(this: *mut c_void) {
    file_dtor_impl(this);
}

/*========================================================================*/
// `CaDiCaL::Internal` shim: `sizeof(Internal) == 12112` under the
// test flags (`-DNDEBUG`, no `QUIET`); see the header comment.

const INTERNAL_SIZE: usize = 12112;

fn internal_ctor_impl(this: *mut c_void) {
    if !this.is_null() {
        unsafe {
            std::ptr::write_bytes(this as *mut u8, 0, INTERNAL_SIZE);
        }
    }
}

/// `CaDiCaL::Internal::Internal()` (complete).
#[export_name = "_ZN7CaDiCaL8InternalC1Ev"]
pub extern "C" fn internal_ctor_c1(this: *mut c_void) {
    internal_ctor_impl(this);
}

/// `CaDiCaL::Internal::Internal()` (base).
#[export_name = "_ZN7CaDiCaL8InternalC2Ev"]
pub extern "C" fn internal_ctor_c2(this: *mut c_void) {
    internal_ctor_impl(this);
}

fn internal_dtor_impl(_this: *mut c_void) {
    // Nothing was allocated by the shim constructor.
}

/// `CaDiCaL::Internal::~Internal()` (complete).
#[export_name = "_ZN7CaDiCaL8InternalD1Ev"]
pub extern "C" fn internal_dtor_d1(this: *mut c_void) {
    internal_dtor_impl(this);
}

/// `CaDiCaL::Internal::~Internal()` (base).
#[export_name = "_ZN7CaDiCaL8InternalD2Ev"]
pub extern "C" fn internal_dtor_d2(this: *mut c_void) {
    internal_dtor_impl(this);
}

/*========================================================================*/
// Profiling stubs (`legacy/src/profile.hpp`): no-ops.

/// `CaDiCaL::ResumeProfile::start_profiling(CaDiCaL::Internal*)`.
#[export_name = "_ZN7CaDiCaL13ResumeProfile15start_profilingEPNS_8InternalE"]
pub extern "C" fn resume_start(_this: *mut c_void, _internal: *mut c_void) {}

/// `CaDiCaL::ResumeProfile::stop_profiling(CaDiCaL::Internal*)`.
#[export_name = "_ZN7CaDiCaL13ResumeProfile14stop_profilingEPNS_8InternalE"]
pub extern "C" fn resume_stop(_this: *mut c_void, _internal: *mut c_void) {}

/// `CaDiCaL::PauseProfile::start_profiling(CaDiCaL::Internal*)`.
#[export_name = "_ZN7CaDiCaL12PauseProfile15start_profilingEPNS_8InternalE"]
pub extern "C" fn pause_start(_this: *mut c_void, _internal: *mut c_void) {}

/// `CaDiCaL::PauseProfile::stop_profiling(CaDiCaL::Internal*)`.
#[export_name = "_ZN7CaDiCaL12PauseProfile14stop_profilingEPNS_8InternalE"]
pub extern "C" fn pause_stop(_this: *mut c_void, _internal: *mut c_void) {}

/*========================================================================*/
// Tracer/checker object shims (`example_tracer`): install a dummy
// vtable (25 slots: Tracer x18 + connect_internal + print_stats +
// closed/close/flush, after D1/D0) so that C++ `delete` through a
// `Tracer`/`InternalTracer`/`FileTracer`/`StatTracer` base pointer
// frees the object.  Slot 0 (D1) is a no-op, slot 1 (D0) frees.

extern "C" fn dummy_tracer_d1(_this: *mut c_void) {}

extern "C" fn dummy_tracer_d0(this: *mut c_void) {
    if !this.is_null() {
        unsafe { operator_delete(this) };
    }
}

extern "C" fn dummy_tracer_noop(_this: *mut c_void) -> usize {
    0
}

static mut DUMMY_VTABLE: [usize; 25] = [0; 25];
static VTABLE_ONCE: Once = Once::new();

fn dummy_vtable() -> *const usize {
    VTABLE_ONCE.call_once(|| unsafe {
        for slot in DUMMY_VTABLE.iter_mut() {
            *slot = dummy_tracer_noop as usize;
        }
        DUMMY_VTABLE[0] = dummy_tracer_d1 as usize;
        DUMMY_VTABLE[1] = dummy_tracer_d0 as usize;
    });
    unsafe { DUMMY_VTABLE.as_ptr() }
}

fn init_tracer_object(this: *mut c_void, internal: *mut c_void) {
    if this.is_null() {
        return;
    }
    unsafe {
        write_ptr(this, 0, dummy_vtable() as *mut c_void);
        write_ptr(this, 8, internal);
    }
}

fn tracer_dtor_noop(_this: *mut c_void) {}

fn tracer_dtor_deleting(this: *mut c_void) {
    if !this.is_null() {
        unsafe { operator_delete(this) };
    }
}

/// `CaDiCaL::Checker::Checker(CaDiCaL::Internal*)` (complete).
#[export_name = "_ZN7CaDiCaL7CheckerC1EPNS_8InternalE"]
pub extern "C" fn checker_ctor_c1(this: *mut c_void, internal: *mut c_void) {
    init_tracer_object(this, internal);
}

/// `CaDiCaL::Checker::Checker(CaDiCaL::Internal*)` (base).
#[export_name = "_ZN7CaDiCaL7CheckerC2EPNS_8InternalE"]
pub extern "C" fn checker_ctor_c2(this: *mut c_void, internal: *mut c_void) {
    init_tracer_object(this, internal);
}

/// `CaDiCaL::Checker::~Checker()` (complete).
#[export_name = "_ZN7CaDiCaL7CheckerD1Ev"]
pub extern "C" fn checker_dtor_d1(this: *mut c_void) {
    tracer_dtor_noop(this);
}

/// `CaDiCaL::Checker::~Checker()` (base).
#[export_name = "_ZN7CaDiCaL7CheckerD2Ev"]
pub extern "C" fn checker_dtor_d2(this: *mut c_void) {
    tracer_dtor_noop(this);
}

/// `CaDiCaL::Checker::~Checker()` (deleting).
#[export_name = "_ZN7CaDiCaL7CheckerD0Ev"]
pub extern "C" fn checker_dtor_d0(this: *mut c_void) {
    tracer_dtor_deleting(this);
}

/// `CaDiCaL::LratChecker::LratChecker(CaDiCaL::Internal*)` (complete).
#[export_name = "_ZN7CaDiCaL11LratCheckerC1EPNS_8InternalE"]
pub extern "C" fn lratchecker_ctor_c1(this: *mut c_void, internal: *mut c_void) {
    init_tracer_object(this, internal);
}

/// `CaDiCaL::LratChecker::LratChecker(CaDiCaL::Internal*)` (base).
#[export_name = "_ZN7CaDiCaL11LratCheckerC2EPNS_8InternalE"]
pub extern "C" fn lratchecker_ctor_c2(this: *mut c_void, internal: *mut c_void) {
    init_tracer_object(this, internal);
}

/// `CaDiCaL::LratChecker::~LratChecker()` (complete).
#[export_name = "_ZN7CaDiCaL11LratCheckerD1Ev"]
pub extern "C" fn lratchecker_dtor_d1(this: *mut c_void) {
    tracer_dtor_noop(this);
}

/// `CaDiCaL::LratChecker::~LratChecker()` (base).
#[export_name = "_ZN7CaDiCaL11LratCheckerD2Ev"]
pub extern "C" fn lratchecker_dtor_d2(this: *mut c_void) {
    tracer_dtor_noop(this);
}

/// `CaDiCaL::LratChecker::~LratChecker()` (deleting).
#[export_name = "_ZN7CaDiCaL11LratCheckerD0Ev"]
pub extern "C" fn lratchecker_dtor_d0(this: *mut c_void) {
    tracer_dtor_deleting(this);
}

fn init_file_tracer_object(this: *mut c_void, internal: *mut c_void, file: *mut c_void) {
    init_tracer_object(this, internal);
    if this.is_null() {
        return;
    }
    unsafe {
        write_ptr(this, 16, file);
    }
}

/// `CaDiCaL::LratTracer::LratTracer(CaDiCaL::Internal*, CaDiCaL::File*, bool)`.
#[export_name = "_ZN7CaDiCaL10LratTracerC1EPNS_8InternalEPNS_4FileEb"]
pub extern "C" fn lrattracer_ctor_c1(
    this: *mut c_void,
    internal: *mut c_void,
    file: *mut c_void,
    binary: bool,
) {
    init_file_tracer_object(this, internal, file);
    if !this.is_null() {
        unsafe { write_bool(this, 24, binary) };
    }
}

/// `CaDiCaL::LratTracer::LratTracer(...)` (base).
#[export_name = "_ZN7CaDiCaL10LratTracerC2EPNS_8InternalEPNS_4FileEb"]
pub extern "C" fn lrattracer_ctor_c2(
    this: *mut c_void,
    internal: *mut c_void,
    file: *mut c_void,
    binary: bool,
) {
    lrattracer_ctor_c1(this, internal, file, binary);
}

/// `CaDiCaL::LratTracer::~LratTracer()` (complete).
#[export_name = "_ZN7CaDiCaL10LratTracerD1Ev"]
pub extern "C" fn lrattracer_dtor_d1(this: *mut c_void) {
    tracer_dtor_noop(this);
}

/// `CaDiCaL::LratTracer::~LratTracer()` (base).
#[export_name = "_ZN7CaDiCaL10LratTracerD2Ev"]
pub extern "C" fn lrattracer_dtor_d2(this: *mut c_void) {
    tracer_dtor_noop(this);
}

/// `CaDiCaL::LratTracer::~LratTracer()` (deleting).
#[export_name = "_ZN7CaDiCaL10LratTracerD0Ev"]
pub extern "C" fn lrattracer_dtor_d0(this: *mut c_void) {
    tracer_dtor_deleting(this);
}

/// `CaDiCaL::FratTracer::FratTracer(CaDiCaL::Internal*, CaDiCaL::File*, bool, bool)`.
#[export_name = "_ZN7CaDiCaL10FratTracerC1EPNS_8InternalEPNS_4FileEbb"]
pub extern "C" fn frattracer_ctor_c1(
    this: *mut c_void,
    internal: *mut c_void,
    file: *mut c_void,
    binary: bool,
    antecedents: bool,
) {
    init_file_tracer_object(this, internal, file);
    if !this.is_null() {
        unsafe {
            write_bool(this, 24, binary);
            write_bool(this, 25, antecedents);
        }
    }
}

/// `CaDiCaL::FratTracer::FratTracer(...)` (base).
#[export_name = "_ZN7CaDiCaL10FratTracerC2EPNS_8InternalEPNS_4FileEbb"]
pub extern "C" fn frattracer_ctor_c2(
    this: *mut c_void,
    internal: *mut c_void,
    file: *mut c_void,
    binary: bool,
    antecedents: bool,
) {
    frattracer_ctor_c1(this, internal, file, binary, antecedents);
}

/// `CaDiCaL::FratTracer::~FratTracer()` (complete).
#[export_name = "_ZN7CaDiCaL10FratTracerD1Ev"]
pub extern "C" fn frattracer_dtor_d1(this: *mut c_void) {
    tracer_dtor_noop(this);
}

/// `CaDiCaL::FratTracer::~FratTracer()` (base).
#[export_name = "_ZN7CaDiCaL10FratTracerD2Ev"]
pub extern "C" fn frattracer_dtor_d2(this: *mut c_void) {
    tracer_dtor_noop(this);
}

/// `CaDiCaL::FratTracer::~FratTracer()` (deleting).
#[export_name = "_ZN7CaDiCaL10FratTracerD0Ev"]
pub extern "C" fn frattracer_dtor_d0(this: *mut c_void) {
    tracer_dtor_deleting(this);
}

// Keep the ccadical option setter referenced (the `set` export
// goes through `Solver::set` directly for its bool result); this
// also documents the delegation for readers of the C API.
#[allow(dead_code)]
fn _ccadical_set_option_ref(h: *mut CcWrapper, name: *const c_char, val: c_int) {
    ccadical_set_option(h, name, val);
}
