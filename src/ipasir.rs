// Ported from legacy/src/ipasir.cpp and legacy/src/ipasir.h (the
// legacy IPASIR v1 incremental SAT solver C API).  Upstream
// 'ipasir.cpp' still exists in the post-3.1.0 legacy tree (it has
// not been replaced by an 'ipasirup' file) and is a thin layer over
// the 'ccadical_*' functions of 'legacy/src/ccadical.cpp': each
// 'ipasir_*' function forwards one call (with 'ipasir_init'
// additionally setting the 'factor' option to 0).  This port
//therefore wraps 'crate::solver::Solver' directly -- the same
// structure as 'src/ccadical.rs' and 'src/ipasir2.rs', including
// the owned adapter structs holding copies of the state/callback
// pointers that are passed to 'Solver::connect_terminator' /
// 'connect_learner' (or the disconnect methods for a null
// callback), exactly as the upstream 'ccadical_set_terminate' /
// 'ccadical_set_learn' do through the C++ 'Wrapper'.
//
// The exact function list is the one declared in 'ipasir.h':
// 'ipasir_signature'/'init'/'release'/'add'/'assume'/'solve'/
// 'val'/'failed'/'set_terminate'/'set_learn'.  In particular there
// is no 'ipasir_set_learn2' and no 'ipasir_set_fixed_listener' in
// 'ipasir.h'/'ipasir.cpp' (those exist only in the 'ccadical' and
// 'ipasir2' APIs), so none are provided here.
//
// Deviations from upstream 'ipasir.cpp':
//  * A null solver handle is a defensive no-op returning 0/null
//    instead of dereferencing null through 'ccadical_*';
//    'ipasir_release' of null is a no-op, mirroring C++
//    'delete nullptr'.  (Same convention as 'src/ccadical.rs'.)
//  * 'max_length' handling is faithful to the forwarded
//    'ccadical_set_learn': 'size <= max_length' with no
//    '-1 means unlimited' special case.  The 'set_learn' clause
//    pointer is zero-terminated, as upstream.
//  * 'ipasir_val' forwards to 'Solver::val' with the C++ default
//    'use_default_value_for_declared_but_not_used_variable =
//    true' ('cadical.hpp'), as 'ccadical_val' does upstream: for
//    a valid literal in SAT state it returns the satisfied
//    literal ('lit' if 'lit' is true, '-lit' otherwise), so
//    'val(lit) == val(-lit)'.  The 0 result only occurs on the
//    defensive null-handle path above.
//  * 'ipasir_solve' returns 'Solver::solve' unchanged: 10 (SAT),
//    20 (UNSAT) or 0 (interrupted/unknown).
//  * State-contract violations panic inside 'Solver' (aborting
//    across the FFI boundary), mirroring the upstream 'REQUIRE'
//    aborts; bool results are returned as 1/0.

use crate::solver::{Learner, Solver, Terminator};
use std::ffi::{c_char, c_int, c_void, CString};
use std::sync::OnceLock;

/*========================================================================*/
// Types of 'ipasir.h'.

/// Terminate callback: "int terminate(void *state)".
pub type IpasirTerminateCallback = extern "C" fn(state: *mut c_void) -> c_int;
/// Learned-clause callback ('ipasir_set_learn'): the clause is a
/// zero-terminated 'int' array.
pub type IpasirLearnCallback = extern "C" fn(state: *mut c_void, clause: *mut c_int);

/*========================================================================*/
// The wrapper behind the opaque handle (the C++ 'Wrapper' of
// 'ccadical.cpp', restricted to the ipasir callbacks).

pub struct IpasirWrapper {
    pub solver: Solver,

    pub terminator_state: *mut c_void,
    pub terminator: Option<IpasirTerminateCallback>,

    pub learner_state: *mut c_void,
    pub learner_max_length: c_int,
    pub learner: Option<IpasirLearnCallback>,
    /// Buffer accumulating one clause for 'set_learn', terminated
    /// by a zero literal ('Wrapper::learner' in 'ccadical.cpp').
    pub learner_buffer: Vec<i32>,
}

// The 'Wrapper::' helper methods below are exercised by the unit
// tests (and mirror the upstream callback entry points).
#[allow(dead_code)]
impl IpasirWrapper {
    /// Create a wrapper with a fresh 'Solver'.  Note that, unlike
    /// 'ipasir_init', this does not set the 'factor' option.
    pub fn new() -> Self {
        IpasirWrapper {
            solver: Solver::new(),
            terminator_state: std::ptr::null_mut(),
            terminator: None,
            learner_state: std::ptr::null_mut(),
            learner_max_length: 0,
            learner: None,
            learner_buffer: Vec::new(),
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
    /// of the given size be exported?  Faithful upstream rule:
    /// 'size <= max_length' (see the header comment).
    pub fn learning(&self, size: i32) -> bool {
        if self.learner.is_some() {
            size <= self.learner_max_length
        } else {
            false
        }
    }

    /// 'Wrapper::learn' of 'ccadical.cpp': feed one literal (with
    /// the terminating zero) to the 'set_learn' callback.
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
    }
}

impl Default for IpasirWrapper {
    fn default() -> Self {
        Self::new()
    }
}

/*========================================================================*/
// Owned adapter objects implementing the 'solver.rs' callback
// traits for the C callbacks (the role of the C++ 'Wrapper', which
// implements both traits and is itself connected).

struct IpasirTerminator {
    state: *mut c_void,
    callback: IpasirTerminateCallback,
}

impl Terminator for IpasirTerminator {
    fn terminate(&mut self) -> bool {
        (self.callback)(self.state) != 0
    }
}

struct IpasirLearner {
    state: *mut c_void,
    max_length: c_int,
    callback: IpasirLearnCallback,
    buffer: Vec<i32>,
}

impl Learner for IpasirLearner {
    fn learning(&mut self, size: i32) -> bool {
        size <= self.max_length
    }

    fn learn(&mut self, lit: i32) {
        self.buffer.push(lit);
        if lit == 0 {
            let clause = self.buffer.as_mut_ptr();
            let state = self.state;
            let callback = self.callback;
            callback(state, clause);
            self.buffer.clear();
        }
    }
}

unsafe fn wrapper_mut<'a>(solver: *mut c_void) -> Option<&'a mut IpasirWrapper> {
    if solver.is_null() {
        None
    } else {
        Some(unsafe { &mut *(solver as *mut IpasirWrapper) })
    }
}

unsafe fn wrapper_ref<'a>(solver: *const c_void) -> Option<&'a IpasirWrapper> {
    if solver.is_null() {
        None
    } else {
        Some(unsafe { &*(solver as *const IpasirWrapper) })
    }
}

/// NUL-terminated signature string ('Solver::signature' upstream;
/// cached in a static, as in 'ipasir2.rs').
static SIGNATURE: OnceLock<CString> = OnceLock::new();

fn signature_cstring() -> &'static CString {
    SIGNATURE.get_or_init(|| CString::new(Solver::signature()).unwrap_or_default())
}

/*========================================================================*/
// The ipasir C API ('ipasir.h' / 'ipasir.cpp').

/// 'ipasir_signature': 'ccadical_signature' upstream, i.e.
/// 'Solver::signature()'.
#[no_mangle]
pub extern "C" fn ipasir_signature() -> *const c_char {
    signature_cstring().as_ptr()
}

/// 'ipasir_init': create a wrapper with a fresh solver and set the
/// 'factor' option to 0 ('ccadical_init' plus
/// 'ccadical_set_option (cadical, "factor", 0)' upstream).
#[no_mangle]
pub extern "C" fn ipasir_init() -> *mut c_void {
    let mut wrapper = Box::new(IpasirWrapper::new());
    wrapper.solver.set("factor", 0);
    Box::into_raw(wrapper) as *mut c_void
}

/// 'ipasir_release': release a wrapper ('ccadical_release'
/// upstream).  Null is a no-op, mirroring 'delete nullptr'.
#[no_mangle]
pub extern "C" fn ipasir_release(solver: *mut c_void) {
    if !solver.is_null() {
        drop(unsafe { Box::from_raw(solver as *mut IpasirWrapper) });
    }
}

/// 'ipasir_add': 'Solver::add' (via 'ccadical_add' upstream).  A
/// zero literal terminates the current clause.
#[no_mangle]
pub extern "C" fn ipasir_add(solver: *mut c_void, lit: c_int) {
    if let Some(w) = unsafe { wrapper_mut(solver) } {
        w.solver.add(lit);
    }
}

/// 'ipasir_assume': 'Solver::assume' (via 'ccadical_assume'
/// upstream).
#[no_mangle]
pub extern "C" fn ipasir_assume(solver: *mut c_void, lit: c_int) {
    if let Some(w) = unsafe { wrapper_mut(solver) } {
        w.solver.assume(lit);
    }
}

/// 'ipasir_solve': 'Solver::solve' (via 'ccadical_solve'
/// upstream), returning 10 (SAT), 20 (UNSAT) or 0 (unknown).
#[no_mangle]
pub extern "C" fn ipasir_solve(solver: *mut c_void) -> c_int {
    match unsafe { wrapper_mut(solver) } {
        Some(w) => w.solver.solve(),
        None => 0,
    }
}

/// 'ipasir_val': 'Solver::val' with the C++ default
/// 'use_default = true' (via 'ccadical_val' upstream); see the
/// header comment for the returned literal convention.
#[no_mangle]
pub extern "C" fn ipasir_val(solver: *mut c_void, lit: c_int) -> c_int {
    match unsafe { wrapper_ref(solver) } {
        Some(w) => w.solver.val(lit, true),
        None => 0,
    }
}

/// 'ipasir_failed': 'Solver::failed' as 1/0 (via 'ccadical_failed'
/// upstream).
#[no_mangle]
pub extern "C" fn ipasir_failed(solver: *mut c_void, lit: c_int) -> c_int {
    match unsafe { wrapper_ref(solver) } {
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

/// 'ipasir_set_terminate': store the callback and connect it on
/// the solver, or disconnect for a null callback (via
/// 'ccadical_set_terminate' upstream).
#[no_mangle]
pub extern "C" fn ipasir_set_terminate(
    solver: *mut c_void,
    state: *mut c_void,
    terminate: Option<IpasirTerminateCallback>,
) {
    let w = match unsafe { wrapper_mut(solver) } {
        Some(w) => w,
        None => return,
    };
    w.terminator_state = state;
    w.terminator = terminate;
    match terminate {
        Some(callback) => {
            w.solver
                .connect_terminator(Box::new(IpasirTerminator { state, callback }));
        }
        None => w.solver.disconnect_terminator(),
    }
}

/// 'ipasir_set_learn': store the callback and connect it on the
/// solver, or disconnect for a null callback (via
/// 'ccadical_set_learn' upstream).
#[no_mangle]
pub extern "C" fn ipasir_set_learn(
    solver: *mut c_void,
    state: *mut c_void,
    max_length: c_int,
    learn: Option<IpasirLearnCallback>,
) {
    let w = match unsafe { wrapper_mut(solver) } {
        Some(w) => w,
        None => return,
    };
    w.learner_state = state;
    w.learner_max_length = max_length;
    w.learner = learn;
    w.learner_buffer.clear();
    match learn {
        Some(callback) => {
            w.solver.connect_learner(Box::new(IpasirLearner {
                state,
                max_length,
                callback,
                buffer: Vec::new(),
            }));
        }
        None => w.solver.disconnect_learner(),
    }
}

/*========================================================================*/

#[cfg(test)]
mod tests {
    use super::*;
    use std::ffi::CStr;

    fn init() -> *mut c_void {
        let s = ipasir_init();
        assert!(!s.is_null());
        // Silence solver chatter (no 'ipasir_set_option' exists);
        // 'quiet' may be set at any time, see 'Solver::set'.
        unsafe { (*(s as *mut IpasirWrapper)).solver.set("quiet", 1) };
        s
    }

    fn release(s: *mut c_void) {
        ipasir_release(s);
    }

    fn add_clause(s: *mut c_void, lits: &[i32]) {
        for &lit in lits {
            ipasir_add(s, lit);
        }
        ipasir_add(s, 0);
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

    extern "C" fn counting_learn(state: *mut c_void, _clause: *mut c_int) {
        unsafe {
            *(state as *mut i32) += 1;
        }
    }

    #[test]
    fn test_signature_init_factor_and_null_safety() {
        let sig = ipasir_signature();
        assert!(!sig.is_null());
        let s = unsafe { CStr::from_ptr(sig) }.to_str().unwrap();
        assert_eq!(s, Solver::signature());

        // Release of null mirrors 'delete nullptr'.
        ipasir_release(std::ptr::null_mut());

        // Null solver: defensive no-ops / zeroes (see header note).
        assert_eq!(ipasir_solve(std::ptr::null_mut()), 0);
        assert_eq!(ipasir_val(std::ptr::null_mut(), 1), 0);
        assert_eq!(ipasir_failed(std::ptr::null_mut(), 1), 0);
        ipasir_add(std::ptr::null_mut(), 1);
        ipasir_add(std::ptr::null_mut(), 0);
        ipasir_assume(std::ptr::null_mut(), 1);
        ipasir_set_terminate(std::ptr::null_mut(), std::ptr::null_mut(), None);
        ipasir_set_learn(std::ptr::null_mut(), std::ptr::null_mut(), 0, None);

        // 'ipasir_init' sets the 'factor' option to 0 upstream.
        let solver = ipasir_init();
        assert!(!solver.is_null());
        let wrapper = unsafe { &*(solver as *const IpasirWrapper) };
        assert_eq!(wrapper.solver.get("factor"), 0);
        release(solver);
    }

    #[test]
    fn test_solve_sat_and_values() {
        let s = init();
        // (1) (-1 2): SAT with x1 = x2 = true.
        add_clause(s, &[1]);
        add_clause(s, &[-1, 2]);
        assert_eq!(ipasir_solve(s), 10);
        assert_eq!(ipasir_val(s, 1), 1);
        assert_eq!(ipasir_val(s, 2), 2);
        // Upstream 'ival' semantics: 'val(lit) == val(-lit)', the
        // true literal under the assignment.
        assert_eq!(ipasir_val(s, -1), 1);
        assert_eq!(ipasir_val(s, -2), 2);
        release(s);

        // A false variable yields the negated literal.
        let s = init();
        add_clause(s, &[-1]);
        assert_eq!(ipasir_solve(s), 10);
        assert_eq!(ipasir_val(s, 1), -1);
        assert_eq!(ipasir_val(s, -1), -1);
        release(s);
    }

    #[test]
    fn test_solve_unsat_and_failed_assumptions() {
        let s = init();
        // (1) (2): assuming -1 contradicts the first unit; the
        // assumption 2 is in the core resp. not.
        add_clause(s, &[1]);
        add_clause(s, &[2]);
        ipasir_assume(s, -1);
        ipasir_assume(s, 2);
        assert_eq!(ipasir_solve(s), 20);
        assert_eq!(ipasir_failed(s, -1), 1);
        assert_eq!(ipasir_failed(s, 2), 0);
        release(s);

        // Plain UNSAT without assumptions.
        let s = init();
        add_clause(s, &[1]);
        add_clause(s, &[-1]);
        assert_eq!(ipasir_solve(s), 20);
        release(s);
    }

    #[test]
    fn test_terminate_callback_is_effective() {
        // Pigeonhole 4 pigeons / 3 holes (UNSAT), via the C API.
        let s = init();
        let npigeons = 4i32;
        let nholes = 3i32;
        let var = |p: i32, h: i32| p * nholes + h + 1;
        for p in 0..npigeons {
            let clause: Vec<i32> = (0..nholes).map(|h| var(p, h)).collect();
            add_clause(s, &clause);
        }
        for h in 0..nholes {
            for p in 0..npigeons {
                for q in (p + 1)..npigeons {
                    add_clause(s, &[-var(p, h), -var(q, h)]);
                }
            }
        }
        // Always-true terminator connected through the solver
        // interrupts the solve (result 0).
        ipasir_set_terminate(s, std::ptr::null_mut(), Some(always_terminate));
        assert_eq!(ipasir_solve(s), 0, "terminate callback was not effective");
        // Disconnected (null), the same formula is UNSAT (20).
        ipasir_set_terminate(s, std::ptr::null_mut(), None);
        assert_eq!(ipasir_solve(s), 20);
        release(s);
    }

    #[test]
    fn test_learner_adapter_directly() {
        // Wrapper helpers mirror 'Wrapper::learn'/'learning' of
        // 'ccadical.cpp' (restricted to the ipasir learner).
        let s = init();
        let wrapper = unsafe { &mut *(s as *mut IpasirWrapper) };

        // Terminate storage.
        let mut flag: c_int = 0;
        ipasir_set_terminate(
            s,
            &mut flag as *mut c_int as *mut c_void,
            Some(flag_terminate),
        );
        assert!(!wrapper.terminate_requested());
        flag = 1;
        assert!(wrapper.terminate_requested());
        ipasir_set_terminate(s, std::ptr::null_mut(), None);
        assert!(!wrapper.terminate_requested());

        // set_learn: zero-terminated clause, size filter faithful
        // ('size <= max_length', no '-1' special case).
        let mut rec = LearnRecord::new();
        let recp = &mut rec as *mut LearnRecord as *mut c_void;
        ipasir_set_learn(s, recp, 3, Some(record_learn));
        assert!(wrapper.learning(3));
        assert!(!wrapper.learning(4));
        wrapper.learn_lit(5);
        wrapper.learn_lit(-6);
        assert_eq!(rec.count, 0); // not yet terminated by 0
        wrapper.learn_lit(0);
        assert_eq!((rec.count, rec.len, rec.first, rec.second), (1, 2, 5, -6));
        assert!(wrapper.learner_buffer.is_empty());

        // Disconnecting (null) stops delivery and learning.
        ipasir_set_learn(s, std::ptr::null_mut(), 0, None);
        assert!(!wrapper.learning(1));
        wrapper.learn_lit(4);
        wrapper.learn_lit(0);
        assert_eq!(rec.count, 1);

        release(s);
    }

    #[test]
    fn test_learner_callback_during_solve() {
        // The connected learner (not just the wrapper helper) must
        // be invoked by the solver on a formula requiring search.
        let s = init();
        let mut learned: i32 = 0;
        ipasir_set_learn(
            s,
            &mut learned as *mut i32 as *mut c_void,
            1000,
            Some(counting_learn),
        );
        // Pigeonhole 4/3 again (UNSAT; needs learned clauses).
        let nholes = 3i32;
        let var = |p: i32, h: i32| p * nholes + h + 1;
        for p in 0..4 {
            let clause: Vec<i32> = (0..nholes).map(|h| var(p, h)).collect();
            add_clause(s, &clause);
        }
        for h in 0..nholes {
            for p in 0..4 {
                for q in (p + 1)..4 {
                    add_clause(s, &[-var(p, h), -var(q, h)]);
                }
            }
        }
        assert_eq!(ipasir_solve(s), 20);
        assert!(learned > 0, "learner callback never invoked during solve");
        ipasir_set_learn(s, std::ptr::null_mut(), 0, None);
        release(s);
    }
}
