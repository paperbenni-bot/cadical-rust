//! Coverage-guided fuzz target: byte-decoded *sequence* of solver API
//! calls over a small variable space (1..=16), driving the public
//! `ccadical` C API (`src/ccadical.rs`, `#[no_mangle]` symbols linked
//! from the `cadical` rlib). This is the ccadical-style surface:
//! add / assume / solve / simplify / freeze / melt / phase / unphase /
//! val / failed, with `ccadical_limit("conflicts", ...)` set before
//! every solve so fuzz inputs terminate quickly.
//!
//! Why the C ABI and not `Solver` directly: `mod solver;` in
//! `src/lib.rs` is private, so the Rust `Solver` type is not reachable
//! from an external fuzz crate without touching `src/**`. The
//! `ccadical_*` symbols are exported from the same rlib and wrap the
//! identical `Solver` methods. Known mapping gaps vs. the Rust API:
//! `ccadical_simplify` hardcodes 3 rounds (no rounds argument), and
//! there is no `ccadical_reset_assumptions`; this harness therefore
//! ends an input right after a `simplify` round and relies on the
//! solver's documented state transition (adding a clause after a
//! solve resets assumptions) between rounds.
//!
//! Internal consistency oracles (a mismatch panics => libFuzzer crash):
//!  * after a SAT solve/simplify, the model read back via
//!    `ccadical_val` must satisfy every clause added so far and every
//!    assumption of the current round;
//!  * whenever the effective variable count is small (<= 13) and the
//!    brute-force work estimate is bounded, the SAT/UNSAT verdict is
//!    cross-checked against exhaustive enumeration over the added
//!    clauses (+ current assumptions).
//!
//! The operation sequence is state-aware (no `val` outside the
//! satisfied state, no `melt` of a non-frozen literal, no assumptions
//! left dangling across rounds) so that contract panics from harness
//! misuse do not masquerade as solver crashes.

#![no_main]

use libfuzzer_sys::fuzz_target;
use std::ffi::{c_char, c_void, CString};
use std::sync::Once;

static ENV_INIT: Once = Once::new();

fn sanitise_env() {
    ENV_INIT.call_once(|| {
        std::env::remove_var("CADICAL_API_TRACE");
        std::env::remove_var("CADICALAPITRACE");
        // Force the `cadical` rlib onto the link line: this target only
        // references the crate through its `ccadical_*` C symbols, and
        // rustc drops unused `--extern` crates from the link.
        std::hint::black_box(cadical::cadical::App::new());
    });
}

/* Raw ccadical C ABI (opaque wrapper = `CcWrapper` in src/ccadical.rs). */
#[allow(non_snake_case)]
extern "C" {
    fn ccadical_init() -> *mut c_void;
    fn ccadical_release(wrapper: *mut c_void);
    fn ccadical_add(wrapper: *mut c_void, lit: i32);
    fn ccadical_assume(wrapper: *mut c_void, lit: i32);
    fn ccadical_solve(wrapper: *mut c_void) -> i32;
    fn ccadical_simplify(wrapper: *mut c_void) -> i32;
    fn ccadical_val(wrapper: *mut c_void, lit: i32) -> i32;
    fn ccadical_failed(wrapper: *mut c_void, lit: i32) -> i32;
    fn ccadical_limit(wrapper: *mut c_void, name: *const c_char, limit: i64);
    fn ccadical_freeze(wrapper: *mut c_void, lit: i32);
    fn ccadical_melt(wrapper: *mut c_void, lit: i32);
    fn ccadical_phase(wrapper: *mut c_void, lit: i32);
    fn ccadical_unphase(wrapper: *mut c_void, lit: i32);
}

struct CcSolver(*mut c_void);

impl CcSolver {
    fn new() -> Self {
        let w = unsafe { ccadical_init() };
        assert!(!w.is_null(), "ccadical_init returned null");
        CcSolver(w)
    }
    fn add(&self, lit: i32) {
        unsafe { ccadical_add(self.0, lit) }
    }
    fn assume(&self, lit: i32) {
        unsafe { ccadical_assume(self.0, lit) }
    }
    fn solve(&self) -> i32 {
        unsafe { ccadical_solve(self.0) }
    }
    fn simplify(&self) -> i32 {
        unsafe { ccadical_simplify(self.0) }
    }
    fn val(&self, lit: i32) -> i32 {
        unsafe { ccadical_val(self.0, lit) }
    }
    fn failed(&self, lit: i32) -> i32 {
        unsafe { ccadical_failed(self.0, lit) }
    }
    fn limit(&self, name: &str, limit: i64) {
        let cname = CString::new(name).unwrap();
        unsafe { ccadical_limit(self.0, cname.as_ptr(), limit) }
    }
    fn freeze(&self, lit: i32) {
        unsafe { ccadical_freeze(self.0, lit) }
    }
    fn melt(&self, lit: i32) {
        unsafe { ccadical_melt(self.0, lit) }
    }
    fn phase(&self, lit: i32) {
        unsafe { ccadical_phase(self.0, lit) }
    }
    fn unphase(&self, lit: i32) {
        unsafe { ccadical_unphase(self.0, lit) }
    }
    fn set_limits(&self) {
        self.limit("conflicts", 2000);
        self.limit("decisions", 20000);
    }
}

impl Drop for CcSolver {
    fn drop(&mut self) {
        if !self.0.is_null() {
            unsafe { ccadical_release(self.0) };
            self.0 = std::ptr::null_mut();
        }
    }
}

struct Cursor<'a> {
    data: &'a [u8],
    pos: usize,
}

impl<'a> Cursor<'a> {
    fn next(&mut self) -> Option<u8> {
        let b = *self.data.get(self.pos)?;
        self.pos += 1;
        Some(b)
    }
    fn remaining(&self) -> usize {
        self.data.len() - self.pos
    }
    fn lit(&mut self, max_var: i32) -> Option<i32> {
        let b1 = self.next()?;
        let b2 = self.next()?;
        let var = 1 + (b1 as i32) % max_var;
        Some(if b2 & 1 == 1 { -var } else { var })
    }
    fn clause(&mut self, max_var: i32) -> Option<Vec<i32>> {
        let len = (self.next()? % 5) as usize; // 0..=4 lits (0 = empty clause)
        let mut lits = Vec::with_capacity(len);
        for _ in 0..len {
            lits.push(self.lit(max_var)?);
        }
        Some(lits)
    }
}

/// Brute-force verdict: `Some(true)` = SAT, `Some(false)` = UNSAT,
/// `None` = skipped (too expensive). `vars` are the variable indices
/// that actually occur; bit `v-1` of the mask is var `v`'s value.
fn brute_force_sat(clauses: &[Vec<i32>], assumptions: &[i32], max_var: i32) -> Option<bool> {
    let n = max_var as u64;
    if n == 0 {
        return Some(clauses.iter().all(|c| !c.is_empty()));
    }
    if n > 13 {
        return None;
    }
    let assignments = 1u64 << n;
    let work = assignments.saturating_mul(clauses.len() as u64 + assumptions.len() as u64);
    if work > 2_000_000 {
        return None;
    }
    let lit_true = |lit: i32, mask: u64| -> bool {
        let idx = (lit.unsigned_abs() - 1) as u64;
        ((mask >> idx) & 1 == 1) == (lit > 0)
    };
    for mask in 0..assignments {
        if assumptions.iter().all(|&a| lit_true(a, mask))
            && clauses.iter().all(|c| c.iter().any(|&l| lit_true(l, mask)))
        {
            return Some(true);
        }
    }
    Some(false)
}

fn check_model(solver: &CcSolver, clauses: &[Vec<i32>], assumptions: &[i32], used: &[bool; 17]) {
    // Only called in the satisfied state, immediately after solve==10.
    let mut assignment = [false; 17];
    for var in 1..=16usize {
        if used[var] {
            let v = solver.val(var as i32);
            assert!(
                v == var as i32 || v == -(var as i32),
                "val({}) returned unexpected {}",
                var,
                v
            );
            assignment[var] = v > 0;
        }
    }
    let lit_true = |lit: i32| -> bool {
        if lit > 0 {
            assignment[lit as usize]
        } else {
            !assignment[(-lit) as usize]
        }
    };
    for (i, clause) in clauses.iter().enumerate() {
        assert!(
            clause.iter().any(|&l| lit_true(l)),
            "model does not satisfy clause #{} {:?}",
            i,
            clause
        );
    }
    for &a in assumptions {
        assert!(lit_true(a), "model violates assumption {}", a);
    }
}

fn check_verdict(res: i32, clauses: &[Vec<i32>], assumptions: &[i32], max_used_var: i32) {
    if res != 10 && res != 20 {
        return; // UNKNOWN under limits: nothing to cross-check
    }
    if let Some(brute_sat) = brute_force_sat(clauses, assumptions, max_used_var) {
        assert_eq!(
            res == 10,
            brute_sat,
            "solver verdict {} disagrees with brute force (sat={}) clauses={:?} assumptions={:?}",
            res,
            brute_sat,
            clauses,
            assumptions
        );
    }
}

fuzz_target!(|data: &[u8]| {
    if data.len() < 3 || data.len() > (1 << 16) {
        return;
    }
    sanitise_env();

    // First byte picks the variable space (1..=16); small spaces make
    // the brute-force oracle fire often.
    let max_var = 1 + (data[0] as i32) % 16;
    let mut cur = Cursor { data, pos: 1 };

    let solver = CcSolver::new();
    let mut clauses: Vec<Vec<i32>> = Vec::new();
    let mut used = [false; 17];
    let mut frozen_count = [0i32; 17];
    let mut max_used_var: i32 = 0;

    for _round in 0..64 {
        if cur.remaining() < 4 || clauses.len() > 512 {
            break;
        }
        let mut assumptions: Vec<i32> = Vec::new();

        // --- freeze / melt / phase / unphase (pre-solve state) ---
        let n_misc = (cur.next().unwrap() % 4) as usize;
        for _ in 0..n_misc {
            let Some(lit) = cur.lit(max_var) else { break };
            let var = lit.unsigned_abs() as usize;
            used[var] = true;
            max_used_var = max_used_var.max(lit.unsigned_abs() as i32);
            match cur.next().unwrap_or(0) % 4 {
                0 => {
                    solver.freeze(lit);
                    frozen_count[var] += 1;
                }
                1 => {
                    if frozen_count[var] > 0 {
                        solver.melt(lit);
                        frozen_count[var] -= 1;
                    } else {
                        solver.unphase(lit);
                    }
                }
                2 => solver.phase(lit),
                _ => solver.unphase(lit),
            }
        }

        // --- add a few clauses ---
        // The misc loop above may have consumed the rest of the input, so
        // never unwrap here: running out of bytes just ends the input.
        let Some(n_clauses_byte) = cur.next() else { break };
        let n_clauses = (n_clauses_byte % 4) as usize;
        let mut exhausted = false;
        for _ in 0..n_clauses {
            let Some(clause) = cur.clause(max_var) else {
                exhausted = true;
                break;
            };
            for &lit in &clause {
                solver.add(lit);
                used[lit.unsigned_abs() as usize] = true;
                max_used_var = max_used_var.max(lit.unsigned_abs() as i32);
            }
            solver.add(0);
            clauses.push(clause);
        }
        if exhausted {
            break;
        }

        // --- optional simplify(3 via ccadical) this round ---
        if cur.next().unwrap_or(0) % 4 == 0 {
            solver.set_limits();
            let res = solver.simplify();
            if res == 10 {
                check_model(&solver, &clauses, &[], &used);
            }
            check_verdict(res, &clauses, &[], max_used_var);
            break; // input ends after a simplify round (see header)
        }

        // --- assumptions + solve ---
        let n_assume = (cur.next().unwrap_or(0) % 3) as usize;
        for _ in 0..n_assume {
            let Some(lit) = cur.lit(max_var) else { break };
            solver.assume(lit);
            used[lit.unsigned_abs() as usize] = true;
            max_used_var = max_used_var.max(lit.unsigned_abs() as i32);
            assumptions.push(lit);
        }

        solver.set_limits();
        let res = solver.solve();
        if res == 10 {
            check_model(&solver, &clauses, &assumptions, &used);
        } else if res == 20 {
            // Exercise failed() in the unsatisfied state.
            for &a in &assumptions {
                let _ = solver.failed(a);
            }
        }
        check_verdict(res, &clauses, &assumptions, max_used_var);
        // Next round's adds/freeze/phase transition out of the solved
        // state and reset assumptions inside the solver.
    }
});
