//! Coverage-guided fuzz target: raw bytes as DIMACS CNF, parse + solve.
//!
//! Two phases per input, both driven by the same bytes:
//!
//! 1. **Real parser** (robustness): the bytes are written to a temporary
//!    file and handed to the public stand-alone entry point
//!    `cadical::cadical::App::main` (`-q -n -c 1000`), which internally
//!    uses `Solver::read_dimacs` + clause addition + `solve` with a
//!    conflict limit, so malformed inputs terminate quickly as ordinary
//!    parse errors (exit code 1) instead of hangs. Panics/aborts surface
//!    as libFuzzer crashes.
//! 2. **Model validation** (correctness): the same bytes are parsed
//!    tolerantly by the harness (never panics, bounded vars/clauses) and
//!    replayed through the public `ccadical_*` C ABI with a conflict
//!    limit. On SAT, every parsed clause is checked against the model
//!    read back via `ccadical_val`; any unsatisfied clause panics
//!    (wrong model = finding).
//!
//! Why not `Solver::read_dimacs` directly: the `solver` module is
//! private in `src/lib.rs` (`mod solver;`), so `Solver` is not reachable
//! from an external fuzz crate without touching `src/**`. `App` (phase
//! 1) and the `ccadical_*` exports (phase 2) are the public surfaces.
//! If `Solver` is ever exported, this target can be simplified to a
//! temp-file `read_dimacs` + `limit("conflicts", 1000)` + `solve()`.

#![no_main]

use libfuzzer_sys::fuzz_target;
use std::ffi::{c_char, c_int, c_void, CString};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Once;

static COUNTER: AtomicUsize = AtomicUsize::new(0);
static ENV_INIT: Once = Once::new();

/* Raw ccadical C ABI (opaque wrapper = `CcWrapper` in src/ccadical.rs). */
#[allow(non_snake_case)]
extern "C" {
    fn ccadical_init() -> *mut c_void;
    fn ccadical_release(wrapper: *mut c_void);
    fn ccadical_add(wrapper: *mut c_void, lit: c_int);
    fn ccadical_solve(wrapper: *mut c_void) -> c_int;
    fn ccadical_val(wrapper: *mut c_void, lit: c_int) -> c_int;
    fn ccadical_limit(wrapper: *mut c_void, name: *const c_char, limit: i64);
}

fn sanitise_env() {
    ENV_INIT.call_once(|| {
        // A tracing env var left over in the fuzzing environment would
        // make `Solver::new` panic for reasons unrelated to the input.
        std::env::remove_var("CADICAL_API_TRACE");
        std::env::remove_var("CADICALAPITRACE");
    });
}

/// Tolerant, total DIMACS parser. Never panics; bounds variables to
/// 1..=1024 and keeps at most `MAX_CLAUSES` clauses. Comments and the
/// `p cnf` header are skipped; everything else is read as integers,
/// with `0` terminating a clause. Variables are derived from the
/// magnitude of each literal (`|lit| & 0x3FF + 1`) so garbage input
/// still maps into the solver's range.
const MAX_CLAUSES: usize = 2048;
const MAX_LITS_PER_CLAUSE: usize = 256;

fn parse_dimacs(data: &[u8]) -> Vec<Vec<i32>> {
    let mut clauses: Vec<Vec<i32>> = Vec::new();
    let mut clause: Vec<i32> = Vec::new();
    let mut in_comment = false;
    let mut header_seen = false;
    let mut i = 0;
    while i < data.len() && clauses.len() < MAX_CLAUSES {
        let b = data[i];
        i += 1;
        if in_comment {
            if b == b'\n' {
                in_comment = false;
            }
            continue;
        }
        match b {
            b'c' => in_comment = true,
            b'p' if !header_seen => {
                header_seen = true;
                // Skip the rest of the "p cnf N M" line.
                while i < data.len() && data[i] != b'\n' {
                    i += 1;
                }
            }
            b'-' | b'0'..=b'9' => {
                // Collect the integer starting at i-1.
                let mut neg = false;
                let mut j = i - 1;
                if data[j] == b'-' {
                    neg = true;
                    j += 1;
                    if j >= data.len() || !data[j].is_ascii_digit() {
                        continue;
                    }
                }
                let mut value: i64 = 0;
                while j < data.len() && data[j].is_ascii_digit() {
                    value = (value * 10 + i64::from(data[j] - b'0')).min(1 << 40);
                    j += 1;
                }
                i = j;
                if value == 0 {
                    // `0` terminates a clause. A bare `0` (empty clause) is
                    // ignored here: keeping it would make almost every input
                    // trivially UNSAT and starve the SAT model check. The
                    // real parser in phase 1 still sees the exact bytes.
                    if !clause.is_empty() {
                        clauses.push(std::mem::take(&mut clause));
                    }
                } else if clause.len() < MAX_LITS_PER_CLAUSE {
                    let var = ((value as u64 & 0x3FF) + 1) as i32;
                    clause.push(if neg { -var } else { var });
                }
            }
            _ => {}
        }
    }
    if !clause.is_empty() && clauses.len() < MAX_CLAUSES {
        clauses.push(clause);
    }
    clauses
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
    fn solve(&self) -> i32 {
        unsafe { ccadical_solve(self.0) }
    }
    fn val(&self, lit: i32) -> i32 {
        unsafe { ccadical_val(self.0, lit) }
    }
    fn limit(&self, name: &str, limit: i64) {
        let cname = CString::new(name).unwrap();
        unsafe { ccadical_limit(self.0, cname.as_ptr(), limit) }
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

/// Replays `clauses` through the public C ABI with a conflict limit and
/// validates the SAT model against every clause. A panic here is a real
/// finding (wrong model / inconsistent solver), not harness misuse.
fn solve_and_check_model(clauses: &[Vec<i32>]) {
    let solver = CcSolver::new();
    solver.limit("conflicts", 1000);
    solver.limit("decisions", 10000);
    for clause in clauses {
        for &lit in clause {
            solver.add(lit);
        }
        solver.add(0);
    }
    let res = solver.solve();
    if res == 10 {
        // ccadical_val(l) returns l if true, -l if false (0 for unused).
        for (i, clause) in clauses.iter().enumerate() {
            let satisfied = clause.iter().any(|&lit| solver.val(lit) == lit);
            assert!(
                satisfied,
                "model does not satisfy clause #{} {:?}",
                i, clause
            );
        }
    }
    // res == 20/0: UNSAT/UNKNOWN under limits, nothing cheap to check.
}

fuzz_target!(|data: &[u8]| {
    if data.is_empty() || data.len() > (1 << 20) {
        return;
    }
    sanitise_env();

    // ---- Phase 1: real DIMACS parser through the stand-alone entry ----
    let n = COUNTER.fetch_add(1, Ordering::Relaxed);
    let path = std::env::temp_dir().join(format!(
        "cadical-fuzz-{}-{}.cnf",
        std::process::id(),
        n
    ));
    if std::fs::write(&path, data).is_ok() {
        let args = vec![
            "cadical".to_string(),
            "-q".to_string(),   // quiet: no banner/statistics noise
            "-n".to_string(),   // do not print the witness
            "-c".to_string(),   // conflict limit ...
            "1000".to_string(), // ... so hard inputs return UNKNOWN (0)
            path.to_string_lossy().into_owned(),
        ];
        let _code = cadical::cadical::App::new().main(args);
        let _ = std::fs::remove_file(&path);
    }

    // ---- Phase 2: harness-parsed replay with model validation ----
    let clauses = parse_dimacs(data);
    if !clauses.is_empty() {
        solve_and_check_model(&clauses);
    }
});
