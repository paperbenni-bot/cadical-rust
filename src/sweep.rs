// Ported from legacy/src/sweep.cpp and legacy/src/sweep.hpp
//
// The 'sweeping' phase uses the external 'citten' SAT solver as a
// sub-solver (see 'legacy/src/citten.h' and the 'kitten' module in
// 'src/kitten.rs'; upstream renamed 'kitten' to 'citten' in post-3.1.0).
// The 'citten' solver is compiled and linked into the final binary by
// 'build.rs'.

use crate::clause::{Clause, ClauseRef};
use crate::internal::Internal;
use crate::kitten as kit;
use crate::random::Random;
use std::os::raw::{c_int, c_uint, c_void};

/// 'UINT_MAX' as used for the 'sweep_id' of core clauses.
const INVALID: u32 = u32::MAX;

/// 'INT64_MAX' as used for the 'cad_id' of core clauses.
const INVALID64: i64 = i64::MAX;

#[derive(Clone, Default)]
pub struct SweepProofClause {
    pub sweep_id: u32,
    pub cad_id: i64,
    pub kit_id: u32,
    pub learned: bool,
    pub literals: Vec<i32>,
    pub chain: Vec<u32>,
}

#[derive(Clone, Default)]
pub struct SweepBlockedClause {
    pub id: i64,
    pub literals: Vec<i32>,
}

#[derive(Clone, Default)]
pub struct SweepBinary {
    pub lit: i32,
    pub other: i32,
    pub id: i64,
}

pub struct Sweeper {
    pub random: Random,
    pub depths: Vec<u32>,
    /// Union-find over literals mapping a literal to its representative.
    /// Indexed by 'literal + repr_base' (the C++ version uses a pointer
    /// which is shifted by 'max_var' to allow negative indices).
    pub reprs: Vec<i32>,
    pub repr_base: i32,
    pub next: Vec<i32>,
    pub prev: Vec<i32>,
    pub first: i32,
    pub last: i32,
    pub encoded: u32,
    pub save: u32,
    pub vars: Vec<i32>,
    pub clauses: Vec<*mut Clause>,
    pub clause: Vec<i32>,
    pub propagate: Vec<i32>,
    pub backbone: Vec<i32>,
    pub partition: Vec<i32>,
    pub prev_units: Vec<bool>,
    pub binaries: Vec<SweepBinary>,
    pub core: Vec<Vec<SweepProofClause>>,
    pub current_ticks: u64,
    pub limit_ticks: u64,
    pub limit_clauses: u32,
    pub limit_depth: u32,
    pub limit_vars: u32,
}

/// State passed to the 'kitten' callbacks which extract the clausal core of
/// the sub-solver.  The C++ version passes the 'Sweeper' and obtains the
/// 'Internal' pointer from it.
struct SweepCoreState {
    internal: *mut Internal,
    sweeper: *mut Sweeper,
}

/// Convert a literal of the 'kitten' solver back to an internal literal
/// ('citten2lit' in 'legacy/src/internal.hpp').
fn citten2lit(ulit: u32) -> i32 {
    let mut res = (ulit / 2) as i32 + 1;
    if ulit & 1 != 0 {
        res = -res;
    }
    res
}

impl Sweeper {
    /// Create a new sweeper.  The random number generator is seeded with the
    /// 'seed' option and advanced by the number of previous sweep rounds so
    /// that every round uses a different seed.
    pub fn new(seed: u64, sweep_count: u64) -> Self {
        let mut random = Random::from_seed(seed);
        random.add(sweep_count);
        Sweeper {
            random,
            depths: Vec::new(),
            reprs: Vec::new(),
            repr_base: 0,
            next: Vec::new(),
            prev: Vec::new(),
            first: 0,
            last: 0,
            encoded: 0,
            save: 0,
            vars: Vec::new(),
            clauses: Vec::new(),
            clause: Vec::new(),
            propagate: Vec::new(),
            backbone: Vec::new(),
            partition: Vec::new(),
            prev_units: Vec::new(),
            binaries: Vec::new(),
            core: vec![Vec::new(), Vec::new()],
            current_ticks: 0,
            limit_ticks: 0,
            limit_clauses: 0,
            limit_depth: 0,
            limit_vars: 0,
        }
    }

    /// The representative of the given literal ('sweeper.reprs[lit]').
    fn repr(&self, lit: i32) -> i32 {
        self.reprs[(lit + self.repr_base) as usize]
    }

    /// Set the representative of the given literal.
    fn set_repr(&mut self, lit: i32, repr: i32) {
        let idx = (lit + self.repr_base) as usize;
        self.reprs[idx] = repr;
    }
}

/// Callback used to extract the clauses of the clausal core of the
/// sub-solver ('save_core_clause' in 'legacy/src/sweep.cpp').
extern "C" fn save_core_clause(
    state: *mut c_void,
    id: c_uint,
    learned: bool,
    size: usize,
    lits: *const c_uint,
) {
    let state = unsafe { &mut *(state as *mut SweepCoreState) };
    let internal = state.internal;
    let sweeper = unsafe { &mut *state.sweeper };

    unsafe {
        if (*internal).unsat || (*internal).terminated_asynchronously() {
            return;
        }

        let mut pc = SweepProofClause {
            sweep_id: INVALID,
            cad_id: INVALID64,
            kit_id: 0,
            learned,
            literals: Vec::new(),
            chain: Vec::new(),
        };

        if !learned {
            pc.sweep_id = id;
            let c = (*sweeper).clauses[id as usize];
            pc.cad_id = ClauseRef::from_raw(c).id();
        }

        for i in 0..size {
            pc.literals.push(citten2lit(*lits.add(i)));
        }

        let save = (*sweeper).save as usize;
        (*sweeper).core[save].push(pc);
    }
}

/// Callback used to extract the clauses of the clausal core of the
/// sub-solver together with the antecedents of the learned clauses
/// ('save_core_clause_with_lrat' in 'legacy/src/sweep.cpp').
extern "C" fn save_core_clause_with_lrat(
    state: *mut c_void,
    cid: c_uint,
    id: c_uint,
    learned: bool,
    size: usize,
    lits: *const c_uint,
    chain_size: usize,
    chain: *const c_uint,
) {
    let state = unsafe { &mut *(state as *mut SweepCoreState) };
    let internal = state.internal;
    let sweeper = unsafe { &mut *state.sweeper };

    unsafe {
        if (*internal).unsat || (*internal).terminated_asynchronously() {
            return;
        }

        let mut pc = SweepProofClause {
            sweep_id: INVALID,
            cad_id: INVALID64,
            kit_id: cid,
            learned,
            literals: Vec::new(),
            chain: Vec::new(),
        };

        if !learned {
            let c = (*sweeper).clauses[id as usize];
            let c_ref = ClauseRef::from_raw(c);
            pc.cad_id = c_ref.id();
            for lit in c_ref.lits_iter() {
                pc.literals.push(lit);
            }
        } else {
            for i in 0..size {
                pc.literals.push(citten2lit(*lits.add(i)));
            }
            for i in (0..chain_size).rev() {
                pc.chain.push(*chain.add(i));
            }
        }

        let save = (*sweeper).save as usize;
        (*sweeper).core[save].push(pc);
    }
}

/// Termination callback of the sub-solver ('citten_terminate' in
/// 'legacy/src/sweep.cpp').
extern "C" fn citten_terminate(data: *mut c_void) -> c_int {
    let internal = data as *mut Internal;
    unsafe { (*internal).terminated_asynchronously() as c_int }
}

impl Internal {
    /// Pointer to the 'kitten' sub-solver instance.
    fn citten(&self) -> *mut kit::Kitten {
        self.cittent as *mut kit::Kitten
    }

    /// Solve the current environment of the sub-solver
    /// ('sweep_solve' in 'legacy/src/sweep.cpp').
    ///
    /// NOTE: upstream post-3.1.0 renamed the per-result counters to
    /// 'sweep_solved_sat' / 'sweep_solved_unsat' / 'sweep_solved_to'; the
    /// Rust 'Stats' struct still uses the old names ('sweep_sat' /
    /// 'sweep_unsat', with no timeout counter yet), so the timeout case
    /// cannot be counted here for now.
    pub fn sweep_solve(&mut self) -> i32 {
        unsafe { kit::kitten_randomize_phases(self.citten()) };
        self.stats.sweep_solved += 1;
        let res = unsafe { kit::kitten_solve(self.citten()) };
        if res == 10 {
            self.stats.sweep_solved_sat += 1;
        } else if res == 20 {
            self.stats.sweep_solved_unsat += 1;
        }
        res
    }

    /// Flip the given literal in the sub-solver
    /// ('sweep_flip' in 'legacy/src/sweep.cpp').
    pub fn sweep_flip(&mut self, lit: i32) -> bool {
        unsafe { kit::kitten_flip_signed_literal(self.citten(), lit) }
    }

    /// Check that the occurrence counters agree with the occurrence lists
    /// ('sweep_check_counts' in 'legacy/src/sweep.cpp'; the literal
    /// 'except' and its negation are skipped).
    ///
    /// Upstream this check is compiled out under 'NDEBUG'; here it only
    /// runs in debug builds.  It is also skipped when the occurrence
    /// tables have not been initialized (which cannot happen while
    /// sweeping, but keeps unit tests that never entered dense mode safe).
    pub fn sweep_check_counts(&mut self, except: i32) {
        if !cfg!(debug_assertions) {
            return;
        }
        if self.otab.is_empty() || self.ntab.is_empty() {
            return;
        }
        for idx in 1..=self.max_var {
            for lit in [-idx, idx] {
                if lit == except || lit == -except {
                    continue;
                }
                if self.flags(lit).substituted() {
                    continue;
                }
                if !self.active(lit) {
                    continue;
                }
                let vidx = self.vlit(lit) as usize;
                if vidx >= self.otab.len() || vidx >= self.ntab.len() {
                    continue;
                }
                let occs_len = self.occs(lit).len();
                let mut count = 0usize;
                for oi in 0..occs_len {
                    let c = self.occs(lit)[oi];
                    if self.can_sweep_clause(c) {
                        count += 1;
                    }
                }
                debug_assert_eq!(
                    count as i64,
                    self.noccs_of(lit),
                    "sweep occurrence count mismatch for literal {}",
                    lit
                );
            }
        }
    }

    /// Set the tick limit of the sub-solver ('sweep_set_citten_ticks_limit' in
    /// 'legacy/src/sweep.cpp').
    pub fn sweep_set_citten_ticks_limit(&mut self, sweeper: &mut Sweeper) {
        let mut remaining = 0u64;
        let current = sweeper.current_ticks;
        if current < sweeper.limit_ticks {
            remaining = sweeper.limit_ticks - current;
        }
        crate::LOG!("'citten_ticks' remaining {}", remaining);
        unsafe { kit::kitten_set_ticks_limit(self.citten(), remaining) };
    }

    /// Update the occurrence counters after a clause was removed
    /// ('sweep_update_noccs' in 'legacy/src/sweep.cpp').
    ///
    /// Upstream post-3.1.0 this decrements the counters of exactly the
    /// clauses that 'can_sweep_clause' (previously only irredundant
    /// clauses were counted, which missed redundant binary clauses), and
    /// callers must therefore call it *before* 'mark_garbage'.
    pub fn sweep_update_noccs(&mut self, c: *mut Clause) {
        if !self.can_sweep_clause(c) {
            return;
        }
        // SAFETY: 'c' is a live sweepable clause owned by the solver; only
        // its literals are read.
        for lit in unsafe { ClauseRef::from_raw(c) }.lits_iter() {
            let n = self.noccs(lit);
            debug_assert!(*n != 0);
            *n -= 1;
        }
    }

    /// Whether the given clause can be used in the sweeping environment
    /// ('can_sweep_clause' in 'legacy/src/sweep.cpp').
    pub fn can_sweep_clause(&mut self, c: *mut Clause) -> bool {
        // SAFETY: 'c' is a live clause owned by the solver; only its
        // header is read.
        let c = unsafe { ClauseRef::from_raw(c) };
        if c.garbage() {
            return false;
        }
        if !c.redundant() {
            return true;
        }
        c.size() == 2
    }

    /// Set up the occurrence lists for the sweeping environment
    /// ('sweep_dense_mode_and_watch_irredundant' in 'legacy/src/sweep.cpp').
    pub fn sweep_dense_mode_and_watch_irredundant(&mut self) {
        self.reset_watches();
        self.init_noccs();

        // Mark satisfied irredundant clauses as garbage and count the
        // occurrences of the remaining ones. Snapshot length captured
        // once and reused for the connect pass below (as the former
        // single clone was): neither pass adds clauses.
        let clauses_len = self.clauses.len();
        for ci in 0..clauses_len {
            let c = self.clauses[ci];
            if !self.can_sweep_clause(c) {
                continue;
            }
            // SAFETY: 'c' is a live sweepable clause owned by the solver;
            // only its literals are read.
            let c_ref = unsafe { ClauseRef::from_raw(c) };
            let mut satisfied = false;
            for lit in c_ref.lits_iter() {
                let tmp = self.val(lit);
                if tmp <= 0 {
                    continue;
                }
                if tmp > 0 {
                    satisfied = true;
                    break;
                }
            }
            if satisfied {
                self.mark_garbage(c);
            } else {
                for lit in c_ref.lits_iter() {
                    *self.noccs(lit) += 1;
                }
            }
        }

        self.init_occs();

        // Connect the irredundant clauses to the occurrence lists.
        for ci in 0..clauses_len {
            let c = self.clauses[ci];
            if self.terminated_asynchronously() {
                break;
            }
            // SAFETY: 'c' is a live clause owned by the solver; the
            // accesses below only read its header and literals (the
            // 'flushed' update and proof call stay raw writes).
            let c_ref = unsafe { ClauseRef::from_raw(c) };
            if !c_ref.garbage() {
                for lit in c_ref.lits_iter() {
                    if self.active(lit) {
                        self.occs(lit).push(c);
                    }
                }
            } else if c_ref.size() == 2 {
                if !c_ref.flushed() {
                    if self.proof != 0 {
                        unsafe {
                            (*c).set_flushed(true);
                            let proof = self.proof as *mut crate::proof::Proof;
                            (*proof).delete_clause_ptr(c);
                        }
                    }
                }
            }
        }
    }

    /// Restore the normal occurrence list and watch scheme
    /// ('sweep_sparse_mode' in 'legacy/src/sweep.cpp').
    pub fn sweep_sparse_mode(&mut self) {
        self.reset_occs();
        self.reset_noccs();
        // Upstream post-3.1.0 added 'reset_watches' here (its assert that
        // the table is non-empty was commented out upstream at the same
        // time; 'src/watch.rs' still asserts, so guard the call -- erasing
        // an already-empty table is a no-op either way).
        if self.watching() {
            self.reset_watches();
        }
        self.init_watches();
        self.connect_watches(false);
    }

    /// Propagate the units derived while substituting equivalences using the
    /// full occurrence lists ('sweep_dense_propagate' in 'legacy/src/sweep.cpp').
    pub fn sweep_dense_propagate(&mut self, sweeper: &mut Sweeper) {
        let mut i = 0usize;
        loop {
            if i >= sweeper.propagate.len() {
                break;
            }
            let lit = sweeper.propagate[i];
            i += 1;
            debug_assert!(self.val(lit) > 0);

            let occs_size = self.occs(-lit).len();
            sweeper.current_ticks +=
                1 + self.cache_lines_of(occs_size, std::mem::size_of::<*mut Clause>()) as u64;

            // Snapshot-length index loop: the body marks garbage /
            // updates noccs / assigns units and pushes only to the
            // sweeper's `propagate` Vec, never to `occs(-lit)`.
            let ns_len = self.occs(-lit).len();
            for ni in 0..ns_len {
                let c = self.occs(-lit)[ni];
                sweeper.current_ticks += 1;
                if !self.can_sweep_clause(c) {
                    continue;
                }
                let mut unit = 0i32;
                let mut satisfied = 0i32;
                // SAFETY: 'c' is a live sweepable clause; only its
                // literals are read.
                for other in unsafe { ClauseRef::from_raw(c) }.lits_iter() {
                    let tmp = self.val(other);
                    if tmp < 0 {
                        continue;
                    }
                    if tmp > 0 {
                        satisfied = other;
                        break;
                    }
                    if unit != 0 {
                        unit = i32::MIN;
                    } else {
                        unit = other;
                    }
                }
                if satisfied != 0 {
                    self.sweep_update_noccs(c);
                    self.mark_garbage(c);
                } else if unit == 0 {
                    self.conflict = c;
                    self.learn_empty_clause();
                    self.conflict = std::ptr::null_mut();
                    break;
                } else if unit != i32::MIN {
                    self.build_chain_for_units(unit, c, false);
                    self.assign_unit(unit);
                    sweeper.propagate.push(unit);
                    sweeper.current_ticks += 1;
                }
            }

            if self.unsat {
                break;
            }

            let occs_size = self.occs(lit).len();
            sweeper.current_ticks +=
                1 + self.cache_lines_of(occs_size, std::mem::size_of::<*mut Clause>()) as u64;

            let ps_len = self.occs(lit).len();
            for pi in 0..ps_len {
                let c = self.occs(lit)[pi];
                sweeper.current_ticks += 1;
                if unsafe { ClauseRef::from_raw(c) }.garbage() {
                    continue;
                }
                self.sweep_update_noccs(c);
                self.mark_garbage(c);
            }
        }
        sweeper.propagate.clear();
    }

    /// Whether the tick limit of the sub-solver has been hit
    /// ('citten_ticks_limit_hit' in 'legacy/src/sweep.cpp').
    pub fn citten_ticks_limit_hit(&mut self, sweeper: &mut Sweeper, when: &str) -> bool {
        let _ = when;
        let current = unsafe { kit::kitten_current_ticks(self.citten()) } + sweeper.current_ticks;
        if current >= sweeper.limit_ticks {
            crate::LOG!("'citten_ticks' limit hit during {}", when);
            return true;
        }
        false
    }

    /// Initialize the sweeping environment ('init_sweeper' in
    /// 'legacy/src/sweep.cpp').
    pub fn init_sweeper(&mut self, sweeper: &mut Sweeper) {
        sweeper.encoded = 0;

        let max_var = self.max_var;
        crate::util::enlarge_zero(&mut sweeper.depths, max_var as usize + 1);

        sweeper.reprs = vec![0i32; 2 * max_var as usize + 1];
        sweeper.repr_base = max_var;
        for lit in 1..=max_var {
            sweeper.set_repr(lit, lit);
            sweeper.set_repr(-lit, -lit);
        }

        crate::util::enlarge_zero(&mut sweeper.prev, max_var as usize + 1);
        crate::util::enlarge_zero(&mut sweeper.next, max_var as usize + 1);

        sweeper.first = 0;
        sweeper.last = 0;
        sweeper.save = 0;
        sweeper.limit_ticks = 0;

        // Initialize with the cost of building the full occurrence list.
        sweeper.current_ticks = 2 * self.clauses.len() as u64;
        sweeper.current_ticks +=
            2 + 2 * self.cache_lines_of(self.clauses.len(), std::mem::size_of::<*mut Clause>()) as u64;

        debug_assert_eq!(self.cittent, 0);
        self.cittent = unsafe { kit::kitten_init() as usize };
        self.citten_clear_track_log_terminate();

        // Use the full occurrence list.
        self.sweep_dense_mode_and_watch_irredundant();

        if self.lrat {
            sweeper.prev_units.push(false);
            for idx in 1..=max_var {
                sweeper.prev_units.push(self.val(idx) != 0);
            }
        }

        let mut completed = self.stats.sweep_completed as u32;
        const MAX_COMPLETED: u32 = 32;
        if completed > MAX_COMPLETED {
            completed = MAX_COMPLETED;
        }

        let mut vars_limit = self.opts.sweepvars as u64;
        vars_limit <<= completed;
        let max_vars_limit = self.opts.sweepmaxvars as u64;
        if vars_limit > max_vars_limit {
            vars_limit = max_vars_limit;
        }
        sweeper.limit_vars = vars_limit as u32;

        let mut depth_limit = self.stats.sweep_completed as u64;
        depth_limit += self.opts.sweepdepth as u64;
        let max_depth = self.opts.sweepmaxdepth as u64;
        if depth_limit > max_depth {
            depth_limit = max_depth;
        }
        sweeper.limit_depth = depth_limit as u32;

        let mut clause_limit = self.opts.sweepclauses as u64;
        clause_limit <<= completed;
        let max_clause_limit = self.opts.sweepmaxclauses as u64;
        if clause_limit > max_clause_limit {
            clause_limit = max_clause_limit;
        }
        sweeper.limit_clauses = clause_limit as u32;
    }

    /// Release the sweeping environment ('release_sweeper' in
    /// 'legacy/src/sweep.cpp').
    pub fn release_sweeper(&mut self, sweeper: &mut Sweeper) {
        sweeper.reprs = Vec::new();
        sweeper.depths.clear();
        sweeper.prev.clear();
        sweeper.next.clear();
        sweeper.vars.clear();
        sweeper.clauses.clear();
        sweeper.backbone.clear();
        sweeper.partition.clear();
        sweeper.prev_units.clear();
        sweeper.core[0].clear();
        sweeper.core[1].clear();

        // Upstream post-3.1.0 guards both the 'reprs' array and the
        // sub-solver pointer here (the 'Sweeper' destructor now calls
        // 'release_sweeper'); in Rust 'reprs' is a 'Vec', so only the
        // sub-solver guard is needed.
        if self.cittent != 0 {
            unsafe { kit::kitten_release(self.citten()) };
            self.cittent = 0;
        }

        self.stats.ticks_sweep += sweeper.current_ticks as i64;
        self.stats.ticks += sweeper.current_ticks as i64;

        self.sweep_sparse_mode();
    }

    /// Clear the state of the sweeping environment but keep the sub-solver
    /// ('clear_sweeper' in 'legacy/src/sweep.cpp').
    pub fn clear_sweeper(&mut self, sweeper: &mut Sweeper) {
        sweeper.current_ticks += unsafe { kit::kitten_current_ticks(self.citten()) };
        self.citten_clear_track_log_terminate();

        // Index loops: the bodies write only `depths` / clause flags,
        // never the Vecs being iterated (cleared afterwards).
        let vars_len = sweeper.vars.len();
        for vi in 0..vars_len {
            let idx = sweeper.vars[vi];
            sweeper.depths[idx as usize] = 0;
        }
        sweeper.vars.clear();

        let clauses_len = sweeper.clauses.len();
        for ci in 0..clauses_len {
            let c = sweeper.clauses[ci];
            unsafe { (*c).set_swept(false) };
        }
        sweeper.clauses.clear();

        sweeper.backbone.clear();
        sweeper.partition.clear();
        sweeper.encoded = 0;

        self.sweep_set_citten_ticks_limit(sweeper);
    }

    /// The representative of the given literal ('sweep_repr' in
    /// 'legacy/src/sweep.cpp').
    pub fn sweep_repr(&mut self, sweeper: &mut Sweeper, lit: i32) -> i32 {
        let mut res;
        let mut prev = lit;
        loop {
            res = sweeper.repr(prev);
            if res == prev {
                break;
            }
            prev = res;
        }
        if res == lit {
            return res;
        }
        let not_res = -res;
        prev = lit;
        loop {
            let next = sweeper.repr(prev);
            if next == res {
                break;
            }
            let not_prev = -prev;
            sweeper.set_repr(not_prev, not_res);
            sweeper.set_repr(prev, res);
            prev = next;
        }
        res
    }

    /// Add the given literal to the sweeping environment
    /// ('add_literal_to_environment' in 'legacy/src/sweep.cpp').
    pub fn add_literal_to_environment(&mut self, sweeper: &mut Sweeper, depth: u32, lit: i32) {
        let repr = self.sweep_repr(sweeper, lit);
        if repr != lit {
            return;
        }
        let idx = lit.abs() as usize;
        if sweeper.depths[idx] != 0 {
            return;
        }
        sweeper.depths[idx] = depth + 1;
        sweeper.vars.push(idx as i32);
    }

    /// Add the current clause to the sub-solver ('sweep_add_clause' in
    /// 'legacy/src/sweep.cpp').
    pub fn sweep_add_clause(&mut self, sweeper: &mut Sweeper, depth: u32) {
        // Index loop: adding a literal pushes to `sweeper.vars` and
        // writes `reprs`/`depths`, never to `sweeper.clause` (taken
        // out with `mem::take` immediately below).
        let clause_len = sweeper.clause.len();
        for li in 0..clause_len {
            let lit = sweeper.clause[li];
            self.add_literal_to_environment(sweeper, depth, lit);
        }
        let id = sweeper.clauses.len() as c_uint;
        let mut lits = std::mem::take(&mut sweeper.clause);
        unsafe { kit::citten_clause_with_id(self.citten(), id, lits.len(), lits.as_mut_ptr()) };
        // NOTE: the C++ version clears the clause before checking its size
        // here, so that only binary clauses are counted when the option
        // 'sweepcountbinary' is disabled.
        if self.opts.sweepcountbinary != 0 || sweeper.clause.len() > 2 {
            sweeper.encoded += 1;
        }
    }

    /// Add the given clause to the sweeping environment ('sweep_clause' in
    /// 'legacy/src/sweep.cpp').
    pub fn sweep_clause(&mut self, sweeper: &mut Sweeper, depth: u32, c: *mut Clause) {
        if unsafe { ClauseRef::from_raw(c) }.swept() {
            return;
        }
        debug_assert!(self.can_sweep_clause(c));
        debug_assert!(sweeper.clause.is_empty());
        // Slice scan: pushes go to `sweeper.clause` (a different Vec);
        // `sweep_update_noccs`/`mark_garbage` run only on the
        // early-return path, after the scan has broken out.
        for lit in unsafe { ClauseRef::from_raw(c) }.lits_iter() {
            let tmp = self.val(lit);
            if tmp > 0 {
                self.sweep_update_noccs(c);
                self.mark_garbage(c);
                sweeper.clause.clear();
                return;
            }
            if tmp < 0 {
                if self.lrat {
                    sweeper.prev_units[lit.abs() as usize] = true;
                }
                continue;
            }
            sweeper.clause.push(lit);
        }
        unsafe { (*c).set_swept(true) };
        self.sweep_add_clause(sweeper, depth);
        sweeper.clauses.push(c);
    }

    /// Reset the sub-solver and re-enable the tracking of antecedents
    /// ('citten_clear_track_log_terminate' in 'legacy/src/sweep.cpp').
    pub fn citten_clear_track_log_terminate(&mut self) {
        debug_assert_ne!(self.cittent, 0);
        unsafe {
            kit::kitten_clear(self.citten());
            kit::kitten_track_antecedents(self.citten());
        }
        // The C++ version only installs the terminator if the user connected
        // one; the Rust port always installs it so that asynchronous
        // termination is honored while sweeping.
        let internal = self as *mut Internal;
        unsafe { kit::kitten_set_terminator(self.citten(), internal as *mut c_void, citten_terminate) };
    }

    /// Add the clauses of the extracted core to the solver
    /// ('add_core' in 'legacy/src/sweep.cpp').
    pub fn add_core(&mut self, sweeper: &mut Sweeper, core_idx: usize) {
        if self.unsat {
            return;
        }
        debug_assert!(!self.lrat || self.proof != 0);

        let mut core = std::mem::take(&mut sweeper.core[core_idx]);
        let mut unsat_size = 0usize;

        for i in 0..core.len() {
            unsat_size += 1;

            if !core[i].learned {
                continue;
            }

            let new_size = core[i].literals.len();

            if self.lrat {
                debug_assert_eq!(core[i].cad_id, INVALID64);
                // Index loops: the bodies push only to `lrat_chain` /
                // `analyzed` on `self`; neither `core[i].chain` nor
                // `cpc.literals` is mutated during the scans.
                let chain_len = core[i].chain.len();
                for chi in 0..chain_len {
                    let cid = core[i].chain[chi];
                    let mut id = 0i64;
                    for cpc in core.iter() {
                        if cpc.kit_id != cid {
                            continue;
                        }
                        if cpc.learned {
                            id = cpc.cad_id;
                        } else {
                            id = cpc.cad_id;
                            // As upstream (sweep.cpp): these checks live in
                            // 'assert(...)' and are compiled out with 'NDEBUG'.
                            debug_assert_eq!(
                                cpc.cad_id,
                                unsafe { ClauseRef::from_raw(sweeper.clauses[cpc.sweep_id as usize]).id() }
                            );
                            debug_assert!(!unsafe {
                                ClauseRef::from_raw(sweeper.clauses[cpc.sweep_id as usize]).garbage()
                            });
                            for li in 0..cpc.literals.len() {
                                let lit = cpc.literals[li];
                                if self.val(lit) >= 0 {
                                    continue;
                                }
                                if self.flags(lit).seen {
                                    continue;
                                }
                                let idx = lit.abs() as usize;
                                if sweeper.prev_units[idx] {
                                    let uid = self.unit_id(-lit);
                                    self.lrat_chain.push(uid);
                                    self.analyzed.push(lit);
                                    self.flags_mut(lit).seen = true;
                                }
                            }
                        }
                        break;
                    }
                    debug_assert_ne!(id, 0);
                    if id != INVALID64 {
                        self.lrat_chain.push(id);
                    }
                }
                self.clear_analyzed_literals();
            }

            if new_size == 0 {
                crate::LOG!("sweeping produced empty clause");
                self.learn_empty_clause();
                core.truncate(unsat_size);
                sweeper.core[core_idx] = core;
                return;
            }

            if new_size == 1 {
                let unit = core[i].literals[0];
                if self.val(unit) > 0 {
                    self.lrat_chain.clear();
                } else if self.val(unit) < 0 {
                    if self.lrat {
                        let id = self.unit_id(-unit);
                        self.lrat_chain.push(id);
                    }
                    self.learn_empty_clause();
                    core.truncate(unsat_size);
                    sweeper.core[core_idx] = core;
                    return;
                } else {
                    self.assign_unit(unit);
                    self.stats.sweep_units += 1;
                    sweeper.propagate.push(unit);
                }
                if self.proof != 0 && self.lrat {
                    core[i].cad_id = self.unit_id(unit);
                }
                continue;
            }

            debug_assert!(new_size > 1);
            debug_assert!(core[i].learned);

            if self.proof != 0 {
                core[i].cad_id = self.clause_id + 1;
                self.clause_id += 1;
                let proof = self.proof as *mut crate::proof::Proof;
                unsafe {
                    (*proof).add_derived_clause_literals(
                        core[i].cad_id,
                        true,
                        &core[i].literals,
                        &self.lrat_chain,
                    )
                };
                self.lrat_chain.clear();
            }
        }

        sweeper.core[core_idx] = core;
    }

    /// Save the clauses of the clausal core of the sub-solver
    /// ('save_core' in 'legacy/src/sweep.cpp').
    pub fn save_core(&mut self, sweeper: &mut Sweeper, core: usize) {
        debug_assert!(core == 0 || core == 1);
        debug_assert!(sweeper.core[core].is_empty());
        sweeper.save = core as u32;

        let citten = self.citten();
        let lrat = self.lrat;
        unsafe { kit::kitten_compute_clausal_core(citten, std::ptr::null_mut()) };

        let mut state = SweepCoreState {
            internal: self,
            sweeper,
        };
        let state_ptr = &mut state as *mut SweepCoreState as *mut c_void;

        unsafe {
            if lrat {
                kit::kitten_trace_core(citten, state_ptr, save_core_clause_with_lrat);
            } else {
                kit::kitten_traverse_core_clauses_with_id(citten, state_ptr, save_core_clause);
            }
        }
    }

    /// Delete the clauses of a saved core from the proof
    /// ('clear_core' in 'legacy/src/sweep.cpp').
    pub fn clear_core(&mut self, sweeper: &mut Sweeper, core_idx: usize) {
        if self.proof != 0 {
            let proof = self.proof as *mut crate::proof::Proof;
            // Index loop: the proof call cannot mutate `sweeper.core`.
            let core_len = sweeper.core[core_idx].len();
            for pi in 0..core_len {
                let pc = &sweeper.core[core_idx][pi];
                if pc.learned && pc.literals.len() > 1 {
                    unsafe { (*proof).delete_clause(pc.cad_id, true, &pc.literals) };
                }
            }
        }
        sweeper.core[core_idx].clear();
    }

    /// Save, add and clear the core of the sub-solver
    /// ('save_add_clear_core' in 'legacy/src/sweep.cpp').
    pub fn save_add_clear_core(&mut self, sweeper: &mut Sweeper) {
        self.save_core(sweeper, 0);
        if !self.terminated_asynchronously() {
            self.add_core(sweeper, 0);
            self.clear_core(sweeper, 0);
        } else {
            sweeper.core[0].clear();
        }
    }

    /// Compute the backbone and equivalence class candidates
    /// ('init_backbone_and_partition' in 'legacy/src/sweep.cpp').
    pub fn init_backbone_and_partition(&mut self, sweeper: &mut Sweeper) {
        sweeper.backbone.clear();
        sweeper.partition.clear();
        // Index loop: the body pushes to `backbone`/`partition`, not `vars`.
        let vars_len = sweeper.vars.len();
        for vi in 0..vars_len {
            let idx = sweeper.vars[vi];
            if !self.active(idx) {
                continue;
            }
            let lit = idx;
            let not_lit = -lit;
            let tmp = unsafe { kit::kitten_signed_value(self.citten(), lit) };
            let candidate = if tmp < 0 { not_lit } else { lit };
            sweeper.backbone.push(candidate);
            sweeper.partition.push(candidate);
        }
        sweeper.partition.push(0);
    }

    /// The sub-solver found the empty clause ('sweep_empty_clause' in
    /// 'legacy/src/sweep.cpp').
    pub fn sweep_empty_clause(&mut self, sweeper: &mut Sweeper) {
        debug_assert!(!self.unsat);
        self.save_add_clear_core(sweeper);
        // 'terminated_asynchronously' has side effects (it decrements the
        // termination limit), so keep the call outside the debug assertion.
        let terminated = self.unsat || self.terminated_asynchronously();
        debug_assert!(terminated);
    }

    /// Refine the equivalence classes of the partition
    /// ('sweep_refine_partition' in 'legacy/src/sweep.cpp').
    pub fn sweep_refine_partition(&mut self, sweeper: &mut Sweeper) {
        // Read `sweeper.partition` in place (snapshot length): the
        // body only writes `reprs` via `sweep_repr` and builds the
        // separate `new_partition`; `partition` itself is replaced
        // only at the end, exactly as with the former clone.
        let partition_len = sweeper.partition.len();
        let mut new_partition: Vec<i32> = Vec::new();

        let mut p = 0usize;
        while p < partition_len {
            // Positive literals of the class.
            let mut assigned_true = 0usize;
            let mut q = p;
            while q < partition_len && sweeper.partition[q] != 0 {
                let other = sweeper.partition[q];
                q += 1;
                if self.sweep_repr(sweeper, other) != other {
                    continue;
                }
                if self.val(other) != 0 {
                    continue;
                }
                let value = unsafe { kit::kitten_signed_value(self.citten(), other) };
                if value > 0 {
                    new_partition.push(other);
                    assigned_true += 1;
                }
            }

            if assigned_true == 1 {
                new_partition.pop();
            } else if assigned_true > 1 {
                new_partition.push(0);
            }

            // Negative literals of the class.
            let mut assigned_false = 0usize;
            let mut q = p;
            while q < partition_len && sweeper.partition[q] != 0 {
                let other = sweeper.partition[q];
                q += 1;
                if self.sweep_repr(sweeper, other) != other {
                    continue;
                }
                if self.val(other) != 0 {
                    continue;
                }
                let value = unsafe { kit::kitten_signed_value(self.citten(), other) };
                if value < 0 {
                    new_partition.push(other);
                    assigned_false += 1;
                }
            }

            if assigned_false == 1 {
                new_partition.pop();
            } else if assigned_false > 1 {
                new_partition.push(0);
            }

            p = q + 1;
        }

        sweeper.partition = new_partition;
    }

    /// Refine the backbone candidates ('sweep_refine_backbone' in
    /// 'legacy/src/sweep.cpp').
    pub fn sweep_refine_backbone(&mut self, sweeper: &mut Sweeper) {
        // In-place compaction (`q <= p` always): reading
        // `backbone[p]` before overwriting `backbone[q]` yields the
        // same sequence as reading the former clone.
        let backbone_len = sweeper.backbone.len();
        let mut q = 0usize;
        for p in 0..backbone_len {
            let lit = sweeper.backbone[p];
            if self.val(lit) != 0 {
                continue;
            }
            let value = unsafe { kit::kitten_signed_value(self.citten(), lit) };
            if value > 0 {
                sweeper.backbone[q] = lit;
                q += 1;
            }
        }
        sweeper.backbone.truncate(q);
    }

    /// Refine the backbone and partition candidates ('sweep_refine' in
    /// 'legacy/src/sweep.cpp').
    pub fn sweep_refine(&mut self, sweeper: &mut Sweeper) {
        debug_assert_eq!(unsafe { kit::kitten_status(self.citten()) }, 10);
        if !sweeper.backbone.is_empty() {
            self.sweep_refine_backbone(sweeper);
        }
        if !sweeper.partition.is_empty() {
            self.sweep_refine_partition(sweeper);
        }
    }

    /// Flip the backbone candidates in the sub-solver
    /// ('flip_backbone_literals' in 'legacy/src/sweep.cpp').
    pub fn flip_backbone_literals(&mut self, sweeper: &mut Sweeper) {
        let max_rounds = self.opts.sweepfliprounds as u32;
        if max_rounds == 0 {
            return;
        }
        debug_assert!(!sweeper.backbone.is_empty());
        if unsafe { kit::kitten_status(self.citten()) } != 10 {
            return;
        }

        let mut round = 0u32;

        loop {
            round += 1;
            let mut flipped = 0u32;
            // The C++ version has a 'refine' flag which is never set.
            let refine = false;

            // In-place compaction (`q <= p`): reading `backbone[p]`
            // before writing `backbone[q]` is identical to reading
            // the former clone, including the tail-copy loop below.
            let backbone_len = sweeper.backbone.len();
            let mut q = 0usize;
            let mut p = 0usize;
            // The C++ version has a 'limit_hit' flag which is never set.
            let limit_hit = false;

            while p < backbone_len {
                let lit = sweeper.backbone[p];
                p += 1;
                self.stats.sweep_bb_flip += 1;
                if limit_hit || self.terminated_asynchronously() {
                    break;
                } else if self.sweep_flip(lit) {
                    flipped += 1;
                    self.stats.sweep_bb_flipped += 1;
                } else {
                    sweeper.backbone[q] = lit;
                    q += 1;
                }
            }

            while p < backbone_len {
                sweeper.backbone[q] = sweeper.backbone[p];
                q += 1;
                p += 1;
            }
            sweeper.backbone.truncate(q);

            if limit_hit {
                break;
            }
            if self.terminated_asynchronously() {
                break;
            }
            if self.citten_ticks_limit_hit(sweeper, "backbone flipping") {
                break;
            }
            if refine {
                self.sweep_refine(sweeper);
            }

            if flipped == 0 || round >= max_rounds {
                break;
            }
        }
    }

    /// The given literal is fixed in the sub-solver, extract the implied unit
    /// ('sweep_extract_fixed' in 'legacy/src/sweep.cpp').
    pub fn sweep_extract_fixed(&mut self, sweeper: &mut Sweeper, lit: i32) -> bool {
        let not_lit = -lit;
        self.stats.sweep_bb_solved += 1;
        unsafe { kit::kitten_assume_signed(self.citten(), not_lit) };
        let res = self.sweep_solve();
        if res == 0 {
            self.stats.sweep_bb_solved_to += 1;
            return false;
        }
        debug_assert_eq!(res, 20);
        self.save_add_clear_core(sweeper);
        self.stats.sweep_bb_solved_unsat += 1;
        true
    }

    /// Try to determine whether the given literal is implied
    /// ('sweep_bb_candidate' in 'legacy/src/sweep.cpp').
    pub fn sweep_bb_candidate(&mut self, sweeper: &mut Sweeper, lit: i32) -> bool {
        let value = unsafe { kit::kitten_fixed_signed(self.citten(), lit) };
        if value != 0 {
            self.stats.sweep_bb_fixed += 1;
            debug_assert!(value > 0);
            if self.val(lit) <= 0 {
                return self.sweep_extract_fixed(sweeper, lit);
            }
            return false;
        }

        let mut res = unsafe { kit::kitten_status(self.citten()) };
        self.stats.sweep_bb_flip += 1;
        if res == 10 && self.sweep_flip(lit) {
            self.stats.sweep_bb_flipped += 1;
            return false;
        }

        let not_lit = -lit;
        self.stats.sweep_bb_solved += 1;
        unsafe { kit::kitten_assume_signed(self.citten(), not_lit) };
        res = self.sweep_solve();
        if res == 10 {
            self.sweep_refine(sweeper);
            self.stats.sweep_bb_solved_sat += 1;
            return false;
        }
        if res == 20 {
            self.save_add_clear_core(sweeper);
            debug_assert!(self.val(lit) != 0 || self.terminated_asynchronously());
            self.stats.sweep_bb_solved_unsat += 1;
            return true;
        }
        self.stats.sweep_bb_solved_to += 1;
        false
    }

    /// Add a binary clause to the proof ('add_sweep_binary' in
    /// 'legacy/src/sweep.cpp').
    pub fn add_sweep_binary(&mut self, pc: &SweepProofClause, lit: i32, other: i32) -> i64 {
        debug_assert!(!self.unsat);
        if self.unsat {
            return 0;
        }
        debug_assert_eq!(self.val(lit), 0);
        debug_assert_eq!(self.val(other), 0);
        if self.val(lit) != 0 || self.val(other) != 0 {
            return 0;
        }

        if self.lrat {
            for plit in pc.literals.iter() {
                if self.val(*plit) != 0 {
                    let id = self.unit_id(-*plit);
                    self.lrat_chain.push(id);
                }
            }
            self.lrat_chain.push(pc.cad_id);
        }

        self.clause.push(lit);
        self.clause.push(other);
        self.clause_id += 1;
        let id = self.clause_id;

        if self.proof != 0 {
            let proof = self.proof as *mut crate::proof::Proof;
            unsafe {
                (*proof).add_derived_clause_literals(id, false, &self.clause, &self.lrat_chain);
                (*proof).weaken_minus(id, &self.clause);
            }
        }

        if self.external != 0 {
            self.push_binary_clause_on_extension(id, lit, other);
        }

        // TODO: tracer->notify_equivalence (elit, -eother);
        // The Rust port does not have a common tracer base object yet.

        self.clause.clear();
        self.lrat_chain.clear();
        id
    }

    /// Delete a binary clause from the proof ('delete_sweep_binary' in
    /// 'legacy/src/sweep.cpp').
    pub fn delete_sweep_binary(&mut self, sb: &SweepBinary) {
        if self.unsat {
            return;
        }
        if self.proof == 0 {
            return;
        }
        let proof = self.proof as *mut crate::proof::Proof;
        let bin = vec![sb.lit, sb.other];
        unsafe { (*proof).delete_clause(sb.id, false, &bin) };
    }

    /// Whether the given variable is already scheduled
    /// ('scheduled_variable' in 'legacy/src/sweep.cpp').
    pub fn scheduled_variable(&mut self, sweeper: &mut Sweeper, idx: i32) -> bool {
        sweeper.prev[idx as usize] != 0 || sweeper.first == idx
    }

    /// Move the given variable to the end of the schedule
    /// ('schedule_inner' in 'legacy/src/sweep.cpp').
    pub fn schedule_inner(&mut self, sweeper: &mut Sweeper, idx: i32) {
        debug_assert_ne!(idx, 0);
        if !self.active(idx) {
            return;
        }
        let next = sweeper.next[idx as usize];
        if next != 0 {
            let prev = sweeper.prev[idx as usize];
            sweeper.prev[next as usize] = prev;
            if prev == 0 {
                sweeper.first = next;
            } else {
                sweeper.next[prev as usize] = next;
            }
            let last = sweeper.last;
            if last == 0 {
                sweeper.first = idx;
            } else {
                sweeper.next[last as usize] = idx;
            }
            sweeper.prev[idx as usize] = last;
            sweeper.next[idx as usize] = 0;
            sweeper.last = idx;
        } else if sweeper.last != idx {
            let last = sweeper.last;
            if last == 0 {
                sweeper.first = idx;
            } else {
                sweeper.next[last as usize] = idx;
            }
            sweeper.prev[idx as usize] = last;
            sweeper.last = idx;
        }
    }

    /// Add the given variable to the front of the schedule
    /// ('schedule_outer' in 'legacy/src/sweep.cpp').
    pub fn schedule_outer(&mut self, sweeper: &mut Sweeper, idx: i32) {
        debug_assert!(!self.scheduled_variable(sweeper, idx));
        debug_assert!(self.active(idx));
        let first = sweeper.first;
        if first == 0 {
            sweeper.last = idx;
        } else {
            sweeper.prev[first as usize] = idx;
        }
        debug_assert_eq!(sweeper.prev[idx as usize], 0);
        sweeper.next[idx as usize] = first;
        sweeper.first = idx;
    }

    /// Get the next variable from the schedule ('next_scheduled' in
    /// 'legacy/src/sweep.cpp').
    pub fn next_scheduled(&mut self, sweeper: &mut Sweeper) -> i32 {
        let res = sweeper.last;
        if res == 0 {
            return 0;
        }
        let prev = sweeper.prev[res as usize];
        sweeper.prev[res as usize] = 0;
        if prev == 0 {
            sweeper.first = 0;
        } else {
            sweeper.next[prev as usize] = 0;
        }
        sweeper.last = prev;
        res
    }

    /// Build the LRAT chain for the substitution of a clause
    /// ('sweep_substitute_lrat' in 'legacy/src/sweep.cpp').
    pub fn sweep_substitute_lrat(&mut self, c: *mut Clause, id: i64) {
        if !self.lrat {
            return;
        }
        // SAFETY: 'c' is a live clause owned by the solver; only its
        // literals and id are read.
        let c_ref = unsafe { ClauseRef::from_raw(c) };
        for lit in c_ref.lits_iter() {
            debug_assert!(self.val(lit) <= 0);
            if self.val(lit) < 0 {
                let uid = self.unit_id(-lit);
                self.lrat_chain.push(uid);
            }
        }
        self.lrat_chain.push(id);
        let cid = c_ref.id();
        self.lrat_chain.push(cid);
    }

    /// Substitute the literal 'lit' by its representative 'repr' in all
    /// clauses of the occurrence list of 'lit'
    /// ('substitute_connected_clauses' in 'legacy/src/sweep.cpp').
    pub fn substitute_connected_clauses(
        &mut self,
        sweeper: &mut Sweeper,
        lit: i32,
        repr: i32,
        id: i64,
    ) {
        if self.unsat {
            return;
        }
        if self.val(lit) != 0 {
            return;
        }
        if self.val(repr) != 0 {
            return;
        }
        debug_assert_ne!(lit, repr);
        debug_assert_ne!(lit, -repr);
        debug_assert!(self.active(lit));
        debug_assert!(self.active(repr));

        let not_repr = -repr;

        let occs_size = self.occs(lit).len();
        sweeper.current_ticks +=
            1 + self.cache_lines_of(occs_size, std::mem::size_of::<*mut Clause>()) as u64;

        // Compact the occurrence list of 'lit' in place (`q <= p`,
        // re-fetching each element), exactly as the C++ code and the
        // former clone-then-compact did: writes only touch slots
        // already read. The only push to an occurrence list in the
        // body is `occs(repr)`, and `repr != lit` (asserted above),
        // so the list being iterated is never appended to; the
        // snapshot length `occs_size` bounds the iteration. No body
        // call reads `occs(lit)` back, so in-place compaction is
        // unobservable except for the final truncated list (identical
        // to assigning back the compacted clone).
        let mut p = 0usize;
        let mut q = 0usize;

        while p < occs_size {
            let c = self.occs(lit)[p];
            self.occs(lit)[q] = c;
            p += 1;
            q += 1;
            sweeper.current_ticks += 1;

            // SAFETY: 'c' is a live clause in an occurrence list; the
            // accesses below only read its header and literals (the
            // in-place literal rewrites stay on the raw pointer).
            let c_ref = unsafe { ClauseRef::from_raw(c) };
            if c_ref.garbage() {
                continue;
            }

            debug_assert!(self.clause.is_empty());

            let mut satisfied = false;
            let mut repr_already_watched = false;
            // The scan builds `self.clause` (a different Vec); this
            // clause's literals are rewritten only far below, after the
            // scan (and the `sweep_substitute_lrat` scan) have finished.
            for other in c_ref.lits_iter() {
                if other == lit {
                    self.clause.push(repr);
                    continue;
                }
                debug_assert_ne!(other, -lit);
                if other == repr {
                    repr_already_watched = true;
                    continue;
                }
                if other == not_repr {
                    satisfied = true;
                    break;
                }
                let tmp = self.val(other);
                if tmp < 0 {
                    continue;
                }
                if tmp > 0 {
                    satisfied = true;
                    break;
                }
                self.clause.push(other);
            }

            if satisfied {
                self.clause.clear();
                self.sweep_update_noccs(c);
                self.mark_garbage(c);
                continue;
            }

            let new_size = self.clause.len();

            self.sweep_substitute_lrat(c, id);

            if new_size == 0 {
                crate::LOG!("substituted empty clause");
                debug_assert!(!self.unsat);
                self.learn_empty_clause();
                break;
            }

            sweeper.current_ticks += 1;

            if new_size == 1 {
                let unit = self.clause[0];
                self.clause.clear();
                self.assign_unit(unit);
                sweeper.propagate.push(unit);
                self.sweep_update_noccs(c);
                self.mark_garbage(c);
                self.stats.sweep_units += 1;
                break;
            }

            debug_assert!(c_ref.size() >= 2);

            if !c_ref.redundant() {
                self.mark_removed_clause(c, 0);
            }

            self.clause_id += 1;
            let new_id = self.clause_id;

            if self.proof != 0 {
                let proof = self.proof as *mut crate::proof::Proof;
                unsafe {
                    (*proof).add_derived_clause_literals(
                        new_id,
                        (*c).redundant(),
                        &self.clause,
                        &self.lrat_chain,
                    );
                    (*proof).delete_clause_ptr(c);
                }
            }

            unsafe { (*c).id = new_id };
            self.lrat_chain.clear();

            // Replace the literals of the clause in place, reading
            // `self.clause` (a different Vec) element by element.
            unsafe {
                let lits = (*c).lits_mut();
                for i in 0..self.clause.len() {
                    let new_lit = self.clause[i];
                    lits[i] = new_lit;
                }
            }
            let flushed = c_ref.size() as usize - new_size;
            if flushed > 0 {
                self.shrink_clause(c, new_size as i32);
            } else if self.likely_to_be_kept_clause(c) {
                self.mark_added_clause(c);
            }

            if !repr_already_watched {
                self.occs(repr).push(c);
            }
            // Upstream post-3.1.0 counting fix: a redundant binary clause
            // that shrank ('flushed') is counted under *all* its literals;
            // otherwise the representative is only counted if the clause
            // can still be swept.
            if flushed > 0 && c_ref.size() == 2 && c_ref.redundant() {
                for l in c_ref.lits_iter() {
                    *self.noccs(l) += 1;
                }
            } else if !repr_already_watched && self.can_sweep_clause(c) {
                *self.noccs(repr) += 1;
            }

            self.clause.clear();

            // The clause is not removed from the occurrence list of 'lit' but
            // the slot is reused for the next clause.
            q -= 1;
        }

        while p < occs_size {
            let tail = self.occs(lit)[p];
            self.occs(lit)[q] = tail;
            q += 1;
            p += 1;
        }
        self.occs(lit).truncate(q);

        // Holds and useful for debugging, but expansive:
        // self.sweep_check_counts(lit);
    }

    /// Substitute the newly found equivalences ('sweep_substitute_new_equivalences'
    /// in 'legacy/src/sweep.cpp').
    pub fn sweep_substitute_new_equivalences(&mut self, sweeper: &mut Sweeper) {
        if self.unsat {
            return;
        }
        let mut count = 0usize;
        debug_assert!(self.lrat_chain.is_empty());

        // Snapshot-length index loop over `sweeper.binaries`: the
        // body substitutes clauses, assigns units and deletes proof
        // binaries, but never pushes to or clears this Vec (clearing
        // happens after the loop; the early `learn_empty_clause`
        // return leaves it intact, as with the former clone). The
        // per-element `.clone()`s below copy three scalars only.
        let binaries_len = sweeper.binaries.len();

        // Upstream post-3.1.0 iterates by index so that the previous
        // binary of a pair ('*(it - 1)') is available when 'count == 2'.
        for i in 0..binaries_len {
            let sb = sweeper.binaries[i].clone();
            count += 1;
            let lit = sb.lit;
            let other = sb.other;

            if lit.abs() < other.abs() {
                self.substitute_connected_clauses(sweeper, -other, lit, sb.id);
            } else {
                self.substitute_connected_clauses(sweeper, -lit, other, sb.id);
            }

            debug_assert!(self.lrat_chain.is_empty());

            if self.val(lit) < 0 {
                if self.lrat {
                    let lid = self.unit_id(-lit);
                    self.lrat_chain.push(lid);
                }
                if self.val(other) == 0 {
                    if self.lrat {
                        self.lrat_chain.push(sb.id);
                    }
                    self.assign_unit(other);
                } else if self.val(other) < 0 {
                    if self.lrat {
                        let oid = self.unit_id(-other);
                        self.lrat_chain.push(oid);
                        self.lrat_chain.push(sb.id);
                    }
                    self.learn_empty_clause();
                    return;
                }
            } else if self.val(other) < 0 {
                if self.val(lit) == 0 {
                    if self.lrat {
                        let oid = self.unit_id(-other);
                        self.lrat_chain.push(oid);
                        self.lrat_chain.push(sb.id);
                    }
                    self.assign_unit(lit);
                } else {
                    debug_assert!(self.val(lit) > 0);
                }
            }
            // Propagating the values is not required here and we could let
            // the propagator do it later for us, but this makes counting
            // more precise (and actually makes the checking for the counts
            // much easier, since we have to deal with leftovers
            // otherwise...).  New in upstream post-3.1.0.
            else if count == 2 && self.val(lit) > 0 && self.val(other) == 0 {
                let sbo = sweeper.binaries[i - 1].clone();
                if self.lrat {
                    let oid = self.unit_id(lit);
                    self.lrat_chain.push(oid);
                    self.lrat_chain.push(sbo.id);
                }
                self.assign_unit(-other);
            } else if count == 2 && self.val(lit) == 0 && self.val(other) > 0 {
                let sbo = sweeper.binaries[i - 1].clone();
                if self.lrat {
                    let oid = self.unit_id(other);
                    self.lrat_chain.push(oid);
                    self.lrat_chain.push(sbo.id);
                }
                self.assign_unit(-lit);
            }

            self.lrat_chain.clear();

            if count == 2 {
                // Upstream post-3.1.0 deletes both binaries of the pair
                // here (previously the current binary was deleted on
                // every iteration).
                let sbo = sweeper.binaries[i - 1].clone();
                self.delete_sweep_binary(&sb);
                self.delete_sweep_binary(&sbo);
                if self.val(lit) == 0 && self.val(other) == 0 {
                    let idx = if lit.abs() < other.abs() {
                        other.abs()
                    } else {
                        lit.abs()
                    };
                    if !self.flags(idx).fixed() {
                        self.mark_substituted(idx);
                    }
                }
                count = 0;
            }
        }

        sweeper.binaries.clear();
    }

    /// Remove the given literal from its equivalence class
    /// ('sweep_remove' in 'legacy/src/sweep.cpp').
    pub fn sweep_remove(&mut self, sweeper: &mut Sweeper, lit: i32) {
        debug_assert_ne!(sweeper.repr(lit), lit);

        // Read `sweeper.partition` in place: it is replaced only by
        // the assignment at the end, after `new_partition` is built.
        let partition_len = sweeper.partition.len();

        // Find the literal in the partition.
        let mut p = 0usize;
        while p < partition_len && sweeper.partition[p] != lit {
            p += 1;
        }
        debug_assert!(p < partition_len);

        // Find the beginning of the class.
        let mut begin_class = p;
        while begin_class > 0 && sweeper.partition[begin_class - 1] != 0 {
            begin_class -= 1;
        }

        // Find the end of the class.
        let mut end_class = p;
        while end_class < partition_len && sweeper.partition[end_class] != 0 {
            end_class += 1;
        }

        let size = end_class - begin_class;
        crate::LOG!(
            "removing non-representative {} from equivalence class of size {}",
            lit,
            size
        );
        debug_assert!(size > 1);

        let mut new_partition: Vec<i32> = Vec::new();

        if size == 2 {
            // Completely squash the equivalence class, i.e., keep the
            // literals before the class and drop the class itself.
            new_partition.extend_from_slice(&sweeper.partition[..begin_class]);
            new_partition.extend_from_slice(&sweeper.partition[end_class + 1..]);
        } else {
            for i in 0..partition_len {
                if i == p {
                    continue;
                }
                let l = sweeper.partition[i];
                new_partition.push(l);
            }
        }

        sweeper.partition = new_partition;
    }

    /// Flip the equivalence class candidates in the sub-solver
    /// ('flip_partition_literals' in 'legacy/src/sweep.cpp').
    pub fn flip_partition_literals(&mut self, sweeper: &mut Sweeper) {
        let max_rounds = self.opts.sweepfliprounds as u32;
        if max_rounds == 0 {
            return;
        }
        debug_assert!(!sweeper.partition.is_empty());
        if unsafe { kit::kitten_status(self.citten()) } != 10 {
            return;
        }

        let mut round = 0u32;

        loop {
            round += 1;
            let mut flipped = 0u32;
            // The C++ version has a 'refine' flag which is never set.
            let refine = false;
            let mut limit_hit = false;

            // In-place compaction over a snapshot length: `dst <= src`
            // is an invariant, so the write index `q` never exceeds
            // the read index `p` (and the terminator write lands at
            // most on the already-read 0 at `end_src`). Reading
            // `partition[p]` before writing `partition[q]` therefore
            // reproduces the former clone's sequence exactly,
            // including classes squashed by the `size < 2` break.
            let partition_len = sweeper.partition.len();
            let mut dst = 0usize;
            let mut src = 0usize;

            while src < partition_len {
                // Find the end of the class.
                let mut end_src = src;
                while end_src < partition_len && sweeper.partition[end_src] != 0 {
                    end_src += 1;
                }
                let mut size = (end_src - src) as u32;
                debug_assert!(size > 1);

                let mut q = dst;

                for p in src..end_src {
                    let lit = sweeper.partition[p];
                    if limit_hit {
                        sweeper.partition[q] = lit;
                        q += 1;
                        continue;
                    } else if self.citten_ticks_limit_hit(sweeper, "partition flipping") {
                        sweeper.partition[q] = lit;
                        q += 1;
                        limit_hit = true;
                        continue;
                    } else if self.sweep_flip(lit) {
                        flipped += 1;
                        size -= 1;
                        if size < 2 {
                            break;
                        }
                    } else {
                        sweeper.partition[q] = lit;
                        q += 1;
                    }
                    self.stats.sweep_eq_flip += 1;
                }

                if size > 1 {
                    sweeper.partition[q] = 0;
                    q += 1;
                    dst = q;
                }

                src = end_src + 1;
            }

            self.stats.sweep_eq_flipped += flipped as i64;
            sweeper.partition.truncate(dst);

            if self.terminated_asynchronously() {
                break;
            }
            if self.citten_ticks_limit_hit(sweeper, "partition flipping") {
                break;
            }
            if refine {
                self.sweep_refine(sweeper);
            }

            if flipped == 0 || round >= max_rounds {
                break;
            }
        }
    }

    /// Try to find an equivalence between the two given literals
    /// ('sweep_equivalence_candidates' in 'legacy/src/sweep.cpp').
    pub fn sweep_equivalence_candidates(
        &mut self,
        sweeper: &mut Sweeper,
        lit: i32,
        other: i32,
    ) -> bool {
        let partition_len = sweeper.partition.len();
        debug_assert!(partition_len >= 3);
        debug_assert_eq!(sweeper.partition[partition_len - 3], lit);
        debug_assert_eq!(sweeper.partition[partition_len - 2], other);
        let third = if partition_len == 3 {
            0
        } else {
            sweeper.partition[partition_len - 4]
        };

        let mut res = unsafe { kit::kitten_status(self.citten()) };

        if res == 10 {
            self.stats.sweep_eq_flip += 1;
            if self.sweep_flip(lit) {
                self.stats.sweep_eq_flipped += 1;
                if third == 0 {
                    sweeper.partition.truncate(partition_len - 3);
                } else {
                    sweeper.partition[partition_len - 3] = other;
                    sweeper.partition[partition_len - 2] = 0;
                    sweeper.partition.truncate(partition_len - 1);
                }
                return false;
            }
            self.stats.sweep_eq_flip += 1;
            if self.sweep_flip(other) {
                self.stats.sweep_eq_flipped += 1;
                if third == 0 {
                    sweeper.partition.truncate(partition_len - 3);
                } else {
                    sweeper.partition[partition_len - 2] = 0;
                    sweeper.partition.truncate(partition_len - 1);
                }
                return false;
            }
        }

        // Frozen variables are not allowed to be eliminated.
        if lit.abs() > other.abs() && self.frozen(lit) {
            if third == 0 {
                sweeper.partition.truncate(partition_len - 3);
            } else {
                sweeper.partition[partition_len - 3] = other;
                sweeper.partition[partition_len - 2] = 0;
                sweeper.partition.truncate(partition_len - 1);
            }
            return false;
        } else if other.abs() > lit.abs() && self.frozen(other) {
            if third == 0 {
                sweeper.partition.truncate(partition_len - 3);
            } else {
                sweeper.partition[partition_len - 2] = 0;
                sweeper.partition.truncate(partition_len - 1);
            }
            return false;
        }

        let not_other = -other;
        let not_lit = -lit;

        unsafe { kit::kitten_assume_signed(self.citten(), not_lit) };
        unsafe { kit::kitten_assume_signed(self.citten(), other) };
        self.stats.sweep_eq_solved += 1;
        res = self.sweep_solve();
        if res == 10 {
            self.stats.sweep_eq_solved_sat += 1;
            self.sweep_refine(sweeper);
        } else if res == 0 {
            self.stats.sweep_eq_solved_to += 1;
        }
        if res != 20 {
            return false;
        }
        self.stats.sweep_eq_solved_unsat += 1;

        self.save_core(sweeper, 0);

        unsafe { kit::kitten_assume_signed(self.citten(), lit) };
        unsafe { kit::kitten_assume_signed(self.citten(), not_other) };
        res = self.sweep_solve();
        self.stats.sweep_eq_solved += 1;
        if res == 10 {
            self.stats.sweep_eq_solved_sat += 1;
            self.sweep_refine(sweeper);
        } else if res == 0 {
            self.stats.sweep_eq_solved_to += 1;
        }
        if res != 20 {
            sweeper.core[0].clear();
            return false;
        }
        self.stats.sweep_eq_solved_unsat += 1;

        self.save_core(sweeper, 1);

        if self.terminated_asynchronously() {
            sweeper.core[0].clear();
            sweeper.core[1].clear();
            return false;
        }

        self.add_core(sweeper, 0);
        self.add_core(sweeper, 1);

        if self.val(lit) == 0 && self.val(other) == 0 {
            debug_assert!(!sweeper.core[0].is_empty());
            debug_assert!(!sweeper.core[1].is_empty());

            self.stats.sweep_eq += 1;

            // Borrow the last core clauses instead of cloning them
            // (with their literal Vecs): `add_sweep_binary` only
            // reads `pc`, and the empty-core default is preserved.
            let default_pc = SweepProofClause::default();
            let pc0 = sweeper.core[0].last().unwrap_or(&default_pc);
            let pc1 = sweeper.core[1].last().unwrap_or(&default_pc);

            let (bin1, bin2) = if lit.abs() > other.abs() {
                let id1 = self.add_sweep_binary(pc0, lit, not_other);
                let id2 = self.add_sweep_binary(pc1, not_lit, other);
                (
                    SweepBinary {
                        lit,
                        other: not_other,
                        id: id1,
                    },
                    SweepBinary {
                        lit: not_lit,
                        other,
                        id: id2,
                    },
                )
            } else {
                let id1 = self.add_sweep_binary(pc0, not_other, lit);
                let id2 = self.add_sweep_binary(pc1, other, not_lit);
                (
                    SweepBinary {
                        lit: not_other,
                        other: lit,
                        id: id1,
                    },
                    SweepBinary {
                        lit: other,
                        other: not_lit,
                        id: id2,
                    },
                )
            };

            if bin1.id != 0 && bin2.id != 0 {
                sweeper.binaries.push(bin1);
                sweeper.binaries.push(bin2);
            }
        }

        let repr = if lit.abs() < other.abs() {
            sweeper.set_repr(other, lit);
            sweeper.set_repr(not_other, not_lit);
            self.sweep_remove(sweeper, other);
            lit
        } else {
            sweeper.set_repr(lit, other);
            sweeper.set_repr(not_lit, not_other);
            self.sweep_remove(sweeper, lit);
            other
        };

        self.clear_core(sweeper, 0);
        self.clear_core(sweeper, 1);

        let repr_idx = repr.abs();
        self.schedule_inner(sweeper, repr_idx);

        true
    }

    /// Sweep the environment of the given variable
    /// ('sweep_variable' in 'legacy/src/sweep.cpp').
    pub fn sweep_variable(&mut self, sweeper: &mut Sweeper, idx: i32) -> &'static str {
        debug_assert!(!self.unsat);

        if !self.active(idx) {
            return "inactive variable";
        }

        let start = idx;

        if sweeper.repr(start) != start {
            return "non-representative variable";
        }

        debug_assert!(sweeper.vars.is_empty());
        debug_assert!(sweeper.clauses.is_empty());
        debug_assert!(sweeper.backbone.is_empty());
        debug_assert!(sweeper.partition.is_empty());
        debug_assert_eq!(sweeper.encoded, 0);

        self.stats.sweep_variables += 1;

        debug_assert_eq!(self.val(start), 0);

        self.add_literal_to_environment(sweeper, 0, start);

        let mut limit_reached = false;
        let mut expand = 0usize;
        let mut next = 1usize;
        let mut success = false;
        let mut depth = 1u32;

        while !limit_reached {
            if sweeper.encoded >= sweeper.limit_clauses {
                limit_reached = true;
                break;
            }

            if expand == next {
                if depth >= sweeper.limit_depth {
                    break;
                }
                next = sweeper.vars.len();
                if expand == next {
                    // Completely copied all clauses.
                    break;
                }
                depth += 1;
            }

            let choices = next - expand;

            if self.opts.sweeprand != 0 && choices > 1 {
                let swaps = sweeper.random.pick_int(0, choices as i32 - 1) as usize;
                if swaps != 0 {
                    sweeper.vars.swap(expand, expand + swaps);
                }
            }

            let idx = sweeper.vars[expand];

            for sign in 0..2 {
                let lit = if sign != 0 { -idx } else { idx };

                let occs_size = self.occs(lit).len();
                sweeper.current_ticks +=
                    1 + self.cache_lines_of(occs_size, std::mem::size_of::<*mut Clause>()) as u64;

                // Snapshot-length index loop (`occs_size` above):
                // `sweep_clause` marks garbage / counts noccs / adds
                // to the sub-solver, but never pushes to `occs(lit)`.
                for oi in 0..occs_size {
                    let c = self.occs(lit)[oi];
                    sweeper.current_ticks += 1;
                    if !self.can_sweep_clause(c) {
                        continue;
                    }
                    self.sweep_clause(sweeper, depth, c);
                    if sweeper.vars.len() >= sweeper.limit_vars as usize {
                        limit_reached = true;
                        break;
                    }
                }

                if limit_reached {
                    break;
                }
            }

            expand += 1;
        }

        self.stats.sweep_depth += depth as i64;
        self.stats.sweep_clauses += sweeper.encoded as i64;
        self.stats.sweep_environment += sweeper.vars.len() as i64;
        crate::VERBOSE!(
            4,
            "sweeping variable {} environment of {} variables {} clauses depth {}",
            self.externalize(idx),
            sweeper.vars.len(),
            sweeper.encoded,
            depth
        );

        // The C++ version uses a 'goto DONE' here which we emulate with the
        // 'done' label below.
        let mut done = false;

        if sweeper.vars.len() != 1 {
            let res = self.sweep_solve();

            if res == 10 {
                self.init_backbone_and_partition(sweeper);

                // Determine the backbone of the environment.
                loop {
                    if sweeper.backbone.is_empty() {
                        break;
                    }
                    if self.unsat
                        || self.terminated_asynchronously()
                        || self.citten_ticks_limit_hit(sweeper, "backbone refinement")
                    {
                        limit_reached = true;
                        done = true;
                        break;
                    }
                    self.flip_backbone_literals(sweeper);
                    if self.terminated_asynchronously()
                        || self.citten_ticks_limit_hit(sweeper, "backbone refinement")
                    {
                        limit_reached = true;
                        done = true;
                        break;
                    }
                    if sweeper.backbone.is_empty() {
                        break;
                    }
                    let lit = sweeper.backbone.pop().unwrap();
                    if !self.active(lit) {
                        continue;
                    }
                    if self.sweep_bb_candidate(sweeper, lit) {
                        success = true;
                    }
                }

                // Determine the equivalences of the environment.
                if !done {
                    loop {
                        if sweeper.partition.is_empty() {
                            break;
                        }
                        if self.unsat
                            || self.terminated_asynchronously()
                            || self.citten_ticks_limit_hit(sweeper, "partition refinement")
                        {
                            limit_reached = true;
                            break;
                        }
                        self.flip_partition_literals(sweeper);
                        if self.terminated_asynchronously()
                            || self.citten_ticks_limit_hit(sweeper, "backbone refinement")
                        {
                            limit_reached = true;
                            break;
                        }
                        if sweeper.partition.is_empty() {
                            break;
                        }
                        if sweeper.partition.len() > 2 {
                            let len = sweeper.partition.len();
                            let lit = sweeper.partition[len - 3];
                            let other = sweeper.partition[len - 2];
                            if self.sweep_equivalence_candidates(sweeper, lit, other) {
                                success = true;
                            }
                        } else {
                            sweeper.partition.clear();
                        }
                    }
                }
            } else if res == 20 {
                self.sweep_empty_clause(sweeper);
            }
        }

        // DONE:
        self.clear_sweeper(sweeper);

        if !self.unsat {
            self.sweep_substitute_new_equivalences(sweeper);
        }

        if !self.unsat {
            self.sweep_dense_propagate(sweeper);
        }

        if success && limit_reached {
            return "successfully despite reaching limit";
        }
        if !success && !limit_reached {
            return "unsuccessfully without reaching limit";
        }
        if success && !limit_reached {
            return "successfully without reaching limit";
        }
        debug_assert!(!success && limit_reached);
        "unsuccessfully and reached limit"
    }

    /// Whether the given variable can be scheduled for sweeping
    /// ('scheduable_variable' in 'legacy/src/sweep.cpp').
    pub fn scheduable_variable(
        &mut self,
        sweeper: &mut Sweeper,
        idx: i32,
        occ: &mut usize,
    ) -> bool {
        let lit = idx;
        let pos = self.noccs_of(lit) as usize;
        if pos == 0 {
            return false;
        }
        let max_occurrences = sweeper.limit_clauses as usize;
        if pos > max_occurrences {
            return false;
        }
        let not_lit = -lit;
        let neg = self.noccs_of(not_lit) as usize;
        if neg == 0 {
            return false;
        }
        if neg > max_occurrences {
            return false;
        }
        *occ = pos + neg;
        true
    }

    /// Schedule all variables which have not been scheduled yet
    /// ('schedule_all_other_not_scheduled_yet' in 'legacy/src/sweep.cpp').
    pub fn schedule_all_other_not_scheduled_yet(&mut self, sweeper: &mut Sweeper) -> usize {
        if self.terminated_asynchronously() {
            return 0;
        }

        let mut fresh: Vec<(usize, i32)> = Vec::new();

        for idx in 1..=self.max_var {
            if !self.flags(idx).active() {
                continue;
            }
            if self.sweep_incomplete && !self.flags(idx).sweep {
                continue;
            }
            if self.scheduled_variable(sweeper, idx) {
                continue;
            }
            let mut occ = 0usize;
            if !self.scheduable_variable(sweeper, idx, &mut occ) {
                self.flags_mut(idx).sweep = false;
                continue;
            }
            fresh.push((occ, idx));
        }

        let size = fresh.len();

        // Sort by the number of occurrences and then by the variable index.
        fresh.sort_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)));

        for (_, idx) in fresh.iter() {
            self.schedule_outer(sweeper, *idx);
        }

        size
    }

    /// Reschedule the variables which could not be swept before
    /// ('reschedule_previously_remaining' in 'legacy/src/sweep.cpp').
    pub fn reschedule_previously_remaining(&mut self, sweeper: &mut Sweeper) -> usize {
        let mut rescheduled = 0usize;

        if self.terminated_asynchronously() {
            return rescheduled;
        }

        // Snapshot-length index loop: `schedule_inner` rewires the
        // sweeper's linked-list schedule, never `sweep_schedule`
        // (cleared after the loop, as before).
        let schedule_len = self.sweep_schedule.len();
        for si in 0..schedule_len {
            let idx = self.sweep_schedule[si];
            if !self.flags(idx).active() {
                continue;
            }
            if self.scheduled_variable(sweeper, idx) {
                continue;
            }
            let mut occ = 0usize;
            if !self.scheduable_variable(sweeper, idx, &mut occ) {
                self.flags_mut(idx).sweep = false;
                continue;
            }
            self.schedule_inner(sweeper, idx);
            rescheduled += 1;
        }

        self.sweep_schedule.clear();

        rescheduled
    }

    /// The number of variables which still need to be swept
    /// ('incomplete_variables' in 'legacy/src/sweep.cpp').
    pub fn incomplete_variables(&mut self) -> usize {
        let mut res = 0usize;
        for idx in 1..=self.max_var {
            if !self.flags(idx).active() {
                continue;
            }
            if self.flags(idx).sweep {
                res += 1;
            }
        }
        res
    }

    /// Mark all scheduled variables as incomplete ('mark_incomplete' in
    /// 'legacy/src/sweep.cpp').
    pub fn mark_incomplete(&mut self, sweeper: &mut Sweeper) {
        let mut marked = 0usize;
        let mut idx = sweeper.first;
        while idx != 0 {
            if !self.flags(idx).sweep {
                self.flags_mut(idx).sweep = true;
                marked += 1;
            }
            idx = sweeper.next[idx as usize];
        }
        self.sweep_incomplete = true;
        let _ = marked;
    }

    /// Schedule the variables to be swept ('schedule_sweeping' in
    /// 'legacy/src/sweep.cpp').
    pub fn schedule_sweeping(&mut self, sweeper: &mut Sweeper) -> usize {
        let rescheduled = self.reschedule_previously_remaining(sweeper);
        let fresh = self.schedule_all_other_not_scheduled_yet(sweeper);
        let scheduled = fresh + rescheduled;
        let incomplete = self.incomplete_variables();
        if incomplete != 0 {
            debug_assert!(self.sweep_incomplete);
        } else {
            if self.sweep_incomplete {
                self.stats.sweep_completed += 1;
            }
            self.mark_incomplete(sweeper);
        }
        scheduled
    }

    /// Remember the variables which could not be swept yet
    /// ('unschedule_sweeping' in 'legacy/src/sweep.cpp').
    pub fn unschedule_sweeping(&mut self, sweeper: &mut Sweeper, swept: u64, scheduled: usize) {
        debug_assert!(self.sweep_schedule.is_empty() || self.terminated_asynchronously());
        debug_assert!(self.sweep_incomplete);

        let mut idx = sweeper.first;
        while idx != 0 {
            if self.active(idx) {
                self.sweep_schedule.push(idx);
            }
            idx = sweeper.next[idx as usize];
        }

        let incomplete = self.incomplete_variables();
        if incomplete != 0 {
            crate::VERBOSE!(
                3,
                "need to sweep {} more variables for completion",
                incomplete
            );
        } else {
            crate::VERBOSE!(3, "no more variables needed to complete sweep");
            self.sweep_incomplete = false;
            self.stats.sweep_completed += 1;
        }

        let _ = scheduled;
        let _ = swept;
    }

    /// The effort limit for the next sweep round (the 'SET_EFFORT_LIMIT'
    /// macro in 'legacy/src/limit.hpp').
    fn sweep_effort_limit(&mut self) -> Option<i64> {
        let old_limit = self.stats.ticks_sweep;
        let ticks = self.stats.ticks_search_unstable + self.stats.ticks_search_stable;
        let last = self.last.sweep.ticks;
        let mut reference = ticks - last;
        if reference == 0 || self.stats.conflicts == 0 {
            reference = self.opts.preprocessinit as i64;
        }
        let effort = (self.opts.sweepeffort as f64) * 1e-3;
        let delta = (effort * reference as f64) as i64;
        let thresh = (self.opts.sweepthresh as i64) * (self.clauses.len() as i64);
        if self.opts.sweepcomplete == 0 && delta < thresh {
            crate::VERBOSE!(
                2,
                "delaying sweep with ticklimit {} and threshhold {}",
                delta,
                thresh
            );
            return None;
        }
        self.last.sweep.ticks = ticks;
        Some(old_limit + delta)
    }

    /// Run the sweeping phase ('sweep' in 'legacy/src/sweep.cpp').
    pub fn sweep(&mut self) -> bool {
        if self.opts.sweep == 0 {
            return false;
        }
        if self.unsat {
            return false;
        }
        if self.terminated_asynchronously() {
            return false;
        }
        if self.delaying_sweep.bumpreasons.delay() {
            self.last.sweep.ticks = self.stats.ticks_search_unstable + self.stats.ticks_search_stable;
            return false;
        }
        self.delaying_sweep.bumpreasons.bypass_delay();
        let tickslimit = match self.sweep_effort_limit() {
            Some(limit) => limit,
            None => return false,
        };
        self.delaying_sweep.bumpreasons.unbypass_delay();

        debug_assert_eq!(self.level, 0);

        self.stats.sweepings += 1;

        let mut equivalences = self.stats.sweep_eq;
        let mut units = self.stats.sweep_units;

        let mut sweeper = Sweeper::new(self.opts.seed as u64, self.stats.sweepings as u64);
        self.init_sweeper(&mut sweeper);

        if self.opts.sweepcomplete != 0 {
            sweeper.limit_ticks = i64::MAX as u64;
        } else {
            sweeper.limit_ticks = (tickslimit - self.stats.ticks_sweep) as u64;
        }
        self.sweep_set_citten_ticks_limit(&mut sweeper);

        let scheduled = self.schedule_sweeping(&mut sweeper);

        let mut swept = 0u64;
        let mut limit = 10u64;

        loop {
            if self.unsat {
                break;
            }
            if self.terminated_asynchronously() {
                break;
            }
            if self.citten_ticks_limit_hit(&mut sweeper, "sweeping loop") {
                break;
            }
            let idx = self.next_scheduled(&mut sweeper);
            if idx == 0 {
                break;
            }
            self.flags_mut(idx).sweep = false;
            let res = self.sweep_variable(&mut sweeper, idx);
            self.sweep_check_counts(0);
            crate::VERBOSE!(
                4,
                "swept[{}] external variable {} {}",
                swept,
                self.externalize(idx),
                res
            );
            let _ = res;
            swept += 1;
            if swept == limit {
                limit *= 10;
            }
        }

        crate::VERBOSE!(2, "swept {} variables", swept);

        equivalences = self.stats.sweep_eq - equivalences;
        units = self.stats.sweep_units - units;

        crate::PHASE!(
            "sweep",
            self.stats.sweepings,
            "found {} equivalences and {} units",
            equivalences,
            units
        );

        self.unschedule_sweeping(&mut sweeper, swept, scheduled);
        self.release_sweeper(&mut sweeper);

        if !self.unsat {
            self.propagated = 0;
            if !self.propagate() {
                self.learn_empty_clause();
            }
        }

        let eliminated = equivalences + units;
        self.report('=', if eliminated == 0 { 1 } else { 0 });
        if eliminated != 0 {
            self.new_binary_since_dedup = true;
        }

        if crate::util::relative(eliminated as f64, swept as f64) < 0.001 {
            self.delaying_sweep.bumpreasons.bump_delay();
        } else {
            self.delaying_sweep.bumpreasons.reduce_delay();
        }

        eliminated != 0
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::internal::Vals;
    use crate::flags::Flags;
    use crate::var::Var;

    /// Minimal 'Internal' setup which is sufficient for the sweeping rounds
    /// (no assignments, all variables active).
    fn new_internal(max_var: i32) -> Internal {
        let mut internal = Internal::default();
        let nvars = (max_var + 1) as usize;
        internal.max_var = max_var;
        internal.vals = Vals::new(nvars);
        internal.marks = vec![0i8; nvars];
        internal.ftab = vec![Flags::default(); nvars];
        internal.vtab = vec![Var::default(); nvars];
        internal.phases.saved = vec![-1i8; nvars];
        internal.phases.forced = vec![0i8; nvars];
        internal.phases.target = vec![0i8; nvars];
        internal.phases.best = vec![0i8; nvars];
        internal.phases.prev = vec![0i8; nvars];
        for f in internal.ftab.iter_mut() {
            f.status = Flags::ACTIVE;
        }
        internal.stats.vars_active = max_var as i64;
        internal.init_watches();
        internal.opts.quiet = 1;
        internal
    }

    fn add_clause(internal: &mut Internal, redundant: bool, literals: Vec<i32>) -> *mut Clause {
        internal.clause_id += 1;
        let id = internal.clause_id;
        let c = Clause::new_alloc(id, redundant, 0, &literals);
        let size = unsafe { ClauseRef::from_raw(c) }.size();
        internal.clauses.push(c);
        internal.stats.clauses_now_total += 1;
        internal.stats.clauses += 1;
        if redundant {
            internal.stats.clauses_now_red += 1;
            internal.stats.clauses_redundant += 1;
        } else {
            internal.stats.irredundant_literals += size as i64;
            internal.stats.clauses_now_irr += 1;
            internal.stats.clauses_irredundant += 1;
        }
        internal.watch_clause(c);
        c
    }

    /// Set up an 'Internal' together with an initialized 'Sweeper'.
    fn new_sweeper(internal: &mut Internal) -> Sweeper {
        let mut sweeper = Sweeper::new(internal.opts.seed as u64, 0);
        internal.init_sweeper(&mut sweeper);
        sweeper
    }

    #[test]
    fn test_sweeper_random_seed_depends_on_round() {
        let first = Sweeper::new(0, 1);
        let second = Sweeper::new(0, 2);
        assert_ne!(first.random.seed(), second.random.seed());
        // The same seed and round produce the same sequence.
        let third = Sweeper::new(0, 1);
        assert_eq!(first.random.seed(), third.random.seed());
    }

    #[test]
    fn test_init_sweeper_sets_up_representatives() {
        let mut internal = new_internal(3);
        let mut sweeper = new_sweeper(&mut internal);
        assert_eq!(sweeper.repr_base, 3);
        assert_eq!(sweeper.reprs.len(), 7);
        for lit in 1..=3 {
            assert_eq!(sweeper.repr(lit), lit);
            assert_eq!(sweeper.repr(-lit), -lit);
        }
        // The limits are derived from the options.
        assert_eq!(sweeper.limit_clauses, internal.opts.sweepclauses as u32);
        assert_eq!(sweeper.limit_vars, internal.opts.sweepvars as u32);
        assert_eq!(sweeper.limit_depth, internal.opts.sweepdepth as u32);
        internal.release_sweeper(&mut sweeper);
    }

    #[test]
    fn test_sweep_repr_finds_representative() {
        let mut internal = new_internal(3);
        let mut sweeper = new_sweeper(&mut internal);

        // Every literal is its own representative initially.
        for lit in 1..=3 {
            assert_eq!(internal.sweep_repr(&mut sweeper, lit), lit);
            assert_eq!(internal.sweep_repr(&mut sweeper, -lit), -lit);
        }

        // Merge '2' into '1'.
        sweeper.set_repr(2, 1);
        sweeper.set_repr(-2, -1);
        assert_eq!(internal.sweep_repr(&mut sweeper, 2), 1);
        assert_eq!(internal.sweep_repr(&mut sweeper, -2), -1);
        // The other literals are unaffected.
        assert_eq!(internal.sweep_repr(&mut sweeper, 3), 3);

        // Chained merges are resolved to the final representative.
        sweeper.set_repr(3, 2);
        sweeper.set_repr(-3, -2);
        assert_eq!(internal.sweep_repr(&mut sweeper, 3), 1);
        assert_eq!(internal.sweep_repr(&mut sweeper, -3), -1);

        internal.release_sweeper(&mut sweeper);
    }

    #[test]
    fn test_add_literal_to_environment() {
        let mut internal = new_internal(3);
        let mut sweeper = new_sweeper(&mut internal);

        internal.add_literal_to_environment(&mut sweeper, 0, 1);
        assert_eq!(sweeper.vars, vec![1]);
        assert_eq!(sweeper.depths[1], 1);

        // Adding the same variable again does not add it twice.
        internal.add_literal_to_environment(&mut sweeper, 0, 1);
        assert_eq!(sweeper.vars, vec![1]);

        // The negative literal of the same variable is ignored as well.
        internal.add_literal_to_environment(&mut sweeper, 0, -1);
        assert_eq!(sweeper.vars, vec![1]);

        // A different variable is added with the incremented depth.
        internal.add_literal_to_environment(&mut sweeper, 1, 2);
        assert_eq!(sweeper.vars, vec![1, 2]);
        assert_eq!(sweeper.depths[2], 2);

        internal.release_sweeper(&mut sweeper);
    }

    #[test]
    fn test_scheduling_is_a_deque() {
        let mut internal = new_internal(3);
        let mut sweeper = new_sweeper(&mut internal);

        // Variables are scheduled at the front.
        internal.schedule_outer(&mut sweeper, 1);
        internal.schedule_outer(&mut sweeper, 2);
        assert_eq!(sweeper.first, 2);
        assert_eq!(sweeper.last, 1);
        assert!(internal.scheduled_variable(&mut sweeper, 1));
        assert!(internal.scheduled_variable(&mut sweeper, 2));
        assert!(!internal.scheduled_variable(&mut sweeper, 3));

        // Variables are taken from the back.
        assert_eq!(internal.next_scheduled(&mut sweeper), 1);
        assert_eq!(internal.next_scheduled(&mut sweeper), 2);
        assert_eq!(internal.next_scheduled(&mut sweeper), 0);
        assert_eq!(sweeper.first, 0);
        assert_eq!(sweeper.last, 0);

        internal.release_sweeper(&mut sweeper);
    }

    #[test]
    fn test_schedule_inner_moves_variable_to_the_back() {
        let mut internal = new_internal(3);
        let mut sweeper = new_sweeper(&mut internal);

        internal.schedule_outer(&mut sweeper, 1);
        internal.schedule_outer(&mut sweeper, 2);
        internal.schedule_outer(&mut sweeper, 3);
        // The order is '3', '2', '1'.
        assert_eq!(sweeper.first, 3);
        assert_eq!(sweeper.last, 1);

        // Move '3' (the first) to the back.
        internal.schedule_inner(&mut sweeper, 3);
        assert_eq!(sweeper.first, 2);
        assert_eq!(sweeper.last, 3);
        assert_eq!(internal.next_scheduled(&mut sweeper), 3);
        assert_eq!(internal.next_scheduled(&mut sweeper), 1);
        assert_eq!(internal.next_scheduled(&mut sweeper), 2);
        assert_eq!(internal.next_scheduled(&mut sweeper), 0);

        internal.release_sweeper(&mut sweeper);
    }

    #[test]
    fn test_sweep_remove_squashes_equivalence_class() {
        let mut internal = new_internal(3);
        let mut sweeper = new_sweeper(&mut internal);

        // The partition consists of two classes of size two, the literals
        // are terminated by a zero.
        sweeper.partition = vec![1, 2, 0, 3, -3, 0];
        // '2' is not its own representative anymore.
        sweeper.set_repr(2, 1);
        sweeper.set_repr(-2, -1);

        // Removing '2' squashes the whole class.
        internal.sweep_remove(&mut sweeper, 2);
        assert_eq!(sweeper.partition, vec![3, -3, 0]);

        internal.release_sweeper(&mut sweeper);
    }

    #[test]
    fn test_sweep_remove_keeps_other_classes() {
        let mut internal = new_internal(3);
        let mut sweeper = new_sweeper(&mut internal);

        // A class of size three is only reduced by the removed literal.
        sweeper.partition = vec![1, 2, 3, 0];
        sweeper.set_repr(2, 1);
        sweeper.set_repr(-2, -1);

        internal.sweep_remove(&mut sweeper, 2);
        assert_eq!(sweeper.partition, vec![1, 3, 0]);

        internal.release_sweeper(&mut sweeper);
    }

    #[test]
    fn test_can_sweep_clause() {
        let mut internal = new_internal(3);
        let c = add_clause(&mut internal, false, vec![1, 2, 3]);
        let binary = add_clause(&mut internal, true, vec![1, 2]);
        let ternary = add_clause(&mut internal, true, vec![1, 2, 3]);
        let garbage = add_clause(&mut internal, false, vec![1, 2]);
        unsafe { (*garbage).set_garbage(true) };

        // Irredundant clauses can always be swept.
        assert!(internal.can_sweep_clause(c));
        // Redundant clauses only if they are binary.
        assert!(internal.can_sweep_clause(binary));
        assert!(!internal.can_sweep_clause(ternary));
        // Garbage clauses are never swept.
        assert!(!internal.can_sweep_clause(garbage));

        unsafe {
            crate::clause::Clause::free_alloc(c);
            crate::clause::Clause::free_alloc(binary);
            crate::clause::Clause::free_alloc(ternary);
            crate::clause::Clause::free_alloc(garbage);
        }
    }

    #[test]
    fn test_sweep_update_noccs() {
        let mut internal = new_internal(3);
        internal.init_noccs();
        let c = add_clause(&mut internal, false, vec![1, 2, 3]);
        *internal.noccs(1) += 1;
        *internal.noccs(2) += 1;
        *internal.noccs(3) += 1;
        internal.sweep_update_noccs(c);
        assert_eq!(internal.noccs_of(1), 0);
        assert_eq!(internal.noccs_of(2), 0);
        assert_eq!(internal.noccs_of(3), 0);

        // Redundant binary clauses can be swept and do contribute to the
        // counters (upstream post-3.1.0 'can_sweep_clause' semantics).
        let r = add_clause(&mut internal, true, vec![1, 2]);
        *internal.noccs(1) += 1;
        *internal.noccs(2) += 1;
        internal.sweep_update_noccs(r);
        assert_eq!(internal.noccs_of(1), 0);
        assert_eq!(internal.noccs_of(2), 0);

        // Redundant non-binary clauses cannot be swept: no decrement.
        let t = add_clause(&mut internal, true, vec![1, 2, 3]);
        *internal.noccs(1) += 1;
        *internal.noccs(2) += 1;
        *internal.noccs(3) += 1;
        internal.sweep_update_noccs(t);
        assert_eq!(internal.noccs_of(1), 1);
        assert_eq!(internal.noccs_of(2), 1);
        assert_eq!(internal.noccs_of(3), 1);

        // Garbage clauses cannot be swept either: no decrement.
        let g = add_clause(&mut internal, false, vec![1, 2]);
        unsafe { (*g).set_garbage(true) };
        internal.sweep_update_noccs(g);
        assert_eq!(internal.noccs_of(1), 1);
        assert_eq!(internal.noccs_of(2), 1);
        internal.reset_noccs();

        unsafe {
            crate::clause::Clause::free_alloc(c);
            crate::clause::Clause::free_alloc(r);
            crate::clause::Clause::free_alloc(t);
            crate::clause::Clause::free_alloc(g);
        }
    }

    #[test]
    fn test_sweep_check_counts_passes_in_dense_mode() {
        let mut internal = new_internal(3);
        let c = add_clause(&mut internal, false, vec![1, 2, 3]);
        let mut sweeper = new_sweeper(&mut internal);

        // Counts built by dense mode agree with the occurrence lists.
        internal.sweep_check_counts(0);
        internal.sweep_check_counts(1);

        internal.release_sweeper(&mut sweeper);
        unsafe {
            crate::clause::Clause::free_alloc(c);
        }
    }

    #[test]
    #[should_panic]
    fn test_sweep_check_counts_detects_mismatch() {
        let mut internal = new_internal(3);
        let c = add_clause(&mut internal, false, vec![1, 2, 3]);
        let mut sweeper = new_sweeper(&mut internal);

        *internal.noccs(1) += 1;
        // Skipping literal '1' (and '-1') hides the mismatch...
        internal.sweep_check_counts(1);
        // ...but checking all literals detects it.
        internal.sweep_check_counts(0);

        internal.release_sweeper(&mut sweeper);
        unsafe {
            crate::clause::Clause::free_alloc(c);
        }
    }

    #[test]
    fn test_sweep_dense_and_sparse_mode() {
        let mut internal = new_internal(3);
        let c = add_clause(&mut internal, false, vec![1, 2, 3]);
        let mut sweeper = new_sweeper(&mut internal);

        // The dense mode builds the full occurrence list.
        assert_eq!(internal.occs(1).len(), 1);
        assert_eq!(internal.occs(2).len(), 1);
        assert_eq!(internal.occs(3).len(), 1);
        assert_eq!(internal.occs(-1).len(), 0);
        // And counts the occurrences of the irredundant clauses.
        assert_eq!(internal.noccs_of(1), 1);
        assert_eq!(internal.noccs_of(2), 1);
        assert_eq!(internal.noccs_of(3), 1);

        // The sparse mode restores the two watch scheme and deallocates the
        // full occurrence lists again ('release_sweeper' switches back).
        internal.release_sweeper(&mut sweeper);
        assert!(internal.otab.is_empty());
        assert!(internal.ntab.is_empty());

        unsafe {
            crate::clause::Clause::free_alloc(c);
        }
    }

    #[test]
    fn test_scheduable_variable() {
        let mut internal = new_internal(3);
        internal.init_noccs();
        let mut sweeper = Sweeper::new(0, 0);
        sweeper.limit_clauses = 10;

        // A variable without occurrences cannot be scheduled.
        let mut occ = 0usize;
        assert!(!internal.scheduable_variable(&mut sweeper, 1, &mut occ));

        *internal.noccs(1) += 1;
        *internal.noccs(-1) += 1;
        assert!(internal.scheduable_variable(&mut sweeper, 1, &mut occ));
        assert_eq!(occ, 2);

        // Too many occurrences prevent scheduling as well.
        *internal.noccs(2) += 100;
        assert!(!internal.scheduable_variable(&mut sweeper, 2, &mut occ));

        internal.reset_noccs();
    }

    #[test]
    fn test_sweep_finds_equivalence() {
        let mut internal = new_internal(3);
        // '1' is equivalent to '2' and '3' is equivalent to '-1'.
        add_clause(&mut internal, false, vec![1, -2]);
        add_clause(&mut internal, false, vec![-1, 2]);
        add_clause(&mut internal, false, vec![1, 3]);
        add_clause(&mut internal, false, vec![-1, -3]);

        let result = internal.sweep();

        // The sweeping phase found the two equivalences of the formula and
        // substituted the non-representative variables.
        assert!(!internal.unsat);
        assert!(result);
        assert_eq!(internal.stats.sweep_eq, 2);
        assert_eq!(internal.stats.sweep_units, 0);
        assert_eq!(internal.stats.sweep_variables, 2);

        // The variable with the smaller absolute value is kept as the
        // representative of the equivalence class.
        assert!(internal.flags(1).active());
        assert!(internal.flags(2).substituted());
        assert!(internal.flags(3).substituted());
    }

    #[test]
    fn test_incomplete_variables_and_mark_incomplete() {
        let mut internal = new_internal(3);
        let mut sweeper = new_sweeper(&mut internal);

        internal.schedule_outer(&mut sweeper, 1);
        internal.schedule_outer(&mut sweeper, 2);

        assert_eq!(internal.incomplete_variables(), 0);
        internal.mark_incomplete(&mut sweeper);
        assert!(internal.sweep_incomplete);
        assert_eq!(internal.incomplete_variables(), 2);
        assert!(internal.flags(1).sweep);
        assert!(internal.flags(2).sweep);
        assert!(!internal.flags(3).sweep);

        internal.release_sweeper(&mut sweeper);
    }
}
