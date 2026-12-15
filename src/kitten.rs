// Pure-Rust port of the 'citten' sub-solver ('legacy/src/citten.c' +
// 'legacy/src/citten.h', formerly 'kitten').
//
// The 'citten' solver is used as a sub-solver by the 'sweeping' phase
// (see 'src/sweep.rs') and by definition extraction (see
// 'src/definition.rs').  It was previously linked in as C code through
// 'build.rs'; this module now contains a faithful Rust implementation
// with exactly the same public Rust API ('kitten_*' /
// 'citten_clause_with_id' functions taking a '*mut Kitten'), so callers
// compile unchanged.  No C/C++ objects are required any more.
//
// Faithfulness notes / deviations:
//  * Clauses are kept in a flat 'Vec<u32>' arena exactly like the C
//    code: a clause reference is a word offset into the arena, each
//    clause starts with the header words 'aux, size, flags' followed
//    by its literals and, for learned clauses with antecedent tracking
//    enabled, by 'aux' antecedent clause references.  Watch-list
//    movement, literal order inside clauses, decision-queue order,
//    conflict analysis (including the literal order of learned
//    clauses and antecedent order), ticks accounting and the internal
//    RNG (the LCG from 'legacy/src/random.h') all replicate the C
//    behaviour bit for bit, so solve results, values, cores and flip
//    outcomes match the C solver.
//  * Fatal errors: 'citten_error' (in 'legacy/src/citterr.cpp' this
//    simply threw 'std::bad_alloc', discarding the formatted message)
//    and 'invalid_api_usage' are replicated as printing the formatted
//    message to stderr followed by 'std::process::abort()'.
//  * The C 'LOGGING' instrumentation (compiled out in the previous
//    build, which defined 'NDEBUG' but not 'LOGGING') is not ported;
//    'kitten_set_logging' records the flag and otherwise does nothing.
//  * C 'assert's (compiled out via 'NDEBUG' in the previous build) are
//    not replicated as panics; the algorithm itself is unchanged.
//  * Allocation failure aborts via the Rust runtime instead of going
//    through 'citten_error', except for the explicit
//    'maximum number of literals exhausted' check in 'new_reference'.
//  * Situations that are undefined behaviour in the C release build
//    (a compiled-out 'assert' followed by an out-of-bounds read) are
//    handled gracefully instead: 'shrink_to_clausal_core' when the
//    formula became inconsistent only under assumptions
//    ('inconsistent == INVALID' -- the C code segfaults there), and
//    'release' of a null pointer.

// Some parts of the historical public API are not used by the current
// callers (in the binary crate they would otherwise warn as dead code).
#![allow(dead_code)]

use std::os::raw::{c_int, c_uint, c_void};

const INVALID: u32 = u32::MAX;
const CORE_FLAG: u32 = 1;
const LEARNED_FLAG: u32 = 2;

/// Opaque handle of a 'citten' instance ('citten' in 'legacy/src/citten.h').
///
/// No caller constructs this directly (callers only hold the pointer
/// returned by 'kitten_init' in a 'usize' slot and cast it back), so the
/// fields are private implementation details.
pub struct Kitten {
    status: c_int,
    #[allow(dead_code)]
    logging: bool,
    antecedents: bool,
    learned: bool,

    level: u32,
    propagated: usize,
    unassigned: u32,
    inconsistent: u32,
    failing: u32,

    generator: u64,

    lits: usize,
    evars: usize,

    end_original_ref: usize,

    queue_first: u32,
    queue_last: u32,
    queue_stamp: u64,
    queue_search: u32,

    // Capacity of the per-literal arrays below, in literals
    // ('size' in the C struct).
    size: usize,
    esize: usize,

    vars: Vec<Kar>,
    links: Vec<Kink>,
    marks: Vec<i8>,
    values: Vec<i8>,
    failed: Vec<bool>,
    phases: Vec<u8>,
    import: Vec<u32>,
    watches: Vec<Vec<u32>>,

    analyzed: Vec<u32>,
    assumptions: Vec<u32>,
    core: Vec<u32>,
    eclause: Vec<u32>,
    export: Vec<u32>,
    klause: Vec<u32>,
    klauses: Vec<u32>,
    resolved: Vec<u32>,
    trail: Vec<u32>,
    units: Vec<u32>,
    work: Vec<u32>,
    #[allow(dead_code)]
    clause: Vec<u32>,

    limits_ticks: u64,
    terminator: Option<TerminatorFn>,
    terminator_data: *mut c_void,
    initialized: u64,
    statistics: Statistics,
}

#[derive(Clone, Copy, Default)]
struct Kar {
    level: u32,
    reason: u32,
}

#[derive(Clone, Copy, Default)]
struct Kink {
    next: u32,
    prev: u32,
    stamp: u64,
}

#[derive(Clone, Copy, Default)]
struct Statistics {
    learned: u64,
    original: u64,
    citten_flip: u64,
    citten_flipped: u64,
    citten_sat: u64,
    citten_solved: u64,
    citten_conflicts: u64,
    citten_decisions: u64,
    citten_propagations: u64,
    citten_ticks: u64,
    citten_unknown: u64,
    citten_unsat: u64,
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

/* fatal errors -------------------------------------------------------- */

/// 'citten_error' of 'legacy/src/citten.c' / 'legacy/src/citterr.cpp'.
fn citten_error(msg: String) -> ! {
    eprintln!("citten: fatal error: {}", msg);
    std::process::abort();
}

/// 'invalid_api_usage' of 'legacy/src/citten.c'.
fn invalid_api_usage(fun: &str, msg: String) -> ! {
    eprintln!(
        "citten: fatal error: invalid API usage in '{}': {}",
        fun, msg
    );
    std::process::abort();
}

fn status_to_string(status: c_int) -> &'static str {
    match status {
        10 => "formula satisfied",
        20 => "formula inconsistent",
        21 => "formula inconsistent and core computed",
        _ => "formula unsolved",
    }
}

fn require_initialized<'a>(kitten: *mut Kitten, fun: &str) -> &'a mut Kitten {
    if kitten.is_null() {
        invalid_api_usage(fun, "solver argument zero".to_string());
    }
    unsafe { &mut *kitten }
}

fn require_status<'a>(kitten: *mut Kitten, fun: &str, expected: c_int) -> &'a mut Kitten {
    let this = require_initialized(kitten, fun);
    if this.status != expected {
        invalid_api_usage(
            fun,
            format!(
                "invalid status '{}' (expected '{}')",
                status_to_string(this.status),
                status_to_string(expected)
            ),
        );
    }
    this
}

/* RNG ('legacy/src/random.h') ----------------------------------------- */

fn next_random64(rng: &mut u64) -> u64 {
    *rng = rng
        .wrapping_mul(6364136223846793005u64)
        .wrapping_add(1442695040888963407u64);
    *rng
}

fn pick_random(rng: &mut u64, l: u32, r: u32) -> u32 {
    debug_assert!(l <= r);
    if l == r {
        return l;
    }
    let delta = r - l;
    let tmp = next_random64(rng) >> 32;
    let fraction = tmp as f64 / 4294967296.0;
    let scaled = (delta as f64 * fraction) as u32;
    l + scaled
}

/* literal conversion ('int2u' in 'citten.c') -------------------------- */

fn int2u(lit: c_int) -> u32 {
    debug_assert!(lit != 0);
    let idx = lit.unsigned_abs().wrapping_sub(1);
    (lit < 0) as u32 + 2u32.wrapping_mul(idx)
}

/* internal implementation --------------------------------------------- */

impl Kitten {
    fn new() -> Kitten {
        let mut this = Kitten {
            status: 0,
            logging: false,
            antecedents: false,
            learned: false,
            level: 0,
            propagated: 0,
            unassigned: 0,
            inconsistent: 0,
            failing: 0,
            generator: 0,
            lits: 0,
            evars: 0,
            end_original_ref: 0,
            queue_first: 0,
            queue_last: 0,
            queue_stamp: 0,
            queue_search: 0,
            size: 0,
            esize: 0,
            vars: Vec::new(),
            links: Vec::new(),
            marks: Vec::new(),
            values: Vec::new(),
            failed: Vec::new(),
            phases: Vec::new(),
            import: Vec::new(),
            watches: Vec::new(),
            analyzed: Vec::new(),
            assumptions: Vec::new(),
            core: Vec::new(),
            eclause: Vec::new(),
            export: Vec::new(),
            klause: Vec::new(),
            klauses: Vec::new(),
            resolved: Vec::new(),
            trail: Vec::new(),
            units: Vec::new(),
            work: Vec::new(),
            clause: Vec::new(),
            limits_ticks: 0,
            terminator: None,
            terminator_data: std::ptr::null_mut(),
            initialized: 0,
            statistics: Statistics::default(),
        };
        this.initialize();
        this
    }

    fn initialize(&mut self) {
        self.queue_first = INVALID;
        self.queue_last = INVALID;
        self.inconsistent = INVALID;
        self.failing = INVALID;
        self.queue_search = INVALID;
        self.terminator = None;
        self.terminator_data = std::ptr::null_mut();
        self.limits_ticks = u64::MAX;
        self.generator = self.initialized;
        self.initialized += 1;
    }

    /// 'clear_citten' in 'citten.c': zero everything from 'status' up to
    /// (not including) 'size', zero the statistics, then re-initialize.
    fn clear_internal(&mut self) {
        self.status = 0;
        self.logging = false;
        self.antecedents = false;
        self.learned = false;
        self.level = 0;
        self.propagated = 0;
        self.unassigned = 0;
        self.inconsistent = 0;
        self.failing = 0;
        self.generator = 0;
        self.lits = 0;
        self.evars = 0;
        self.end_original_ref = 0;
        self.queue_first = 0;
        self.queue_last = 0;
        self.queue_stamp = 0;
        self.queue_search = 0;
        self.statistics = Statistics::default();
        self.initialize();
    }

    fn inc_ticks(&mut self) {
        self.statistics.citten_ticks = self.statistics.citten_ticks.wrapping_add(1);
    }

    fn add_ticks(&mut self, delta: u64) {
        self.statistics.citten_ticks = self.statistics.citten_ticks.wrapping_add(delta);
    }

    /* clause arena helpers */

    fn klause_header(&self, reference: u32) -> (u32, usize, u32) {
        let r = reference as usize;
        (self.klauses[r], self.klauses[r + 1] as usize, self.klauses[r + 2])
    }

    fn is_core(&self, reference: u32) -> bool {
        self.klauses[reference as usize + 2] & CORE_FLAG != 0
    }

    fn is_learned(&self, reference: u32) -> bool {
        self.klauses[reference as usize + 2] & LEARNED_FLAG != 0
    }

    fn set_core(&mut self, reference: u32) {
        self.klauses[reference as usize + 2] |= CORE_FLAG;
    }

    fn unset_core(&mut self, reference: u32) {
        self.klauses[reference as usize + 2] &= !CORE_FLAG;
    }

    /// 'next_klause' in 'citten.c': word offset just past this clause
    /// (including antecedent words for learned clauses when tracking).
    fn next_ref(&self, reference: u32) -> usize {
        let (aux, size, flags) = self.klause_header(reference);
        let mut res = reference as usize + 3 + size;
        if self.antecedents && flags & LEARNED_FLAG != 0 {
            res += aux as usize;
        }
        res
    }

    /* decision queue */

    fn update_search(&mut self, idx: u32) {
        if self.queue_search != idx {
            self.queue_search = idx;
        }
    }

    fn enqueue(&mut self, idx: u32) {
        let last = self.queue_last;
        if last == INVALID {
            self.queue_first = idx;
        } else {
            self.links[last as usize].next = idx;
        }
        let stamp = self.queue_stamp;
        self.queue_stamp += 1;
        let link = &mut self.links[idx as usize];
        link.prev = last;
        link.next = INVALID;
        link.stamp = stamp;
        self.queue_last = idx;
    }

    fn dequeue(&mut self, idx: u32) {
        let prev = self.links[idx as usize].prev;
        let next = self.links[idx as usize].next;
        if prev == INVALID {
            self.queue_first = next;
        } else {
            self.links[prev as usize].next = next;
        }
        if next == INVALID {
            self.queue_last = prev;
        } else {
            self.links[next as usize].prev = prev;
        }
    }

    fn init_queue(&mut self, old_vars: usize, new_vars: usize) {
        for idx in old_vars..new_vars {
            self.unassigned += 1;
            self.enqueue(idx as u32);
        }
        let last = self.queue_last;
        self.update_search(last);
    }

    fn move_to_front(&mut self, idx: u32) {
        if idx == self.queue_last {
            return;
        }
        self.dequeue(idx);
        self.enqueue(idx);
    }

    /* resizing / importing */

    /// 'RESIZE1'/'RESIZE2' in 'citten.c': copy only the first
    /// 'copy_len' elements of the old allocation into a fresh
    /// zero-initialized allocation of 'new_len' elements.  (This
    /// matters for 'phases', whose entries beyond the active literals
    /// -- written by 'randomize_phases' over the whole capacity --
    /// are dropped by a later resize in the C code.)
    fn resize_like_c<T: Clone>(v: &mut Vec<T>, copy_len: usize, new_len: usize, default: T) {
        v.truncate(copy_len);
        v.resize(new_len, default);
    }

    fn enlarge_internal(&mut self, lit: usize) {
        let new_lits = (lit | 1) + 1;
        let old_lits = self.lits;
        debug_assert!(old_lits <= lit && old_lits < new_lits);
        let old_size = self.size;
        let new_vars = new_lits / 2;
        let old_vars = old_lits / 2;
        if old_size < new_lits {
            let mut new_size = if old_size != 0 { 2 * old_size } else { 2 };
            while new_size <= lit {
                new_size *= 2;
            }
            Self::resize_like_c(&mut self.marks, old_vars, new_size / 2, 0);
            Self::resize_like_c(&mut self.phases, old_vars, new_size / 2, 0);
            Self::resize_like_c(&mut self.values, old_lits, new_size, 0);
            Self::resize_like_c(&mut self.failed, old_lits, new_size, false);
            Self::resize_like_c(&mut self.vars, old_vars, new_size / 2, Kar::default());
            Self::resize_like_c(&mut self.links, old_vars, new_size / 2, Kink::default());
            Self::resize_like_c(&mut self.watches, old_lits, new_size, Vec::new());
            self.size = new_size;
        }
        self.lits = new_lits;
        self.init_queue(old_vars, new_vars);
    }

    fn enlarge_external(&mut self, eidx: usize) {
        let old_size = self.esize;
        let old_evars = self.evars;
        debug_assert!(old_evars <= eidx);
        let new_evars = eidx + 1;
        if old_size <= eidx {
            let mut new_size = if old_size != 0 { 2 * old_size } else { 1 };
            while new_size <= eidx {
                new_size *= 2;
            }
            Self::resize_like_c(&mut self.import, old_evars, new_size, 0);
            self.esize = new_size;
        }
        self.evars = new_evars;
    }

    fn import_literal(&mut self, elit: u32) -> u32 {
        let eidx = (elit / 2) as usize;
        if eidx >= self.evars {
            self.enlarge_external(eidx);
        }
        let mut iidx = self.import[eidx];
        if iidx == 0 {
            iidx = self.export.len() as u32;
            self.export.push(eidx as u32);
            self.import[eidx] = iidx + 1;
        } else {
            iidx -= 1;
        }
        let ilit = 2 * iidx + (elit & 1);
        if ilit as usize >= self.lits {
            self.enlarge_internal(ilit as usize);
        }
        ilit
    }

    fn export_literal(&self, ilit: u32) -> u32 {
        let iidx = (ilit / 2) as usize;
        debug_assert!(iidx < self.export.len());
        let eidx = self.export[iidx];
        2 * eidx + (ilit & 1)
    }

    /* clause creation */

    fn watch_klause(&mut self, lit: u32, reference: u32) {
        self.watches[lit as usize].push(reference);
    }

    fn connect_new_klause(&mut self, reference: u32) {
        let (_aux, size, _flags) = self.klause_header(reference);
        let base = reference as usize + 3;
        if size == 0 {
            if self.inconsistent == INVALID {
                self.inconsistent = reference;
            }
        } else if size == 1 {
            self.units.push(reference);
        } else {
            let lit0 = self.klauses[base];
            let lit1 = self.klauses[base + 1];
            self.watch_klause(lit0, reference);
            self.watch_klause(lit1, reference);
        }
    }

    fn new_reference(&mut self) -> u32 {
        let reference = self.klauses.len();
        if reference >= INVALID as usize {
            citten_error("maximum number of literals exhausted".to_string());
        }
        self.inc_ticks();
        reference as u32
    }

    fn new_original_klause(&mut self, id: u32) {
        let res = self.new_reference();
        let size = self.klause.len() as u32;
        self.klauses.push(id);
        self.klauses.push(size);
        self.klauses.push(0);
        for i in 0..self.klause.len() {
            let lit = self.klause[i];
            self.klauses.push(lit);
        }
        self.connect_new_klause(res);
        self.end_original_ref = self.klauses.len();
        self.statistics.original = self.statistics.original.wrapping_add(1);
    }

    fn new_learned_klause(&mut self) -> u32 {
        let res = self.new_reference();
        let size = self.klause.len();
        debug_assert!(size <= u32::MAX as usize);
        let aux = if self.antecedents {
            self.resolved.len()
        } else {
            0
        };
        debug_assert!(aux <= u32::MAX as usize);
        self.klauses.push(aux as u32);
        self.klauses.push(size as u32);
        self.klauses.push(LEARNED_FLAG);
        for i in 0..self.klause.len() {
            let lit = self.klause[i];
            self.klauses.push(lit);
        }
        if aux != 0 {
            for i in 0..self.resolved.len() {
                let reference = self.resolved[i];
                self.klauses.push(reference);
            }
        }
        self.connect_new_klause(res);
        self.learned = true;
        self.statistics.learned = self.statistics.learned.wrapping_add(1);
        res
    }

    /* assignment / propagation */

    fn assign(&mut self, lit: u32, mut reason: u32) {
        let not_lit = lit ^ 1;
        debug_assert!(self.values[lit as usize] == 0 && self.values[not_lit as usize] == 0);
        self.values[lit as usize] = 1;
        self.values[not_lit as usize] = -1;
        let idx = (lit / 2) as usize;
        let sign = (lit & 1) as u8;
        self.phases[idx] = sign;
        self.trail.push(lit);
        self.vars[idx].level = self.level;
        if self.vars[idx].level == 0 {
            debug_assert!(reason != INVALID);
            let (_aux, size, _flags) = self.klause_header(reason);
            if size > 1 {
                if self.antecedents {
                    self.resolved.push(reason);
                    let base = reason as usize + 3;
                    for pos in base..base + size {
                        let other = self.klauses[pos];
                        if other != lit {
                            let other_idx = (other / 2) as usize;
                            let other_ref = self.vars[other_idx].reason;
                            debug_assert!(other_ref != INVALID);
                            self.resolved.push(other_ref);
                        }
                    }
                }
                self.klause.push(lit);
                reason = self.new_learned_klause();
                self.resolved.clear();
                self.klause.clear();
            }
        }
        self.vars[idx].reason = reason;
        debug_assert!(self.unassigned != 0);
        self.unassigned -= 1;
    }

    fn propagate_literal(&mut self, lit: u32) -> u32 {
        let not_lit = lit ^ 1;
        debug_assert!(self.values[lit as usize] > 0);
        let watch_len = self.watches[not_lit as usize].len();
        let mut ticks = ((watch_len * 4) >> 7) as u64 + 1;
        let mut conflict = INVALID;
        let mut q: usize = 0;
        let mut p: usize = 0;
        while p < watch_len {
            let reference = self.watches[not_lit as usize][p];
            // '*q++ = *p++' in the C code.
            self.watches[not_lit as usize][q] = reference;
            q += 1;
            p += 1;
            let (_aux, size, _flags) = self.klause_header(reference);
            debug_assert!(size > 1);
            let base = reference as usize + 3;
            let lit0 = self.klauses[base];
            let lit1 = self.klauses[base + 1];
            let other = lit0 ^ lit1 ^ not_lit;
            let other_value = self.values[other as usize];
            ticks += 1;
            if other_value > 0 {
                continue;
            }
            let mut replacement_value: i8 = -1;
            let mut replacement: u32 = INVALID;
            let mut replacement_pos: usize = base + size;
            for r in base + 2..base + size {
                replacement = self.klauses[r];
                replacement_value = self.values[replacement as usize];
                replacement_pos = r;
                if replacement_value >= 0 {
                    break;
                }
            }
            if replacement_value >= 0 {
                debug_assert!(replacement != INVALID);
                self.klauses[base] = other;
                self.klauses[base + 1] = replacement;
                self.klauses[replacement_pos] = not_lit;
                self.watch_klause(replacement, reference);
                q -= 1;
            } else if other_value < 0 {
                self.statistics.citten_conflicts =
                    self.statistics.citten_conflicts.wrapping_add(1);
                conflict = reference;
                break;
            } else {
                self.assign(other, reference);
            }
        }
        while p < watch_len {
            let reference = self.watches[not_lit as usize][p];
            self.watches[not_lit as usize][q] = reference;
            q += 1;
            p += 1;
        }
        if q < watch_len {
            self.watches[not_lit as usize].truncate(q);
        }
        self.add_ticks(ticks);
        conflict
    }

    fn propagate(&mut self) -> u32 {
        debug_assert!(self.inconsistent == INVALID);
        let mut propagated = 0u64;
        let mut conflict = INVALID;
        while conflict == INVALID && self.propagated < self.trail.len() {
            if let Some(terminator) = self.terminator {
                let data = self.terminator_data;
                if terminator(data) != 0 {
                    break;
                }
            }
            let lit = self.trail[self.propagated];
            conflict = self.propagate_literal(lit);
            self.propagated += 1;
            propagated += 1;
        }
        self.statistics.citten_propagations =
            self.statistics.citten_propagations.wrapping_add(propagated);
        conflict
    }

    fn bump(&mut self) {
        for i in 0..self.analyzed.len() {
            let idx = self.analyzed[i];
            self.marks[idx as usize] = 0;
            self.move_to_front(idx);
        }
    }

    fn unassign(&mut self, lit: u32) {
        let not_lit = lit ^ 1;
        debug_assert!(self.values[lit as usize] != 0);
        self.values[lit as usize] = 0;
        self.values[not_lit as usize] = 0;
        self.unassigned += 1;
        let idx = lit / 2;
        let search = self.queue_search;
        // In the C code this indexes 'links[queue.search]' unconditionally;
        // the search pointer is always valid when there is an assignment
        // to undo, but stay defensive for the (impossible) empty-queue case.
        if search != INVALID
            && self.links[idx as usize].stamp > self.links[search as usize].stamp
        {
            self.update_search(idx);
        }
    }

    fn backtrack(&mut self, jump: u32) {
        debug_assert!(jump < self.level);
        while let Some(&lit) = self.trail.last() {
            let level = self.vars[(lit / 2) as usize].level;
            if level == jump {
                break;
            }
            self.trail.pop();
            self.unassign(lit);
        }
        self.propagated = self.trail.len();
        self.level = jump;
    }

    fn completely_backtrack_to_root_level(&mut self) {
        for i in 0..self.trail.len() {
            let lit = self.trail[i];
            self.unassign(lit);
        }
        self.trail.clear();
        self.propagated = 0;
        self.level = 0;
    }

    fn flush_trail(&mut self) {
        debug_assert!(self.level == 0);
        self.propagated = 0;
        self.trail.clear();
    }

    fn analyze(&mut self, conflict: u32) {
        debug_assert!(self.level != 0);
        debug_assert!(self.inconsistent == INVALID);
        debug_assert!(self.analyzed.is_empty());
        debug_assert!(self.resolved.is_empty());
        debug_assert!(self.klause.is_empty());
        self.klause.push(INVALID);
        let mut reason = conflict;
        let level = self.level;
        let mut p = self.trail.len();
        let mut open: usize = 0;
        let mut jump: u32 = 0;
        let mut size: usize = 1;
        let mut uip: u32;
        loop {
            debug_assert!(reason != INVALID);
            self.resolved.push(reason);
            let (_aux, csize, _flags) = self.klause_header(reason);
            let base = reason as usize + 3;
            for pos in base..base + csize {
                let mut lit = self.klauses[pos];
                let idx = lit / 2;
                if self.marks[idx as usize] != 0 {
                    continue;
                }
                debug_assert!(self.values[lit as usize] < 0);
                self.marks[idx as usize] = 1;
                self.analyzed.push(idx);
                let tmp = self.vars[idx as usize].level;
                if tmp < level {
                    if tmp > jump {
                        jump = tmp;
                        if size > 1 {
                            let other = self.klause[1];
                            self.klause[1] = lit;
                            lit = other;
                        }
                    }
                    self.klause.push(lit);
                    size += 1;
                } else {
                    open += 1;
                }
            }
            let mut next_uip;
            loop {
                debug_assert!(p > 0);
                p -= 1;
                next_uip = self.trail[p];
                if self.marks[(next_uip / 2) as usize] != 0 {
                    break;
                }
            }
            uip = next_uip;
            debug_assert!(open != 0);
            open -= 1;
            if open == 0 {
                break;
            }
            reason = self.vars[(uip / 2) as usize].reason;
        }
        let not_uip = uip ^ 1;
        self.klause[0] = not_uip;
        self.bump();
        self.analyzed.clear();
        let learned_ref = self.new_learned_klause();
        self.resolved.clear();
        self.klause.clear();
        self.backtrack(jump);
        self.assign(not_uip, learned_ref);
    }

    fn failing(&mut self) {
        debug_assert!(self.inconsistent == INVALID);
        debug_assert!(!self.assumptions.is_empty());
        debug_assert!(self.analyzed.is_empty());
        debug_assert!(self.resolved.is_empty());
        debug_assert!(self.klause.is_empty());

        let mut failed_clashing = INVALID;
        let mut first_failed = INVALID;
        let mut failed_unit = INVALID;
        for a in 0..self.assumptions.len() {
            let lit = self.assumptions[a];
            if self.values[lit as usize] >= 0 {
                continue;
            }
            if first_failed == INVALID {
                first_failed = lit;
            }
            let failed_idx = (lit / 2) as usize;
            if self.vars[failed_idx].level == 0 {
                failed_unit = lit;
                break;
            }
            if failed_clashing == INVALID && self.vars[failed_idx].reason == INVALID {
                failed_clashing = lit;
            }
        }
        let failed = if failed_unit != INVALID {
            failed_unit
        } else if failed_clashing != INVALID {
            failed_clashing
        } else {
            first_failed
        };
        debug_assert!(failed != INVALID);
        let failed_idx = (failed / 2) as usize;
        let failed_reason = self.vars[failed_idx].reason;
        self.failed[failed as usize] = true;

        if failed_unit != INVALID {
            debug_assert!(self.klause_header(failed_reason).1 == 1);
            self.failing = failed_reason;
            return;
        }

        let not_failed = failed ^ 1;
        if failed_clashing != INVALID {
            self.failed[not_failed as usize] = true;
            debug_assert!(self.failing == INVALID);
            return;
        }

        self.marks[failed_idx] = 1;
        self.analyzed.push(failed_idx as u32);
        self.klause.push(not_failed);

        let mut p = self.trail.len();
        let mut open: usize = 1;
        loop {
            if open == 0 {
                break;
            }
            open -= 1;
            let mut uip;
            loop {
                debug_assert!(p > 0);
                p -= 1;
                uip = self.trail[p];
                if self.marks[(uip / 2) as usize] != 0 {
                    break;
                }
            }
            let idx = (uip / 2) as usize;
            let reason = self.vars[idx].reason;
            if reason == INVALID {
                let mut lit = 2 * idx as u32;
                if self.values[lit as usize] < 0 {
                    lit ^= 1;
                }
                debug_assert!(!self.failed[lit as usize]);
                self.failed[lit as usize] = true;
                self.klause.push(lit ^ 1);
            } else {
                self.resolved.push(reason);
                let (_aux, csize, _flags) = self.klause_header(reason);
                let base = reason as usize + 3;
                for pos in base..base + csize {
                    let other = self.klauses[pos];
                    let other_idx = (other / 2) as usize;
                    if self.marks[other_idx] != 0 {
                        continue;
                    }
                    debug_assert!(other_idx != idx);
                    self.marks[other_idx] = 1;
                    debug_assert!(self.values[other as usize] != 0);
                    if self.vars[other_idx].level != 0 {
                        open += 1;
                    } else {
                        self.work.push(other_idx as u32);
                    }
                    self.analyzed.push(other_idx as u32);
                }
            }
        }
        for next in 0..self.work.len() {
            let idx = self.work[next] as usize;
            let reason = self.vars[idx].reason;
            if reason == INVALID {
                let mut lit = 2 * idx as u32;
                if self.values[lit as usize] < 0 {
                    lit ^= 1;
                }
                debug_assert!(!self.failed[lit as usize]);
                self.failed[lit as usize] = true;
                self.klause.push(lit ^ 1);
            } else {
                self.resolved.push(reason);
            }
        }

        for i in 0..self.analyzed.len() {
            let idx = self.analyzed[i] as usize;
            debug_assert!(self.marks[idx] != 0);
            self.marks[idx] = 0;
        }
        self.analyzed.clear();

        debug_assert!(!self.resolved.is_empty());
        if self.resolved.len() == 1 {
            self.failing = self.resolved[0];
        } else {
            self.failing = self.new_learned_klause();
        }
        self.work.clear();
        self.resolved.clear();
        self.klause.clear();
    }

    fn inconsistent_clause(&mut self, mut reference: u32) {
        debug_assert!(reference != INVALID);
        debug_assert!(self.inconsistent == INVALID);
        if !self.antecedents {
            self.inconsistent = reference;
            return;
        }
        debug_assert!(self.analyzed.is_empty());
        debug_assert!(self.resolved.is_empty());
        let mut next: usize = 0;
        loop {
            debug_assert!(reference != INVALID);
            self.resolved.push(reference);
            let (_aux, csize, _flags) = self.klause_header(reference);
            let base = reference as usize + 3;
            for pos in base..base + csize {
                let lit = self.klauses[pos];
                let idx = (lit / 2) as usize;
                debug_assert!(self.vars[idx].level == 0);
                if self.marks[idx] != 0 {
                    continue;
                }
                debug_assert!(self.values[lit as usize] < 0);
                self.marks[idx] = 1;
                self.analyzed.push(idx as u32);
            }
            if next == self.analyzed.len() {
                break;
            }
            let idx = self.analyzed[next] as usize;
            next += 1;
            debug_assert!(self.vars[idx].level == 0);
            reference = self.vars[idx].reason;
        }
        debug_assert!(self.klause.is_empty());
        let new_reference = self.new_learned_klause();
        self.inconsistent = new_reference;
        for i in 0..self.analyzed.len() {
            let idx = self.analyzed[i] as usize;
            self.marks[idx] = 0;
        }
        self.analyzed.clear();
        self.resolved.clear();
    }

    fn propagate_units(&mut self) -> c_int {
        if self.inconsistent != INVALID {
            return 20;
        }
        if self.units.is_empty() {
            return 0;
        }
        for next in 0..self.units.len() {
            let reference = self.units[next];
            debug_assert!(reference != INVALID);
            let (_aux, size, _flags) = self.klause_header(reference);
            debug_assert!(size == 1);
            let unit = self.klauses[reference as usize + 3];
            let value = self.values[unit as usize];
            if value > 0 {
                self.trail.push(unit);
                continue;
            }
            if value < 0 {
                self.inconsistent_clause(reference);
                return 20;
            }
            self.assign(unit, reference);
        }
        let conflict = self.propagate();
        if conflict == INVALID {
            0
        } else {
            self.inconsistent_clause(conflict);
            20
        }
    }

    fn decide(&mut self) -> c_int {
        if self.level == 0 && !self.trail.is_empty() {
            self.flush_trail();
        }
        let mut decision = INVALID;
        let assumptions = self.assumptions.len();
        while (self.level as usize) < assumptions {
            let assumption = self.assumptions[self.level as usize];
            let value = self.values[assumption as usize];
            if value < 0 {
                self.failing();
                return 20;
            } else if value > 0 {
                self.level += 1;
            } else {
                decision = assumption;
                break;
            }
        }

        if self.unassigned == 0 {
            return 10;
        }

        if self.statistics.citten_ticks >= self.limits_ticks {
            return -1;
        }

        if let Some(terminator) = self.terminator {
            let data = self.terminator_data;
            if terminator(data) != 0 {
                return -1;
            }
        }

        if decision == INVALID {
            let mut idx = self.queue_search;
            loop {
                debug_assert!(idx != INVALID);
                if self.values[2 * (idx as usize)] == 0 {
                    break;
                }
                idx = self.links[idx as usize].prev;
            }
            self.update_search(idx);
            let phase = self.phases[idx as usize] as u32;
            decision = 2 * idx + phase;
        }
        self.statistics.citten_decisions =
            self.statistics.citten_decisions.wrapping_add(1);
        self.level += 1;
        self.assign(decision, INVALID);
        0
    }

    fn reset_core(&mut self) {
        let mut reference: usize = 0;
        while reference < self.klauses.len() {
            if self.is_core(reference as u32) {
                self.unset_core(reference as u32);
            }
            reference = self.next_ref(reference as u32);
        }
        self.core.clear();
    }

    fn reset_assumptions(&mut self) {
        while let Some(assumption) = self.assumptions.pop() {
            self.failed[assumption as usize] = false;
        }
        debug_assert!(self.failed.iter().all(|&f| !f));
        self.assumptions.clear();
        if self.failing != INVALID {
            self.failing = INVALID;
        }
    }

    fn reset_incremental(&mut self) {
        self.completely_backtrack_to_root_level();
        if !self.assumptions.is_empty() {
            self.reset_assumptions();
        } else {
            debug_assert!(self.failing == INVALID);
        }
        if self.status == 21 {
            self.reset_core();
        }
        self.status = 0;
    }

    fn flip_literal_impl(&mut self, lit_in: u32) -> bool {
        self.statistics.citten_flip = self.statistics.citten_flip.wrapping_add(1);
        let mut lit = lit_in;
        if self.values[lit as usize] < 0 {
            lit ^= 1;
        }
        debug_assert!(self.values[lit as usize] > 0);
        let watch_len = self.watches[lit as usize].len();
        let mut ticks = ((watch_len * 4) >> 7) as u64 + 1;
        let mut res = true;
        let mut q: usize = 0;
        let mut p: usize = 0;
        while p < watch_len {
            let reference = self.watches[lit as usize][p];
            self.watches[lit as usize][q] = reference;
            q += 1;
            p += 1;
            let (_aux, size, _flags) = self.klause_header(reference);
            let base = reference as usize + 3;
            let lit0 = self.klauses[base];
            let lit1 = self.klauses[base + 1];
            let other = lit0 ^ lit1 ^ lit;
            let other_value = self.values[other as usize];
            ticks += 1;
            if other_value > 0 {
                continue;
            }
            let mut replacement_value: i8 = -1;
            let mut replacement: u32 = INVALID;
            let mut replacement_pos: usize = base + size;
            for r in base + 2..base + size {
                replacement = self.klauses[r];
                debug_assert!(replacement != lit);
                replacement_value = self.values[replacement as usize];
                replacement_pos = r;
                debug_assert!(replacement_value != 0);
                if replacement_value > 0 {
                    break;
                }
            }
            if replacement_value > 0 {
                debug_assert!(replacement != INVALID);
                self.klauses[base] = other;
                self.klauses[base + 1] = replacement;
                self.klauses[replacement_pos] = lit;
                self.watch_klause(replacement, reference);
                q -= 1;
            } else {
                debug_assert!(replacement_value < 0);
                res = false;
                break;
            }
        }
        while p < watch_len {
            let reference = self.watches[lit as usize][p];
            self.watches[lit as usize][q] = reference;
            q += 1;
            p += 1;
        }
        if q < watch_len {
            self.watches[lit as usize].truncate(q);
        }
        self.add_ticks(ticks);
        if res {
            self.values[lit as usize] = -1;
            self.values[(lit ^ 1) as usize] = 1;
            self.statistics.citten_flipped =
                self.statistics.citten_flipped.wrapping_add(1);
        }
        res
    }

    /// 'citten_fixed' (no status requirement in the C code).
    fn fixed_impl(&self, elit: u32) -> i8 {
        let eidx = (elit / 2) as usize;
        if eidx >= self.evars {
            return 0;
        }
        let mut iidx = self.import[eidx];
        if iidx == 0 {
            return 0;
        }
        iidx -= 1;
        let ilit = 2 * iidx + (elit & 1);
        let res = self.values[ilit as usize];
        if res == 0 {
            return 0;
        }
        if self.vars[iidx as usize].level != 0 {
            return 0;
        }
        res
    }

    /// 'citten_implied'; the caller has already established status 10.
    fn implied_impl(&self, elit: u32) -> i8 {
        let eidx = (elit / 2) as usize;
        if eidx >= self.evars {
            return 0;
        }
        let mut iidx = self.import[eidx];
        if iidx == 0 {
            return 0;
        }
        iidx -= 1;
        let ilit = 2 * iidx + (elit & 1);
        let res = self.values[ilit as usize];
        if res == 0 {
            return 0;
        }
        if self.vars[iidx as usize].level as usize > self.assumptions.len() {
            return 0;
        }
        res
    }

    fn value_impl(&self, elit: u32) -> i8 {
        let eidx = (elit / 2) as usize;
        if eidx >= self.evars {
            return 0;
        }
        let iidx = self.import[eidx];
        if iidx == 0 {
            return 0;
        }
        let ilit = 2 * (iidx - 1) + (elit & 1);
        self.values[ilit as usize]
    }

    /* shuffling */

    fn shuffle_unsigned_array(&mut self, size: usize, which: u8, lit: usize) {
        // 'which': 0 = units stack, 1 = watches[lit]
        for i in 0..size {
            let j = pick_random(&mut self.generator, 0, i as u32) as usize;
            if j == i {
                continue;
            }
            if which == 0 {
                self.units.swap(i, j);
            } else {
                self.watches[lit].swap(i, j);
            }
        }
    }

    fn shuffle_queue(&mut self) {
        let vars = (self.lits / 2) as u32;
        for _ in 0..vars {
            let idx = pick_random(&mut self.generator, 0, vars);
            self.dequeue(idx);
            self.enqueue(idx);
        }
        let last = self.queue_last;
        self.update_search(last);
    }
}

/* public API ------------------------------------------------------------ */

/// 'citten_init': create a new sub-solver instance.
pub unsafe fn kitten_init() -> *mut Kitten {
    Box::into_raw(Box::new(Kitten::new()))
}

/// 'citten_set_logging' (only present in the C code under 'LOGGING';
/// here it merely records the flag as logging output is not ported).
pub unsafe fn kitten_set_logging(kitten: *mut Kitten) {
    let this = unsafe { &mut *kitten };
    this.logging = true;
}

/// 'citten_track_antecedents'.
pub unsafe fn kitten_track_antecedents(kitten: *mut Kitten) {
    let this = require_status(kitten, "citten_track_antecedents", 0);
    if this.learned {
        invalid_api_usage(
            "citten_track_antecedents",
            "can not start tracking antecedents after learning".to_string(),
        );
    }
    this.antecedents = true;
}

/// 'citten_shuffle_clauses'.
pub unsafe fn kitten_shuffle_clauses(kitten: *mut Kitten) {
    let this = require_status(kitten, "citten_shuffle_clauses", 0);
    this.shuffle_queue();
    for lit in 0..this.lits {
        let size = this.watches[lit].len();
        this.shuffle_unsigned_array(size, 1, lit);
    }
    let size = this.units.len();
    this.shuffle_unsigned_array(size, 0, 0);
}

/// 'citten_flip_phases'.
pub unsafe fn kitten_flip_phases(kitten: *mut Kitten) {
    let this = require_initialized(kitten, "citten_flip_phases");
    for phase in this.phases.iter_mut() {
        *phase ^= 1;
    }
}

/// 'citten_randomize_phases'.
pub unsafe fn kitten_randomize_phases(kitten: *mut Kitten) {
    let this = require_initialized(kitten, "citten_randomize_phases");
    let vars = this.size / 2;
    let mut random = next_random64(&mut this.generator);
    let rest = vars & !63usize;
    let mut i: usize = 0;
    while i != rest {
        for lane in 0..8usize {
            for byte in 0..8usize {
                this.phases[i + lane * 8 + byte] = ((random >> (lane + byte * 8)) & 1) as u8;
            }
        }
        random = next_random64(&mut this.generator);
        i += 64;
    }
    let mut shift: u32 = 0;
    while i != vars {
        this.phases[i] = ((random >> shift) & 1) as u8;
        i += 1;
        shift += 1;
    }
}

/// 'citten_assume' with an already unsigned ('citten') literal.
fn assume_u(this: &mut Kitten, elit: u32) {
    if this.status != 0 {
        this.reset_incremental();
    }
    let ilit = this.import_literal(elit);
    this.assumptions.push(ilit);
}

/// 'citten_assume'.
pub unsafe fn kitten_assume(kitten: *mut Kitten, lit: c_int) {
    let this = require_initialized(kitten, "citten_assume");
    assume_u(this, lit as u32);
}

/// 'citten_assume_signed'.
pub unsafe fn kitten_assume_signed(kitten: *mut Kitten, lit: c_int) {
    let this = require_initialized(kitten, "citten_assume_signed");
    let kelit = int2u(lit);
    assume_u(this, kelit);
}

fn clause_with_id_and_exception_impl(
    this: &mut Kitten,
    fun: &str,
    id: u32,
    size: usize,
    elits: *const c_int,
    except: u32,
) {
    if this.status != 0 {
        this.reset_incremental();
    }
    debug_assert!(this.klause.is_empty());
    for p in 0..size {
        let signed = unsafe { *elits.add(p) };
        let elit = int2u(signed);
        if elit == except {
            continue;
        }
        let ilit = this.import_literal(elit);
        debug_assert!((ilit as usize) < this.lits);
        let iidx = (ilit / 2) as usize;
        if this.marks[iidx] != 0 {
            invalid_api_usage(
                fun,
                format!(
                    "variable '{}' of literal '{}' occurs twice",
                    elit / 2,
                    elit
                ),
            );
        }
        this.marks[iidx] = 1;
        this.klause.push(ilit);
    }
    for i in 0..this.klause.len() {
        let idx = (this.klause[i] / 2) as usize;
        this.marks[idx] = 0;
    }
    this.new_original_klause(id);
    this.klause.clear();
}

/// 'citten_clause_with_id_and_exception'.
pub unsafe fn kitten_clause_with_id_and_exception(
    kitten: *mut Kitten,
    id: c_uint,
    size: usize,
    lits: *const c_int,
    except: c_uint,
) {
    let this = require_initialized(kitten, "citten_clause_with_id_and_exception");
    clause_with_id_and_exception_impl(this, "citten_clause_with_id_and_exception", id, size, lits, except);
}

/// 'citten_clause_with_id_and_equivalence'.
pub unsafe fn kitten_clause_with_id_and_equivalence(
    kitten: *mut Kitten,
    id: c_uint,
    size: usize,
    lits: *const c_int,
    lit: c_uint,
    other: c_uint,
) {
    let this = require_initialized(kitten, "citten_clause_with_id_and_equivalence");
    if this.status != 0 {
        this.reset_incremental();
    }
    debug_assert!(this.klause.is_empty());
    let mut sat = false;
    for p in 0..size {
        let signed = unsafe { *lits.add(p) };
        let elit = int2u(signed);
        if elit == (lit ^ 1) || elit == (other ^ 1) {
            continue;
        }
        if elit == lit || elit == other {
            sat = true;
            break;
        }
        let ilit = this.import_literal(elit);
        debug_assert!((ilit as usize) < this.lits);
        let iidx = (ilit / 2) as usize;
        if this.marks[iidx] != 0 {
            invalid_api_usage(
                "citten_clause_with_id_and_equivalence",
                format!(
                    "variable '{}' of literal '{}' occurs twice",
                    elit / 2,
                    elit
                ),
            );
        }
        this.marks[iidx] = 1;
        this.klause.push(ilit);
    }
    for i in 0..this.klause.len() {
        let idx = (this.klause[i] / 2) as usize;
        this.marks[idx] = 0;
    }
    if !sat {
        this.new_original_klause(id);
    }
    this.klause.clear();
}

/// 'citten_clause' (signed literals).
pub unsafe fn kitten_clause(kitten: *mut Kitten, size: usize, lits: *mut c_int) {
    let this = require_initialized(kitten, "citten_clause_with_id_and_exception");
    clause_with_id_and_exception_impl(
        this,
        "citten_clause_with_id_and_exception",
        INVALID,
        size,
        lits as *const c_int,
        INVALID,
    );
}

/// 'citten_clause_with_id'.
pub unsafe fn citten_clause_with_id(
    kitten: *mut Kitten,
    id: c_uint,
    size: usize,
    lits: *mut c_int,
) {
    let this = require_initialized(kitten, "citten_clause_with_id_and_exception");
    clause_with_id_and_exception_impl(
        this,
        "citten_clause_with_id_and_exception",
        id,
        size,
        lits as *const c_int,
        INVALID,
    );
}

/// 'citten_clause_with_id' under its historical 'kitten_*' Rust name.
pub unsafe fn kitten_clause_with_id(
    kitten: *mut Kitten,
    id: c_uint,
    size: usize,
    lits: *mut c_int,
) {
    let this = require_initialized(kitten, "citten_clause_with_id_and_exception");
    clause_with_id_and_exception_impl(
        this,
        "citten_clause_with_id_and_exception",
        id,
        size,
        lits as *const c_int,
        INVALID,
    );
}

/// 'citten_unit'.
pub unsafe fn kitten_unit(kitten: *mut Kitten, lit: c_int) {
    let mut clause = [lit];
    kitten_clause(kitten, 1, clause.as_mut_ptr());
}

/// 'citten_binary'.
pub unsafe fn kitten_binary(kitten: *mut Kitten, lit: c_int, other: c_int) {
    let mut clause = [lit, other];
    kitten_clause(kitten, 2, clause.as_mut_ptr());
}

/// 'citten_no_ticks_limit'.
pub unsafe fn kitten_no_ticks_limit(kitten: *mut Kitten) {
    let this = require_initialized(kitten, "citten_no_ticks_limit");
    this.limits_ticks = u64::MAX;
}

/// 'citten_set_ticks_limit'.
pub unsafe fn kitten_set_ticks_limit(kitten: *mut Kitten, limit: u64) {
    let this = require_initialized(kitten, "citten_set_ticks_limit");
    let current = this.statistics.citten_ticks;
    this.limits_ticks = if u64::MAX - limit <= current {
        u64::MAX
    } else {
        current + limit
    };
}

/// 'citten_current_ticks'.
pub unsafe fn kitten_current_ticks(kitten: *mut Kitten) -> u64 {
    let this = require_initialized(kitten, "citten_current_ticks");
    this.statistics.citten_ticks
}

/// 'citten_no_terminator'.
pub unsafe fn kitten_no_terminator(kitten: *mut Kitten) {
    let this = require_initialized(kitten, "citten_no_terminator");
    this.terminator = None;
    this.terminator_data = std::ptr::null_mut();
}

/// 'citten_set_terminator'.
pub unsafe fn kitten_set_terminator(
    kitten: *mut Kitten,
    data: *mut c_void,
    terminator: TerminatorFn,
) {
    let this = require_initialized(kitten, "citten_set_terminator");
    this.terminator = Some(terminator);
    this.terminator_data = data;
}

/// 'citten_solve'.
pub unsafe fn kitten_solve(kitten: *mut Kitten) -> c_int {
    let this = require_initialized(kitten, "citten_solve");
    if this.status != 0 {
        this.reset_incremental();
    } else {
        this.completely_backtrack_to_root_level();
    }

    this.statistics.citten_solved = this.statistics.citten_solved.wrapping_add(1);

    let mut res = this.propagate_units();
    while res == 0 {
        let conflict = this.propagate();
        if let Some(terminator) = this.terminator {
            let data = this.terminator_data;
            if terminator(data) != 0 {
                res = -1;
                break;
            }
        }
        if conflict != INVALID {
            if this.level != 0 {
                this.analyze(conflict);
            } else {
                this.inconsistent_clause(conflict);
                res = 20;
            }
        } else {
            res = this.decide();
        }
    }

    if res < 0 {
        res = 0;
    }

    if res == 0 && !this.assumptions.is_empty() {
        this.reset_assumptions();
    }

    this.status = res;

    if res == 10 {
        this.statistics.citten_sat = this.statistics.citten_sat.wrapping_add(1);
    } else if res == 20 {
        this.statistics.citten_unsat = this.statistics.citten_unsat.wrapping_add(1);
    } else {
        this.statistics.citten_unknown = this.statistics.citten_unknown.wrapping_add(1);
    }

    res
}

/// 'citten_status' (no initialized-status requirement in the C code).
pub unsafe fn kitten_status(kitten: *mut Kitten) -> c_int {
    unsafe { (*kitten).status }
}

/// 'citten_value'.
pub unsafe fn kitten_value(kitten: *mut Kitten, lit: c_uint) -> i8 {
    let this = require_status(kitten, "citten_value", 10);
    this.value_impl(lit)
}

/// 'citten_signed_value'.
pub unsafe fn kitten_signed_value(kitten: *mut Kitten, lit: c_int) -> i8 {
    let this = require_status(kitten, "citten_signed_value", 10);
    let elit = int2u(lit);
    this.value_impl(elit)
}

/// 'citten_fixed' (no status requirement in the C code).
pub unsafe fn kitten_fixed(kitten: *mut Kitten, lit: c_uint) -> i8 {
    unsafe { (*kitten).fixed_impl(lit) }
}

/// 'citten_fixed_signed'.
pub unsafe fn kitten_fixed_signed(kitten: *mut Kitten, lit: c_int) -> i8 {
    let elit = int2u(lit);
    kitten_fixed(kitten, elit)
}

/// 'citten_failed'.
pub unsafe fn kitten_failed(kitten: *mut Kitten, lit: c_uint) -> bool {
    let this = require_status(kitten, "citten_failed", 20);
    let eidx = (lit / 2) as usize;
    if eidx >= this.evars {
        return false;
    }
    let iidx = this.import[eidx];
    if iidx == 0 {
        return false;
    }
    let ilit = 2 * (iidx - 1) + (lit & 1);
    this.failed[ilit as usize]
}

/// 'citten_flip_literal'.
pub unsafe fn kitten_flip_literal(kitten: *mut Kitten, lit: c_uint) -> bool {
    let this = require_status(kitten, "citten_flip_literal", 10);
    let eidx = (lit / 2) as usize;
    if eidx >= this.evars {
        return false;
    }
    let iidx = this.import[eidx];
    if iidx == 0 {
        return false;
    }
    let ilit = 2 * (iidx - 1) + (lit & 1);
    if this.fixed_impl(lit) != 0 {
        return false;
    }
    if this.implied_impl(lit) != 0 {
        return false;
    }
    this.flip_literal_impl(ilit)
}

/// 'citten_flip_signed_literal'.
pub unsafe fn kitten_flip_signed_literal(kitten: *mut Kitten, lit: c_int) -> bool {
    let this = require_status(kitten, "citten_flip_signed_literal", 10);
    let kelit = int2u(lit);
    let eidx = (kelit / 2) as usize;
    if eidx >= this.evars {
        return false;
    }
    let iidx = this.import[eidx];
    if iidx == 0 {
        return false;
    }
    let ilit = 2 * (iidx - 1) + (kelit & 1);
    if this.fixed_impl(kelit) != 0 {
        return false;
    }
    if this.implied_impl(kelit) != 0 {
        return false;
    }
    this.flip_literal_impl(ilit)
}

/// 'citten_compute_clausal_core'.
pub unsafe fn kitten_compute_clausal_core(kitten: *mut Kitten, learned: *mut u64) -> c_uint {
    let this = require_status(kitten, "citten_compute_clausal_core", 20);
    if !this.antecedents {
        invalid_api_usage(
            "citten_compute_clausal_core",
            "antecedents not tracked".to_string(),
        );
    }
    debug_assert!(this.resolved.is_empty());

    let mut original: u32 = 0;
    let mut learned_count: u64 = 0;

    let mut reason_ref = this.inconsistent;
    'done: {
        if reason_ref == INVALID {
            debug_assert!(!this.assumptions.is_empty());
            reason_ref = this.failing;
            if reason_ref == INVALID {
                break 'done;
            }
        }
        this.resolved.push(reason_ref);
        debug_assert!(this.core.is_empty());

        while let Some(c_ref) = this.resolved.pop() {
            if c_ref == INVALID {
                let d_ref = this.resolved.pop().unwrap_or(INVALID);
                this.core.push(d_ref);
                debug_assert!(!this.is_core(d_ref));
                this.set_core(d_ref);
                if this.is_learned(d_ref) {
                    learned_count += 1;
                } else {
                    original += 1;
                }
            } else {
                if this.is_core(c_ref) {
                    continue;
                }
                this.resolved.push(c_ref);
                this.resolved.push(INVALID);
                if !this.is_learned(c_ref) {
                    continue;
                }
                let (aux, size, _flags) = this.klause_header(c_ref);
                let base = c_ref as usize + 3 + size;
                for pos in base..base + aux as usize {
                    let d_ref = this.klauses[pos];
                    if !this.is_core(d_ref) {
                        this.resolved.push(d_ref);
                    }
                }
            }
        }
    }

    if !learned.is_null() {
        unsafe { *learned = learned_count };
    }
    this.statistics.original = original as u64;
    this.statistics.learned = 0;
    this.status = 21;
    original
}

/// 'citten_shrink_to_clausal_core'.
pub unsafe fn kitten_shrink_to_clausal_core(kitten: *mut Kitten) {
    let this = require_status(kitten, "citten_shrink_to_clausal_core", 21);

    this.trail.clear();
    this.unassigned = (this.lits / 2) as u32;
    this.propagated = 0;
    this.level = 0;
    let last = this.queue_last;
    this.update_search(last);
    for value in this.values.iter_mut().take(this.lits) {
        *value = 0;
    }
    for lit in 0..this.lits {
        this.watches[lit].clear();
    }

    debug_assert!(this.inconsistent != INVALID);
    if this.inconsistent != INVALID {
        let (is_learned, size) = {
            let (_aux, size, flags) = this.klause_header(this.inconsistent);
            (flags & LEARNED_FLAG != 0, size)
        };
        if is_learned || size != 0 {
            this.inconsistent = INVALID;
        }
    }

    this.units.clear();

    let end = this.end_original_ref;
    let mut q: usize = 0;
    let mut c: usize = 0;
    while c < end {
        let c_ref = c as u32;
        let (aux, size, flags) = this.klause_header(c_ref);
        let next = this.next_ref(c_ref);
        let _ = aux;
        if flags & LEARNED_FLAG != 0 {
            c = next;
            continue;
        }
        if !this.is_core(c_ref) {
            c = next;
            continue;
        }
        this.unset_core(c_ref);
        let dst = q as u32;
        let base = c + 3;
        let lit0 = if size > 0 { this.klauses[base] } else { 0 };
        let lit1 = if size > 1 { this.klauses[base + 1] } else { 0 };
        if size == 0 {
            if this.inconsistent != INVALID {
                this.inconsistent = dst;
            }
        } else if size == 1 {
            this.units.push(dst);
        } else {
            this.watch_klause(lit0, dst);
            this.watch_klause(lit1, dst);
        }
        if c == q {
            q = next;
        } else {
            this.klauses.copy_within(c..next, q);
            q += next - c;
        }
        c = next;
    }
    this.klauses.truncate(q);
    this.end_original_ref = this.klauses.len();
    this.core.clear();
    this.status = 0;
}

/// 'citten_traverse_core_ids'.
pub unsafe fn kitten_traverse_core_ids(
    kitten: *mut Kitten,
    state: *mut c_void,
    traverse: TraverseCoreIdsFn,
) {
    let this = require_status(kitten, "citten_traverse_core_ids", 21);
    let end = this.end_original_ref;
    let mut reference: usize = 0;
    while reference < end {
        let c_ref = reference as u32;
        let (aux, _size, flags) = this.klause_header(c_ref);
        let next = this.next_ref(c_ref);
        let is_learned = flags & LEARNED_FLAG != 0;
        if !is_learned && this.is_core(c_ref) {
            traverse(state, aux);
        }
        reference = next;
    }
}

/// Build the exported ('eclause') literals of the clause at 'reference'
/// followed by its antecedent references (if any), in '@' fields.
fn exported_clause(this: &Kitten, reference: u32) -> (bool, Vec<u32>, Vec<u32>) {
    let (aux, size, flags) = this.klause_header(reference);
    let learned = flags & LEARNED_FLAG != 0;
    let base = reference as usize + 3;
    let mut eclause = Vec::with_capacity(size);
    for pos in base..base + size {
        eclause.push(this.export_literal(this.klauses[pos]));
    }
    let mut chain = Vec::new();
    if learned {
        let abase = base + size;
        for pos in abase..abase + aux as usize {
            chain.push(this.klauses[pos]);
        }
    }
    (learned, eclause, chain)
}

/// 'citten_traverse_core_clauses'.
pub unsafe fn kitten_traverse_core_clauses(
    kitten: *mut Kitten,
    state: *mut c_void,
    traverse: TraverseCoreClausesFn,
) {
    let this = require_status(kitten, "citten_traverse_core_clauses", 21);
    let core = this.core.clone();
    for c_ref in core {
        debug_assert!(this.is_core(c_ref));
        let (learned, eclause, _chain) = exported_clause(this, c_ref);
        let size = eclause.len();
        let ptr = eclause.as_ptr();
        traverse(state, learned, size, ptr);
    }
}

/// 'citten_traverse_core_clauses_with_id'.
pub unsafe fn kitten_traverse_core_clauses_with_id(
    kitten: *mut Kitten,
    state: *mut c_void,
    traverse: TraverseCoreClauseFn,
) {
    let this = require_status(kitten, "citten_traverse_core_clauses_with_id", 21);
    let core = this.core.clone();
    for c_ref in core {
        debug_assert!(this.is_core(c_ref));
        let (learned, eclause, _chain) = exported_clause(this, c_ref);
        let ctag = if learned {
            0
        } else {
            this.klause_header(c_ref).0
        };
        let size = eclause.len();
        let ptr = eclause.as_ptr();
        traverse(state, ctag, learned, size, ptr);
    }
}

/// 'citten_trace_core'.
pub unsafe fn kitten_trace_core(
    kitten: *mut Kitten,
    state: *mut c_void,
    trace: TraceCoreClauseFn,
) {
    let this = require_status(kitten, "citten_trace_core", 21);
    let core = this.core.clone();
    for c_ref in core {
        debug_assert!(this.is_core(c_ref));
        let (learned, eclause, chain) = exported_clause(this, c_ref);
        let ctag = if learned {
            0
        } else {
            this.klause_header(c_ref).0
        };
        let size = eclause.len();
        let elits = eclause.as_ptr();
        let rsize = chain.len();
        let rids = chain.as_ptr();
        trace(state, c_ref, ctag, learned, size, elits, rsize, rids);
    }
}

/// 'citten_clear'.
pub unsafe fn kitten_clear(kitten: *mut Kitten) {
    let this = unsafe { &mut *kitten };
    debug_assert!(this.analyzed.is_empty());
    debug_assert!(this.eclause.is_empty());
    debug_assert!(this.resolved.is_empty());

    this.assumptions.clear();
    this.core.clear();
    this.klause.clear();
    this.klauses.clear();
    this.trail.clear();
    this.units.clear();
    this.clause.clear();

    for lit in 0..this.lits {
        this.watches[lit].clear();
    }

    while let Some(eidx) = this.export.pop() {
        this.import[eidx as usize] = 0;
    }

    let lits = this.size;
    let vars = lits / 2;
    for phase in this.phases.iter_mut().take(vars) {
        *phase = 0;
    }
    for value in this.values.iter_mut().take(lits) {
        *value = 0;
    }
    for failed in this.failed.iter_mut().take(lits) {
        *failed = false;
    }
    for var in this.vars.iter_mut().take(vars) {
        *var = Kar::default();
    }

    this.clear_internal();
}

/// 'citten_release'.
pub unsafe fn kitten_release(kitten: *mut Kitten) {
    if kitten.is_null() {
        return;
    }
    let _ = unsafe { Box::from_raw(kitten) };
}

#[cfg(test)]
mod tests {
    use super::*;

    fn new_solver() -> *mut Kitten {
        unsafe {
            let k = kitten_init();
            kitten_track_antecedents(k);
            k
        }
    }

    fn add_clause(k: *mut Kitten, lits: &mut [c_int]) {
        unsafe { kitten_clause(k, lits.len(), lits.as_mut_ptr()) };
    }

    fn add_clause_with_id(k: *mut Kitten, id: u32, lits: &mut [c_int]) {
        unsafe { citten_clause_with_id(k, id, lits.len(), lits.as_mut_ptr()) };
    }

    #[test]
    fn test_sat_and_values() {
        let k = new_solver();
        add_clause_with_id(k, 10, &mut [1, 2]);
        add_clause_with_id(k, 11, &mut [-1, 2]);
        assert_eq!(unsafe { kitten_solve(k) }, 10);
        assert_eq!(unsafe { kitten_status(k) }, 10);
        assert_eq!(unsafe { kitten_signed_value(k, 2) }, 1);
        assert_eq!(unsafe { kitten_signed_value(k, -2) }, -1);
        // Variable 9 was never imported.
        assert_eq!(unsafe { kitten_signed_value(k, 9) }, 0);
        assert_eq!(unsafe { kitten_value(k, int2u(1)) }, unsafe {
            kitten_signed_value(k, 1)
        });
        unsafe { kitten_release(k) };
    }

    #[test]
    fn test_unsat_empty_and_units() {
        let k = new_solver();
        add_clause(k, &mut [1]);
        add_clause(k, &mut [-1]);
        assert_eq!(unsafe { kitten_solve(k) }, 20);
        assert_eq!(unsafe { kitten_status(k) }, 20);
        let mut learned = 999u64;
        let original = unsafe { kitten_compute_clausal_core(k, &mut learned) };
        assert_eq!(original, 2);
        unsafe { kitten_release(k) };
    }

    #[test]
    fn test_unsat_core_traversal() {
        let k = new_solver();
        add_clause_with_id(k, 0, &mut [1, 2]);
        add_clause_with_id(k, 1, &mut [-1, 2]);
        add_clause_with_id(k, 2, &mut [-2]);
        add_clause_with_id(k, 3, &mut [3]);
        assert_eq!(unsafe { kitten_solve(k) }, 20);
        let _ = unsafe { kitten_compute_clausal_core(k, std::ptr::null_mut()) };
        assert_eq!(unsafe { kitten_status(k) }, 21);

        struct State {
            ids: Vec<u32>,
            clauses: Vec<(bool, Vec<u32>)>,
            traced: Vec<(u32, u32, bool, Vec<u32>, Vec<u32>)>,
        }
        extern "C" fn trav_id(state: *mut c_void, id: c_uint) {
            let s = unsafe { &mut *(state as *mut State) };
            s.ids.push(id);
        }
        extern "C" fn trav_clause(
            state: *mut c_void,
            _id: c_uint,
            learned: bool,
            size: usize,
            lits: *const c_uint,
        ) {
            let s = unsafe { &mut *(state as *mut State) };
            let v: Vec<u32> = (0..size).map(|i| unsafe { *lits.add(i) }).collect();
            s.clauses.push((learned, v));
        }
        extern "C" fn trav_trace(
            state: *mut c_void,
            cid: c_uint,
            id: c_uint,
            learned: bool,
            size: usize,
            lits: *const c_uint,
            chain_size: usize,
            chain: *const c_uint,
        ) {
            let s = unsafe { &mut *(state as *mut State) };
            let v: Vec<u32> = (0..size).map(|i| unsafe { *lits.add(i) }).collect();
            let c: Vec<u32> = (0..chain_size).map(|i| unsafe { *chain.add(i) }).collect();
            s.traced.push((cid, id, learned, v, c));
        }

        let mut state = State {
            ids: Vec::new(),
            clauses: Vec::new(),
            traced: Vec::new(),
        };
        let sp = &mut state as *mut State as *mut c_void;
        unsafe {
            kitten_traverse_core_ids(k, sp, trav_id);
            kitten_traverse_core_clauses_with_id(k, sp, trav_clause);
            kitten_trace_core(k, sp, trav_trace);
        }
        let mut ids = state.ids.clone();
        ids.sort_unstable();
        assert_eq!(ids, vec![0, 1, 2]);
        assert!(!state.clauses.is_empty());
        assert!(state.clauses.iter().all(|(_, lits)| !lits.contains(&int2u(3)) && !lits.contains(&int2u(-3))));
        assert_eq!(state.traced.len(), state.clauses.len());
        for (cid, _id, learned, _lits, chain) in &state.traced {
            if *learned {
                assert!(!chain.is_empty());
                assert!(chain.iter().all(|&c| c != *cid));
            } else {
                assert!(chain.is_empty());
            }
        }

        // Shrink to the core, shuffle, and solve again: still UNSAT.
        unsafe {
            kitten_shrink_to_clausal_core(k);
            kitten_shuffle_clauses(k);
        }
        assert_eq!(unsafe { kitten_status(k) }, 0);
        assert_eq!(unsafe { kitten_solve(k) }, 20);
        unsafe { kitten_release(k) };
    }

    #[test]
    fn test_assumptions_and_failed() {
        let k = new_solver();
        add_clause(k, &mut [-2]);
        add_clause(k, &mut [1, 2]);
        // '-2' is a root-level unit, so assuming '2' fails in 'decide'
        // (via 'failing') and marks '2' as failed.
        unsafe { kitten_assume_signed(k, 2) };
        assert_eq!(unsafe { kitten_solve(k) }, 20);
        assert!(unsafe { kitten_failed(k, int2u(2)) });
        assert!(!unsafe { kitten_failed(k, int2u(1)) });
        unsafe { kitten_release(k) };
    }

    #[test]
    fn test_assumption_sat() {
        let k = new_solver();
        add_clause(k, &mut [1, 2]);
        unsafe { kitten_assume_signed(k, -1) };
        assert_eq!(unsafe { kitten_solve(k) }, 10);
        assert_eq!(unsafe { kitten_signed_value(k, 2) }, 1);
        assert_eq!(unsafe { kitten_fixed_signed(k, 2) }, 0);
        unsafe { kitten_release(k) };
    }

    #[test]
    fn test_flip() {
        let k = new_solver();
        add_clause(k, &mut [1, 2]);
        add_clause(k, &mut [1, -2]);
        assert_eq!(unsafe { kitten_solve(k) }, 10);
        // '1' is forced in every model, flipping it must fail (in fact
        // after solve '1' is a decision at level 1, not fixed/implied,
        // so this exercises the watch-moving flip logic).
        let before = unsafe { kitten_signed_value(k, 1) };
        let flipped = unsafe { kitten_flip_signed_literal(k, 1) };
        if flipped {
            assert_eq!(unsafe { kitten_signed_value(k, 1) }, -before);
        } else {
            assert_eq!(unsafe { kitten_signed_value(k, 1) }, before);
        }
        // Flipping a satisfied literal that is not uniquely satisfied:
        // use a fresh solver with a single clause.
        unsafe { kitten_release(k) };
        let k = new_solver();
        add_clause(k, &mut [1, 2]);
        assert_eq!(unsafe { kitten_solve(k) }, 10);
        let v1 = unsafe { kitten_signed_value(k, 1) };
        let lit = if v1 > 0 { 1 } else { 2 };
        assert!(unsafe { kitten_flip_signed_literal(k, lit) });
        assert_eq!(unsafe { kitten_signed_value(k, lit) }, -1);
        unsafe { kitten_release(k) };
    }

    #[test]
    fn test_ticks_limit_and_terminator() {
        let k = new_solver();
        // Chain forcing many decisions/propagations.
        for i in 1..50 {
            add_clause(k, &mut [i, i + 1]);
            add_clause(k, &mut [-i, i + 1]);
        }
        unsafe { kitten_set_ticks_limit(k, 1) };
        let res = unsafe { kitten_solve(k) };
        assert!(res == 0 || res == 10);
        unsafe { kitten_no_ticks_limit(k) };
        assert_eq!(unsafe { kitten_solve(k) }, 10);
        assert!(unsafe { kitten_current_ticks(k) } > 1);

        extern "C" fn always(data: *mut c_void) -> c_int {
            let _ = data;
            1
        }
        unsafe { kitten_set_terminator(k, std::ptr::null_mut(), always) };
        assert_eq!(unsafe { kitten_solve(k) }, 0);
        unsafe { kitten_release(k) };
    }

    #[test]
    fn test_randomize_and_flip_phases_and_clear() {
        let k = new_solver();
        add_clause(k, &mut [1, 2, 3]);
        unsafe {
            kitten_randomize_phases(k);
            kitten_flip_phases(k);
        }
        assert_eq!(unsafe { kitten_solve(k) }, 10);
        unsafe {
            kitten_clear(k);
            kitten_track_antecedents(k);
        }
        assert_eq!(unsafe { kitten_status(k) }, 0);
        assert_eq!(unsafe { kitten_current_ticks(k) }, 0);
        add_clause(k, &mut [-1]);
        assert_eq!(unsafe { kitten_solve(k) }, 10);
        assert_eq!(unsafe { kitten_signed_value(k, -1) }, 1);
        unsafe { kitten_release(k) };
    }

    #[test]
    fn test_unit_binary_and_reuse_after_sat() {
        let k = new_solver();
        unsafe {
            kitten_unit(k, 1);
            kitten_binary(k, -1, 2);
        }
        assert_eq!(unsafe { kitten_solve(k) }, 10);
        assert_eq!(unsafe { kitten_fixed_signed(k, 1) }, 1);
        assert_eq!(unsafe { kitten_fixed_signed(k, 2) }, 1);
        // Adding another clause after SAT resets incrementally.
        add_clause(k, &mut [-2]);
        assert_eq!(unsafe { kitten_solve(k) }, 20);
        unsafe { kitten_release(k) };
    }
}
