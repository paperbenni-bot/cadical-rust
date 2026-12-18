// Ported from legacy/src/internal.hpp (Internal struct definition)

use crate::arena::Arena;
use crate::averages::Averages;
use crate::bins::Bins;
use crate::clause::Clause;
use crate::flags::Flags;
use crate::format::Format;
use crate::level::Level;
use crate::limit::{Delay, Inc, Last, Limit};
use crate::occs::Occs;
use crate::options::Options;
use crate::phases::Phases;
use crate::profile::Profiles;
use crate::queue::{Link, Links, Queue};
use crate::reap::Reap;
use crate::score::{ScoreSchedule, ScoreSmaller};
use crate::stats::Stats;
use crate::var::Var;
use crate::watch::{Watch, Watches};
use std::sync::atomic::AtomicBool;
use std::sync::Arc;

// Donald Knuth's reluctant doubling sequence ('Reluctant' in
// legacy/src/reluctant.hpp).
#[derive(Clone, Copy, Default)]
pub struct Reluctant {
    pub u: u64,
    pub v: u64,
    pub limit: u64,
    pub period: u64,
    pub countdown: u64,
    pub trigger: bool,
    pub limited: bool,
}

impl Reluctant {
    pub fn enable(&mut self, p: i32, l: i64) {
        debug_assert!(p > 0);
        self.u = 1;
        self.v = 1;
        self.period = p as u64;
        self.countdown = p as u64;
        self.trigger = false;
        if l <= 0 {
            self.limited = false;
        } else {
            self.limited = true;
            self.limit = l as u64;
        }
    }

    pub fn disable(&mut self) {
        self.period = 0;
        self.trigger = false;
    }

    // Increments the count until the 'period' is hit.  Then it performs the
    // actual increment of reluctant doubling.  This gives the common 'Luby'
    // sequence with the specified base interval period.  As soon the limit
    // is reached (countdown goes to zero) we remember this event and then
    // disable updating the reluctant sequence until the signal is delivered.
    pub fn tick(&mut self) {
        if self.period == 0 {
            return; // disabled
        }
        if self.trigger {
            return; // already triggered
        }
        self.countdown -= 1;
        if self.countdown != 0 {
            return; // not there yet
        }
        if (self.u & self.u.wrapping_neg()) == self.v {
            self.u += 1;
            self.v = 1;
        } else {
            self.v = 2 * self.v; // (DK)
        }
        if self.limited && self.v >= self.limit {
            self.u = 1;
            self.v = 1;
        }
        self.countdown = self.v * self.period;
        self.trigger = true;
    }

    // The 'operator bool ()' of the C++ version.
    pub fn triggered(&mut self) -> bool {
        if !self.trigger {
            return false;
        }
        self.trigger = false;
        true
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(i32)]
pub enum Mode {
    Block = 1 << 0,
    Condition = 1 << 1,
    Congruence = 1 << 2,
    Cover = 1 << 3,
    Decomp = 1 << 4,
    Dedup = 1 << 5,
    Elim = 1 << 6,
    Factor = 1 << 7,
    Lucky = 1 << 8,
    Probe = 1 << 9,
    Search = 1 << 10,
    Simplify = 1 << 11,
    Subsume = 1 << 12,
    Sweep = 1 << 13,
    Ternary = 1 << 14,
    Transred = 1 << 15,
    Vivify = 1 << 16,
    Walk = 1 << 17,
    Backbone = 1 << 18,
}

/// Owns the solver value array ('vals' in C++).
///
/// The allocation has '2 * vsize' bytes and 'ptr' points at its middle
/// ('base + vsize'), so that 'ptr[lit]' and 'ptr[-lit]' are both valid
/// for every literal with '|lit| <= vsize' (the C++ 'vals' indexing
/// trick).  Keeping the offset pointer together with the allocation
/// size (instead of a bare shifted pointer) makes resizing and freeing
/// possible without re-deriving the base, and rules out the
/// unshifted-pointer bug class.
pub struct Vals {
    ptr: *mut i8,
    vsize: usize,
}

impl Vals {
    /// Allocate '2 * vsize' zero-initialized bytes and offset the
    /// pointer to the middle (the allocation part of 'enlarge_vals' in
    /// legacy/src/internal.cpp).
    pub fn new(vsize: usize) -> Self {
        let buf = vec![0i8; 2 * vsize].into_boxed_slice();
        let base = Box::into_raw(buf) as *mut i8;
        Vals {
            ptr: unsafe { base.add(vsize) },
            vsize,
        }
    }

    /// Number of variables the allocation can index on each side.
    pub fn vsize(&self) -> usize {
        self.vsize
    }

    /// Get the value of an internal literal: -1=false, 0=unassigned,
    /// 1=true (the raw access of 'val' in C++).
    #[inline(always)]
    pub fn get(&self, lit: i32) -> i8 {
        debug_assert!(lit != 0);
        debug_assert!(lit.unsigned_abs() as usize <= self.vsize);
        unsafe { *self.ptr.offset(lit as isize) }
    }

    /// Set the value of a literal and its negation (the raw accesses of
    /// 'set_val' in C++).
    #[inline(always)]
    pub fn set(&mut self, lit: i32, val: i8) {
        debug_assert!((-1..=1).contains(&val));
        debug_assert!(lit != 0);
        debug_assert!(lit.unsigned_abs() as usize <= self.vsize);
        unsafe {
            *self.ptr.offset(lit as isize) = val;
            *self.ptr.offset((-lit) as isize) = -val;
        }
    }

    /// Unchecked single read at 'lit' (no debug assertions).
    ///
    /// # Safety
    /// 'lit.abs() <= vsize' must hold.
    #[inline(always)]
    pub unsafe fn get_unchecked(&self, lit: i32) -> i8 {
        *self.ptr.offset(lit as isize)
    }

    /// Unchecked single write at 'lit' (no debug assertions).
    ///
    /// # Safety
    /// 'lit.abs() <= vsize' must hold.
    #[inline(always)]
    pub unsafe fn set_unchecked(&mut self, lit: i32, val: i8) {
        *self.ptr.offset(lit as isize) = val;
    }

    /// Raw offset pointer for reading (points at index 0, i.e. at the
    /// middle of the allocation).
    pub fn as_ptr(&self) -> *const i8 {
        self.ptr
    }

    /// Raw offset pointer for writing (points at index 0, i.e. at the
    /// middle of the allocation).
    pub fn as_mut_ptr(&mut self) -> *mut i8 {
        self.ptr
    }

    /// Grow to 'new_vsize' slots, migrating the values of variables
    /// '1..=max_var' (both polarities) from the old allocation (the
    /// reallocation part of 'enlarge_vals' in legacy/src/internal.cpp).
    /// A no-op if the allocation is already large enough.
    pub fn resize(&mut self, new_vsize: usize, max_var: i32) {
        if self.ptr.is_null() || new_vsize > self.vsize {
            let mut new_vals = Vals::new(new_vsize);
            if !self.ptr.is_null() {
                for src in 1..=max_var {
                    unsafe {
                        new_vals.set_unchecked(-src, self.get_unchecked(-src));
                        new_vals.set_unchecked(src, self.get_unchecked(src));
                    }
                }
            }
            *self = new_vals;
        }
    }
}

impl Default for Vals {
    fn default() -> Self {
        Vals {
            ptr: std::ptr::null_mut(),
            vsize: 0,
        }
    }
}

impl Drop for Vals {
    fn drop(&mut self) {
        if !self.ptr.is_null() && self.vsize > 0 {
            unsafe {
                let base = self.ptr.sub(self.vsize);
                let _ = Box::from_raw(std::slice::from_raw_parts_mut(
                    base,
                    2 * self.vsize,
                ));
            }
        }
    }
}

/// Owned online proof checker connected through 'Internal::stat_tracers'.
/// Keeping the concrete boxes in an enum makes 'Internal' the single
/// owner, so 'Solver::drop' no longer reconstructs and frees them by hand.
pub enum ProofChecker {
    Lrat(Box<crate::lratchecker::LratChecker>),
    Drat(Box<crate::checker::Checker>),
}

impl ProofChecker {
    pub fn sync_carrier(&mut self) {
        match self {
            ProofChecker::Lrat(c) => c.sync_carrier(),
            ProofChecker::Drat(c) => c.sync_carrier(),
        }
    }

    pub fn print_stats(&mut self) {
        match self {
            ProofChecker::Lrat(c) => c.print_stats(),
            ProofChecker::Drat(c) => c.print_stats(),
        }
    }

    pub fn report_status(&mut self, status: i32, id: i64) {
        match self {
            ProofChecker::Lrat(c) => c.report_status(status, id),
            ProofChecker::Drat(c) => c.report_status(status, id),
        }
    }
}

/// Sub-object of 'Internal' owning the EVSIDS score heap.
///
/// 'Internal' dereferences to this base ('Deref'/'DerefMut' below), so
/// every `self.scores` access in the solver goes through
/// 'DerefMut::deref_mut' when an exclusive borrow is available and can
/// rebind the heap comparator to the current '&mut Internal' borrow
/// right before the heap operation.  That is what keeps 'ScoreSmaller'
/// sound: a pointer stored in the comparator is only valid within the
/// borrow it was created from (see score.rs).
pub struct InternalBase {
    pub scores: ScoreSchedule,
}

pub struct Internal {
    pub mode: i32,
    pub tier1: [i32; 2],
    pub tier2: [i32; 2],
    pub unsat: bool,
    pub iterating: bool,
    pub localsearching: bool,
    pub lookingahead: bool,
    pub preprocessing: bool,
    pub protected_reasons: bool,
    pub force_saved_phase: bool,
    pub searching_lucky_phases: bool,
    pub stable: bool,
    pub reported: bool,
    pub external_prop: bool,
    pub did_external_prop: bool,
    pub external_prop_is_lazy: bool,
    pub forced_backt_allowed: bool,
    pub private_steps: bool,
    pub out_of_order_level: i32,
    pub out_of_order_trail: i32,
    pub rephased: i8,
    pub reluctant: Reluctant,
    pub vsize: usize,
    pub max_var: i32,
    pub clause_id: i64,
    pub original_id: i64,
    pub reserved_ids: i64,
    pub conflict_id: i64,
    pub saved_decisions: i64,
    pub concluded: bool,
    pub conclusion: Vec<i64>,
    pub unit_clauses_idx: Vec<i64>,
    pub lrat_chain: Vec<i64>,
    pub mini_chain: Vec<i64>,
    pub minimize_chain: Vec<i64>,
    pub unit_chain: Vec<i64>,
    pub inst_chain: Vec<*mut Clause>,
    pub probehbr_chains: Vec<Vec<Vec<i64>>>,
    pub lrat: bool,
    pub frat: bool,
    pub new_binary_since_dedup: bool,
    pub level: i32,
    pub phases: Phases,
    pub vals: Vals,
    pub marks: Vec<i8>,
    pub frozentab: Vec<u32>,
    /// External frozen counters ('External::frozentab' in C++), indexed
    /// by external variable.  Kept separate from the internal
    /// 'frozentab' above: internal assume/constrain freezes must not
    /// be visible through the API 'frozen' query, and API 'freeze'/
    /// 'melt' must not disturb the internal counters.
    pub ext_frozentab: Vec<u32>,
    pub i2e: Vec<i32>,
    pub relevanttab: Vec<u32>,
    pub e2i: Vec<i32>,
    pub ervars: Vec<bool>,
    pub is_observed: Vec<bool>,
    pub propagator: usize,
    /// Connected external callbacks ('External::{terminator, learner,
    /// fixed_listener, propagator}' in C++), owned trait objects set
    /// through the 'Solver' connect/disconnect API in 'solver.rs'.
    /// A callback object is temporarily taken out ('None') while it is
    /// invoked from an 'Internal' method, so presence checks that must
    /// also succeed during a callback use the 'propagator' flag above
    /// (for the external propagator) rather than the 'Option'.
    pub terminator: Option<Box<dyn crate::solver::Terminator>>,
    pub learner: Option<Box<dyn crate::solver::Learner>>,
    pub fixed_listener: Option<Box<dyn crate::solver::FixedAssignmentListener>>,
    pub external_propagator: Option<Box<dyn crate::solver::ExternalPropagator>>,
    /// Nesting depth of an external propagator callback that is
    /// currently being invoked (the box above is taken out then).
    /// Nested notifications generated while this is non-zero are
    /// queued in 'pending_external_notifications' and delivered
    /// right after the callback returns (see 'external_propagate.rs').
    pub external_callback_depth: usize,
    /// Notifications the external propagator missed because it was
    /// taken out for an enclosing callback (C++ delivers these
    /// re-entrantly through its raw propagator pointer).
    pub pending_external_notifications: Vec<crate::external_propagate::PendingExternalNotification>,
    pub forgettable_original: std::collections::HashMap<i64, Vec<i32>>,
    pub queue: Queue,
    pub links: Links,
    pub score_inc: f64,
    pub base: InternalBase,
    pub stab: Vec<f64>,
    pub vtab: Vec<Var>,
    pub parents: Vec<i32>,
    pub ftab: Vec<Flags>,
    pub btab: Vec<i64>,
    pub gtab: Vec<i64>,
    pub otab: Vec<Occs>,
    pub rtab: Vec<Occs>,
    pub ptab: Vec<i32>,
    pub ntab: Vec<i64>,
    pub big: Vec<Bins>,
    pub wtab: Vec<Watches>,
    pub conflict: *mut Clause,
    pub ignore: *mut Clause,
    pub dummy_binary: *mut Clause,
    pub newest_clause: *mut Clause,
    pub force_no_backtrack: bool,
    pub from_propagator: bool,
    pub ext_clause_forgettable: bool,
    pub changed_val: i32,
    pub notified: usize,
    pub notified_level: i32,
    pub probe_reason: *mut Clause,
    pub propagated: usize,
    pub propagated2: usize,
    pub propergated: usize,
    pub best_assigned: usize,
    pub target_assigned: usize,
    pub no_conflict_until: usize,
    pub trail: Vec<i32>,
    pub clause: Vec<i32>,
    pub extension: Vec<i32>,
    pub tainted: Vec<bool>,
    pub witness: Vec<bool>,
    pub ext_units: Vec<i64>,
    pub ext_flags: Vec<bool>,
    pub eclause: Vec<i32>,
    pub ext_max_var: i32,
    pub extended: bool,
    /// Given solution used for checking the solver's result (debugging only).
    pub solution: Vec<i8>,
    pub solution_size: i32,
    pub assumptions: Vec<i32>,
    pub constraint: Vec<i32>,
    pub unsat_constraint: bool,
    pub marked_failed: bool,
    pub original: Vec<i32>,
    pub levels: Vec<i32>,
    pub analyzed: Vec<i32>,
    pub unit_analyzed: Vec<i32>,
    pub sign_marked: Vec<i32>,
    pub minimized: Vec<i32>,
    pub shrinkable: Vec<i32>,
    /// Reusable '(rank, literal)' scratch buffer for the per-conflict
    /// sorts in 'analyze.rs' ('new_driving_clause', 'bump_variables'),
    /// 'minimize.rs' ('minimize_sort_clause') and 'shrink.rs'
    /// ('shrink_and_minimize_clause').  Taken out with 'mem::take'
    /// while in use (so ranks can be snapshotted from 'self' and the
    /// sorted literals written back), then cleared and restored, so
    /// its capacity is retained across conflicts.  The sites are
    /// never nested (each restores the buffer before any call that
    /// could sort again), so a single buffer suffices.
    pub sort_pairs: Vec<(u64, i32)>,
    pub reap: Reap,
    pub factorcheckdone: bool,
    pub sweep_schedule: Vec<i32>,
    pub sweep_incomplete: bool,
    pub randomized_deciding: u64,
    /// Imported (declared but not yet activated) variable indices, in
    /// order of appearance ('imports' in legacy/src/internal.hpp).
    pub imports: Vec<i32>,
    pub cittent: usize,
    pub num_assigned: usize,
    pub probes: Vec<i32>,
    pub control: Vec<Level>,
    pub clauses: Vec<*mut Clause>,
    pub averages: Averages,
    pub delay: [Delay; 2],
    pub congruence_delay: Delay,
    pub lim: Limit,
    pub last: Last,
    pub inc: Inc,
    pub delaying_vivify_irredundant: Delay,
    pub delaying_sweep: Delay,
    /// Proof object owned by the 'Solver' that owns this 'Internal':
    /// null or a 'Box<Proof>' address.  Single owner is 'Solver'
    /// (freed only in 'Solver::drop', or manually in tests that install a
    /// proof on an unboxed 'Internal').  Kept as 'usize' because many
    /// modules outside proof.rs compare it with 0 and cast it.
    pub proof: usize,
    /// Legacy list of externally connected API tracers (never populated
    /// in this port; kept because walk.rs inspects it when deciding
    /// whether a parallel walk is allowed).
    pub tracers: Vec<crate::tracer::TracerKey>,
    /// Keys into the file tracers owned by 'Proof' (non-owning here).
    pub file_tracers: Vec<crate::tracer::TracerKey>,
    /// Owned online proof checkers (see 'ProofChecker').
    pub stat_tracers: Vec<ProofChecker>,
    pub opts: Options,
    pub stats: Stats,
    pub profiles: Profiles,
    pub arena: Arena,
    pub error_message: Format,
    pub prefix: String,
    pub internal: usize,
    pub external: usize,
    pub termination_forced: bool,
    /// Shared early-exit signal for the opt-in parallel DDFW walk
    /// portfolio (`CADICAL_WALK_THREADS`, see `walk.rs`).  `None` on
    /// the main/serial solver (the default, byte-identical serial
    /// behavior); `Some` only on throwaway portfolio worker clones,
    /// where the first worker to find a satisfying assignment sets
    /// it and the others poll it and abort their round promptly.
    pub walk_stop: Option<Arc<AtomicBool>>,
}

impl std::ops::Deref for Internal {
    type Target = InternalBase;
    #[inline]
    fn deref(&self) -> &InternalBase {
        &self.base
    }
}

impl std::ops::DerefMut for Internal {
    #[inline]
    fn deref_mut(&mut self) -> &mut InternalBase {
        // Rebind the score heap comparator to *this* borrow before the
        // heap operation that triggered the deref.  The returned heap
        // borrow is derived from 'this', so the comparator pointer stays
        // an ancestor of it: reads of 'max_var'/'stab' through the
        // pointer cannot invalidate the heap borrow, and the '&mut self'
        // reborrow that created it is never popped by those reads.
        let this = self as *mut Internal;
        self.base.scores.less_mut().set_internal(this);
        &mut self.base
    }
}

impl Internal {
    pub fn in_mode(&self, m: Mode) -> bool {
        (self.mode & (m as i32)) != 0
    }
    pub fn set_mode(&mut self, m: Mode) {
        self.mode |= m as i32;
    }
    pub fn reset_mode(&mut self, m: Mode) {
        self.mode &= !(m as i32);
    }
    pub fn require_mode(&self, m: Mode) {
        debug_assert!(self.in_mode(m));
    }

    /// Asynchronous terminating check ('terminated_asynchronously' in
    /// C++, with the upstream default 'factor = 1'; the factored
    /// variants used by 'lucky.rs' go through this default call in
    /// this port, as before).
    ///
    /// The first way of asynchronous termination is through 'terminate' or
    /// 'catch_signal' which sets the 'termination_forced' flag directly.
    /// The second way is through the internal forced termination limit,
    /// which is only used for testing and debugging.  The third way is
    /// through a connected external 'Terminator' (see 'solver.rs'),
    /// which is only consulted every 'opts.terminateint' checks (the
    /// 'lim.terminate.check' countdown of 'internal.hpp'); a positive
    /// answer is cached in 'termination_forced'.
    pub fn terminated_asynchronously(&mut self) -> bool {
        if self.termination_forced {
            crate::LOG!("termination asynchronously forced");
            return true;
        }

        if self.lim.terminate.forced > 0 {
            if self.lim.terminate.forced == 1 {
                self.lim.terminate.forced -= 1;
                crate::LOG!("internally forcing termination");
                self.termination_forced = true;
                return true;
            }
            self.lim.terminate.forced -= 1;
            crate::LOG!(
                "decremented internal forced termination limit to {}",
                self.lim.terminate.forced
            );
        }

        // Connected terminator ('internal.hpp': `if
        // (external->terminator && !lim.terminate.check--)`, with
        // factor 1 here).  The countdown is only decremented while a
        // terminator is connected (short-circuit evaluation upstream).
        if self.terminator.is_some() {
            let check = self.lim.terminate.check;
            self.lim.terminate.check -= 1;
            if check == 0 {
                self.lim.terminate.check = self.opts.terminateint;
                let mut terminator = self.terminator.take().unwrap();
                let terminate = terminator.terminate();
                if self.terminator.is_none() {
                    self.terminator = Some(terminator);
                }
                if terminate {
                    self.termination_forced = true; // Cache it.
                    crate::LOG!("connected terminator forces termination");
                    return true;
                }
            }
        }

        false
    }

    /// Force asynchronous termination ('terminate' in C++).
    pub fn terminate(&mut self) {
        crate::LOG!("forcing asynchronous termination");
        self.termination_forced = true;
    }

    // ------------------------------------------------------------------
    // Inline helpers ported from 'internal.hpp': literal and variable
    // accessors and small utilities (also used in the hot propagation
    // loops).

    // The hot literal/variable accessors below are 'inline' in C++
    // ('internal.hpp') and called from the tight propagation and
    // conflict-analysis loops.  'inline (always)' mirrors that, and
    // their internal 'assert's are 'debug_assert!' here to mirror
    // upstream '-DNDEBUG' release builds (asserts at API boundaries
    // elsewhere are unchanged).

    /// Unsigned literal (abs) with checks ('vidx' in C++).
    #[inline(always)]
    pub fn vidx(&self, lit: i32) -> i32 {
        debug_assert!(lit != 0);
        debug_assert!(lit != i32::MIN);
        let idx = lit.abs();
        debug_assert!(idx <= self.max_var);
        idx
    }

    /// Unsigned version with LSB denoting sign.  This is used in indexing
    /// arrays by literals ('vlit' in C++).
    #[inline(always)]
    pub fn vlit(&self, lit: i32) -> usize {
        ((lit < 0) as usize) + 2 * self.vidx(lit) as usize
    }

    /// Get the value of an internal literal: -1=false, 0=unassigned, 1=true.
    #[inline(always)]
    pub fn val(&self, lit: i32) -> i8 {
        debug_assert!(-self.max_var <= lit);
        debug_assert!(lit != 0);
        debug_assert!(lit <= self.max_var);
        self.vals.get(lit)
    }

    /// Set the value of a literal and its negation ('set_val' in C++).
    #[inline(always)]
    pub fn set_val(&mut self, lit: i32, val: i8) {
        debug_assert!((-1..=1).contains(&val));
        debug_assert!(-self.max_var <= lit);
        debug_assert!(lit != 0);
        debug_assert!(lit <= self.max_var);
        self.vals.set(lit, val);
    }

    #[inline(always)]
    pub fn var(&self, lit: i32) -> &Var {
        // Unchecked like upstream's raw-array access; the tables are
        // sized past 'max_var' by 'resize_var_tables' before use
        // (see 'marked_lit' below for the same pattern).
        let idx = self.vidx(lit) as usize;
        debug_assert!(idx < self.vtab.len());
        unsafe { self.vtab.get_unchecked(idx) }
    }

    #[inline(always)]
    pub fn var_mut(&mut self, lit: i32) -> &mut Var {
        let idx = self.vidx(lit) as usize;
        debug_assert!(idx < self.vtab.len());
        unsafe { self.vtab.get_unchecked_mut(idx) }
    }

    #[inline(always)]
    pub fn flags(&self, lit: i32) -> &Flags {
        let idx = self.vidx(lit) as usize;
        debug_assert!(idx < self.ftab.len());
        unsafe { self.ftab.get_unchecked(idx) }
    }

    #[inline(always)]
    pub fn flags_mut(&mut self, lit: i32) -> &mut Flags {
        let idx = self.vidx(lit) as usize;
        debug_assert!(idx < self.ftab.len());
        unsafe { self.ftab.get_unchecked_mut(idx) }
    }

    pub fn watching(&self) -> bool {
        !self.wtab.is_empty()
    }

    pub fn watches(&mut self, lit: i32) -> &mut Watches {
        let idx = self.vlit(lit);
        debug_assert!(idx < self.wtab.len());
        unsafe { self.wtab.get_unchecked_mut(idx) }
    }

    /// The solver currently uses occurrence lists ('occurring' in C++).
    pub fn occurring(&self) -> bool {
        !self.otab.is_empty()
    }

    /// Occurrence lists of a literal ('occs' in C++).
    pub fn occs(&mut self, lit: i32) -> &mut Occs {
        let idx = self.vlit(lit);
        debug_assert!(idx < self.otab.len());
        unsafe { self.otab.get_unchecked_mut(idx) }
    }

    /// As 'val' but restricted to the root-level value of a literal.  It is
    /// not that time critical and also needs to check the decision level of
    /// the variable anyhow ('fixed' in C++).
    pub fn fixed(&self, lit: i32) -> i32 {
        debug_assert!(-self.max_var <= lit);
        debug_assert!(lit != 0);
        debug_assert!(lit <= self.max_var);
        let idx = self.vidx(lit);
        let mut res = self.vals.get(idx) as i32;
        if res != 0 && self.vtab[idx as usize].level != 0 {
            res = 0;
        }
        if lit < 0 {
            res = -res;
        }
        res
    }

    /// Watch literal 'lit' in clause with blocking literal 'blit'
    /// ('watch_literal' in C++).
    pub fn watch_literal(&mut self, lit: i32, blit: i32, c: *mut Clause) {
        debug_assert!(lit != blit);
        let ws = self.watches(lit);
        ws.push(Watch::new(blit, c));
        crate::LOG!(c, "watch {} blit {} in", lit, blit);
    }

    /// Add two watches to a clause.  This is used initially during
    /// allocation of a clause and during connecting back all watches after
    /// preprocessing ('watch_clause' in C++).
    pub fn watch_clause(&mut self, c: *mut Clause) {
        let lits = unsafe { std::slice::from_raw_parts((*c).lits().as_ptr(), (*c).size as usize) };
        let (l0, l1) = (lits[0], lits[1]);
        self.watch_literal(l0, l1, c);
        self.watch_literal(l1, l0, c);
    }

    // Map back an internal literal to an external one ('externalize' in C++).
    pub fn externalize(&self, lit: i32) -> i32 {
        debug_assert!(lit != i32::MIN);
        let idx = lit.unsigned_abs() as usize;
        debug_assert!(idx != 0);
        debug_assert!(idx <= self.max_var as usize);
        let mut res = self.i2e[idx];
        if lit < 0 {
            res = -res;
        }
        res
    }

    /// The 'unit_id' of a literal assigned as root-level unit
    /// ('unit_id' in C++).
    pub fn unit_id(&self, lit: i32) -> i64 {
        debug_assert!(self.lrat || self.frat);
        debug_assert!(self.val(lit) > 0);
        let uidx = self.vlit(lit);
        let id = self.unit_clauses_idx[uidx];
        debug_assert!(id != 0);
        id
    }

    pub fn unit_clauses(&mut self, uidx: usize) -> &mut i64 {
        debug_assert!(self.lrat || self.frat);
        debug_assert!(uidx > 0);
        debug_assert!(uidx < self.unit_clauses_idx.len());
        &mut self.unit_clauses_idx[uidx]
    }

    /// Number of cache lines for a number of bytes ('cache_lines' in C++).
    #[inline(always)]
    pub fn cache_lines(&self, bytes: usize) -> i64 {
        ((bytes + 127) / 128) as i64
    }

    /// Number of cache lines for 'n' objects of 'bytes' bytes each.
    pub fn cache_lines_of(&self, n: usize, bytes: usize) -> i64 {
        self.cache_lines(n * bytes)
    }

    /// The 'link' of a variable in the VMTF queue ('link' in C++).
    #[inline(always)]
    pub fn link(&self, lit: i32) -> &Link {
        &self.links[self.vidx(lit) as usize]
    }

    #[inline(always)]
    pub fn link_mut(&mut self, lit: i32) -> &mut Link {
        let idx = self.vidx(lit) as usize;
        &mut self.links[idx]
    }

    /// Last time the variable was bumped ('bumped' in C++).
    #[inline(always)]
    pub fn bumped(&self, lit: i32) -> i64 {
        self.btab[self.vidx(lit) as usize]
    }

    /// The EVSIDS score of a variable ('score' in C++).
    #[inline(always)]
    pub fn score(&self, lit: i32) -> f64 {
        self.stab[self.vidx(lit) as usize]
    }

    /// Set the EVSIDS score of a variable (the 'score (idx) = ...' lvalue
    /// use in C++).
    #[inline(always)]
    pub fn set_score(&mut self, lit: i32, s: f64) {
        let idx = self.vidx(lit) as usize;
        self.stab[idx] = s;
    }

    /// Grow 'ptab' on demand so that all literals up to 'max_var' are
    /// valid.  Upstream relies on 'enlarge' for this allocation (see
    /// 'resize_var_tables' above); probing/lookahead grow it here, as
    /// the former private 'probe_ensure_ptab'/'lookahead_ensure_ptab'
    /// copies in 'probe.rs'/'lookahead.rs' did.
    pub fn ensure_ptab(&mut self) {
        let need = 2 * (std::cmp::max(self.max_var, 0) as usize + 1);
        if self.ptab.len() < need {
            self.ptab.resize(need, -1);
        }
    }

    /// Cached probing value of a literal ('propfixed' in
    /// 'legacy/src/internal.hpp': `ptab[vlit (lit)]`; the Rust port
    /// splits the upstream mutable-reference accessor into this
    /// getter and 'set_propfixed' below).
    #[inline(always)]
    pub fn propfixed(&mut self, lit: i32) -> i32 {
        self.ensure_ptab();
        let idx = self.vlit(lit);
        self.ptab[idx]
    }

    /// Set the cached probing value of a literal (the
    /// 'propfixed (lit) = value' lvalue use in C++).
    #[inline(always)]
    pub fn set_propfixed(&mut self, lit: i32, value: i32) {
        self.ensure_ptab();
        let idx = self.vlit(lit);
        self.ptab[idx] = value;
    }

    /// Grow 'parents' on demand so that all variables up to 'max_var'
    /// are valid (see 'ensure_ptab' above; formerly the private
    /// 'probe_ensure_parents' copy in 'probe.rs').
    pub fn ensure_parents(&mut self) {
        let need = std::cmp::max(self.max_var, 0) as usize + 1;
        if self.parents.len() < need {
            self.parents.resize(need, 0);
        }
    }

    /// Variable is active, i.e., not fixed, eliminated or substituted
    /// ('active' in C++).
    pub fn active(&self, lit: i32) -> bool {
        self.flags(lit).active()
    }

    // Signed marking of single literals ('mark'/'marked'/'unmark' in C++).
    //
    /// ('marked' in C++)
    pub fn marked_lit(&self, lit: i32) -> i8 {
        // Unchecked like upstream 'marks[vidx (lit)]'
        // (legacy/src/internal.hpp:508); 'marks' is kept sized past
        // 'max_var' (see the growth at 'internal.rs' resize sites), and
        // this read sits in the eager-subsumption inner loop in
        // 'analyze', where a per-literal bounds check is measurable.
        let idx = self.vidx(lit) as usize;
        debug_assert!(idx < self.marks.len());
        let mut res = unsafe { *self.marks.get_unchecked(idx) };
        if lit < 0 {
            res = -res;
        }
        res
    }

    /// ('mark' in C++)
    pub fn mark_lit(&mut self, lit: i32) {
        // Single index derivation and direct 'marks' access; the
        // pre-mark invariant is one load (debug only, mirroring the
        // upstream C++ 'assert' under 'NDEBUG').
        let idx = self.vidx(lit) as usize;
        debug_assert!(self.marks[idx] == 0);
        self.marks[idx] = crate::util::sign(lit) as i8;
    }

    /// ('unmark' in C++)
    pub fn unmark_lit(&mut self, lit: i32) {
        let idx = self.vidx(lit) as usize;
        self.marks[idx] = 0;
        debug_assert!(self.marks[idx] == 0);
    }

    /// ('marked2 (int)' in legacy/src/internal.hpp): unsigned bit of
    /// 'lit' in the 'marks' byte of its variable (canonical home;
    /// formerly identical private 'block_'/'vivify_' copies).
    pub fn marked2_lit(&self, lit: i32) -> bool {
        let res = self.marks[self.vidx(lit) as usize] as u8;
        (res as u32 & crate::util::bign(lit)) != 0
    }

    /// ('mark2 (int)' in legacy/src/internal.hpp; see 'marked2_lit'.)
    pub fn mark2_lit(&mut self, lit: i32) {
        let idx = self.vidx(lit) as usize;
        self.marks[idx] |= crate::util::bign(lit) as i8;
        debug_assert!(self.marked2_lit(lit));
    }

    // Marking of individual literals as 'subsumption' or 'ternary'
    // resolution candidates ('mark_subsume'/'mark_ternary' in C++).
    pub fn mark_subsume(&mut self, lit: i32) {
        if self.flags(lit).subsume {
            return;
        }
        crate::LOG!("marking {} as subsuming literal candidate", lit.abs());
        self.stats.mark_subsume += 1;
        self.flags_mut(lit).subsume = true;
    }

    pub fn mark_ternary(&mut self, lit: i32) {
        if self.flags(lit).ternary {
            return;
        }
        crate::LOG!("marking {} as ternary resolution literal candidate", lit.abs());
        self.stats.mark_ternary += 1;
        self.flags_mut(lit).ternary = true;
    }

    pub fn mark_factor(&mut self, lit: i32) {
        let bit = crate::util::bign(lit);
        if (self.flags(lit).factor as u32 & bit) != 0 {
            return;
        }
        crate::LOG!("marking {} as factor literal candidate", lit);
        self.stats.mark_factor += 1;
        self.flags_mut(lit).factor |= bit as u8;
    }

    /// Mark a variable to be reconsidered in the next variable elimination
    /// phase ('mark_elim' in C++).
    pub fn mark_elim(&mut self, lit: i32) {
        if self.flags(lit).elim {
            return;
        }
        crate::LOG!("marking {} as elimination literal candidate", lit);
        self.stats.mark_elim += 1;
        self.flags_mut(lit).elim = true;
    }

    /// Mark a literal as a blocking clause candidate ('mark_block' in C++).
    pub fn mark_block(&mut self, lit: i32) {
        let bit = crate::util::bign(lit);
        if (self.flags(lit).block as u32 & bit) != 0 {
            return;
        }
        crate::LOG!("marking {} as blocking literal candidate", lit);
        self.stats.mark_block += 1;
        self.flags_mut(lit).block |= bit as u8;
    }

    /// Mark the variable of 'lit' as removed (of an irredundant clause) and
    /// reconsider blocking clauses on the negated literal
    /// ('mark_removed (int)' in C++).
    pub fn mark_removed(&mut self, lit: i32) {
        self.mark_elim(lit);
        self.mark_block(-lit);
    }

    /// Mark a variable as declared ('mark_declared' in
    /// legacy/src/flags.cpp; post-3.1.0 'DECLARED' status).
    pub fn mark_declared(&mut self, lit: i32) {
        let f = self.flags_mut(lit);
        debug_assert!(f.status == Flags::UNUSED);
        f.status = Flags::DECLARED;
        self.stats.vars_declared += 1;
        self.stats.vars_unused -= 1;
        crate::LOG!(
            "declaring new {} (max_var: {}, unused: {}, active: {})",
            lit,
            self.max_var,
            self.stats.vars_unused,
            self.stats.vars_active
        );
    }

    /// Activate a previously declared variable ('mark_active' in
    /// legacy/src/flags.cpp).
    pub fn mark_active(&mut self, lit: i32) {
        let f = self.flags_mut(lit);
        debug_assert!(f.status == Flags::DECLARED);
        f.status = Flags::ACTIVE;
        crate::LOG!("activate {} previously declared", lit.abs());
        debug_assert!(self.stats.vars_inactive > 0);
        self.stats.vars_inactive -= 1;
        debug_assert!(self.stats.vars_declared > 0);
        self.stats.vars_declared -= 1;
        self.stats.vars_active += 1;
        debug_assert!(self.active(lit));
    }

    /*--------------------------------------------------------------------*/
    // Deferred variable declaration/activation ('reserve_vars',
    // 'enlarge', 'declare_variable' and
    // 'activating_all_new_imported_literals' in legacy/src/internal.cpp,
    // 'init_enqueue'/'check_queue' in legacy/src/queue.cpp; post-3.1.0).
    //
    // Variables are first *declared* (status 'DECLARED', queued in
    // 'imports') by 'declare_variable' and only *activated* (marked
    // active, enqueued in the VMTF queue and pushed to the score heap)
    // by 'activating_all_new_imported_literals', which is called from
    // 'propagate'/'decide'/'solve' when 'imports' is non-empty.
    //
    // Deviation: the table allocation performed here resizes the union
    // of the tables resized by 'enlarge' and 'reserve_vars' in C++
    // (the latter omits e.g. 'parents'/'links'/'ptab'/'phases.forced',
    // which 'enlarge' then fills in during activation).  Resizing the
    // superset in both cases only allocates default-initialized slots
    // earlier; it is not observable through the API.

    /// Grow all per-variable tables to 'new_vsize' slots (the
    /// allocation part of 'enlarge'/'reserve_vars', including the
    /// shifted 'vals' array of 'enlarge_vals').
    fn resize_var_tables(&mut self, new_vsize: usize) {
        let was_first = self.vsize == 0;
        self.vals.resize(new_vsize, self.max_var);
        if new_vsize > self.vsize {
            self.vsize = new_vsize;
        }
        let nvars = new_vsize;
        if self.vtab.len() < nvars {
            self.vtab.resize(nvars, Var::default());
        }
        if self.parents.len() < nvars {
            self.parents.resize(nvars, 0);
        }
        if self.links.len() < nvars {
            self.links.resize(nvars, Link::default());
        }
        if self.btab.len() < nvars {
            self.btab.resize(nvars, 0);
        }
        if self.gtab.len() < nvars {
            self.gtab.resize(nvars, 0);
        }
        if self.stab.len() < nvars {
            self.stab.resize(nvars, 0.0);
        }
        if self.marks.len() < nvars {
            self.marks.resize(nvars, 0);
        }
        if self.ftab.len() < nvars {
            self.ftab.resize(nvars, Flags::default());
        }
        if self.ptab.len() < 2 * nvars {
            self.ptab.resize(2 * nvars, -1);
        }
        let saved_phase: i8 = if self.opts.phase != 0 { 1 } else { -1 };
        if self.phases.saved.len() < nvars {
            self.phases.saved.resize(nvars, saved_phase);
        }
        if self.phases.forced.len() < nvars {
            self.phases.forced.resize(nvars, 0);
        }
        if self.phases.target.len() < nvars {
            self.phases.target.resize(nvars, 0);
        }
        if self.phases.best.len() < nvars {
            self.phases.best.resize(nvars, 0);
        }
        if self.phases.prev.len() < nvars {
            self.phases.prev.resize(nvars, 0);
        }
        if self.lrat || self.frat {
            if self.unit_clauses_idx.len() < 2 * nvars {
                self.unit_clauses_idx.resize(2 * nvars, 0);
            }
        }
        // For the first literal we cannot distinguish between not
        // watching and watching, therefore we resize the watch lists,
        // because we are watching anyway (as in 'enlarge'/'reserve_vars'
        // in C++).
        if was_first || self.watching() {
            if self.wtab.len() < 2 * nvars {
                self.wtab.resize(2 * nvars, Vec::new());
            }
        }
        if self.occurring() && self.otab.len() < 2 * nvars {
            self.otab.resize(2 * nvars, Vec::new());
        }
        if !self.ntab.is_empty() && self.ntab.len() < 2 * nvars {
            self.ntab.resize(2 * nvars, 0);
        }
        if self.propagator != 0 && self.relevanttab.len() < nvars {
            self.relevanttab.resize(nvars, 0);
        }
    }

    /// ('Internal::enlarge' in legacy/src/internal.cpp: enlarge all
    /// data structures so that variable 'new_max_var' is valid.)
    pub fn enlarge(&mut self, new_max_var: i32) {
        debug_assert!(new_max_var >= 0);
        let mut new_vsize = if self.vsize > 0 {
            self.vsize
        } else {
            1 + new_max_var as usize
        };
        while new_vsize <= new_max_var as usize {
            new_vsize *= 2;
        }
        crate::LOG!(
            "enlarge internal size from {} to new size {}",
            self.vsize,
            new_vsize
        );
        self.resize_var_tables(new_vsize);
    }

    /// ('Internal::reserve_vars' in legacy/src/internal.cpp: enlarge
    /// the tables enough for variable 'new_min_vsize' to be valid
    /// (for backtracking and watches), without activating anything or
    /// changing 'max_var'.)
    pub fn reserve_vars(&mut self, new_min_vsize: i32) {
        debug_assert!(new_min_vsize >= 0);
        if (new_min_vsize as usize) < self.vsize {
            return;
        }
        let mut new_vsize = if self.vsize > 0 {
            2 * self.vsize
        } else {
            1 + self.max_var as usize
        };
        while new_vsize <= new_min_vsize as usize {
            new_vsize *= 2;
        }
        crate::LOG!(
            "reserving {} new internal variables, reserved so far: {}",
            new_vsize as i32 - self.max_var,
            self.max_var
        );
        self.resize_var_tables(new_vsize);
    }

    /// ('Internal::declare_variable' in legacy/src/internal.cpp:
    /// declare 'ilit' (status 'DECLARED') and queue it in 'imports'
    /// for later activation; does not enqueue it anywhere.)
    pub fn declare_variable(&mut self, ilit: i32) {
        debug_assert!(ilit != 0 && ilit != i32::MIN);
        let iidx = ilit.unsigned_abs() as i32;
        self.reserve_vars(iidx);
        debug_assert!((iidx as usize) < self.vsize);
        if iidx >= self.max_var {
            let gap = (iidx - self.max_var) as i64;
            self.stats.vars_unused += gap;
            self.stats.vars_inactive += gap;
            self.max_var = iidx;
        }
        if self.flags(ilit).declared() {
            return;
        }
        crate::LOG!("declaring {}", ilit);
        self.mark_declared(ilit);
        let idx = self.vidx(ilit);
        self.imports.push(idx);
    }

    /// ('Internal::init_enqueue' in legacy/src/queue.cpp: enqueue a
    /// freshly activated variable at the beginning ('varprioritizeswap')
    /// or at the end of the VMTF queue.)
    pub fn init_enqueue(&mut self, idx: i32) {
        debug_assert!(self.flags(idx).active() || self.flags(idx).fixed());
        if self.opts.varprioritizeswap != 0 {
            crate::LOG!("enqueueing {} at the beginning", idx);
            self.links[idx as usize].prev = 0;
            if self.queue.first != 0 {
                let first = self.queue.first;
                debug_assert!(self.links[first as usize].prev == 0);
                self.links[first as usize].prev = idx;
                self.btab[idx as usize] = self.btab[first as usize] - 1;
            } else {
                debug_assert!(self.queue.last == 0);
                self.queue.last = idx;
                self.btab[idx as usize] = 0;
            }
            debug_assert!(self.btab[idx as usize] <= self.stats.vars_bumped);
            self.links[idx as usize].next = self.queue.first;
            self.queue.first = idx;
            crate::LOG!(
                "enqueueing {} at the beginning, next: {}, last: {}",
                idx,
                self.links[idx as usize].next,
                self.queue.last
            );
            // Due to interactions with IPASIR-UP, update every time.
            let last = self.queue.last;
            self.update_queue_unassigned(last);
        } else {
            crate::LOG!("enqueueing {} at the end", idx);
            self.links[idx as usize].next = 0;
            if self.queue.last != 0 {
                let last = self.queue.last;
                debug_assert!(self.links[last as usize].next == 0);
                self.links[last as usize].next = idx;
            } else {
                debug_assert!(self.queue.first == 0);
                self.queue.first = idx;
            }
            self.stats.vars_bumped += 1;
            self.btab[idx as usize] = self.stats.vars_bumped;
            self.links[idx as usize].prev = self.queue.last;
            self.queue.last = idx;
            let last = self.queue.last;
            self.update_queue_unassigned(last);
        }
    }

    /// ('Internal::check_queue' in legacy/src/queue.cpp; only checked
    /// in debug builds, as upstream.)
    pub fn check_queue(&mut self) {
        #[cfg(debug_assertions)]
        {
            let mut seen = vec![false; self.max_var as usize + 1];
            let mut res = self.queue.first;
            while res != 0 {
                let f = self.flags(res);
                debug_assert!(!f.declared() && !f.unused());
                seen[res as usize] = true;
                let next = self.links[res as usize].next;
                if next == 0 {
                    break;
                }
                debug_assert!(self.links[next as usize].prev == res);
                debug_assert!(self.btab[next as usize] > self.btab[res as usize]);
                res = next;
            }
            let mut res = self.queue.last;
            while res != self.queue.unassigned {
                let f = self.flags(res);
                debug_assert!(!f.declared() && !f.unused());
                debug_assert!(self.val(res) != 0);
                res = self.links[res as usize].prev;
                debug_assert!(res != 0);
            }
            for v in 1..=self.max_var {
                if self.active(v) {
                    debug_assert!(seen[v as usize]);
                }
            }
        }
    }

    /// ('Internal::activating_all_new_imported_literals' in
    /// legacy/src/internal.cpp: activate all variables queued in
    /// 'imports' by 'declare_variable'.)
    pub fn activating_all_new_imported_literals(&mut self) {
        crate::LOG!(self.imports.as_slice(), "activating all new variables");
        if self.imports.is_empty() {
            return;
        }
        let new_max_var = if self.opts.varindexorder != 0 {
            // Sort by external name ('i2e'); internal-only variables
            // without an external name sort as 0, as they have no
            // entry in the (merged) table here.
            let i2e = &self.i2e;
            self.imports.sort_by(|&l, &o| {
                let le = if (l as usize) < i2e.len() { i2e[l as usize] } else { 0 };
                let oe = if (o as usize) < i2e.len() { i2e[o as usize] } else { 0 };
                le.cmp(&oe)
            });
            *self.imports.last().unwrap()
        } else {
            *self.imports.iter().max().unwrap()
        };
        self.enlarge(new_max_var);

        if self.opts.varprioritizefirst == 0 {
            self.imports.reverse();
        }

        let imports = std::mem::take(&mut self.imports);
        let num_imports = imports.len() as i64;
        for idx in imports {
            debug_assert!(idx > 0);
            if self.flags(idx).unused() {
                // The user asked for it but did not put the literal in
                // any clause; we still should declare it (for future
                // use by the user).
                self.mark_declared(idx);
            }
            if self.flags(idx).fixed() {
                // For units we do not have to enqueue (in case we
                // backtracked and already added it).
                continue;
            }
            if self.flags(idx).declared() {
                self.mark_active(idx);
            }
            // Otherwise, reactivating literal.
            self.init_enqueue(idx);
            // Due to propagation and backtracking, the literal might
            // have already been added.
            if !self.scores.contains(idx as u32) {
                crate::LOG!("pushing {} to the scores", idx);
                self.scores.push_back(idx as u32);
            }
            debug_assert!(self.scores.contains(idx as u32));
            debug_assert!(self.flags(idx).active() || self.flags(idx).fixed());
        }

        self.stats.vars += num_imports;
        self.check_var_stats();
        #[cfg(debug_assertions)]
        {
            for c in self.clauses.clone() {
                if unsafe { (*c).garbage() } {
                    continue;
                }
                for lit in unsafe { (*c).lits().to_vec() } {
                    let f = self.flags(lit);
                    debug_assert!(f.active() || f.fixed() || f.eliminated());
                }
            }
            for v in 1..=self.max_var {
                let f = self.flags(v);
                debug_assert!(f.unused() || self.val(v) != 0 || self.scores.contains(v as u32));
                if f.unused() {
                    debug_assert!(!self.scores.contains(v as u32));
                }
            }
            self.check_queue();
        }
    }

    /// Externalize 'lit' for a callback, returning 0 for variables
    /// without an external name (extension variables, or internal-only
    /// variables of an 'Internal' used without the 'Solver' layer).
    /// Upstream asserts 'elit != 0' at the call sites; here the
    /// notification/export is simply skipped for unmapped literals.
    fn externalize_for_callback(&self, lit: i32) -> i32 {
        let idx = lit.unsigned_abs() as usize;
        if idx == 0 || idx >= self.i2e.len() {
            return 0;
        }
        let elit = self.i2e[idx];
        if elit == 0 {
            0
        } else if lit < 0 {
            -elit
        } else {
            elit
        }
    }

    /// ('External::export_learned_empty_clause' in
    /// legacy/src/external.cpp.)
    pub fn export_learned_empty_clause(&mut self) {
        let mut learner = match self.learner.take() {
            Some(learner) => learner,
            None => return,
        };
        if learner.learning(0) {
            crate::LOG!("exporting learned empty clause");
            learner.learn(0);
        } else {
            crate::LOG!("not exporting learned empty clause");
        }
        if self.learner.is_none() {
            self.learner = Some(learner);
        }
    }

    /// ('External::export_learned_unit_clause' in
    /// legacy/src/external.cpp, for an internal literal.)
    pub fn export_learned_unit_clause(&mut self, ilit: i32) {
        let mut learner = match self.learner.take() {
            Some(learner) => learner,
            None => return,
        };
        if learner.learning(1) {
            let elit = self.externalize_for_callback(ilit);
            debug_assert!(elit != 0, "learned unit clause over unmapped literal");
            crate::LOG!("exporting learned unit clause");
            learner.learn(elit);
            learner.learn(0);
        } else {
            crate::LOG!("not exporting learned unit clause");
        }
        if self.learner.is_none() {
            self.learner = Some(learner);
        }
    }

    /// ('External::export_learned_large_clause' in
    /// legacy/src/external.cpp, for internal literals.)
    pub fn export_learned_large_clause(&mut self, clause: &[i32]) {
        let mut learner = match self.learner.take() {
            Some(learner) => learner,
            None => return,
        };
        let size = clause.len();
        if learner.learning(size as i32) {
            crate::LOG!("exporting learned clause of size {}", size);
            for &ilit in clause {
                let elit = self.externalize_for_callback(ilit);
                debug_assert!(elit != 0, "learned clause over unmapped literal");
                learner.learn(elit);
            }
            learner.learn(0);
        } else {
            crate::LOG!("not exporting learned clause of size {}", size);
        }
        if self.learner.is_none() {
            self.learner = Some(learner);
        }
    }

    /// Mark a variable as fixed ('mark_fixed' in legacy/src/flags.cpp).
    pub fn mark_fixed(&mut self, lit: i32) {
        if self.fixed_listener.is_some() {
            // 'flags.cpp': notify before changing the status, unless
            // the external variable is an extension variable.
            let elit = self.externalize_for_callback(lit);
            if elit != 0 {
                let eidx = elit.unsigned_abs() as usize;
                let is_evar = eidx < self.ervars.len() && self.ervars[eidx];
                if !is_evar {
                    let mut listener = self.fixed_listener.take().unwrap();
                    listener.notify_fixed_assignment(elit);
                    if self.fixed_listener.is_none() {
                        self.fixed_listener = Some(listener);
                    }
                }
            }
        }
        if self.flags(lit).declared() {
            self.mark_active(lit);
        }
        {
            let f = self.flags_mut(lit);
            debug_assert!(f.status == Flags::ACTIVE);
            f.status = Flags::FIXED;
        }
        crate::LOG!("fixed {}", lit.abs());
        self.stats.vars_all_fixed += 1;
        self.stats.vars_now_fixed += 1;
        self.stats.vars_inactive += 1;
        debug_assert!(self.stats.vars_active > 0);
        self.stats.vars_active -= 1;
        debug_assert!(!self.active(lit));
        debug_assert!(self.flags(lit).fixed());

        if self.external_prop && self.private_steps {
            // If pre/inprocessing found a fixed assignment, we want the
            // propagator to know about it.  But at that point it is not
            // guaranteed to be already on the trail, so notification will
            // happen only later.
            debug_assert!(self.level == 0 || self.in_mode(Mode::Backbone));
        }
    }

    /// Variable bumping through exponential VSIDS (EVSIDS) as in MiniSAT
    /// ('use_scores' in C++).
    pub fn use_scores(&self) -> bool {
        self.opts.score != 0 && self.stable
    }

    /// Marked as assumption ('assumed' in C++).
    pub fn assumed(&self, lit: i32) -> bool {
        let f = self.flags(lit);
        let bit = crate::util::bign(lit);
        (f.assumed as u32 & bit) != 0
    }

    /// Mark a variable as substituted, i.e., it has been replaced by its
    /// representative during 'decompose' ('mark_substituted' in
    /// legacy/src/flags.cpp).
    pub fn mark_substituted(&mut self, lit: i32) {
        {
            let f = self.flags_mut(lit);
            debug_assert!(f.status == Flags::ACTIVE);
            f.status = Flags::SUBSTITUTED;
        }
        crate::LOG!("substituted {}", lit.abs());
        self.stats.vars_all_substituted += 1;
        self.stats.vars_now_substituted += 1;
        self.stats.vars_inactive += 1;
        debug_assert!(self.stats.vars_active > 0);
        self.stats.vars_active -= 1;
        debug_assert!(!self.active(lit));
        debug_assert!(self.flags(lit).substituted());
    }

    /// Update queue to point to last potentially still unassigned variable.
    /// All variables after 'queue.unassigned' in bump order are assumed to be
    /// assigned.  Then update the 'queue.bumped' field and log it.  This is
    /// inlined here since it occurs in several inner loops
    /// ('update_queue_unassigned' in C++).
    pub fn update_queue_unassigned(&mut self, idx: i32) {
        debug_assert!(0 < idx);
        debug_assert!(idx <= self.max_var);
        self.queue.unassigned = idx;
        self.queue.bumped = self.btab[idx as usize];
        crate::LOG!("queue unassigned now {} bumped {}", idx, self.btab[idx as usize]);
    }

    /*--------------------------------------------------------------------*/
    // Online proof checking ('Internal::new_proof_on_demand',
    // 'Internal::force_lrat', 'Internal::resize_unit_clause_idx',
    // 'Internal::check' and the tracing helpers in
    // legacy/src/proof.cpp).  Private copies of the first three also
    // exist in 'solver.rs' for the file-tracer path, following the
    // established 'solver_*' duplication pattern there.
    //
    // Deviation (event delivery): upstream connects the checkers
    // directly to 'Proof' (virtual 'Tracer' dispatch).  Here
    // 'Proof' only dispatches to the sealed 'AnyTracer' enum of
    // file tracers, so each checker is instead driven through a
    // 'FratTracer' carrier connected to 'Proof' in its place (see
    // the header comments in 'checker.rs'/'lratchecker.rs'): the
    // carrier serialises the proof events to a temporary file and
    // 'sync_checkers' replays them into the checkers at the sync
    // hooks in this file ('analyze_wrapper', the preprocessing
    // rounds and 'finalize').  The checkers themselves are owned
    // through 'stat_tracers' (in upstream order: LRAT checker first
    // when 'checkproof > 1', then the DRAT checker when
    // 'checkproof' is 1 or 3) as 'ProofChecker' boxes and dropped
    // with 'Internal'.

    /// ('Internal::new_proof_on_demand' in legacy/src/proof.cpp.)
    pub fn new_proof_on_demand(&mut self) {
        if self.proof == 0 {
            crate::LOG!("connecting proof to internal solver");
            let ptr = self as *mut Internal;
            self.proof =
                Box::into_raw(Box::new(crate::proof::Proof::new(ptr))) as usize;
        }
    }

    /// ('Internal::force_lrat' in legacy/src/proof.cpp.)
    pub fn force_lrat(&mut self) {
        if self.lrat {
            return;
        }
        debug_assert!(self.proof != 0);
        self.lrat = true;
    }

    /// ('Internal::resize_unit_clause_idx' in legacy/src/proof.cpp.)
    pub fn resize_unit_clause_idx(&mut self) {
        let new_vsize = if self.vsize > 0 {
            2 * self.vsize
        } else {
            1 + self.max_var.max(0) as usize
        };
        if self.unit_clauses_idx.len() < 2 * new_vsize {
            self.unit_clauses_idx.resize(2 * new_vsize, 0);
        }
    }

    /// ('Internal::check' in legacy/src/proof.cpp: enable online
    /// proof checking by connecting the checkers selected by
    /// 'opts.checkproof'.)  Called from
    /// 'Solver::transition_to_steady_state' when leaving the
    /// CONFIGURING state with 'opts.check' and 'opts.checkproof'
    /// enabled.
    pub fn check(&mut self) {
        self.new_proof_on_demand();
        let proof_ptr = self.proof as *mut crate::proof::Proof;
        if self.opts.checkproof > 1 {
            let ptr = self as *mut Internal;
            let mut lratchecker =
                Box::new(crate::lratchecker::LratChecker::new(ptr));
            crate::LOG!("PROOF connecting LRAT proof checker");
            self.force_lrat();
            self.frat = true;
            self.resize_unit_clause_idx();
            lratchecker.connect_carrier(proof_ptr);
            self.stat_tracers.push(ProofChecker::Lrat(lratchecker));
        }
        if self.opts.checkproof == 1 || self.opts.checkproof == 3 {
            let ptr = self as *mut Internal;
            let mut checker = Box::new(crate::checker::Checker::new(ptr));
            crate::LOG!("PROOF connecting proof checker");
            checker.connect_carrier(proof_ptr);
            self.stat_tracers.push(ProofChecker::Drat(checker));
        }
    }

    /// Replay all proof events buffered in the checker carriers
    /// since the last sync into the connected checkers (the
    /// carrier-feed deviation documented above).  A no-op when no
    /// checker is connected, i.e. on the default path.
    pub fn sync_checkers(&mut self) {
        if self.stat_tracers.is_empty() {
            return;
        }
        let mut idx = 0usize;
        if self.opts.checkproof > 1 {
            if idx < self.stat_tracers.len() {
                self.stat_tracers[idx].sync_carrier();
            }
            idx += 1;
        }
        if self.opts.checkproof == 1 || self.opts.checkproof == 3 {
            if idx < self.stat_tracers.len() {
                self.stat_tracers[idx].sync_carrier();
            }
        }
    }
}

impl Default for Internal {
    fn default() -> Self {
        Internal {
            mode: Mode::Search as i32,
            tier1: [2, 2],
            tier2: [6, 6],
            unsat: false,
            iterating: false,
            localsearching: false,
            lookingahead: false,
            preprocessing: false,
            protected_reasons: false,
            force_saved_phase: false,
            searching_lucky_phases: false,
            stable: false,
            reported: false,
            external_prop: false,
            did_external_prop: false,
            external_prop_is_lazy: true,
            forced_backt_allowed: false,
            private_steps: false,
            out_of_order_level: -1,
            out_of_order_trail: -1,
            rephased: 0,
            reluctant: Reluctant::default(),
            vsize: 0,
            max_var: 0,
            clause_id: 0,
            original_id: 0,
            reserved_ids: 0,
            conflict_id: 0,
            saved_decisions: 0,
            concluded: false,
            conclusion: Vec::new(),
            unit_clauses_idx: Vec::new(),
            lrat_chain: Vec::new(),
            mini_chain: Vec::new(),
            minimize_chain: Vec::new(),
            unit_chain: Vec::new(),
            inst_chain: Vec::new(),
            probehbr_chains: Vec::new(),
            lrat: false,
            frat: false,
            new_binary_since_dedup: true,
            level: 0,
            phases: Phases::default(),
            vals: Vals::default(),
            marks: Vec::new(),
            frozentab: Vec::new(),
            ext_frozentab: Vec::new(),
            i2e: Vec::new(),
            relevanttab: Vec::new(),
            e2i: Vec::new(),
            ervars: Vec::new(),
            is_observed: Vec::new(),
            propagator: 0,
            terminator: None,
            learner: None,
            fixed_listener: None,
            external_propagator: None,
            external_callback_depth: 0,
            pending_external_notifications: Vec::new(),
            forgettable_original: std::collections::HashMap::new(),
            queue: Queue::default(),
            links: Links::default(),
            score_inc: 1.0,
            // 'scores (score_smaller (this))' upstream; see
            // 'ScoreSmaller::embedded' in score.rs for why the
            // comparator starts unbound and is rebound by
            // 'DerefMut::deref_mut' below.
            base: InternalBase {
                scores: ScoreSchedule::new(ScoreSmaller::embedded()),
            },
            stab: Vec::new(),
            vtab: Vec::new(),
            parents: Vec::new(),
            ftab: Vec::new(),
            btab: Vec::new(),
            gtab: Vec::new(),
            otab: Vec::new(),
            rtab: Vec::new(),
            ptab: Vec::new(),
            ntab: Vec::new(),
            big: Vec::new(),
            wtab: Vec::new(),
            conflict: std::ptr::null_mut(),
            ignore: std::ptr::null_mut(),
            dummy_binary: std::ptr::null_mut(),
            newest_clause: std::ptr::null_mut(),
            force_no_backtrack: false,
            from_propagator: false,
            ext_clause_forgettable: false,
            changed_val: 0,
            notified: 0,
            notified_level: 0,
            probe_reason: std::ptr::null_mut(),
            propagated: 0,
            propagated2: 0,
            propergated: 0,
            best_assigned: 0,
            target_assigned: 0,
            no_conflict_until: 0,
            trail: Vec::new(),
            clause: Vec::new(),
            extension: Vec::new(),
            tainted: Vec::new(),
            witness: Vec::new(),
            ext_units: Vec::new(),
            ext_flags: Vec::new(),
            eclause: Vec::new(),
            ext_max_var: 0,
            extended: false,
            solution: Vec::new(),
            solution_size: 0,
            assumptions: Vec::new(),
            constraint: Vec::new(),
            unsat_constraint: false,
            marked_failed: true,
            original: Vec::new(),
            levels: Vec::new(),
            analyzed: Vec::new(),
            unit_analyzed: Vec::new(),
            sign_marked: Vec::new(),
            minimized: Vec::new(),
            shrinkable: Vec::new(),
            sort_pairs: Vec::new(),
            reap: Reap::default(),
            factorcheckdone: false,
            sweep_schedule: Vec::new(),
            sweep_incomplete: false,
            randomized_deciding: 0,
            imports: Vec::new(),
            cittent: 0,
            num_assigned: 0,
            probes: Vec::new(),
            control: vec![Level::default()],
            clauses: Vec::new(),
            averages: Averages::default(),
            delay: [Delay::default(); 2],
            congruence_delay: Delay::default(),
            lim: Limit::default(),
            last: Last::default(),
            inc: Inc::default(),
            delaying_vivify_irredundant: Delay::default(),
            delaying_sweep: Delay::default(),
            proof: 0,
            tracers: Vec::new(),
            file_tracers: Vec::new(),
            stat_tracers: Vec::new(),
            opts: Options::new(std::ptr::null_mut()),
            stats: Stats::new(),
            profiles: Profiles::new(),
            arena: Arena::new(),
            error_message: Format::new(),
            prefix: "c ".to_string(),
            internal: 0,
            external: 0,
            termination_forced: false,
            walk_stop: None,
        }
    }
}

impl Internal {
    pub fn new() -> Self {
        Self::default()
    }
}

/*========================================================================*/
//
// Solve entry points, ported from legacy/src/internal.cpp (the main search
// loop and its helpers: 'Internal::solve', 'cdcl_loop_with_inprocessing',
// 'propagate_assumptions', 'already_solved', 'restore_clauses',
// 'init_search_limits', 'init_preprocessing_limits', 'preprocess*',
// 'local_search*', 'try_to_satisfy_formula_by_saved_phases',
// 'produce_failed_assumptions', 'lookahead', 'solve_and_generate_cubes',
// 'finalize', 'implied') plus the inline helpers from 'internal.hpp'
// ('search_limits_hit') and 'limit.cpp' ('limit'/'reset_limits') and
// 'clause.cpp' ('decay_clauses_upon_incremental_clauses'), which were
// missing as 'Internal' methods in this port.
//
// Deviations from the C++ version, following the other ported modules:
//  * 'activating_all_new_imported_literals' is implemented on
//    'Internal' (see the declaration/activation section above) and
//    called at the upstream call sites in 'propagate_assumptions',
//    'solve', 'solve_and_generate_cubes' and 'lookahead' below.
//  * Profiling scopes ('PROFILE_SCOPE') are not ported.
//  * 'lim.lucky' has no field in 'limit.rs', so 'run_lucky' in 'solve' is
//    always true (the C++ default 'lim.lucky == 0' also makes the first
//    call run lucky) and 'lucky_phases' is called without its
//    'update_limits' argument, as in 'lucky.rs'.
//  * 'local_search_round' uses the 'walkmineffinit'/'walkalgo' options
//    ('options.rs' now carries the post-3.1.0 option set).
//  * 'stats.stable_phases_current' is reset in 'init_search_limits'
//    (post-3.1.0 split from 'stable_phases_total').
//  * 'check_solve_result' style checking is not done here (the external
//    clause lists needed for it are not kept in this port); see
//    'solver.rs'.
//
/*------------------------------------------------------------------------*/

impl Internal {
    /// ('limit' in legacy/src/limit.cpp, delegating to the free functions
    /// in 'limit.rs'.)
    pub fn limit(&mut self, name: &str, val: i32) -> bool {
        crate::limit::limit(&mut self.lim, &mut self.inc, name, val)
    }

    /// ('is_valid_limit' in legacy/src/limit.cpp.)
    pub fn is_valid_limit(name: &str) -> bool {
        crate::limit::is_valid_limit(name)
    }

    /// ('reset_limits' in legacy/src/limit.cpp.)
    pub fn reset_limits(&mut self) {
        crate::limit::reset_limits(&mut self.lim, &mut self.inc);
    }

    /// 'Internal::scale' of 'limit.cpp' (canonical home; formerly the
    /// identical private 'elim_scale' copy in 'elim.rs' and the
    /// 'scale_for_limits' copy here): scale 'v' relative to the
    /// clause/variable ratio (via the free 'limit::scale').
    pub(crate) fn scale(&self, v: f64) -> f64 {
        let ratio = crate::util::relative(
            self.stats.clauses_now_irr as f64,
            self.stats.vars_active as f64,
        );
        crate::limit::scale(v, ratio)
    }

    /// ('search_limits_hit' in legacy/src/internal.hpp.)
    pub fn search_limits_hit(&mut self) -> bool {
        debug_assert!(!self.preprocessing);
        debug_assert!(!self.localsearching);

        if self.lim.conflicts >= 0 && self.stats.conflicts >= self.lim.conflicts {
            crate::LOG!("conflict limit {} reached", self.lim.conflicts);
            return true;
        }
        if self.lim.decisions >= 0 && self.stats.decisions >= self.lim.decisions {
            crate::LOG!("decision limit {} reached", self.lim.decisions);
            return true;
        }
        if self.lim.ticks >= 0
            && self.stats.ticks_search_unstable + self.stats.ticks_search_stable >= self.lim.ticks
        {
            crate::LOG!("ticks limit {} reached", self.lim.ticks);
            return true;
        }
        false
    }

    // Wrappers dispatching on the stable/unstable mode ('*_wrapper' in
    // legacy/src/internal.cpp, in the profiling build there).
    pub fn propagate_wrapper(&mut self) -> bool {
        if self.stable {
            self.propagate_stable()
        } else {
            self.propagate_unstable()
        }
    }

    pub fn analyze_wrapper(&mut self) {
        if self.learner.is_none() {
            if self.stable {
                self.analyze_stable()
            } else {
                self.analyze_unstable()
            }
            // Replay the just-streamed learned clauses (if any) into
            // the online proof checkers (see 'sync_checkers').
            self.sync_checkers();
            return;
        }
        // Mirror of the learner export points in upstream
        // 'analyze.cpp' (learned empty clause at the root-level
        // conflict and in 'lazy_external_up_out_of_order_clause',
        // learned large/unit clause after minimization/shrinking of
        // the 1st UIP clause).  Deviation: 'analyze.rs' is outside
        // the files editable for this task, so the export is
        // reconstructed post-hoc here from the clauses created by
        // this 'analyze' call (new redundant clauses with a fresh
        // clause id, a 1st-UIP learned unit detected via the fixed
        // flags, and the empty clause via the 'unsat' transition).
        // Downsides versus upstream: the learner observes the
        // post-analysis state (after backjumping/assignment and
        // eager subsumption) instead of the minimized clause at
        // export time, learned units from 'backbone.rs' are not
        // exported (that file is likewise outside this task's
        // scope), and the direct 'analyze' calls in 'lucky.rs' /
        // 'walk.rs' bypass this wrapper (upstream exports inside
        // 'analyze' itself, so those paths export there).
        let clause_id_before = self.clause_id;
        let unsat_before = self.unsat;
        let learned_clauses_before = self.stats.learned_clauses;
        let learned_units_before = self.stats.learned_units;
        let fixed_before: Vec<bool> =
            self.ftab.iter().skip(1).map(|f| f.fixed()).collect();

        if self.stable {
            self.analyze_stable()
        } else {
            self.analyze_unstable()
        }

        let mut new_clauses: Vec<(i64, Vec<i32>)> = Vec::new();
        for &c in &self.clauses {
            if c.is_null() {
                continue;
            }
            let (id, redundant, garbage, lits) = unsafe {
                (
                    (*c).id,
                    (*c).redundant(),
                    (*c).garbage(),
                    (*c).lits().to_vec(),
                )
            };
            if id > clause_id_before && redundant && !garbage && lits.len() >= 2 {
                new_clauses.push((id, lits));
            }
        }
        new_clauses.sort_by_key(|&(id, _)| id);
        for (_, lits) in &new_clauses {
            self.export_learned_large_clause(lits);
        }

        if self.stats.learned_clauses > learned_clauses_before
            && self.stats.learned_units > learned_units_before
        {
            for idx in 1..=self.max_var {
                let pos = (idx - 1) as usize;
                if pos < fixed_before.len()
                    && !fixed_before[pos]
                    && self.flags(idx).fixed()
                {
                    let lit = if self.val(idx) < 0 { -idx } else { idx };
                    self.export_learned_unit_clause(lit);
                }
            }
        }

        if self.unsat && !unsat_before {
            self.export_learned_empty_clause();
        }
        // Replay the just-streamed learned clauses (if any) into
        // the online proof checkers (see 'sync_checkers').
        self.sync_checkers();
    }

    pub fn decide_wrapper(&mut self) -> i32 {
        if self.stable {
            self.decide_stable()
        } else {
            self.decide_unstable()
        }
    }

    /// ('already_solved' in legacy/src/internal.cpp.)
    pub fn already_solved(&mut self) -> i32 {
        let mut res = 0;
        if self.unsat || self.unsat_constraint {
            crate::LOG!("already inconsistent");
            res = 20;
        } else {
            if self.level != 0 && self.opts.ilb == 0 {
                self.backtrack(0);
            }
            if self.level == 0 && !self.propagate() {
                crate::LOG!("root level propagation produces conflict");
                self.learn_empty_clause();
                res = 20;
            }
            if self.max_var == 0 && res == 0 {
                res = 10;
            }
        }
        res
    }

    /// ('Internal::restore_clauses' in legacy/src/internal.cpp, calling
    /// the external restore ported in 'restore.rs' as 'restore_clauses'.)
    pub fn restore_clauses_before_solve(&mut self) -> i32 {
        if self.opts.restoreall == 0 && self.tainted.is_empty() {
            crate::LOG!("no tainted literals and nothing to restore");
            self.report('*', 0);
            return 0;
        }
        self.report('+', 0);
        if self.opts.restoreall != 0 || !self.tainted.is_empty() {
            self.restore_clauses();
        }
        self.report('r', 0);
        if !self.unsat && self.level == 0 && !self.propagate() {
            crate::LOG!("root level propagation after restore produces conflict");
            self.learn_empty_clause();
            return 20;
        }
        0
    }

    /// ('init_preprocessing_limits' in legacy/src/internal.cpp.)
    pub fn init_preprocessing_limits(&mut self) {
        let incremental = self.lim.initialized;
        if incremental {
            crate::LOG!("reinitializing preprocessing limits incrementally");
        } else {
            crate::LOG!("initializing preprocessing limits and increments");
        }

        if !incremental {
            self.last.elim.marked = -1;
            self.lim.elim =
                self.stats.conflicts + self.scale(self.opts.elimint as f64) as i64;
        }
        crate::LOG!(
            "elim limit {} after {} conflicts",
            self.lim.elim,
            self.lim.elim - self.stats.conflicts
        );

        // Initialize and reset elimination bounds in any case.
        self.lim.elimbound = self.opts.elimboundmin as i64;
        crate::LOG!("elimination bound {}", self.lim.elimbound);

        if !incremental {
            self.last.ternary.marked = -1;
            self.lim.compact = self.stats.conflicts + self.opts.compactint as i64;
            crate::LOG!(
                "initial compact limit {} increment {}",
                self.lim.compact,
                self.lim.compact - self.stats.conflicts
            );
        }

        if !incremental {
            let mut delta = if self.stats.clauses_now_irr != 0 {
                (self.stats.clauses_now_irr as f64).log10()
            } else {
                100.0
            };
            delta *= delta;
            self.lim.inprobe =
                self.stats.conflicts + (self.opts.inprobeint as f64 * delta) as i64;
        }
        crate::LOG!(
            "probe limit {} after {} conflicts",
            self.lim.inprobe,
            self.lim.inprobe - self.stats.conflicts
        );

        if !incremental {
            self.lim.condition = self.stats.conflicts + self.opts.conditionint as i64;
        }
        crate::LOG!(
            "condition limit {} increment {}",
            self.lim.condition,
            self.lim.condition - self.stats.conflicts
        );

        if self.inc.preprocessing <= 0 {
            self.lim.preprocessing = 0;
            crate::LOG!("no preprocessing");
        } else {
            self.lim.preprocessing = self.inc.preprocessing;
            crate::LOG!(
                "limiting to {} preprocessing rounds",
                self.lim.preprocessing
            );
        }
    }

    /// ('init_search_limits' in legacy/src/internal.cpp.)
    pub fn init_search_limits(&mut self) {
        let incremental = self.lim.initialized;
        if incremental {
            crate::LOG!("reinitializing search limits incrementally");
        } else {
            crate::LOG!("initializing search limits and increments");
        }

        if !incremental {
            self.last.reduce.conflicts = -1;
            self.lim.reduce = self.stats.conflicts + self.opts.reduceinit as i64;
        }
        crate::LOG!(
            "reduce limit {} after {} conflicts",
            self.lim.reduce,
            self.lim.reduce - self.stats.conflicts
        );

        if !incremental {
            self.lim.flush = self.opts.flushint as i64;
            self.inc.flush = self.opts.flushint as i64;
        }
        crate::LOG!(
            "flush limit {} interval {}",
            self.lim.flush,
            self.inc.flush
        );

        // Initialize or reset 'rephase' limits in any case.
        self.lim.rephase = self.stats.conflicts + self.opts.rephaseint as i64;
        self.lim.rephased = [0, 0];
        self.last.stabilize.rephased = 0;
        crate::LOG!(
            "new rephase limit {} after {} conflicts",
            self.lim.rephase,
            self.lim.rephase - self.stats.conflicts
        );

        // Initialize or reset 'restart' limits in any case.
        self.lim.restart = self.stats.conflicts + self.opts.restartint as i64;
        crate::LOG!(
            "new restart limit {} increment {}",
            self.lim.restart,
            self.lim.restart - self.stats.conflicts
        );

        if !incremental {
            self.stable = self.opts.stabilize != 0 && self.opts.stabilizeonly != 0;
            if self.stable {
                crate::LOG!("starting in always forced stable phase");
            } else {
                crate::LOG!("starting in default non-stable phase");
            }
            self.init_averages();
        } else if self.opts.stabilize != 0 && self.opts.stabilizeonly != 0 {
            crate::LOG!("keeping always forced stable phase");
            debug_assert!(self.stable);
        } else if self.stable {
            crate::LOG!("switching back to default non-stable phase");
            self.stable = false;
            self.swap_averages();
        } else {
            crate::LOG!("keeping non-stable phase");
        }

        self.inc.stabilize = 0;
        self.last.stabilize.conflicts = self.stats.conflicts;
        self.lim.stabilize = self.stats.conflicts + self.opts.stabilizeinit as i64;
        self.last.stabilize.ticks = self.stats.ticks_search_unstable;
        self.stats.stable_phases_current = 0;
        crate::LOG!(
            "new ticks-based stabilize limit {} after {} conflicts",
            self.lim.stabilize,
            self.opts.stabilizeinit
        );

        if self.opts.stabilize != 0 && self.opts.reluctant != 0 && self.opts.reluctantint != 0 {
            crate::LOG!(
                "new restart reluctant doubling sequence period {}",
                self.opts.reluctant
            );
            self.reluctant
                .enable(self.opts.reluctantint, self.opts.reluctantmax as i64);
        } else {
            self.reluctant.disable();
        }

        // Conflict and decision limits.
        if self.inc.conflicts < 0 {
            self.lim.conflicts = -1;
            crate::LOG!("no limit on conflicts");
        } else {
            self.lim.conflicts = self.stats.conflicts + self.inc.conflicts;
            crate::LOG!(
                "conflict limit after {} conflicts at {} conflicts",
                self.inc.conflicts,
                self.lim.conflicts
            );
        }

        if self.inc.decisions < 0 {
            self.lim.decisions = -1;
            crate::LOG!("no limit on decisions");
        } else {
            self.lim.decisions = self.stats.decisions + self.inc.decisions;
            crate::LOG!(
                "decision limit after {} decisions at {} decisions",
                self.inc.decisions,
                self.lim.decisions
            );
        }

        if self.inc.ticks < 0 {
            self.lim.ticks = -1;
            crate::LOG!("no limit on ticks");
        } else {
            self.lim.ticks =
                self.stats.ticks_search_unstable + self.stats.ticks_search_stable + self.inc.ticks;
            crate::LOG!(
                "ticks limit after {} ticks at {} ticks",
                self.inc.ticks,
                self.lim.ticks
            );
        }

        if self.inc.localsearch <= 0 {
            self.lim.localsearch = 0;
            crate::LOG!("no local search");
        } else {
            self.lim.localsearch = self.inc.localsearch;
            crate::LOG!(
                "limiting to {} local search rounds",
                self.lim.localsearch
            );
        }

        if incremental && self.opts.recomputetier != 0 {
            for m in 0..2 {
                for u in self.stats.used[m].iter_mut() {
                    *u = 0;
                }
            }
            self.stats.bump_used = vec![0, 0];
            for u in 0..2 {
                self.tier1[u] = std::cmp::max(
                    self.tier1[u],
                    if self.opts.tier1minglue != 0 {
                        self.opts.tier1minglue
                    } else {
                        2
                    },
                );
                self.tier2[u] = std::cmp::max(
                    self.tier2[u],
                    if self.opts.tier2minglue != 0 {
                        self.opts.tier2minglue
                    } else {
                        6
                    },
                );
            }
            self.stats.recomputed_tiers = 0;
        }

        if incremental {
            self.last.incremental_decay.last_id = 0;
        } else {
            self.lim.incremental_decay = self.opts.incdecayint as i64;
        }

        if !incremental {
            self.lim.random_decision = self.stats.conflicts + self.opts.randecinit as i64;
        }
        crate::LOG!(
            "randomize decision limit {} after {} conflicts",
            self.lim.random_decision,
            self.lim.random_decision - self.stats.conflicts
        );

        self.lim.initialized = true;
    }

    /// ('preprocess_round' in legacy/src/internal.cpp.)
    pub fn preprocess_round(&mut self, round: i32, triggered: &mut bool) -> bool {
        let _ = round;
        if self.unsat {
            return false;
        }
        if self.max_var == 0 {
            return false;
        }
        if self.terminated_asynchronously() {
            return false;
        }
        if !*triggered {
            self.report('(', 0);
            *triggered = true;
        }
        let before_vars = self.stats.vars_active;
        let before_clauses = self.stats.clauses_now_irr;
        self.stats.preprocessings += 1;
        debug_assert!(!self.preprocessing);
        self.preprocessing = true;
        crate::PHASE!(
            "preprocessing",
            self.stats.preprocessings,
            "starting round {} with {} variables and {} clauses",
            round,
            before_vars,
            before_clauses
        );
        let old_elimbound = self.lim.elimbound;
        let old_eliminated = self.stats.vars_all_elim;
        if self.opts.inprobing != 0 {
            self.inprobe(false);
        }
        if self.opts.elim != 0 {
            self.elim(false);
        }
        if self.opts.condition != 0 {
            self.condition(false);
        }
        let after_vars = self.stats.vars_active;
        let after_clauses = self.stats.clauses_now_irr;
        debug_assert!(self.preprocessing);
        self.preprocessing = false;
        crate::PHASE!(
            "preprocessing",
            self.stats.preprocessings,
            "finished round {} with {} variables and {} clauses",
            round,
            after_vars,
            after_clauses
        );
        self.report('P', 0);
        // Replay this round's streamed proof events (probing and
        // elimination resolvents) into the online proof checkers.
        self.sync_checkers();
        if self.unsat {
            return false;
        }
        if after_vars != before_vars {
            return true;
        }
        if old_elimbound < self.lim.elimbound {
            return true;
        }
        if old_eliminated < self.stats.vars_all_elim {
            return true;
        }
        false
    }

    /// ('preprocess_quickly' in legacy/src/internal.cpp.)
    pub fn preprocess_quickly(&mut self, always: bool, triggered: &mut bool) {
        if self.unsat {
            return;
        }
        if self.max_var == 0 {
            return;
        }
        if self.terminated_asynchronously() {
            return;
        }
        if self.opts.preprocesslight == 0 {
            return;
        }
        if !always && self.stats.searches > 1 {
            return;
        }
        let before_vars = self.stats.vars_active;
        let before_clauses = self.stats.clauses_now_irr;
        debug_assert!(!self.preprocessing);
        self.preprocessing = true;
        *triggered = true;
        self.report('(', 0);
        crate::PHASE!(
            "preprocessing",
            self.stats.preprocessings,
            "starting with {} variables and {} clauses",
            before_vars,
            before_clauses
        );
        if self.extract_gates(true) {
            self.decompose();
        }
        self.binary_clauses_backbone();
        if self.sweep() {
            self.decompose();
        }
        self.mark_duplicated_binary_clauses_as_garbage();
        self.factor();

        if self.opts.fastelim != 0 {
            self.elimfast();
        }
        let after_vars = self.stats.vars_active;
        let after_clauses = self.stats.clauses_now_irr;
        debug_assert!(self.preprocessing);
        self.preprocessing = false;
        crate::PHASE!(
            "preprocessing",
            self.stats.preprocessings,
            "finished with {} variables and {} clauses",
            after_vars,
            after_clauses
        );
        self.report('P', 0);
        // Replay this round's streamed proof events (gate
        // extraction, sweep, factorization and fast elimination)
        // into the online proof checkers.
        self.sync_checkers();
    }

    /// ('preprocess' in legacy/src/internal.cpp.)
    pub fn preprocess(&mut self, always: bool) -> i32 {
        let mut triggered = false;

        if self.opts.deduplicateallinit != 0 && self.stats.deduplicate_rounds == 0 {
            self.deduplicate_all_clauses();
        }
        self.preprocess_quickly(always, &mut triggered);
        let mut i = 0;
        while i < self.lim.preprocessing {
            if !self.preprocess_round(i as i32, &mut triggered) {
                break;
            }
            i += 1;
        }
        if triggered {
            self.report(')', 0);
        }
        if self.unsat {
            return 20;
        }
        0
    }

    /*--------------------------------------------------------------------*/

    /// ('try_to_satisfy_formula_by_saved_phases' in
    /// legacy/src/internal.cpp.)
    pub fn try_to_satisfy_formula_by_saved_phases(&mut self) -> i32 {
        crate::LOG!("satisfying formula by saved phases");
        debug_assert_eq!(self.level, 0);
        debug_assert!(!self.force_saved_phase);
        debug_assert_eq!(self.propagated, self.trail.len());
        self.force_saved_phase = true;
        if self.external_prop {
            debug_assert_eq!(self.level, 0);
            crate::LOG!("external notifications are turned off during preprocessing.");
            self.private_steps = true;
        }
        let mut res = 0;
        while res == 0 {
            if self.satisfied() {
                crate::LOG!("formula indeed satisfied by saved phases");
                res = 10;
            } else if self.decide() != 0 {
                crate::LOG!("inconsistent assumptions with redundant clauses and phases");
                res = 20;
            } else if !self.propagate() {
                crate::LOG!("saved phases do not satisfy redundant clauses");
                debug_assert!(self.level > 0);
                self.backtrack(0);
                self.conflict = std::ptr::null_mut(); // ignore conflict
                debug_assert_eq!(res, 0);
                break;
            }
        }
        debug_assert!(self.force_saved_phase);
        self.force_saved_phase = false;
        if self.external_prop {
            self.private_steps = false;
            crate::LOG!("external notifications are turned back on.");
            if self.level == 0 {
                self.notify_assignments(); // In case fixed assignments were found.
            } else {
                self.renotify_trail_after_local_search();
            }
        }
        res
    }

    /// ('produce_failed_assumptions' in legacy/src/internal.cpp; called
    /// through the external propagator paths in C++.)
    pub fn produce_failed_assumptions(&mut self) {
        crate::LOG!("producing failed assumptions");
        debug_assert_eq!(self.level, 0);
        debug_assert!(!self.assumptions.is_empty());
        while !self.unsat {
            debug_assert!(!self.satisfied());
            self.notify_assignments();
            if self.decide() != 0 {
                break;
            }
            while !self.unsat && !self.propagate() {
                self.analyze_wrapper();
            }
        }
        self.notify_assignments();
        if self.unsat {
            crate::LOG!("formula is actually unsatisfiable unconditionally");
        } else {
            crate::LOG!("assumptions indeed failing");
        }
    }

    /// ('local_search_round' in legacy/src/internal.cpp.)
    pub fn local_search_round(&mut self, round: i32) -> i32 {
        debug_assert!(round > 0);
        if self.unsat {
            return 0;
        }
        if self.max_var == 0 {
            return 0;
        }
        if self.terminated_asynchronously() {
            return 0;
        }
        self.set_mode(Mode::Walk);
        debug_assert!(!self.localsearching);
        self.localsearching = true;

        // Determine propagation limit quadratically scaled with rounds.
        let mut limit: i64 = self.opts.walkmineffinit as i64;
        limit *= round as i64;
        if i64::MAX / round as i64 > limit {
            limit *= round as i64;
        } else {
            limit = i64::MAX;
        }

        let res = if self.opts.walkalgo == 1 {
            self.walk_ddfw_round(limit, true)
        } else {
            self.walk_round(limit, true)
        };

        debug_assert!(self.localsearching);
        self.localsearching = false;
        self.reset_mode(Mode::Walk);
        self.report('L', 0);

        res
    }

    /// ('local_search' in legacy/src/internal.cpp.)
    pub fn local_search(&mut self) -> i32 {
        if self.unsat {
            return 0;
        }
        if self.max_var == 0 {
            return 0;
        }
        if self.opts.walk == 0 {
            return 0;
        }
        if !self.constraint.is_empty() {
            return 0;
        }
        if self.lim.localsearch == 0 {
            return 0;
        }

        let mut res = 0;
        debug_assert!(self.imports.is_empty());
        debug_assert_eq!(self.level, 0);

        let mut i = 1;
        while res == 0 && i <= self.lim.localsearch {
            res = self.local_search_round(i as i32);
            i += 1;
        }

        if res == 10 {
            crate::LOG!("local search determined formula to be satisfiable");
            debug_assert_eq!(self.stats.walk_minimum, 0);
            res = self.try_to_satisfy_formula_by_saved_phases();
        } else if res == 20 {
            crate::LOG!("local search determined assumptions to be inconsistent");
            debug_assert!(!self.assumptions.is_empty());
        }

        res
    }

    /// ('decay_clauses_upon_incremental_clauses' in
    /// legacy/src/clause.cpp; kept in this solve section of
    /// 'internal.rs' rather than in 'clause.rs'.)
    pub fn decay_clauses_upon_incremental_clauses(&mut self) {
        if self.opts.incdecay == 0 {
            return;
        }
        if self.stats.searches == 0 {
            return;
        }
        if self.stats.conflicts < self.lim.incremental_decay {
            return;
        }

        crate::PHASE!(
            "decay",
            self.stats.incremental_decay,
            "decaying clauses with next decaying at conflict {} (after the next incremental call)",
            self.lim.incremental_decay
        );

        let clauses = self.clauses.clone();
        for c in clauses {
            if unsafe { (*c).garbage() } || !unsafe { (*c).redundant() } {
                continue;
            }
            if unsafe { (*c).id } >= self.last.incremental_decay.last_id {
                continue;
            }
            match self.opts.incdecay {
                1 => unsafe {
                    (*c).glue += 1;
                },
                2 => {
                    if unsafe { (*c).glue } < self.tier1[0] {
                        unsafe {
                            (*c).used = 1;
                        }
                    }
                }
                3 => {
                    if unsafe { (*c).glue } < self.tier1[0] {
                        unsafe {
                            (*c).used = 1;
                        }
                    }
                    unsafe {
                        (*c).glue += 1;
                    }
                }
                _ => {}
            }
        }

        self.lim.incremental_decay += self.stats.conflicts + self.opts.incdecayint as i64;
        self.stats.incremental_decay += 1;
        self.last.incremental_decay.last_id = self.clause_id;
    }

    /*--------------------------------------------------------------------*/

    /// ('cdcl_loop_with_inprocessing' in legacy/src/internal.cpp: the
    /// main CDCL search loop with interleaved inprocessing.)
    pub fn cdcl_loop_with_inprocessing(&mut self) -> i32 {
        let mut res = 0;

        if self.stable {
            self.report('[', 0);
        } else {
            self.report('{', 0);
        }

        while res == 0 {
            if self.unsat {
                res = 20;
            } else if self.unsat_constraint {
                res = 20;
            } else if !self.propagate_wrapper() {
                self.analyze_wrapper(); // propagate and analyze
            } else if self.iterating {
                self.iterate(); // report learned unit
            } else if self.terminated_asynchronously() {
                break; // externally terminated
            } else if !self.external_propagate() || self.unsat {
                // external propagation
                if self.unsat {
                    continue;
                } else {
                    self.analyze_wrapper();
                }
            } else if self.satisfied() {
                // found model
                if !self.external_check_solution() || self.unsat {
                    if self.unsat {
                        continue;
                    } else {
                        self.analyze_wrapper();
                    }
                } else if self.satisfied() {
                    res = 10;
                }
            } else if self.search_limits_hit() {
                break; // decision or conflict limit
            } else if self.terminated_asynchronously() {
                break; // externally terminated
            } else if self.restarting() {
                self.restart(); // restart by backtracking
            } else if self.rephasing() {
                self.rephase(); // reset variable phases
            } else if self.reducing() {
                self.reduce(); // collect useless clauses
            } else if self.inprobing() {
                self.inprobe(true); // schedule of inprocessing
            } else if self.ineliminating() {
                self.elim(true); // variable elimination
            } else if self.compacting() {
                self.compact(); // collect variables
            } else if self.conditioning() {
                self.condition(true); // globally blocked clauses
            } else {
                res = self.decide_wrapper(); // next decision
            }
        }

        if self.stable {
            self.report(']', 0);
        } else {
            self.report('}', 0);
        }

        res
    }

    /// ('propagate_assumptions' in legacy/src/internal.cpp.)
    pub fn propagate_assumptions(&mut self) -> i32 {
        self.activating_all_new_imported_literals();
        if self.proof != 0 {
            let proof = self.proof as *mut crate::proof::Proof;
            unsafe {
                (*proof).solve_query();
            }
        }
        if self.opts.ilb != 0 {
            self.sort_and_reuse_assumptions();
            debug_assert!(self.opts.ilb == 2 || (self.level as usize) <= self.assumptions.len());
            self.stats.ilb_triggers += 1;
            self.stats.ilb_success += (self.level > 0) as i64;
            self.stats.ilb_reuse_levels += self.level as i64;
            if self.level != 0 {
                debug_assert!(self.control.len() > 1);
                self.stats.ilb_reuse_literals +=
                    self.num_assigned as i64 - self.control[1].trail as i64;
            }
        }
        self.init_search_limits();
        self.init_report_limits();

        let mut res = self.already_solved(); // root-level propagation is done here

        let mut last_assumption_level = self.assumptions.len() as i32;
        if !self.constraint.is_empty() {
            last_assumption_level += 1;
        }

        if res == 0 {
            res = self.restore_clauses_before_solve();
            while res == 0 {
                if self.unsat {
                    res = 20;
                } else if self.unsat_constraint {
                    res = 20;
                } else if !self.propagate() {
                    // let analyze run to get failed assumptions
                    self.analyze_wrapper();
                } else if !self.external_propagate() || self.unsat {
                    // external propagation
                    if self.unsat {
                        continue;
                    } else {
                        self.analyze_wrapper();
                    }
                } else if self.satisfied() {
                    // found model
                    if !self.external_check_solution() || self.unsat {
                        if self.unsat {
                            continue;
                        } else {
                            self.analyze_wrapper();
                        }
                    } else if self.satisfied() {
                        res = 10;
                    }
                } else if self.search_limits_hit() {
                    break; // decision or conflict limit
                } else if self.terminated_asynchronously() {
                    break; // externally terminated
                } else if self.level >= last_assumption_level {
                    break;
                } else {
                    res = self.decide();
                }
            }
        }

        if self.unsat || self.unsat_constraint {
            res = 20;
        }

        if res == 0 && self.satisfied() {
            res = 10;
        }

        self.finalize(res);
        self.reset_solving();
        self.report_solving(res);

        res
    }

    /// ('implied' in legacy/src/internal.cpp: collect the internal trail
    /// literals implied at the last assumption level.)
    pub fn implied(&mut self, entrailed: &mut Vec<i32>) {
        let last_assumption_level = self.assumptions.len();

        let mut trail_limit = self.trail.len();
        if (self.level as usize) > last_assumption_level {
            trail_limit = self.control[last_assumption_level + 1].trail as usize;
        }

        for i in 0..trail_limit {
            entrailed.push(self.trail[i]);
        }
    }

    /// The external version of 'implied' ('External::implied' in
    /// legacy/src/external.cpp): externalize the implied internal trail
    /// literals and filter out tainted literals and extension variables.
    /// Private copy in this solve section (the merged 'External' layer
    /// lives in 'solver.rs', but this 'External' helper is needed by
    /// 'Internal::finalize' here).
    pub fn implied_external(&mut self) -> Vec<i32> {
        let mut ilits: Vec<i32> = Vec::new();
        self.implied(&mut ilits);

        let mut trailed: Vec<i32> = Vec::new();
        for ilit in ilits {
            debug_assert!(ilit != 0);
            let elit = self.externalize(ilit);
            let eidx = elit.unsigned_abs() as usize;
            let is_extension_var = eidx < self.ervars.len() && self.ervars[eidx];
            if !self.marked_ext(&self.tainted, elit) && !is_extension_var {
                trailed.push(elit);
            }
        }
        trailed
    }

    /// ('External::conclude_unknown' in legacy/src/external.cpp.)
    pub fn conclude_unknown(&mut self) {
        if self.proof == 0 || self.concluded {
            return;
        }
        self.concluded = true;

        let trail = self.implied_external();
        let proof = self.proof as *mut crate::proof::Proof;
        unsafe {
            (*proof).conclude_unknown(&trail);
        }
    }

    /*--------------------------------------------------------------------*/

    /// ('solve' in legacy/src/internal.cpp.)
    pub fn solve(&mut self, preprocess_only: bool) -> i32 {
        debug_assert!(self.clause.is_empty());
        self.stats.searches += 1;
        self.activating_all_new_imported_literals();
        if self.proof != 0 {
            let proof = self.proof as *mut crate::proof::Proof;
            unsafe {
                (*proof).solve_query();
            }
        }
        if self.opts.ilb != 0 {
            self.sort_and_reuse_assumptions();
            debug_assert!(self.opts.ilb != 0 || (self.level as usize) <= self.assumptions.len());
            self.stats.ilb_triggers += 1;
            self.stats.ilb_success += (self.level > 0) as i64;
            self.stats.ilb_reuse_levels += self.level as i64;
            if self.level != 0 {
                debug_assert!(self.control.len() > 1);
                self.stats.ilb_reuse_literals +=
                    self.num_assigned as i64 - self.control[1].trail as i64;
            }
            if self.propagator != 0 {
                self.renotify_trail_after_ilb();
            }
        }
        if preprocess_only {
            crate::LOG!("internal solving in preprocessing only mode");
        } else {
            crate::LOG!("internal solving in full mode");
        }
        self.init_report_limits();
        let mut res = self.already_solved();
        if res == 0 && preprocess_only && self.level != 0 {
            self.backtrack(0);
        }
        if res == 0 {
            res = self.restore_clauses_before_solve();
        }
        if res == 0 || (res == 10 && self.external_prop) {
            self.init_preprocessing_limits();
            if !preprocess_only {
                self.init_search_limits();
            }
        }
        if !preprocess_only && res == 0 && self.level == 0 {
            res = self.local_search();
        }
        // 'lim.lucky' has no field in 'limit.rs' (see the section
        // header), so this is always true.
        let run_lucky = self.stats.conflicts >= 0;
        let update_lucky_limits = self.opts.luckylate == 0;
        let _ = update_lucky_limits;
        let will_do_any_preprocessing = (self.opts.preprocesslight != 0 && self.stats.searches <= 1)
            || preprocess_only
            || self.lim.preprocessing != 0;
        if !preprocess_only && res == 0 && self.level == 0 && self.opts.luckyearly != 0 && run_lucky
        {
            res = self.lucky_phases();
        }
        if res == 0 && self.level == 0 {
            res = self.preprocess(preprocess_only);
        }
        if !preprocess_only {
            if res == 0
                && self.level == 0
                && will_do_any_preprocessing
                && self.opts.luckylate != 0
                && run_lucky
            {
                res = self.lucky_phases();
            }
            if res == 0 && self.level == 0 {
                res = self.local_search();
            }
            if res == 0 {
                self.decay_clauses_upon_incremental_clauses();
            }
            if res == 0 || (res == 10 && self.external_prop) {
                if res == 10 && self.external_prop && self.level != 0 {
                    self.backtrack(0);
                }
                res = self.cdcl_loop_with_inprocessing();
            }
        }
        self.finalize(res);
        self.reset_solving();
        self.report_solving(res);
        res
    }

    /// ('solve_and_generate_cubes' in legacy/src/internal.cpp.)
    pub fn solve_and_generate_cubes(
        &mut self,
        depth: i32,
        min_depth: i32,
    ) -> crate::lookahead::CubesWithStatus {
        debug_assert!(self.clause.is_empty());
        debug_assert!(!self.lookingahead);
        self.lookingahead = true;
        if self.proof != 0 {
            let proof = self.proof as *mut crate::proof::Proof;
            unsafe {
                (*proof).solve_query();
            }
        }
        self.activating_all_new_imported_literals();
        if self.external_prop {
            if self.level != 0 {
                self.backtrack(0);
            }
            crate::LOG!("external notifications are turned off during preprocessing.");
            self.private_steps = true;
        }

        let mut cubes = crate::lookahead::CubesWithStatus::new();
        let mut res = self.already_solved();
        if res == 0 {
            res = self.restore_clauses_before_solve();
        }
        if self.unsat {
            res = 20;
        }
        if res != 0 {
            res = self.solve(true);
        }
        cubes.status = res;
        if res == 0 {
            cubes = self.generate_cubes(depth, min_depth);
        }
        self.lookingahead = false;
        res = cubes.status;
        self.finalize(res);
        self.reset_solving();
        self.report_solving(res);
        if self.external_prop {
            self.private_steps = false;
            crate::LOG!("external notifications are turned back on.");
            self.notify_assignments(); // In case fixed assignments were found.
        }
        cubes
    }

    /// ('lookahead' in legacy/src/internal.cpp.)
    pub fn lookahead(&mut self, lit: &mut i32) -> i32 {
        debug_assert!(self.clause.is_empty());
        debug_assert!(!self.lookingahead);
        self.lookingahead = true;
        if self.proof != 0 {
            let proof = self.proof as *mut crate::proof::Proof;
            unsafe {
                (*proof).solve_query();
            }
        }
        self.activating_all_new_imported_literals();
        if self.external_prop {
            if self.level != 0 {
                self.backtrack(0);
            }
            crate::LOG!("external notifications are turned off during preprocessing.");
            self.private_steps = true;
        }
        let mut res = self.already_solved();
        if res == 0 {
            res = self.restore_clauses_before_solve();
        }
        if self.unsat {
            res = 20;
        }
        if res == 0 {
            *lit = self.lookahead_probing();
        } else if res == 20 {
            *lit = i32::MIN;
        }
        if *lit == i32::MIN {
            debug_assert!(self.unsat || self.unsat_constraint);
            res = 20;
            *lit = 0;
        } else {
            debug_assert!(!self.unsat && !self.unsat_constraint);
        }
        self.finalize(res);
        self.reset_solving();
        self.report_solving(res);
        debug_assert!(self.lookingahead);
        self.lookingahead = false;
        if self.external_prop {
            self.private_steps = false;
            crate::LOG!("external notifications are turned back on.");
            self.notify_assignments(); // In case fixed assignments were found.
        }
        res
    }

    /*--------------------------------------------------------------------*/

    /// ('finalize' in legacy/src/internal.cpp.)
    pub fn finalize(&mut self, res: i32) {
        if self.proof == 0 {
            return;
        }
        crate::LOG!("finalizing");
        let proof = self.proof as *mut crate::proof::Proof;
        if self.frat {
            for evar in 1..=self.ext_max_var {
                debug_assert!(evar > 0);
                let eidx = 2 * evar as usize;
                let mut sign = 1i32;
                let mut id = self.ext_units.get(eidx).copied().unwrap_or(0);
                if id == 0 {
                    sign = -1;
                    id = self.ext_units.get(eidx + 1).copied().unwrap_or(0);
                }
                if id != 0 {
                    unsafe {
                        (*proof).finalize_external_unit(id, evar * sign);
                    }
                }
            }
            // Upstream iterates 'lits' ('-1, 1, -2, 2, ...', both
            // signs): learned units on negative literals are stored
            // at 'vlit (-idx)' and must be finalized too.
            for idx in 1..=self.max_var {
                for lit in [-idx, idx] {
                    let elit = if (lit.unsigned_abs() as usize) < self.i2e.len()
                        && self.i2e[lit.unsigned_abs() as usize] != 0
                    {
                        self.externalize(lit)
                    } else {
                        0
                    };
                    if elit != 0 {
                        let eidx =
                            ((elit < 0) as usize) + 2 * elit.unsigned_abs() as usize;
                        let id = self.ext_units.get(eidx).copied().unwrap_or(0);
                        if id != 0 {
                            debug_assert!(
                                (lit.unsigned_abs() as usize) * 2
                                    + (lit < 0) as usize
                                    >= self.unit_clauses_idx.len()
                                    || self.unit_clauses_idx[self.vlit(lit)] == id
                            );
                            continue;
                        }
                    }
                    if self.vlit(lit) >= self.unit_clauses_idx.len() {
                        continue;
                    }
                    let id = self.unit_clauses_idx[self.vlit(lit)];
                    if id == 0 {
                        continue;
                    }
                    unsafe {
                        (*proof).finalize_unit(id, lit);
                    }
                }
            }
            let clauses = self.clauses.clone();
            for c in clauses {
                if !unsafe { (*c).garbage() } || (unsafe { (*c).size } == 2 && !unsafe { (*c).flushed() }) {
                    unsafe {
                        (*proof).finalize_clause_ptr(c);
                    }
                }
            }
            if self.conflict_id != 0 {
                unsafe {
                    (*proof).finalize_clause(self.conflict_id, &[]);
                }
            }
        }
        // Replay all remaining streamed events (including the
        // finalize sweep above) into the online proof checkers and
        // deliver the status report the carrier dispatch drops for
        // the LRAT checker (see 'sync_checkers').
        self.sync_checkers();
        if self.opts.checkproof > 1 && !self.stat_tracers.is_empty() {
            self.stat_tracers[0].report_status(res, self.conflict_id);
        }
        unsafe {
            (*proof).report_status(res, self.conflict_id);
        }
        if res == 10 {
            self.conclude_sat();
        } else if res == 20 {
            self.conclude_unsat();
        } else if res == 0 {
            self.conclude_unknown();
        }
    }

    /// ('reset_solving' in legacy/src/internal.cpp.)
    pub fn reset_solving(&mut self) {
        if self.termination_forced {
            self.termination_forced = false;
            crate::LOG!("reset forced termination");
        }
    }
}
