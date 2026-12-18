// Ported from legacy/src/walk.cpp and legacy/src/walk.hpp.
//
// This file also contains the port of legacy/src/ddfw.cpp, which is the
// upstream successor of the deleted legacy/src/walk_full_occs.cpp (the
// full-occurrence walk).  Upstream `rephase_walk` now calls
// `walk_ddfw()` when `opts.walkalgo == 1` (the new default) and `walk()`
// otherwise.  The Rust `Options`/`Stats` structs carry the post-3.1.0
// flattened names (`stats.walk`, `stats.walk_minimum`,
// `stats.ticks_walk_*`, `stats.walk_flips_*`, the total `stats.ticks`,
// and `opts.walkalgo`/`opts.walkddfwstrat`/`opts.walkbinarylimit`).
//
// For compatibility with the existing caller in `rephase.rs`, the legacy
// names `walk_full_occs`, `walk_full_occs_round`,
// `walk_full_occs_save_minimum` and `WalkerFO` are kept as thin aliases
// of the `walk_ddfw*` implementation.
//
// Deviations following the other ported modules:
//  * `MODE_SCOPE_WALK`/`PROFILE_SCOPE` are not macros here: `walk()` and
//    `walk_ddfw()` save the mode bits, add `Mode::Walk` (keeping
//    `Mode::Search` set, as `MODE_SCOPE_WALK` does) and restore the saved
//    bits on every exit path.
//  * Debug-only (`NDEBUG`) bookkeeping in C++ (`current_best_model`,
//    the `check_*` assertions of the ddfw walker except for the parts
//    ported under `cfg(debug_assertions)`) is skipped or only checked in
//    debug builds.  In particular the ddfw `walk_ddfw_save_minimum`
//    debug block which writes `phases.saved` is not reproduced.
//  * `force_phase_messages` has no Rust field; the `localsearching`
//    handling around the QUIET-only phase messages is skipped.
//  * Watch lists being iterated (in `walk_break_value` and in the
//    second half of `walk_flip_lit`) are taken out of `wtab` with
//    `mem::take` and put back (or dropped, where C++ clears the list),
//    as in `propagate.rs`, instead of being iterated in place.
//  * Watch lists of clauses are manipulated through raw literal
//    pointers exactly as in C++ (the clause literals are a `Vec` here),
//    and literal snapshots are cloned where a `&mut Internal` is needed
//    while iterating a clause.
//  * A made binary clause is re-watched with its real clause pointer
//    instead of the `dummy_binary` placeholder used in non-LOGGING C++
//    builds; the resulting watch has the same literal, blocking literal
//    and binary size.
//  * Opt-in parallel DDFW portfolio (`CADICAL_WALK_THREADS=N`, N>1):
//    `walk_ddfw_round` is a thin wrapper over the former body (now
//    `walk_ddfw_round_serial`).  With the environment variable unset,
//    `1`, or unparsable -- the default -- the wrapper calls the serial
//    body directly and behavior is byte-identical to upstream.  This
//    is deliberately an environment variable rather than a named
//    option, so the 287-option table keeps upstream parity.  With
//    N>1 (capped by `available_parallelism` and by 64) and no guard
//    tripped (see `walk_ddfw_round_parallel`), the wrapper snapshots
//    the round-relevant `Internal` state once into owned plain data
//    (`WalkSnapshot`), then runs one in-flight DDFW round per scoped
//    thread on a private `Internal` clone built from that snapshot,
//    with distinct seeds (`opts.seed + thread_id`; thread 0 therefore
//    replays the serial trajectory).  The best worker (SAT first,
//    then lowest reported walk minimum / unsatisfied count) has its
//    saved phases installed into the main solver exactly as
//    `WalkerDDFW::save_final_minimum` would for that worker, and its
//    return value (10/0/20) is propagated.  Deviation from the
//    sketched `Solver::copy` mechanism: `Solver::copy` is unusable
//    here -- it requires the source solver to be in a READY state
//    (mid-solve the state is Solving), `Internal` has no back-pointer
//    to its owning `Solver`, and it copies only external irredundant
//    clauses (losing redundant clauses, internal numbering, trail
//    state and phases).  The snapshot/clone route preserves internal
//    numbering and the exact round inputs instead.  No new
//    dependencies: a fixed-size fan-out needs no work-stealing, so
//    `std::thread::scope` suffices and rayon would only add a dep.
//    Workers never share an `Internal` (not `Send`): each builds its
//    own exclusively-owned clone inside its thread from the shared
//    read-only snapshot, and only owned result data crosses back.
//    With N>1 results may vary run to run (which worker wins, and
//    hence the installed phases); with N unset/1 nothing changes.
//    Early exit: each portfolio invocation creates one shared
//    `Arc<AtomicBool>` stop signal, installed as `walk_stop` on the
//    worker clones only (the main solver keeps `None`).  The first
//    worker whose round reaches a satisfying assignment (broken
//    empty, i.e. a new walk minimum of zero) sets it; the other
//    workers poll it before their flip loop and then every 1024
//    loop iterations (the modulo is only evaluated when `walk_stop`
//    is `Some`, so the serial path pays one predictable branch per
//    iteration) and abort their round, returning their current best
//    minimum as an ordinary non-SAT result.  No worker found SAT
//    means the flag is never set and every worker runs its full
//    budget exactly as before this early exit was added.

use crate::averages::Averages;
use crate::clause::{Clause, ClauseRef};
use crate::flags::Flags;
use crate::internal::{Internal, Mode, Vals};
use crate::level::Level;
use crate::limit::{Delay, Inc, Last, Limit};
use crate::options::Options;
use crate::phases::Phases;
use crate::random::Random;
use crate::stats::Stats;
use crate::var::{Reason, Var};
use crate::watch::Watch;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;

/*------------------------------------------------------------------------*/

// A binary clause compressed into the broken-clause list: the first
// literal is stored as its unsigned literal code (`vlit`, 31 bits in
// C++, see `walkbinarylimit`), the second literal verbatim.  If a
// literal code does not fit, the clause is stored as a plain clause
// pointer instead, exactly as in `ClauseOrBinary` in walk.hpp/walk.cpp.

#[derive(Clone, Copy)]
pub struct TaggedBinary {
    pub first_literal: u32,
    pub other: i32,
    /// The clause this tagged binary was taken from (debug/logging in
    /// C++, kept unconditionally here).
    pub d: *mut Clause,
}

fn u2i(code: u32) -> i32 {
    // Inverse of `Internal::vlit`: positive literals get even codes,
    // negative literals odd codes.
    let idx = (code / 2) as i32;
    if code % 2 == 1 {
        -idx
    } else {
        idx
    }
}

impl TaggedBinary {
    pub fn new() -> Self {
        TaggedBinary {
            first_literal: 0,
            other: 0,
            d: std::ptr::null_mut(),
        }
    }

    pub fn lit(&self, _internal: &Internal) -> i32 {
        u2i(self.first_literal)
    }
}

#[derive(Clone, Copy)]
pub enum ClauseOrBinary {
    Clause(*mut Clause),
    Binary(TaggedBinary),
}

impl ClauseOrBinary {
    pub fn is_binary(&self) -> bool {
        matches!(self, ClauseOrBinary::Binary(_))
    }

    pub fn clause(&self) -> *mut Clause {
        match self {
            ClauseOrBinary::Clause(c) => *c,
            _ => panic!("ClauseOrBinary is not a clause"),
        }
    }

    pub fn tagged_binary(&self) -> &TaggedBinary {
        match self {
            ClauseOrBinary::Binary(b) => b,
            _ => panic!("ClauseOrBinary is not a tagged binary"),
        }
    }

    /// `ClauseOrBinary (Internal *, Clause *)` in C++: a binary clause
    /// whose first (or, failing that, second) literal fits is stored as
    /// a `TaggedBinary`, everything else as a plain clause pointer.
    pub fn from_clause_internal(internal: &Internal, c: *mut Clause) -> Self {
        // SAFETY: 'c' is a live clause owned by the solver; only its
        // header and first two literals are read.
        let c = unsafe { ClauseRef::from_raw(c) };
        if c.size() == 2 {
            let limit: usize = 1usize << (internal.opts.walkbinarylimit as u32);
            let (l0, l1) = (c.lit(0), c.lit(1));
            let lit1 = internal.vlit(l0);
            if lit1 < limit {
                return ClauseOrBinary::Binary(TaggedBinary {
                    first_literal: lit1 as u32,
                    other: l1,
                    d: c.as_ptr(),
                });
            }
            let lit2 = internal.vlit(l1);
            if lit2 < limit {
                return ClauseOrBinary::Binary(TaggedBinary {
                    first_literal: lit2 as u32,
                    other: l0,
                    d: c.as_ptr(),
                });
            }
        }
        ClauseOrBinary::Clause(c.as_ptr())
    }

    /// `ClauseOrBinary (Clause *)` in C++ (non-binary clauses only).
    pub fn from_clause(c: *mut Clause) -> Self {
        // SAFETY: 'c' is a live clause owned by the solver; only its
        // header is read.
        debug_assert!(unsafe { ClauseRef::from_raw(c) }.size() != 2);
        ClauseOrBinary::Clause(c)
    }

    /// `ClauseOrBinary (Internal *, Clause *, int lit, int other)` in
    /// C++: store the binary clause given by its two literals, falling
    /// back to a plain clause pointer if neither literal fits.
    pub fn from_binary_parts(internal: &Internal, c: *mut Clause, lit: i32, other: i32) -> Self {
        debug_assert!(lit != other);
        // SAFETY: 'c' is a live clause owned by the solver; only its
        // header is read.
        debug_assert!(unsafe { ClauseRef::from_raw(c) }.size() == 2);
        let limit: usize = 1usize << (internal.opts.walkbinarylimit as u32);
        let lit1 = internal.vlit(lit);
        if lit1 < limit {
            return ClauseOrBinary::Binary(TaggedBinary {
                first_literal: lit1 as u32,
                other,
                d: c,
            });
        }
        let lit2 = internal.vlit(other);
        if lit2 < limit {
            return ClauseOrBinary::Binary(TaggedBinary {
                first_literal: lit2 as u32,
                other: lit,
                d: c,
            });
        }
        ClauseOrBinary::Clause(c)
    }
}

/*------------------------------------------------------------------------*/

// Random walk local search based on 'ProbSAT' ideas.
//
// We (based on the Master project from Leah Hohl) tried to ticks
// local search similarly to the other parts of the solver with
// limited success however.
//
// On the problem `ncc_none_5047_6_3_3_3_0_435991723', the broken part
// of walk_flip is very cheap and should not be counted in ticks, but
// on various other problems `9pipe_k' it is very important to ticks
// this part too.

// These are in essence the CB values from Adrian Balint's thesis.  They
// denote the inverse 'cb' of the base 'b' of the (probability) weight
// 'b^-i' for picking a literal with the break value 'i' (first column is
// the 'size', second the 'CB' value).

const CBVALS: [[f64; 2]; 6] = [
    [0.0, 2.00],
    [3.0, 2.50],
    [4.0, 2.85],
    [5.0, 3.70],
    [6.0, 5.10],
    [7.0, 7.40], // Adrian has '5.4', but '7.4' looks better.
];

// We interpolate the CB values for uniform random SAT formula to the non
// integer situation of average clause size by piecewise linear functions.
//
//   y2 - y1
//   ------- * (x - x1) + y1
//   x2 - x1
//
// where 'x' is the average size of clauses and 'y' the CB value.

fn fitcbval(size: f64) -> f64 {
    let ncbvals = CBVALS.len();
    let mut i = 0usize;
    while i + 2 < ncbvals && (CBVALS[i][0] > size || CBVALS[i + 1][0] < size) {
        i += 1;
    }
    let (x2, x1) = (CBVALS[i + 1][0], CBVALS[i][0]);
    let y2 = CBVALS[i + 1][1];
    let y1 = CBVALS[i][1];
    let dx = x2 - x1;
    let dy = y2 - y1;
    debug_assert!(dx != 0.0);
    let res = dy * (size - x1) / dx + y1;
    debug_assert!(res > 0.0);
    res
}

pub struct Walker {
    pub internal: *mut Internal,
    pub random: Random,                 // local random number generator
    pub ticks: i64,                     // ticks to approximate run time
    pub limit: i64,                     // limit on number of propagations
    pub broken: Vec<ClauseOrBinary>,    // currently unsatisfied clauses
    pub epsilon: f64,                   // smallest considered score
    pub table: Vec<f64>,                // break value to score table
    pub scores: Vec<f64>,               // scores of candidate literals
    pub flips: Vec<i32>, // remember the flips compared to the last best saved model
    pub best_trail_pos: i32,
    pub minimum: usize,
    pub best_values: Vec<i8>, // best model stored so far
}

impl Walker {
    pub fn new(internal: *mut Internal, limit: i64) -> Self {
        debug_assert!(!internal.is_null());
        let (seed, walk_count, max_var) = unsafe {
            (
                (*internal).opts.seed,
                (*internal).stats.walk,
                (*internal).max_var,
            )
        };
        let mut random = Random::from_seed(seed as u64); // global random seed
        random.add(walk_count as u64); // different seed every time
        let nvars = if max_var > 0 { max_var as usize } else { 0 };
        Walker {
            internal,
            random,
            ticks: 0,
            limit,
            broken: Vec::new(),
            epsilon: -1.0,
            table: Vec::new(),
            scores: Vec::new(),
            flips: Vec::with_capacity(nvars / 4),
            best_trail_pos: -1,
            minimum: usize::MAX,
            best_values: vec![0; nvars + 1],
        }
    }

    pub fn populate_table(&mut self, internal: &Internal, size: f64) {
        // This is the magic constant in ProbSAT (also called 'CB'), which we pick
        // according to the average size every second invocation and otherwise
        // just the default '2.0', which turns into the base '0.5'.
        let use_size_based_cb = internal.stats.walk & 1 != 0;
        let cb = if use_size_based_cb { fitcbval(size) } else { 2.0 };
        debug_assert!(cb != 0.0);
        let base = 1.0 / cb; // scores are 'base^0,base^1,base^2,...

        let mut next = 1.0f64;
        while next != 0.0 {
            self.epsilon = next;
            let epsilon = next;
            self.table.push(epsilon);
            next = epsilon * base;
        }

        crate::PHASE!(
            "walk",
            internal.stats.walk,
            "CB {} with inverse {} as base and table size {}",
            cb,
            base,
            self.table.len()
        );
    }

    // The scores are tabulated for faster computation (to avoid 'pow').

    pub fn score(&self, i: u32) -> f64 {
        let res = if (i as usize) < self.table.len() {
            self.table[i as usize]
        } else {
            self.epsilon
        };
        res
    }

    // for efficiency, storing the model each time an improvement is
    // found is too costly. Instead we store some of the flips since
    // last time and the position of the best model found so far.
    //
    // Once that buffer is full, we save the last best assignment. This is
    // particularly important at the beginning where every or nearly every
    // flip improves the current assignment.

    // Push the literal on the buffer of flipped literals
    pub fn push_flipped(&mut self, internal: &Internal, flipped: i32) {
        debug_assert!(flipped != 0);
        if self.best_trail_pos < 0 {
            return;
        }

        let size_trail = self.flips.len();
        let limit = (internal.max_var / 4 + 1) as usize;
        if size_trail < limit {
            self.flips.push(flipped);
            return;
        }

        if self.best_trail_pos != 0 {
            self.save_walker_trail(internal, true);
            self.flips.push(flipped);
        } else {
            self.flips.clear();
            self.best_trail_pos = -1;
        }
    }

    // save the best assignment found so far, if any was found
    pub fn save_walker_trail(&mut self, _internal: &Internal, keep: bool) {
        debug_assert!(self.best_trail_pos != -1);
        debug_assert!((self.best_trail_pos as usize) <= self.flips.len());
        let best = self.best_trail_pos as usize;
        let kept = self.flips.len() - best;

        for k in 0..best {
            let lit = self.flips[k];
            debug_assert!(lit != 0);
            let value = crate::util::sign(lit) as i8;
            let idx = lit.unsigned_abs() as usize;
            self.best_values[idx] = value;
        }
        if !keep {
            return;
        }

        self.flips.copy_within(best.., 0);
        self.flips.truncate(kept);
        self.best_trail_pos = 0;
    }

    // finally export the final minimum
    pub fn save_final_minimum(&mut self, internal: &mut Internal, old_init_minimum: usize) {
        debug_assert!(self.minimum <= old_init_minimum);
        if self.minimum == old_init_minimum {
            return;
        }

        if self.best_trail_pos == 0 || self.best_trail_pos == -1 {
            // minimum already saved
        } else {
            self.save_walker_trail(internal, false);
        }

        internal.stats.walk_improved += 1;
        for idx in 1..=internal.max_var {
            let val = self.best_values[idx as usize];
            if val != 0 {
                internal.phases.saved[idx as usize] = val;
            } else {
                debug_assert!(!internal.active(idx));
            }
        }
        let mut best = std::mem::take(&mut internal.phases.best);
        internal.copy_phases(&mut best);
        internal.phases.best = best;
        let mut prev = std::mem::take(&mut internal.phases.prev);
        internal.copy_phases(&mut prev);
        internal.phases.prev = prev;
    }
}

/*------------------------------------------------------------------------*/

impl Internal {
    // `watch_binary_literal` in C++ (inlined in internal.hpp).  The
    // Rust `Watch::new` derives the size from the clause, so binary
    // watches are pushed directly with size 2 here.
    fn walk_watch_binary_literal(&mut self, lit: i32, blit: i32, c: *mut Clause) {
        debug_assert!(lit != blit);
        let ws = self.watches(lit);
        ws.push(Watch {
            clause: c,
            blit,
            size: 2,
        });
        crate::LOG!(c, "watch binary {} blit {} in", lit, blit);
    }

    // `decide_and_propagate_all_assumptions` in legacy/src/warmup.cpp.
    // The Rust `warmup.rs` port predates this helper (it has its own
    // decide loop), so it is kept here as a private walk helper.
    fn walk_decide_and_propagate_all_assumptions(&mut self, set_literals: &mut Vec<i32>) -> i32 {
        debug_assert!(!self.private_steps);
        let mut res = 0i32;
        let last_assumption_level = self.assumptions.len()
            + if self.constraint.is_empty() { 0 } else { 1 };
        if last_assumption_level == 0 {
            return res;
        }
        while res == 0 {
            if self.unsat {
                res = 20;
            } else if self.unsat_constraint {
                res = 20;
            } else if !self.propagate() {
                // let analyze run to get failed assumptions
                if !self.unsat {
                    self.analyze();
                } else {
                    break;
                }
            } else if self.satisfied() {
                break;
            } else {
                if self.level as usize >= last_assumption_level {
                    break;
                }
                self.notify_assignments();
                res = self.decide();
            }
        }

        if self.unsat || self.unsat_constraint {
            res = 20;
        }

        set_literals.clear();
        set_literals.extend_from_slice(&self.trail);
        if res == 0 {
            // we need to repropagate now due to out-of-order units and renotify
            // them
            self.backtrack(0);
            if self.propagated < self.trail.len() && !self.propagate() {
                crate::LOG!("empty clause after root level propagation");
                self.learn_empty_clause();
                res = 20;
            }
        } else {
            debug_assert!(res == 20);
            self.notify_assignments();
        }
        res
    }

    pub fn walk_pick_clause(&mut self, walker: &mut Walker) -> ClauseOrBinary {
        self.require_mode(Mode::Walk);
        debug_assert!(!walker.broken.is_empty());
        let mut size = walker.broken.len();
        if size > i32::MAX as usize {
            size = i32::MAX as usize;
        }
        let pos = walker.random.pick_int(0, size as i32 - 1);
        walker.broken[pos as usize]
    }

    /*------------------------------------------------------------------------*/

    // Compute the number of clauses which would be become unsatisfied if 'lit'
    // is flipped and set to false.  This is called the 'break-count' of 'lit'.

    pub fn walk_break_value(&mut self, lit: i32, ticks: &mut i64) -> u32 {
        self.require_mode(Mode::Walk);
        // PROFILE_SCOPE (walkbreak): profiling is not ported yet.
        debug_assert!(self.val(lit) > 0);
        let oldticks = *ticks;
        let mut local_ticks = oldticks;

        let mut res = 0u32; // The computed break-count of 'lit'.
        let widx = self.vlit(lit);
        let mut ws = std::mem::take(&mut self.wtab[widx]);
        local_ticks += 1 + self.cache_lines_of(ws.len(), std::mem::size_of::<Watch>());

        for wi in 0..ws.len() {
            let w = ws[wi];
            debug_assert!(w.blit != lit);
            if self.val(w.blit) > 0 {
                continue;
            }
            if w.binary() {
                res += 1;
                continue;
            }

            let c = w.clause;
            local_ticks += 1;

            // SAFETY: 'c' is a live watched clause; only its header and
            // first literal are read (the literal permutation below stays
            // on the raw pointer).
            let c_ref = unsafe { ClauseRef::from_raw(c) };
            debug_assert!(lit == c_ref.lit(0));

            // Now try to find a second satisfied literal starting at 'literals[1]'
            // shifting all the traversed literals to right by one position in order
            // to move such a second satisfying literal to 'literals[1]'.  This move
            // to front strategy improves the chances to find the second satisfying
            // literal earlier in subsequent break-count computations.
            let lits = unsafe { (*c).lits_mut().as_mut_ptr() };
            let size = c_ref.size() as usize;
            let mut i = 1usize;
            let mut prev = 0i32;
            while i != size {
                let other = unsafe { *lits.add(i) };
                unsafe {
                    *lits.add(i) = prev;
                }
                i += 1;
                prev = other;
                if self.val(other) < 0 {
                    continue;
                }

                // Found 'other' as second satisfying literal.
                ws[wi].blit = other; // Update 'blit'
                unsafe {
                    *lits.add(1) = other;
                } // and move to front.
                break;
            }

            if i != size {
                continue; // Double satisfied!
            }

            // Otherwise restore literals (undo shift to the right).
            while i != 1 {
                i -= 1;
                let other = unsafe { *lits.add(i) };
                unsafe {
                    *lits.add(i) = prev;
                }
                prev = other;
            }
            res += 1; // Literal 'lit' single satisfies clause 'c'.
        }
        self.wtab[widx] = ws;
        self.stats.ticks_walk_break += local_ticks - oldticks;
        *ticks += local_ticks - oldticks;

        res
    }

    /*------------------------------------------------------------------------*/

    // Given an unsatisfied clause 'c', in which we want to flip a literal, we
    // first determine the exponential score based on the break-count of its
    // literals and then sample the literals based on these scores.  The CB
    // value is smaller than one and thus the score is exponentially decreasing
    // with the break-count increasing.  The sampling works as in 'ProbSAT' and
    // 'YalSAT' by summing up the scores and then picking a random limit in the
    // range of zero to the sum, then summing up the scores again and picking
    // the first literal which reaches the limit.  Note, that during incremental
    // SAT solving we can not flip assumed variables.  Those are assigned at
    // decision level one, while the other variables are assigned at two.
    //
    // The C++ overloads for a clause and for a tagged binary are merged
    // into this helper (plus the two public wrappers below); the clause
    // variant adds one tick up front, the binary variant does not.

    fn walk_pick_lit_from_lits(
        &mut self,
        walker: &mut Walker,
        lits: &[i32],
        plus_one_tick: bool,
    ) -> i32 {
        debug_assert!(walker.scores.is_empty());
        let old = walker.ticks;
        if plus_one_tick {
            walker.ticks += 1;
        }
        let mut sum = 0.0f64;
        for &lit in lits {
            debug_assert!(self.active(lit));
            if self.var(lit).level == 1 {
                continue;
            }
            debug_assert!(self.active(lit));
            let tmp = self.walk_break_value(-lit, &mut walker.ticks);
            let score = walker.score(tmp);
            walker.scores.push(score);
            sum += score;
        }
        debug_assert!(!walker.scores.is_empty());
        debug_assert!(walker.scores.len() <= lits.len());
        let lim = sum * walker.random.generate_double();
        let mut i = 0usize;
        let mut res;
        loop {
            debug_assert!(i != lits.len());
            res = lits[i];
            i += 1;
            if self.var(res).level > 1 {
                break;
            }
        }
        let mut score_sum = walker.scores[0];
        let mut j = 1usize;
        while score_sum <= lim && i != lits.len() {
            res = lits[i];
            i += 1;
            if self.var(res).level == 1 {
                continue;
            }
            score_sum += walker.scores[j];
            j += 1;
        }
        walker.scores.clear();
        self.stats.ticks_walk_pick += walker.ticks - old;
        res
    }

    pub fn walk_pick_lit_clause(&mut self, walker: &mut Walker, c: *mut Clause) -> i32 {
        // Bounded slice passed straight to the helper taking `&[i32]`.
        // Safe against `walk_break_value`'s in-place literal moves:
        // the picked clause is a broken (unsatisfied, unwatched)
        // clause, and it contains none of the literals `-lit` whose
        // watch lists `walk_break_value` scans and permutes, so its
        // literals cannot be touched during the pick.
        let lits = unsafe { (*c).lits() };
        self.walk_pick_lit_from_lits(walker, lits, true)
    }

    pub fn walk_pick_lit_binary(&mut self, walker: &mut Walker, c: TaggedBinary) -> i32 {
        let clause = [c.lit(self), c.other];
        self.walk_pick_lit_from_lits(walker, &clause, false)
    }

    pub fn walk_pick_lit(&mut self, walker: &mut Walker, c: ClauseOrBinary) -> i32 {
        if c.is_binary() {
            self.walk_pick_lit_binary(walker, *c.tagged_binary())
        } else {
            self.walk_pick_lit_clause(walker, c.clause())
        }
    }

    /*------------------------------------------------------------------------*/

    // flips a literal unless we run out of ticks.
    pub fn walk_flip_lit(&mut self, walker: &mut Walker, lit: i32) -> bool {
        self.require_mode(Mode::Walk);
        // PROFILE_SCOPE (walkflip): profiling is not ported yet.
        let old = walker.ticks;
        let mut ticks = old;
        debug_assert!(self.val(lit) < 0);

        // First flip the literal value.
        let tmp = crate::util::sign(lit) as i8;
        let idx = lit.unsigned_abs() as i32;
        self.set_val(idx, tmp);
        debug_assert!(self.val(lit) > 0);

        let neg_lit = -lit;
        let limit = walker.limit;

        // Then remove 'c' and all other now satisfied (made) clauses.
        {
            // Simply go over all unsatisfied (broken) clauses.
            let broken_size = walker.broken.len();
            // Upstream charges 'cache_lines(broken_size, sizeof(*i))'
            // where 'i' is a 'ClauseOrBinary *', and 'ClauseOrBinary'
            // is exactly 8 bytes in release builds ('walk.hpp'
            // static_assert).  The Rust enum is 24 bytes (its
            // 'TaggedBinary' keeps a debug clause pointer), so charge
            // the upstream release size, as for 'DDFWTagged' below.
            ticks += 1 + self.cache_lines_of(broken_size, 8);

            let mut j = 0usize;
            let mut i = 0usize;
            while i != broken_size {
                let tagged = walker.broken[i];
                walker.broken[j] = tagged;
                j += 1;
                i += 1;

                if tagged.is_binary() {
                    let b = *tagged.tagged_binary();
                    let clit = b.lit(self);
                    let other = b.other;
                    debug_assert!(self.val(clit) < 0 || self.val(other) < 0);
                    if clit == lit || other == lit {
                        let second_lit = clit ^ lit ^ other;
                        // Placeholder clause does not matter in C++
                        // (LOG-only uses the real clause); watch with
                        // the real clause here.
                        self.walk_watch_binary_literal(lit, second_lit, b.d);
                        ticks += 1;
                        j -= 1;
                    }
                    continue;
                }

                // now the expansive part
                let d = tagged.clause();
                ticks += 1;
                let literals = unsafe { (*d).lits_mut().as_mut_ptr() };
                let mut prev = 0i32;
                // Find 'lit' in 'd'.
                let size = unsafe { ClauseRef::from_raw(d) }.size();
                let mut k = 0i32;
                while k < size {
                    let other = unsafe { *literals.add(k as usize) };
                    debug_assert!(self.active(other));
                    unsafe {
                        *literals.add(k as usize) = prev;
                    }
                    prev = other;
                    k += 1;
                    if other == lit {
                        break;
                    }
                    debug_assert!(self.val(other) < 0);
                }
                // If 'lit' is in 'd' then move it to the front to watch it.
                if prev == lit {
                    unsafe {
                        *literals.add(0) = lit;
                    }
                    let l0 = unsafe { *literals.add(0) };
                    let l1 = unsafe { *literals.add(1) };
                    self.watch_literal(l0, l1, d);
                    ticks += 1;
                    j -= 1;
                } else {
                    // Otherwise the clause is not satisfied, undo shift.
                    let mut m = size - 1;
                    while m >= 0 {
                        let other = unsafe { *literals.add(m as usize) };
                        unsafe {
                            *literals.add(m as usize) = prev;
                        }
                        prev = other;
                        m -= 1;
                    }
                }
            }
            walker.broken.truncate(j);
            if ticks > limit {
                walker.ticks = ticks;
                return false;
            }
        }

        self.stats.ticks_walk_flip_broke += ticks - old;

        let old_after_broken = ticks;

        // Finally add all new unsatisfied (broken) clauses.
        {
            let neg_idx = self.vlit(neg_lit);
            let ws = std::mem::take(&mut self.wtab[neg_idx]);
            let ws_size = ws.len();
            ticks += 1 + self.cache_lines_of(ws_size, std::mem::size_of::<Watch>());

            let mut wi = 0usize;
            while wi != ws_size {
                let w = ws[wi];
                wi += 1;
                let d = w.clause;
                let binary = w.binary();
                if binary {
                    let other = w.blit;
                    debug_assert!(other != neg_lit);
                    let other_val = self.val(other);
                    if other_val > 0 {
                        self.walk_watch_binary_literal(other, neg_lit, d);
                        ticks += 1;
                        continue;
                    }
                    walker
                        .broken
                        .push(ClauseOrBinary::from_binary_parts(self, d, neg_lit, other));
                    ticks += 1;
                    continue;
                }

                if ticks > limit {
                    // Put the watch list back before aborting (the
                    // taken-out list is cleared only on the success
                    // path, as in C++).
                    self.wtab[neg_idx] = ws;
                    walker.ticks = ticks;
                    return false;
                }
                // now the expansive part
                debug_assert!(unsafe { ClauseRef::from_raw(d) }.size() != 2);
                ticks += 1;
                let literals = unsafe { (*d).lits_mut().as_mut_ptr() };
                let mut replacement = 0i32;
                let mut prev = neg_lit;
                debug_assert!(unsafe { ClauseRef::from_raw(d) }.size() == w.size);
                let size = unsafe { ClauseRef::from_raw(d) }.size();
                debug_assert!(unsafe { *literals } == neg_lit);

                let mut k = 1i32;
                while k < size {
                    let other = unsafe { *literals.add(k as usize) };
                    debug_assert!(self.active(other));
                    unsafe {
                        *literals.add(k as usize) = prev; // shift all to right
                    }
                    prev = other;
                    let other_val = self.val(other);
                    if other_val < 0 {
                        k += 1;
                        continue;
                    }
                    replacement = other; // satisfying literal
                    break;
                }
                if replacement != 0 {
                    debug_assert!(neg_lit != replacement);
                    unsafe {
                        *literals.add(1) = neg_lit;
                        *literals.add(0) = replacement;
                    }
                    self.watch_literal(replacement, neg_lit, d);
                    ticks += 1;
                } else {
                    let mut m = size - 1;
                    while m > 0 {
                        let other = unsafe { *literals.add(m as usize) };
                        unsafe {
                            *literals.add(m as usize) = prev;
                        }
                        prev = other;
                        m -= 1;
                    }
                    debug_assert!(unsafe { *literals } == neg_lit);
                    walker.broken.push(ClauseOrBinary::from_clause(d));
                    ticks += 1;
                }
            }

            // `ws.clear()` in C++: the taken-out list is dropped.
        }
        walker.ticks = ticks;
        self.stats.ticks_walk_flip_wl += ticks - old_after_broken;
        self.stats.ticks_walk_flip += ticks - old;
        true
    }

    /*------------------------------------------------------------------------*/

    // Check whether to save the current phases as new global minimum.

    pub fn walk_save_minimum(&mut self, walker: &mut Walker) {
        let broken = walker.broken.len();
        if broken >= walker.minimum {
            return;
        }
        if broken as i64 <= self.stats.walk_minimum {
            self.stats.walk_minimum = broken as i64;
            crate::VERBOSE!(3, "new global minimum {}", broken);
        } else {
            crate::VERBOSE!(3, "new walk minimum {}", broken);
        }

        walker.minimum = broken;

        if walker.best_trail_pos == -1 {
            crate::VERBOSE!(3, "saving the new walk minimum {}", broken);
            for idx in 1..=self.max_var {
                let tmp = self.val(idx);
                if tmp != 0 {
                    walker.best_values[idx as usize] = tmp;
                } else {
                    debug_assert!(!self.active(idx));
                }
            }
            walker.best_trail_pos = 0;
        } else {
            walker.best_trail_pos = walker.flips.len() as i32;
            crate::LOG!("new best trail position {}", walker.best_trail_pos);
        }
    }

    /*------------------------------------------------------------------------*/

    pub fn walk_round(&mut self, limit: i64, prev: bool) -> i32 {
        self.stats.walk += 1;
        let mut propagated: Vec<i32> = Vec::new();
        let mut failed = false; // Inconsistent assumptions?
        let res0 = self.walk_decide_and_propagate_all_assumptions(&mut propagated);
        if res0 != 0 {
            return res0;
        }

        // Remove all fixed variables first (assigned at decision level zero).
        if self.last.collect.fixed < self.stats.vars_all_fixed {
            self.garbage_collection();
        }

        self.clear_watches();

        crate::PHASE!(
            "walk",
            self.stats.walk,
            "random walk limit of {} ticks",
            limit
        );

        // Instantiate data structures for this local search round.
        let mut walker = Walker::new(self as *mut Internal, limit);

        self.level = 1; // Assumed variables assigned at level 1.

        if self.assumptions.is_empty() {
            crate::LOG!("no assumptions so assigning all variables to decision phase");
        } else {
            crate::LOG!("assigning assumptions to their forced phase first");
            // Index loop over `self.trail`: the body only sets
            // values/levels, never pushes to the trail.
            let trail_len = self.trail.len();
            for tri in 0..trail_len {
                let lit = self.trail[tri];
                let tmp0 = self.val(lit);
                if tmp0 > 0 {
                    continue;
                }
                debug_assert!(tmp0 == 0);
                if !self.active(lit) {
                    continue;
                }
                let tmp = crate::util::sign(lit) as i8;
                let idx = lit.unsigned_abs() as i32;
                crate::LOG!("initial assign {} to assumption phase", lit);
                self.set_val(idx, tmp);
                debug_assert!(self.level == 1);
                self.var_mut(idx).level = 1;
            }
            if !failed {
                crate::LOG!("now assigning remaining variables to their decision phase");
            }
        }

        self.level = 2; // All other non assumed variables assigned at level 2.

        if !failed {
            // warmup stores the result in phases, not in target
            let target = if self.opts.warmup != 0 {
                false
            } else {
                self.stable || self.opts.target == 2
            };
            for idx in 1..=self.max_var {
                if !self.active(idx) {
                    continue;
                }
                if self.val(idx) != 0 {
                    debug_assert!(self.var(idx).level == 1);
                    continue;
                }
                let mut tmp = 0i32;
                if prev {
                    tmp = self.phases.prev[idx as usize] as i32;
                }
                if tmp == 0 {
                    tmp = crate::util::sign(self.decide_phase(idx, target));
                }
                debug_assert!(tmp == 1 || tmp == -1);
                self.set_val(idx, tmp as i8);
                debug_assert!(self.level == 2);
                self.var_mut(idx).level = 2;
                crate::LOG!("initial assign {} to decision phase", idx);
            }

            crate::LOG!("watching satisfied and registering broken clauses");

            let mut size_sum = 0.0f64;
            let mut n = 0i64;
            // Snapshot-length index loop: the body permutes each
            // clause's own literals in place and pushes watches /
            // broken entries, but never adds to `self.clauses`.
            let clauses_len = self.clauses.len();
            for ci in 0..clauses_len {
                let c = self.clauses[ci];
                // SAFETY: 'c' is a live clause owned by the solver; the
                // header reads below only inspect it (the literal
                // permutation stays on the raw pointer).
                let c_ref = unsafe { ClauseRef::from_raw(c) };
                if c_ref.garbage() {
                    continue;
                }
                if c_ref.redundant() {
                    let redundant = c_ref.redundant();
                    let csize = c_ref.size();
                    let hyper = c_ref.hyper();
                    if self.opts.walkredundant == 1 && csize == 2 && !hyper {
                        crate::LOG!(c, "importing binary clause");
                    } else if self.opts.walkredundant == 0 {
                        continue;
                    }
                    let _ = redundant;
                    if !self.likely_to_be_kept_clause(c) {
                        continue;
                    }
                }

                let mut satisfiable = false; // contains not only assumptions
                let mut satisfied = 0i32; // clause satisfied?

                let lits_ptr = unsafe { (*c).lits_mut().as_mut_ptr() };
                size_sum += c_ref.size() as f64;
                n += 1;
                let csize = c_ref.size();

                // Move to front satisfied literals and determine whether there
                // is at least one (non-assumed) literal that can be flipped.
                let mut i = 0i32;
                while satisfied < 2 && i < csize {
                    let lit = unsafe { *lits_ptr.add(i as usize) };
                    debug_assert!(self.active(lit)); // Due to garbage collection.
                    if self.val(lit) > 0 {
                        let front = unsafe { *lits_ptr.add(satisfied as usize) };
                        unsafe {
                            *lits_ptr.add(satisfied as usize) = lit;
                            *lits_ptr.add(i as usize) = front;
                        }
                        if satisfied == 0 {
                            crate::LOG!("first satisfying literal {}", lit);
                        }
                        satisfied += 1;
                    } else if !satisfiable && self.var(lit).level > 1 {
                        crate::LOG!("non-assumption potentially satisfying literal {}", lit);
                        satisfiable = true;
                    }
                    i += 1;
                }

                if satisfied == 0 && !satisfiable {
                    crate::LOG!(c, "due to assumptions unsatisfiable");
                    crate::LOG!("stopping local search since assumptions falsify a clause");
                    failed = true;
                    break;
                }

                if satisfied != 0 {
                    crate::LOG!(c, "pushing to satisfied");
                    let l0 = unsafe { *lits_ptr.add(0) };
                    let l1 = unsafe { *lits_ptr.add(1) };
                    if csize == 2 {
                        self.walk_watch_binary_literal(l0, l1, c);
                    } else {
                        self.watch_literal(l0, l1, c);
                    }
                } else {
                    debug_assert!(satisfiable); // at least one non-assumed variable ...
                    crate::LOG!(c, "broken");
                    debug_assert!(c_ref.size() == csize);
                    if csize == 2 {
                        walker
                            .broken
                            .push(ClauseOrBinary::from_clause_internal(self, c));
                    } else {
                        walker.broken.push(ClauseOrBinary::from_clause(c));
                    }
                }
            }

            let average_size = crate::util::relative(size_sum, n as f64);
            walker.populate_table(self, average_size);
            crate::PHASE!(
                "walk",
                self.stats.walk,
                "{} clauses average size {} over {} variables",
                n,
                average_size,
                self.active()
            );
        }

        debug_assert!(failed || !walker.table.is_empty());

        let res;
        if !failed {
            let mut broken = walker.broken.len();
            let initial_minimum = broken;

            crate::PHASE!(
                "walk",
                self.stats.walk,
                "starting with {} unsatisfied clauses",
                broken
            );

            self.walk_save_minimum(&mut walker);
            debug_assert!(self.stats.walk_minimum <= walker.minimum as i64);

            let mut minimum = broken;
            #[allow(unused_assignments)]
            let mut flips: i64 = 0;
            while !self.terminated_asynchronously()
                && !walker.broken.is_empty()
                && walker.ticks < walker.limit
            {
                flips += 1;
                self.stats.walk_flips += 1;
                self.stats.walk_broken += broken as i64;
                let c = self.walk_pick_clause(&mut walker);
                let lit = self.walk_pick_lit(&mut walker, c);
                let finished = self.walk_flip_lit(&mut walker, lit);
                if !finished {
                    break;
                }
                walker.push_flipped(self, lit);
                broken = walker.broken.len();
                crate::LOG!("now have {} broken clauses in total", broken);
                if broken >= minimum {
                    continue;
                }
                minimum = broken;
                crate::VERBOSE!(
                    3,
                    "new phase minimum {} after {} flips",
                    minimum,
                    flips
                );
                self.walk_save_minimum(&mut walker);
            }

            walker.save_final_minimum(self, initial_minimum);
            let _ = flips; // only used by the (no-op) PHASE macro below

            crate::PHASE!(
                "walk",
                self.stats.walk,
                "minimum {} in {} flips and {} ticks",
                minimum,
                flips,
                walker.ticks
            );

            if minimum > 0 {
                crate::LOG!("minimum {} non-zero thus potentially continue", minimum);
                res = 0;
            } else {
                crate::LOG!("minimum is zero thus stop local search");
                res = 10;
            }
        } else {
            res = 20;

            crate::PHASE!(
                "walk",
                self.stats.walk,
                "aborted due to inconsistent assumptions"
            );
        }

        for idx in 1..=self.max_var {
            if self.active(idx) {
                self.set_val(idx, 0);
            }
        }

        debug_assert!(self.level == 2);
        self.level = 0;

        self.clear_watches();
        self.connect_watches(false);

        self.stats.ticks_walk += walker.ticks;
        self.stats.ticks += walker.ticks;
        res
    }

    fn walk_inner(&mut self) {
        self.backtrack(0);
        if self.propagated < self.trail.len() && !self.propagate() {
            crate::LOG!("empty clause after root level propagation");
            self.learn_empty_clause();
            return;
        }

        let mut res = 0;
        if self.opts.warmup != 0 {
            res = self.warmup();
        }
        if res != 0 {
            crate::LOG!("stopping walk due to warmup");
            return;
        }
        let ticks = self.stats.ticks_search_unstable + self.stats.ticks_search_stable;
        let mut limit = ticks - self.last.walk.ticks;

        self.last.walk.ticks = ticks;
        limit = (limit as f64 * 1e-3 * self.opts.walkeffort as f64) as i64;
        if limit < self.opts.walkmineff as i64 {
            limit = self.opts.walkmineff as i64;
        }
        // local search is very cache friendly, so we actually really go over a
        // lot of ticks
        if limit > 1_000i64 * self.opts.walkmaxeff as i64 {
            crate::MSG!("reached maximum efficiency {}", limit);
            limit = 1_000i64 * self.opts.walkmaxeff as i64;
        }
        crate::VERBOSE!(
            2,
            "walk scheduling: last {} current {} delta {}",
            self.last.walk.ticks,
            ticks,
            limit
        );
        let _ = self.walk_round(limit, false);
    }

    pub fn walk(&mut self) {
        // MODE_SCOPE_WALK (WALK): requires Search, adds Walk and
        // asserts !preprocessing, restoring the saved mode on exit.
        self.require_mode(Mode::Search);
        debug_assert!(!self.preprocessing);
        let saved_mode = self.mode;
        self.set_mode(Mode::Walk);
        // PROFILE_SCOPE_WALK (walk): profiling is not ported yet.
        self.walk_inner();
        self.mode = saved_mode;
    }
}

/*------------------------------------------------------------------------*/

// DDFW walk with full occurrence lists: port of legacy/src/ddfw.cpp,
// the upstream successor of walk_full_occs.cpp.  See the file header
// for the mapping of the new flattened option/statistic names.

pub type PositionType = u32;
pub const DDFW_INVALID_POSITION: PositionType = u32::MAX;

// This is the core structure representing positions in the array of values.
#[derive(Clone, Copy)]
pub struct DDFWTagged {
    pub counter_pos: PositionType,
    /// Debug/logging only in C++; kept unconditionally here.
    pub c: *mut Clause,
}

impl DDFWTagged {
    pub fn new(d: *mut Clause, pos: PositionType) -> Self {
        DDFWTagged {
            counter_pos: pos,
            c: d,
        }
    }
}

#[derive(Clone, Copy, Default)]
pub struct DDFWCompactBinary {
    pub lit: i32,
    pub other: i32,
}

// This is the main structure containing all informations about any
// clause: its weight, the critical variable (if any), the number of
// true literals, and the position in the array of broken clauses.
#[derive(Clone, Copy)]
pub struct DDFWCounter {
    pub clause: *mut Clause,
    pub binary_clause: DDFWCompactBinary,
    /// Only useful for debugging or logging in C++; kept here.
    pub always_clause: *mut Clause,
    pub weight: f64,
    pub critical_var: u32, // critical literal if any
    pub binary: bool,
    pub count: u32, // number of true literals
    pub pos: PositionType, // pos in the broken clauses
}

impl DDFWCounter {
    fn initialize_binary(&mut self, d: *mut Clause) {
        debug_assert!(!d.is_null());
        // SAFETY: 'd' is a live clause; only its header and first two
        // literals are read.
        let d_ref = unsafe { ClauseRef::from_raw(d) };
        if d_ref.size() == 2 {
            self.binary = true;
            let (l0, l1) = (d_ref.lit(0), d_ref.lit(1));
            self.binary_clause = DDFWCompactBinary {
                lit: l0,
                other: l1,
            };
        } else {
            self.binary = false;
        }
        self.always_clause = d;
        debug_assert!(self.binary || d == self.always_clause);
    }

    pub fn new(count: u32, pos: PositionType, critical_var: u32, d: *mut Clause, w: f64) -> Self {
        let mut counter = DDFWCounter {
            clause: d,
            binary_clause: DDFWCompactBinary::default(),
            always_clause: std::ptr::null_mut(),
            weight: w,
            critical_var,
            binary: false,
            count,
            pos,
        };
        counter.initialize_binary(d);
        counter
    }

    pub fn new_with_invalid_pos(count: u32, d: *mut Clause, w: f64) -> Self {
        Self::new(count, DDFW_INVALID_POSITION, 0, d, w)
    }

    pub fn satisfied(&self) -> bool {
        self.count != 0
    }
}

pub struct WalkerDDFW {
    pub internal: *mut Internal,
    pub random: Random,              // local random number generator
    pub ticks: i64,                  // ticks to approximate run time
    pub limit: i64,                  // limit on number of propagations
    pub broken: Vec<DDFWTagged>,     // currently unsatisfied clauses
    pub var_weights: Vec<(f64, f64)>, // unsat, sat
    pub flips: Vec<i32>, // remember the flips compared to the last best saved model
    pub best_trail_pos: i32,
    pub minimum: usize,
    pub best_values: Vec<i8>, // best model stored so far
    /// Set when this round aborted early because another portfolio
    /// worker found a satisfying assignment (see the file header).
    pub aborted_early: bool,
    // counts the number of transferred weight in order to estimate how
    // much the imprecision accumulated (debug only in C++)
    pub transferred_weights: f64,
    // variables appearing in a broken clause, called uvars in the paper
    pub vars_in_broken: Vec<i32>,
    pub position_vars_in_broken: Vec<PositionType>,
    pub noccs_vars_in_broken: Vec<u32>,
    pub last_searched_vars_in_broken: usize,
    // for sideways jumps, we remember all the literals that have no
    // impact on the overall cost
    pub no_gain_literals: Vec<i32>,
    // the core part: the weights
    pub weight_clause_info: Vec<DDFWCounter>,
    // walk occurrences
    pub woccs: Vec<Vec<DDFWTagged>>,
}

impl WalkerDDFW {
    // yal-lin uses 8.0.
    pub const BASE_WEIGHT: f64 = 100.0;
    pub const INVALID_POSITION: PositionType = DDFW_INVALID_POSITION;

    pub fn new(internal: *mut Internal, limit: i64) -> Self {
        debug_assert!(!internal.is_null());
        let (seed, walk_count, max_var, irredundant) = unsafe {
            (
                (*internal).opts.seed,
                (*internal).stats.walk,
                (*internal).max_var,
                (*internal).stats.clauses_now_irr,
            )
        };
        let mut random = Random::from_seed(seed as u64); // global random seed
        random.add(walk_count as u64); // different seed every time
        let nvars = if max_var > 0 { max_var as usize } else { 0 };
        WalkerDDFW {
            internal,
            random,
            ticks: 0,
            limit,
            broken: Vec::new(),
            var_weights: Vec::new(),
            flips: Vec::with_capacity(nvars / 4),
            best_trail_pos: -1,
            minimum: usize::MAX,
            best_values: vec![0; nvars + 1],
            aborted_early: false,
            transferred_weights: 0.0,
            vars_in_broken: Vec::new(),
            position_vars_in_broken: Vec::new(),
            noccs_vars_in_broken: Vec::new(),
            last_searched_vars_in_broken: 0,
            no_gain_literals: Vec::new(),
            weight_clause_info: Vec::with_capacity(1 + irredundant.max(0) as usize),
            woccs: vec![Vec::new(); 2 * nvars + 2],
        }
    }

    pub fn occs(&mut self, internal: &Internal, lit: i32) -> &mut Vec<DDFWTagged> {
        let idx = internal.vlit(lit);
        debug_assert!(idx < self.woccs.len());
        &mut self.woccs[idx]
    }

    pub fn occs_ref(&self, internal: &Internal, lit: i32) -> &Vec<DDFWTagged> {
        let idx = internal.vlit(lit);
        debug_assert!(idx < self.woccs.len());
        &self.woccs[idx]
    }

    pub fn critical_sat_weight_ref(&self, internal: &Internal, lit: i32) -> f64 {
        let idx = internal.vidx(lit) as usize;
        debug_assert!(idx < self.var_weights.len());
        self.var_weights[idx].1
    }

    pub fn critical_sat_weight_mut(&mut self, internal: &Internal, lit: i32) -> &mut f64 {
        let idx = internal.vidx(lit) as usize;
        debug_assert!(idx < self.var_weights.len());
        &mut self.var_weights[idx].1
    }

    pub fn critical_unsat_weight_ref(&self, internal: &Internal, lit: i32) -> f64 {
        let idx = internal.vidx(lit) as usize;
        debug_assert!(idx < self.var_weights.len());
        self.var_weights[idx].0
    }

    pub fn critical_unsat_weight_mut(&mut self, internal: &Internal, lit: i32) -> &mut f64 {
        let idx = internal.vidx(lit) as usize;
        debug_assert!(idx < self.var_weights.len());
        &mut self.var_weights[idx].0
    }

    pub fn uvar_count_ref(&self, internal: &Internal, lit: i32) -> u32 {
        let idx = internal.vidx(lit) as usize;
        debug_assert!(idx < self.noccs_vars_in_broken.len());
        self.noccs_vars_in_broken[idx]
    }

    pub fn uvar_count_mut(&mut self, internal: &Internal, lit: i32) -> &mut u32 {
        let idx = internal.vidx(lit) as usize;
        debug_assert!(idx < self.noccs_vars_in_broken.len());
        &mut self.noccs_vars_in_broken[idx]
    }

    pub fn clause_info(&mut self, pos: PositionType) -> &mut DDFWCounter {
        debug_assert!((pos as usize) < self.weight_clause_info.len());
        &mut self.weight_clause_info[pos as usize]
    }

    pub fn clause_info_ref(&self, pos: PositionType) -> &DDFWCounter {
        debug_assert!((pos as usize) < self.weight_clause_info.len());
        &self.weight_clause_info[pos as usize]
    }

    pub fn connect_clause(&mut self, internal: &Internal, lit: i32, clause: *mut Clause, pos: PositionType) {
        debug_assert!((pos as usize) < self.weight_clause_info.len());
        debug_assert!(self.clause_info_ref(pos).binary || self.clause_info_ref(pos).clause == clause);
        crate::LOG!(clause, "connecting clause on {} with already in occurrences {}", lit, self.occs_ref(internal, lit).len());
        self.occs(internal, lit).push(DDFWTagged::new(clause, pos));
    }

    pub fn connect_clause_all(&mut self, internal: &Internal, clause: *mut Clause, pos: PositionType) {
        debug_assert!((pos as usize) < self.weight_clause_info.len());
        debug_assert!(self.clause_info_ref(pos).binary || self.clause_info_ref(pos).clause == clause);
        // The clause is only scanned: `connect_clause` pushes to `woccs`
        // lists.
        for lit in unsafe { ClauseRef::from_raw(clause) }.lits_iter() {
            self.connect_clause(internal, lit, clause, pos);
        }
    }

    pub fn add_uvar(&mut self, internal: &Internal, lit: i32) {
        let idx = internal.vidx(lit);
        if internal.var(lit).level == 1 {
            return;
        }
        if self.uvar_count_ref(internal, lit) == 0 {
            self.position_vars_in_broken[idx as usize] = self.vars_in_broken.len() as PositionType;
            self.vars_in_broken.push(idx);
        }
        *self.uvar_count_mut(internal, lit) += 1;
    }

    pub fn remove_uvar(&mut self, internal: &Internal, lit: i32) {
        if internal.var(lit).level == 1 {
            return;
        }
        debug_assert!(self.uvar_count_ref(internal, lit) >= 1);
        if self.uvar_count_ref(internal, lit) == 1 {
            let pos = self.position_vars_in_broken[internal.vidx(lit) as usize];
            debug_assert!((pos as usize) < self.vars_in_broken.len());
            debug_assert!(self.vars_in_broken[pos as usize] == lit);
            let replacement = *self.vars_in_broken.last().unwrap();
            self.vars_in_broken[pos as usize] = replacement;
            self.vars_in_broken.pop();
            self.position_vars_in_broken[replacement as usize] = pos;
        }
        *self.uvar_count_mut(internal, lit) -= 1;
    }

    // for an explanation, please refer to the comment in walk.cpp

    // Push the literal on the buffer of flipped literals
    pub fn push_flipped(&mut self, internal: &Internal, flipped: i32) {
        debug_assert!(flipped != 0);
        if self.best_trail_pos < 0 {
            return;
        }

        let size_trail = self.flips.len();
        let limit = (internal.max_var / 4 + 1) as usize;
        if size_trail < limit {
            self.flips.push(flipped);
            return;
        }

        if self.best_trail_pos != 0 {
            self.save_walker_trail(internal, true);
            self.flips.push(flipped);
        } else {
            self.flips.clear();
            self.best_trail_pos = -1;
        }
    }

    // save the best assignment found so far in the flip buffer, if any was
    // found
    pub fn save_walker_trail(&mut self, _internal: &Internal, keep: bool) {
        debug_assert!(self.best_trail_pos != -1);
        debug_assert!((self.best_trail_pos as usize) <= self.flips.len());
        let best = self.best_trail_pos as usize;
        let kept = self.flips.len() - best;

        for k in 0..best {
            let lit = self.flips[k];
            debug_assert!(lit != 0);
            let value = crate::util::sign(lit) as i8;
            let idx = lit.unsigned_abs() as usize;
            self.best_values[idx] = value;
        }
        if !keep {
            return;
        }

        self.flips.copy_within(best.., 0);
        self.flips.truncate(kept);
        self.best_trail_pos = 0;
    }

    // export the best model from walk to the main solver
    pub fn save_final_minimum(&mut self, internal: &mut Internal, old_init_minimum: usize) {
        debug_assert!(self.minimum <= old_init_minimum);
        if self.minimum == old_init_minimum {
            return;
        }
        crate::VERBOSE!(3, "saving the final walk minimum {}", self.minimum);

        if self.best_trail_pos == 0 || self.best_trail_pos == -1 {
            // minimum already saved
        } else {
            self.save_walker_trail(internal, false);
        }

        internal.stats.walk_improved += 1;
        for idx in 1..=internal.max_var {
            let val = self.best_values[idx as usize];
            if val != 0 {
                internal.phases.saved[idx as usize] = val;
            } else {
                debug_assert!(!internal.active(idx));
            }
        }
        let mut prev = std::mem::take(&mut internal.phases.prev);
        internal.copy_phases(&mut prev);
        internal.phases.prev = prev;
    }

    /*------------------------------------------------------------------------*/

    pub fn make_clause(&mut self, internal: &mut Internal, t: DDFWTagged, lit: i32) {
        debug_assert!(internal.val(lit) > 0);
        debug_assert!((t.counter_pos as usize) < self.weight_clause_info.len());
        let old_critical = self.clause_info_ref(t.counter_pos).critical_var;
        self.clause_info(t.counter_pos).critical_var ^= internal.vidx(lit) as u32;
        let old_count = {
            let d = self.clause_info(t.counter_pos);
            let oc = d.count;
            d.count += 1;
            oc
        };
        if old_count != 0 {
            crate::LOG!(t.c, "already made with counter {}", self.clause_info_ref(t.counter_pos).count);
            debug_assert!(self.clause_info_ref(t.counter_pos).pos == Self::INVALID_POSITION);
            if old_count == 1 {
                let weight = self.clause_info_ref(t.counter_pos).weight;
                *self.critical_sat_weight_mut(internal, old_critical as i32) -= weight;
            }
            return;
        }
        crate::LOG!(t.c, "make");
        debug_assert!(self.clause_info_ref(t.counter_pos).pos != Self::INVALID_POSITION);
        debug_assert!((self.clause_info_ref(t.counter_pos).pos as usize) < self.broken.len());
        self.ticks += 1;
        let last = *self.broken.last().unwrap();
        let pos = self.clause_info_ref(t.counter_pos).pos;
        debug_assert!((pos as usize) < self.broken.len());
        self.broken[pos as usize] = last;
        // the order is important
        self.clause_info(last.counter_pos).pos = pos;
        self.clause_info(t.counter_pos).pos = Self::INVALID_POSITION;
        self.broken.pop();

        self.ticks += 1;
        let counter = *self.clause_info_ref(t.counter_pos);
        // Iterate the two binary literals, or a bounded slice of the
        // clause, in place of the former temporary Vec: `remove_uvar`
        // only rewrites walker bookkeeping, never clause literals.
        if counter.binary {
            for l in [counter.binary_clause.lit, counter.binary_clause.other] {
                let idx = internal.vidx(l);
                self.remove_uvar(internal, idx);
                *self.critical_unsat_weight_mut(internal, l) -= counter.weight;
            }
        } else {
            self.ticks += 1;
            for l in unsafe { ClauseRef::from_raw(counter.clause) }.lits_iter() {
                let idx = internal.vidx(l);
                self.remove_uvar(internal, idx);
                *self.critical_unsat_weight_mut(internal, l) -= counter.weight;
            }
        }
        debug_assert!(self.clause_info_ref(t.counter_pos).critical_var == internal.vidx(lit) as u32);
        *self.critical_sat_weight_mut(internal, lit) += counter.weight;
    }

    pub fn make_clauses_along_occurrences(&mut self, internal: &mut Internal, lit: i32) {
        // Resolve the occurrence list once (bounded ptr+len snapshot)
        // and iterate it raw: `make_clause` rewrites
        // counters/broken/weights but never pushes to or pops from
        // any `woccs` list, and `woccs` itself never resizes here, so
        // the snapshot stays valid across the `&mut self` calls and
        // yields exactly the same elements in the same order.
        let widx = internal.vlit(lit);
        debug_assert!(widx < self.woccs.len());
        let occs_ptr = self.woccs[widx].as_ptr();
        let occs_len = self.woccs[widx].len();
        crate::LOG!("making clauses with {} along {} occurrences", lit, occs_len);
        debug_assert!(internal.val(lit) > 0);
        let mut made = 0usize;
        self.ticks += 1 + internal.cache_lines_of(occs_len, std::mem::size_of::<*mut Clause>());

        for oi in 0..occs_len {
            let c = unsafe { *occs_ptr.add(oi) };
            self.make_clause(internal, c, lit);
            made += 1;
        }
        crate::LOG!("made {} clauses by flipping {}, still {} broken", made, lit, self.broken.len());
        let _ = made;
    }

    pub fn make_clauses(&mut self, internal: &mut Internal, lit: i32) {
        // PROFILE_SCOPE (walkflipWL): profiling is not ported yet.
        let old = self.ticks;
        self.make_clauses_along_occurrences(internal, lit);
        internal.stats.ticks_walk_flip_wl += self.ticks - old;
    }

    pub fn break_clauses(&mut self, internal: &mut Internal, lit: i32) {
        // PROFILE_SCOPE (walkflipbroken): profiling is not ported yet.
        let old = self.ticks;
        crate::LOG!("breaking clauses on {}", lit);
        // Finally add all new unsatisfied (broken) clauses.

        // Resolve the occurrence list once (bounded ptr+len
        // snapshot) and iterate it raw: the body rewrites
        // counters/weights and pushes to `broken` / `vars_in_broken`,
        // never to any `woccs` list, and `woccs` itself never
        // resizes here, so the snapshot stays valid and yields
        // exactly the same elements in the same order.
        let widx = internal.vlit(lit);
        debug_assert!(widx < self.woccs.len());
        let occs_ptr = self.woccs[widx].as_ptr();
        let ws_len = self.woccs[widx].len();
        self.ticks += 1 + internal.cache_lines_of(ws_len, std::mem::size_of::<*mut Clause>());

        crate::LOG!("trying to break {} clauses", ws_len);

        for wi in 0..ws_len {
            let w = unsafe { *occs_ptr.add(wi) };
            let pos = w.counter_pos;
            debug_assert!((pos as usize) < self.weight_clause_info.len());
            let old_critical = self.clause_info_ref(pos).critical_var;
            self.clause_info(pos).critical_var ^= internal.vidx(lit) as u32;
            crate::LOG!(w.c, "trying to break");
            let new_count = {
                let d = self.clause_info(pos);
                debug_assert!(d.count >= 1);
                d.count -= 1;
                d.count
            };
            let weight = self.clause_info_ref(pos).weight;
            // new critical
            if new_count == 1 {
                let critical = self.clause_info_ref(pos).critical_var;
                *self.critical_sat_weight_mut(internal, critical as i32) += weight;
                continue;
            }
            // still satisfied
            if new_count != 0 {
                continue;
            }
            crate::LOG!(w.c, "new broken clause with weight {}", weight);
            *self.critical_sat_weight_mut(internal, old_critical as i32) -= weight;
            let new_pos = self.broken.len() as PositionType;
            self.clause_info(pos).pos = new_pos;
            self.broken.push(w);
            let counter = *self.clause_info_ref(pos);
            if counter.binary {
                for l in [counter.binary_clause.lit, counter.binary_clause.other] {
                    self.add_uvar(internal, l);
                    *self.critical_unsat_weight_mut(internal, l) += weight;
                }
            } else {
                self.ticks += 1;
                for l in unsafe { ClauseRef::from_raw(counter.clause) }.lits_iter() {
                    self.add_uvar(internal, l);
                    *self.critical_unsat_weight_mut(internal, l) += weight;
                }
            }
        }
        crate::LOG!("broken clauses by flipping {}", lit);
        internal.stats.ticks_walk_flip_broke += self.ticks - old;
    }

    pub fn walk_ddfw_flip_lit(&mut self, internal: &mut Internal, lit: i32) {
        internal.require_mode(Mode::Walk);
        // PROFILE_SCOPE (walkflip): profiling is not ported yet.
        crate::LOG!("flipping assign {}", lit);
        debug_assert!(internal.val(lit) < 0);
        debug_assert!(internal.active(lit));
        let old = self.ticks;

        // First flip the literal value.
        let tmp = crate::util::sign(lit) as i8;
        let idx = lit.unsigned_abs() as i32;
        internal.set_val(idx, tmp);
        debug_assert!(internal.val(lit) > 0);

        self.make_clauses(internal, lit);
        self.break_clauses(internal, -lit);

        internal.stats.ticks_walk_flip += self.ticks - old;
    }

    /*------------------------------------------------------------------------*/
    // babywalk does not filter out here that the weights are <= 0.

    pub fn satisfied_maximum_weight_neighbor(
        &mut self,
        internal: &Internal,
        c: &DDFWCounter,
    ) -> PositionType {
        crate::LOG!(c.always_clause, "searching for maximum weight neighbor of");
        let mut max_clause = Self::INVALID_POSITION;
        let mut max_weight = 0.0f64;
        // Unified slice view (backing array for the binary case) in
        // place of the former temporary Vec; the inner scan only
        // reads occurrence lists and clause counters.
        let binary_lits = [c.binary_clause.lit, c.binary_clause.other];
        let lits: &[i32] = if c.binary {
            &binary_lits
        } else {
            self.ticks += 1;
            // SAFETY: 'c.clause' is a live clause; the slice is only
            // read during the scan below.
            let c_ref = unsafe { ClauseRef::from_raw(c.clause) };
            unsafe { std::slice::from_raw_parts(c_ref.lits_ptr(), c_ref.size().max(0) as usize) }
        };
        // Bounded snapshot of the clause counters: this scan only
        // reads them (and bumps `ticks`, a separate field), so the
        // allocation is stable for the whole scan.  Each literal's
        // occurrence list is likewise resolved once (ptr+len) before
        // its inner loop instead of re-deriving it per occurrence;
        // nothing here pushes to any `woccs` list.
        let info_ptr = self.weight_clause_info.as_ptr();
        let info_len = self.weight_clause_info.len();
        for &lit in lits {
            let widx = internal.vlit(lit);
            debug_assert!(widx < self.woccs.len());
            let occs_ptr = self.woccs[widx].as_ptr();
            let occs_len = self.woccs[widx].len();
            self.ticks += 1 + internal.cache_lines_of(occs_len, std::mem::size_of::<*mut Clause>());
            for oi in 0..occs_len {
                let tag = unsafe { *occs_ptr.add(oi) };
                debug_assert!((tag.counter_pos as usize) < info_len);
                let neighbor = unsafe { *info_ptr.add(tag.counter_pos as usize) };
                if !neighbor.satisfied() {
                    continue;
                }
                if neighbor.weight >= max_weight {
                    max_clause = tag.counter_pos;
                    max_weight = neighbor.weight;
                }
            }
        }
        max_clause
    }

    pub fn random_satisfied_big_weight_clause(&mut self, w_0: f64) -> PositionType {
        debug_assert!(!self.weight_clause_info.is_empty());
        let mut max_clause = Self::INVALID_POSITION;
        while max_clause == Self::INVALID_POSITION {
            let pos = self.random.pick_int(0, self.weight_clause_info.len() as i32 - 1);
            debug_assert!((pos as usize) < self.weight_clause_info.len());
            let c = *self.clause_info_ref(pos as PositionType);
            if !c.satisfied() {
                continue;
            }
            crate::LOG!("searching at position {} with weight {} < {}", pos, c.weight, w_0);
            if c.weight < w_0 {
                continue;
            }
            max_clause = pos as PositionType;
            debug_assert!(max_clause != Self::INVALID_POSITION);
            break;
        }
        max_clause
    }

    // side remark: we assume that there is a variable to flip without loss. In
    // yal-lin, the functions also handles the case there is no such variable,
    // but the assumptions is checked before the function call.
    pub fn do_sideways_jump(&mut self, internal: &mut Internal) {
        debug_assert!(!self.no_gain_literals.is_empty());
        let pos = self.random.pick_int(0, self.no_gain_literals.len() as i32 - 1);
        let lit = self.no_gain_literals[pos as usize];
        self.walk_ddfw_flip_lit(internal, lit);
        self.push_flipped(internal, lit);
        internal.stats.walk_flips += 1;
        internal.stats.walk_broken += self.broken.len() as i64;
        internal.stats.walk_flips_sideways += 1;
    }

    pub fn transfer_weights(&mut self, internal: &mut Internal) {
        // PROFILE_SCOPE (walktransferweights): profiling is not ported yet.
        crate::LOG!("transferring weights");
        // In TaSSAT, the value is different in each thread by taking a value
        // between 10% + thread_id / number_of_threads.
        let strat = internal.opts.walkddfwstrat;
        let cspt = if strat != 3 { 0.1 } else { 0.01 }; // probability to choose random satisfied clause
        const C_BIG: f64 = 2.0; // big weight increase factor
        const C_SMALL: f64 = 1.0; // small weight increase factor

        self.transferred_weights += self.broken.len() as f64;

        internal.stats.walk_flips_transfer += 1;
        // Upstream charges 'sizeof(DDFW_Tagged)', which is 4 in the
        // release (-DNDEBUG) build: the 'Clause *' member is debug-only
        // there.  Our 'DDFWTagged' always carries the pointer (16
        // bytes), so charge the release size to keep tick accounting
        // (and hence walk-round termination) identical to upstream.
        self.ticks += 1 + internal.cache_lines_of(self.broken.len(), 4);
        // Snapshot-length index loop over `broken`: the body only
        // transfers weights (counters/weights/random state) and
        // never pushes to or pops from `broken`.
        let broken_len = self.broken.len();
        for bi in 0..broken_len {
            let c = self.broken[bi];
            debug_assert!((c.counter_pos as usize) < self.weight_clause_info.len());
            crate::LOG!(c.c, "transferring weight to");
            let robber = *self.clause_info_ref(c.counter_pos);
            let mut robbed_pos = self.satisfied_maximum_weight_neighbor(internal, &robber);
            let p = self.random.generate_double();
            if robbed_pos == Self::INVALID_POSITION || p <= cspt {
                robbed_pos = self.random_satisfied_big_weight_clause(Self::BASE_WEIGHT);
            }
            // TODO does this really trigger?
            if robbed_pos == Self::INVALID_POSITION {
                continue;
            }
            debug_assert!((robbed_pos as usize) < self.weight_clause_info.len());
            let robbed_weight = self.clause_info_ref(robbed_pos).weight;
            debug_assert!(robbed_pos != c.counter_pos);

            // coefficients for the weight transfer.
            let coeff_a: f64;
            let coeff_c: f64;
            // this is the linear transfer function from the paper. The original
            // ddfw implementation had actually coeff_a == 0 and `coeff_c ==
            // robbed.weight > w_0 ? c_big : c_small` with the inverted small/big!
            //
            // The idea of the condition `robbed.weight > w_0` is to initially
            // transfer more weights and later less.
            //
            // One important difference is that Tassat has a different base-weight,
            // but the authors have decided not to scale the coefficients in the
            // linear_wt2 function and just use the old coefficients as 2 from a
            // base weight of 8 is the same as 2 from a base weight of 100.
            // Therefore, we have decided to scale the weight accordingly.
            let weight_larger = robbed_weight > Self::BASE_WEIGHT;
            match strat {
                0 => {
                    // lw-itl
                    coeff_a = if weight_larger { 0.1 } else { 0.05 };
                    coeff_c = if weight_larger { 2.0 } else { 1.0 };
                }
                1 => {
                    // lw-ite
                    coeff_a = 0.075;
                    coeff_c = 1.75 * Self::BASE_WEIGHT / 8.0;
                }
                2 => {
                    // lw-ith, called linear_wt2 in tassat
                    coeff_a = if weight_larger { 0.05 } else { 0.10 };
                    coeff_c = (if weight_larger { C_SMALL } else { C_BIG }) * Self::BASE_WEIGHT / 8.0;
                }
                3 => {
                    // original ddfw, not in tassat anymore
                    coeff_a = 0.0;
                    coeff_c = (if weight_larger { C_BIG } else { C_SMALL }) * Self::BASE_WEIGHT / 8.0;
                }
                _ => {
                    // tassat
                    debug_assert!(strat == 4);
                    if robbed_weight == Self::BASE_WEIGHT {
                        coeff_a = 1.0; // initpct in the TaSSaT paper
                        coeff_c = 0.0; // simplified to 0 in the TaSSAT paper
                    } else {
                        coeff_a = 0.075; // currpct in the TaSSaT paper
                        coeff_c = 0.175 * Self::BASE_WEIGHT; // baspct in the TaSSaT paper
                    }
                }
            }
            let weight_difference = robbed_weight * coeff_a + coeff_c;
            self.clause_info(c.counter_pos).weight += weight_difference;
            self.clause_info(robbed_pos).weight -= weight_difference;
            crate::LOG!(self.clause_info_ref(robbed_pos).always_clause, "transferring weight from");
            self.update_unsat_weights(internal, c.counter_pos, weight_difference);
            self.update_sat_weights(internal, robbed_pos, weight_difference);
        }
    }

    pub fn update_unsat_weights(&mut self, internal: &Internal, pos: PositionType, weight_difference: f64) {
        debug_assert!((pos as usize) < self.weight_clause_info.len());
        let w = *self.clause_info_ref(pos);
        debug_assert!(w.count == 0);
        let binary_lits = [w.binary_clause.lit, w.binary_clause.other];
        let lits: &[i32] = if w.binary {
            &binary_lits
        } else {
            self.ticks += 1;
            // SAFETY: 'w.clause' is a live clause; the slice is only read
            // during the scan below.
            let w_ref = unsafe { ClauseRef::from_raw(w.clause) };
            unsafe { std::slice::from_raw_parts(w_ref.lits_ptr(), w_ref.size().max(0) as usize) }
        };
        for &lit in lits {
            *self.critical_unsat_weight_mut(internal, lit) += weight_difference;
        }
    }

    pub fn update_sat_weights(&mut self, internal: &Internal, pos: PositionType, weight_difference: f64) {
        debug_assert!((pos as usize) < self.weight_clause_info.len());
        debug_assert!(self.clause_info_ref(pos).count != 0);
        if self.clause_info_ref(pos).count != 1 {
            return;
        }
        let var = self.clause_info_ref(pos).critical_var;
        *self.critical_sat_weight_mut(internal, var as i32) -= weight_difference;
    }

    /*------------------------------------------------------------------------*/

    pub fn check_occs(&self, internal: &Internal) {
        #[cfg(not(debug_assertions))]
        {
            let _ = internal;
            return;
        }
        #[cfg(debug_assertions)]
        {
            let mut sat_weights = vec![0.0f64; internal.max_var as usize + 1];
            let mut unsat_weights = vec![0.0f64; internal.max_var as usize + 1];
            for idx in 1..=internal.max_var {
                for lit in [idx, -idx] {
                    for w in self.occs_ref(internal, lit) {
                        debug_assert!((w.counter_pos as usize) < self.weight_clause_info.len());
                    }
                }
            }

            let mut unsatisfied = 0u32;
            for c in self.weight_clause_info.iter() {
                let mut count = 0u32;
                let mut xor_lit = 0u32;
                let mut satisfied = false;
                for lit in unsafe { ClauseRef::from_raw(c.always_clause) }.lits_iter() {
                    if internal.val(lit) > 0 {
                        count += 1;
                        xor_lit ^= internal.vidx(lit) as u32;
                        satisfied = true;
                    }
                }
                debug_assert!(count == c.count);
                debug_assert!(c.critical_var == xor_lit);
                if count == 0 {
                    unsatisfied += 1;
                }
                if !satisfied {
                    debug_assert!((c.pos as usize) < self.broken.len());
                    debug_assert!(self.broken[c.pos as usize].c == c.always_clause);
                }
                if count == 1 {
                    sat_weights[internal.vidx(xor_lit as i32) as usize] += c.weight;
                }
                if count == 0 {
                    for lit in unsafe { ClauseRef::from_raw(c.always_clause) }.lits_iter() {
                        unsat_weights[internal.vidx(lit) as usize] += c.weight;
                    }
                }
            }
            debug_assert!(self.broken.len() as u32 == unsatisfied);

            // exact values do not work due to rounding issues; see the
            // explanation in ddfw.cpp.
            let bound = 0.0001 * (self.transferred_weights + 1.0);
            for v in 1..=internal.max_var {
                debug_assert!(
                    (unsat_weights[internal.vidx(v) as usize]
                        - self.critical_unsat_weight_ref(internal, v))
                        .abs()
                        < bound
                );
                debug_assert!(
                    (sat_weights[internal.vidx(v) as usize]
                        - self.critical_sat_weight_ref(internal, v))
                        .abs()
                        < bound
                );
            }
        }
    }

    pub fn check_vars_in_broken(&self, internal: &Internal) {
        #[cfg(not(debug_assertions))]
        {
            let _ = internal;
            return;
        }
        #[cfg(debug_assertions)]
        {
            let mut count = vec![0usize; internal.max_var as usize + 1];
            for t in self.broken.iter() {
                debug_assert!(!t.c.is_null());
                debug_assert!((t.counter_pos as usize) < self.weight_clause_info.len());
                debug_assert!(self.clause_info_ref(t.counter_pos).always_clause == t.c);
                for lit in unsafe { ClauseRef::from_raw(t.c) }.lits_iter() {
                    debug_assert!(internal.val(lit) < 0);
                    count[internal.vidx(lit) as usize] += 1;
                }
            }
            debug_assert!(self.vars_in_broken.len() <= internal.max_var as usize);
            for v in 1..=internal.max_var {
                // for assumption, count is not important:
                if internal.var(v).level == 1 {
                    continue;
                }
                debug_assert!(count[v as usize] == self.uvar_count_ref(internal, v) as usize);
                if count[v as usize] != 0 {
                    debug_assert!(
                        (self.position_vars_in_broken[v as usize] as usize)
                            < self.vars_in_broken.len()
                    );
                    debug_assert!(self.vars_in_broken[self.position_vars_in_broken[v as usize] as usize] == v);
                }
            }
        }
    }

    pub fn check_broken(&self, internal: &Internal) {
        #[cfg(not(debug_assertions))]
        {
            let _ = internal;
            return;
        }
        #[cfg(debug_assertions)]
        {
            for t in self.broken.iter() {
                debug_assert!(!t.c.is_null());
                debug_assert!((t.counter_pos as usize) < self.weight_clause_info.len());
                debug_assert!(self.clause_info_ref(t.counter_pos).always_clause == t.c);
                for lit in unsafe { ClauseRef::from_raw(t.c) }.lits_iter() {
                    debug_assert!(internal.val(lit) < 0);
                }
            }
        }
    }

    pub fn check_all(&self, internal: &Internal) {
        self.check_broken(internal);
        self.check_occs(internal);
        self.check_vars_in_broken(internal);
    }

    // In a departure from the yal-lin implementation we remember where we found
    // a literal for the last time and start from here. Unlike the cache for
    // propagations, we do not save a quadratic effort, because we have to go
    // through all literals anyway. However, this is an attempt to flip in a
    // more fair way (first literals with the same probability as the last
    // literals), as we pick the first reached minimum.
    //
    // Also the only store the literals for sideways jumps (yal-lin and ddfw
    // only), only when the option is activated.
    pub fn find_weight_reducing_variable(&mut self, internal: &Internal) -> (i32, f64) {
        // PROFILE_SCOPE (walkwrv): profiling is not ported yet.
        let mut weight_reducing_var = 0i32;
        let mut best_new_satisfied = 0.0f64;
        let mut loop_iterations = 0i64;
        let sideways_opt = internal.opts.walkddfwstrat < 4;
        if sideways_opt {
            self.no_gain_literals.clear();
        }
        let mid = if self.last_searched_vars_in_broken < self.vars_in_broken.len() {
            self.last_searched_vars_in_broken
        } else {
            self.vars_in_broken.len()
        };

        // Index loops over both segments of `vars_in_broken`: the
        // scan pushes only to `no_gain_literals` (a different Vec).
        let vars_len = self.vars_in_broken.len();
        // first segment [mid, end)
        for it_pos in mid..vars_len {
            let idx = self.vars_in_broken[it_pos];
            let lit = if internal.val(idx) > 0 { -idx } else { idx };
            let flip_gain = self.critical_unsat_weight_ref(internal, lit)
                - self.critical_sat_weight_ref(internal, lit);
            crate::LOG!("considering flipping {} gives {}", lit, flip_gain);
            if flip_gain > best_new_satisfied {
                best_new_satisfied = flip_gain;
                weight_reducing_var = idx;
                loop_iterations += 1;
                self.last_searched_vars_in_broken = it_pos;
            } else if sideways_opt && flip_gain == 0.0 {
                self.no_gain_literals.push(lit);
            }
        }

        // second segment [0, mid)
        for it_pos in 0..mid {
            let idx = self.vars_in_broken[it_pos];
            let lit = if internal.val(idx) > 0 { -idx } else { idx };
            let flip_gain = self.critical_unsat_weight_ref(internal, lit)
                - self.critical_sat_weight_ref(internal, lit);
            crate::LOG!("considering flipping {} gives {}", lit, flip_gain);
            if flip_gain < 0.0 {
                continue;
            }
            if flip_gain > best_new_satisfied {
                best_new_satisfied = flip_gain;
                weight_reducing_var = idx;
                loop_iterations += 1;
                self.last_searched_vars_in_broken = it_pos;
            } else if sideways_opt && flip_gain == 0.0 {
                self.no_gain_literals.push(lit);
            }
        }
        self.ticks += internal.cache_lines_of(self.vars_in_broken.len(), std::mem::size_of::<i32>())
            + loop_iterations / 64;
        if weight_reducing_var != 0 && internal.val(weight_reducing_var) > 0 {
            weight_reducing_var = -weight_reducing_var;
        }

        if weight_reducing_var != 0 {
            crate::LOG!(
                "deciding to flip {} gives {}",
                weight_reducing_var,
                best_new_satisfied
            );
        } else {
            crate::LOG!("no literal to flip");
        }
        (weight_reducing_var, best_new_satisfied)
    }

    /*------------------------------------------------------------------------*/

    // sets up the occurrence lists
    pub fn import_clauses(&mut self, internal: &mut Internal, failed: &mut bool) -> bool {
        let nvars = internal.max_var as usize;
        self.var_weights = vec![(0.0, 0.0); nvars + 1];
        self.noccs_vars_in_broken = vec![0; nvars + 1];
        self.position_vars_in_broken = vec![Self::INVALID_POSITION; nvars + 1];

        // Snapshot-length index loop over `internal.clauses`: the
        // body pushes only to walker bookkeeping (`weight_clause_info`,
        // `woccs`, `broken`, weights), never to `internal.clauses`.
        let clauses_len = internal.clauses.len();
        for ci in 0..clauses_len {
            let c = internal.clauses[ci];
            // SAFETY: 'c' is a live clause owned by the solver; the
            // header reads below only inspect it (the literal swaps stay
            // on the raw pointer).
            let c_ref = unsafe { ClauseRef::from_raw(c) };
            if c_ref.garbage() {
                continue;
            }
            if c_ref.redundant() {
                if internal.opts.walkredundant == 0 {
                    continue;
                }
                if !internal.likely_to_be_kept_clause(c) {
                    continue;
                }
            }
            crate::LOG!(c, "checking clause");
            let mut satisfiable = false; // contains not only assumptions
            let mut satisfied = 0u32; // clause satisfied?

            // Move satisfied literals to the front by swapping in
            // place through the raw literal pointer, instead of
            // cloning the Vec, swapping in the copy and assigning it
            // back. The reordering persists even on the failure
            // `break` below, exactly as the former assign-back (which
            // also preceded that check) did.
            let lits_ptr = unsafe { (*c).lits_mut().as_mut_ptr() };
            let size = c_ref.size();
            let mut critical = 0u32;

            // Move to front satisfied literals and determine whether there
            // is at least one (non-assumed) literal that can be flipped.
            for i in 0..size as usize {
                let lit = unsafe { *lits_ptr.add(i) };
                debug_assert!(internal.active(lit)); // Due to garbage collection.
                if internal.val(lit) > 0 {
                    critical ^= internal.vidx(lit) as u32;
                    let front = unsafe { *lits_ptr.add(satisfied as usize) };
                    unsafe {
                        *lits_ptr.add(satisfied as usize) = lit;
                        *lits_ptr.add(i) = front;
                    }
                    if satisfied == 0 {
                        crate::LOG!("first satisfying literal {}", lit);
                    }
                    satisfied += 1;
                } else if !satisfiable && internal.var(lit).level > 1 {
                    crate::LOG!("non-assumption potentially satisfying literal {}", lit);
                    satisfiable = true;
                }
            }

            if satisfied == 0 && !satisfiable {
                crate::LOG!(c, "due to assumptions unsatisfiable");
                crate::LOG!("stopping local search since assumptions falsify a clause");
                *failed = true;
                break;
            }

            debug_assert!(satisfied <= size as u32);
            let pos = self.weight_clause_info.len() as PositionType;
            let cw = DDFWCounter::new(satisfied, Self::INVALID_POSITION, critical, c, Self::BASE_WEIGHT);
            crate::LOG!(c, "found {} clauses so far, it has {} satisfied literals", pos, satisfied);
            self.weight_clause_info.push(cw);
            self.connect_clause_all(internal, c, pos);

            if satisfied == 0 {
                debug_assert!(satisfiable); // at least one non-assumed variable ...
                crate::LOG!(c, "broken");
                debug_assert!((pos as usize) < self.weight_clause_info.len());
                self.clause_info(pos).pos = self.broken.len() as PositionType;
                self.broken.push(DDFWTagged::new(c, pos));
                self.ticks += 1;
                for lit in c_ref.lits_iter() {
                    *self.critical_unsat_weight_mut(internal, lit) += cw.weight;
                    self.add_uvar(internal, lit);
                }
            } else if satisfied == 1 {
                *self.critical_sat_weight_mut(internal, critical as i32) += cw.weight;
            }
        }
        true
    }
}

// Legacy name of the full-occurrence walker (see file header).
pub type WalkerFO = WalkerDDFW;

/*------------------------------------------------------------------------*/
// Opt-in parallel DDFW portfolio (env var `CADICAL_WALK_THREADS`, see
// the file header).  A `WalkSnapshot` is owned plain data (no clause
// pointers, no trait objects, no `Internal` references), so it can be
// shared read-only across scoped threads; each worker builds its own
// exclusive `Internal` clone from it inside its thread.

struct WalkClauseSnapshot {
    old_ptr: usize,
    id: i64,
    used: u32,
    flags: u32,
    glue: i32,
    pos: i32,
    lits: Vec<i32>,
}

#[derive(Clone, Copy, Default)]
struct WalkStatsSnapshot {
    walk: i64,
    walk_minimum: i64,
    clauses_now_irr: i64,
    vars_all_fixed: i64,
    vars_active: i64,
    rephased: i64,
    ticks: i64,
    ticks_walk: i64,
    ticks_walk_break: i64,
    ticks_walk_flip: i64,
    ticks_walk_flip_broke: i64,
    ticks_walk_flip_wl: i64,
    ticks_walk_pick: i64,
    walk_broken: i64,
    walk_flips: i64,
    walk_flips_reducing: i64,
    walk_flips_sideways: i64,
    walk_flips_transfer: i64,
    walk_improved: i64,
}

struct WalkSnapshot {
    max_var: i32,
    vsize: usize,
    mode: i32,
    tier1: [i32; 2],
    tier2: [i32; 2],
    stable: bool,
    score_inc: f64,
    propagated: usize,
    propagated2: usize,
    propergated: usize,
    num_assigned: usize,
    clause_id: i64,
    original_id: i64,
    reserved_ids: i64,
    conflict_id: i64,
    saved_decisions: i64,
    base_seed: i32,
    conflict_ptr: usize,
    newest_clause_ptr: usize,
    probe_reason_ptr: usize,
    ignore_ptr: usize,
    // `vals` indexed by `lit + max_var`; the remaining per-variable
    // tables are verbatim copies (internal numbering is preserved).
    vals: Vec<i8>,
    marks: Vec<i8>,
    frozentab: Vec<u32>,
    i2e: Vec<i32>,
    relevanttab: Vec<u32>,
    e2i: Vec<i32>,
    ervars: Vec<bool>,
    is_observed: Vec<bool>,
    phases: Phases,
    vtab: Vec<Var>,
    ftab: Vec<Flags>,
    parents: Vec<i32>,
    ptab: Vec<i32>,
    ntab: Vec<i64>,
    btab: Vec<i64>,
    gtab: Vec<i64>,
    stab: Vec<f64>,
    trail: Vec<i32>,
    control: Vec<Level>,
    clauses: Vec<WalkClauseSnapshot>,
    wtab_len: usize,
    otab_len: usize,
    tainted: Vec<bool>,
    witness: Vec<bool>,
    ext_units: Vec<i64>,
    ext_flags: Vec<bool>,
    // Option values indexed by option-table index (see `Options::val`).
    opt_vals: Vec<i32>,
    stats: WalkStatsSnapshot,
    lim: Limit,
    last: Last,
    inc: Inc,
    averages: Averages,
    delay: [Delay; 2],
    congruence_delay: Delay,
    delaying_vivify_irredundant: Delay,
    delaying_sweep: Delay,
    prefix: String,
}

struct WalkWorkerResult {
    thread_id: usize,
    res: i32,
    /// True when this worker aborted its round early because
    /// another portfolio worker found a satisfying assignment and
    /// set the shared stop signal (its `res`/minimum are those at
    /// the abort point, and `res` is never SAT for an aborted
    /// worker: had it found SAT itself it would have won).
    aborted: bool,
    improved: bool,
    saved: Vec<i8>,
    walk_minimum_after: i64,
    metric_saved: usize,
    ticks_delta: i64,
    ticks_walk_delta: i64,
    ticks_walk_break_delta: i64,
    ticks_walk_flip_delta: i64,
    ticks_walk_flip_broke_delta: i64,
    ticks_walk_flip_wl_delta: i64,
    ticks_walk_pick_delta: i64,
    walk_broken_delta: i64,
    walk_flips_delta: i64,
    walk_flips_reducing_delta: i64,
    walk_flips_sideways_delta: i64,
    walk_flips_transfer_delta: i64,
    walk_improved_delta: i64,
}

/// Parse a `CADICAL_WALK_THREADS` value: anything but an integer > 1
/// selects the serial path (1); the result is capped by the hardware
/// concurrency and by a sanity bound of 64.
fn walk_parse_threads_env(value: Option<&str>, hardware: usize) -> usize {
    let Some(value) = value else { return 1 };
    let Ok(n) = value.trim().parse::<i64>() else {
        return 1;
    };
    if n <= 1 {
        return 1;
    }
    let cap = hardware.max(1).min(64);
    (n as usize).min(cap).max(1)
}

/// Thread count requested through `CADICAL_WALK_THREADS` (1 = serial).
fn walk_env_threads() -> usize {
    let hardware = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1);
    walk_parse_threads_env(
        std::env::var("CADICAL_WALK_THREADS").ok().as_deref(),
        hardware,
    )
}

fn walk_snapshot_build(src: &Internal) -> Option<WalkSnapshot> {
    let max_var = src.max_var;
    if max_var <= 0 {
        return None;
    }
    let mut vals = vec![0i8; (2 * max_var + 1) as usize];
    for lit in -max_var..=max_var {
        if lit != 0 {
            vals[(lit + max_var) as usize] = src.val(lit);
        }
    }
    let mut clauses = Vec::with_capacity(src.clauses.len());
    let mut known_ptrs = std::collections::HashSet::with_capacity(src.clauses.len());
    for &c in &src.clauses {
        if c.is_null() {
            return None;
        }
        known_ptrs.insert(c as usize);
        // SAFETY: 'c' is a live clause owned by the solver; the header
        // fields are copied out and the literals snapshotted.
        let c_ref = unsafe { ClauseRef::from_raw(c) };
        clauses.push(WalkClauseSnapshot {
            old_ptr: c as usize,
            id: c_ref.id(),
            used: c_ref.used(),
            flags: c_ref.flags(),
            glue: c_ref.glue(),
            pos: c_ref.pos(),
            lits: c_ref.lits_iter().collect(),
        });
    }
    let reason_ok = |r: Reason| {
        r.is_unit() || r.is_decision() || r.is_external() || known_ptrs.contains(&r.raw())
    };
    for v in &src.vtab {
        if !reason_ok(v.reason) {
            return None;
        }
    }
    let clause_ok = |p: usize| p == 0 || known_ptrs.contains(&p);
    if !clause_ok(src.conflict as usize)
        || !clause_ok(src.newest_clause as usize)
        || !clause_ok(src.probe_reason as usize)
        || !clause_ok(src.ignore as usize)
    {
        return None;
    }
    // 'Options::val' takes `&mut self` (it returns `&mut i32`), but
    // this snapshot phase only reads the values from a shared 'src'.
    // Casting `&src` to `*mut Internal` for that retag is UB (Miri:
    // the pointer only grants SharedReadOnly), so read a private
    // bitwise copy of the options instead.
    let mut opt_vals = vec![0i32; crate::options::TABLE.len()];
    {
        // SAFETY: 'Options' consists solely of 'i32' fields and has no
        // 'Drop', so duplicating its bytes is a plain read: the copy can
        // be used mutably and dropped without touching 'src.opts'.
        let mut opts = unsafe { std::ptr::read(&src.opts) };
        for opt in crate::options::TABLE {
            let idx = opt.index as usize;
            if idx >= opt_vals.len() {
                opt_vals.resize(idx + 1, 0);
            }
            opt_vals[idx] = *opts.val(opt.index);
        }
    }
    let vsize = if src.vsize > 0 {
        src.vsize
    } else {
        (max_var + 1) as usize
    };
    Some(WalkSnapshot {
        max_var,
        vsize,
        mode: src.mode,
        tier1: src.tier1,
        tier2: src.tier2,
        stable: src.stable,
        score_inc: src.score_inc,
        propagated: src.propagated,
        propagated2: src.propagated2,
        propergated: src.propergated,
        num_assigned: src.num_assigned,
        clause_id: src.clause_id,
        original_id: src.original_id,
        reserved_ids: src.reserved_ids,
        conflict_id: src.conflict_id,
        saved_decisions: src.saved_decisions,
        base_seed: src.opts.seed,
        conflict_ptr: src.conflict as usize,
        newest_clause_ptr: src.newest_clause as usize,
        probe_reason_ptr: src.probe_reason as usize,
        ignore_ptr: src.ignore as usize,
        vals,
        marks: src.marks.clone(),
        frozentab: src.frozentab.clone(),
        i2e: src.i2e.clone(),
        relevanttab: src.relevanttab.clone(),
        e2i: src.e2i.clone(),
        ervars: src.ervars.clone(),
        is_observed: src.is_observed.clone(),
        phases: src.phases.clone(),
        vtab: src.vtab.clone(),
        ftab: src.ftab.clone(),
        parents: src.parents.clone(),
        ptab: src.ptab.clone(),
        ntab: src.ntab.clone(),
        btab: src.btab.clone(),
        gtab: src.gtab.clone(),
        stab: src.stab.clone(),
        trail: src.trail.clone(),
        control: src.control.clone(),
        clauses,
        wtab_len: src.wtab.len(),
        otab_len: src.otab.len(),
        tainted: src.tainted.clone(),
        witness: src.witness.clone(),
        ext_units: src.ext_units.clone(),
        ext_flags: src.ext_flags.clone(),
        opt_vals,
        stats: WalkStatsSnapshot {
            walk: src.stats.walk,
            walk_minimum: src.stats.walk_minimum,
            clauses_now_irr: src.stats.clauses_now_irr,
            vars_all_fixed: src.stats.vars_all_fixed,
            vars_active: src.stats.vars_active,
            rephased: src.stats.rephased,
            ticks: src.stats.ticks,
            ticks_walk: src.stats.ticks_walk,
            ticks_walk_break: src.stats.ticks_walk_break,
            ticks_walk_flip: src.stats.ticks_walk_flip,
            ticks_walk_flip_broke: src.stats.ticks_walk_flip_broke,
            ticks_walk_flip_wl: src.stats.ticks_walk_flip_wl,
            ticks_walk_pick: src.stats.ticks_walk_pick,
            walk_broken: src.stats.walk_broken,
            walk_flips: src.stats.walk_flips,
            walk_flips_reducing: src.stats.walk_flips_reducing,
            walk_flips_sideways: src.stats.walk_flips_sideways,
            walk_flips_transfer: src.stats.walk_flips_transfer,
            walk_improved: src.stats.walk_improved,
        },
        lim: src.lim,
        last: src.last,
        inc: src.inc,
        averages: src.averages,
        delay: src.delay,
        congruence_delay: src.congruence_delay,
        delaying_vivify_irredundant: src.delaying_vivify_irredundant,
        delaying_sweep: src.delaying_sweep,
        prefix: src.prefix.clone(),
    })
}

/// Build one worker's exclusive `Internal` clone from the snapshot.
/// Runs inside the worker thread; the resulting clone is never
/// shared with any other thread.
fn walk_build_worker(snap: &WalkSnapshot, thread_id: usize) -> Box<Internal> {
    let mut boxed = Box::new(Internal::default());
    let ptr = &mut *boxed as *mut Internal;
    boxed.mode = snap.mode;
    boxed.tier1 = snap.tier1;
    boxed.tier2 = snap.tier2;
    boxed.stable = snap.stable;
    boxed.score_inc = snap.score_inc;
    boxed.max_var = snap.max_var;
    boxed.vsize = snap.vsize;
    boxed.clause_id = snap.clause_id;
    boxed.original_id = snap.original_id;
    boxed.reserved_ids = snap.reserved_ids;
    boxed.conflict_id = snap.conflict_id;
    boxed.saved_decisions = snap.saved_decisions;
    boxed.level = 0;
    boxed.propagated = snap.propagated;
    boxed.propagated2 = snap.propagated2;
    boxed.propergated = snap.propergated;
    boxed.num_assigned = snap.num_assigned;
    boxed.marks = snap.marks.clone();
    boxed.frozentab = snap.frozentab.clone();
    boxed.i2e = snap.i2e.clone();
    boxed.relevanttab = snap.relevanttab.clone();
    boxed.e2i = snap.e2i.clone();
    boxed.ervars = snap.ervars.clone();
    boxed.is_observed = snap.is_observed.clone();
    boxed.phases = snap.phases.clone();
    boxed.vtab = snap.vtab.clone();
    boxed.ftab = snap.ftab.clone();
    boxed.parents = snap.parents.clone();
    boxed.ptab = snap.ptab.clone();
    boxed.ntab = snap.ntab.clone();
    boxed.btab = snap.btab.clone();
    boxed.gtab = snap.gtab.clone();
    boxed.stab = snap.stab.clone();
    boxed.trail = snap.trail.clone();
    boxed.control = snap.control.clone();
    boxed.tainted = snap.tainted.clone();
    boxed.witness = snap.witness.clone();
    boxed.ext_units = snap.ext_units.clone();
    boxed.ext_flags = snap.ext_flags.clone();
    boxed.lim = snap.lim;
    boxed.last = snap.last;
    boxed.inc = snap.inc;
    boxed.averages = snap.averages;
    boxed.delay = snap.delay;
    boxed.congruence_delay = snap.congruence_delay;
    boxed.delaying_vivify_irredundant = snap.delaying_vivify_irredundant;
    boxed.delaying_sweep = snap.delaying_sweep;
    boxed.prefix = snap.prefix.clone();
    {
        let mut opts = Options::new(ptr);
        for opt in crate::options::TABLE {
            let idx = opt.index as usize;
            if idx < snap.opt_vals.len() {
                *opts.val(opt.index) = snap.opt_vals[idx];
            }
        }
        // Distinct seed per worker (thread 0 replays the serial
        // trajectory: `WalkerDDFW::new` mixes `opts.seed` with the
        // cloned `stats.walk` counter, exactly as serially).
        opts.seed = snap.base_seed.wrapping_add(thread_id as i32);
        boxed.opts = opts;
    }
    {
        let mut stats = Stats::new();
        stats.walk = snap.stats.walk;
        stats.walk_minimum = snap.stats.walk_minimum;
        stats.clauses_now_irr = snap.stats.clauses_now_irr;
        stats.vars_all_fixed = snap.stats.vars_all_fixed;
        stats.vars_active = snap.stats.vars_active;
        stats.rephased = snap.stats.rephased;
        stats.ticks = snap.stats.ticks;
        stats.ticks_walk = snap.stats.ticks_walk;
        stats.ticks_walk_break = snap.stats.ticks_walk_break;
        stats.ticks_walk_flip = snap.stats.ticks_walk_flip;
        stats.ticks_walk_flip_broke = snap.stats.ticks_walk_flip_broke;
        stats.ticks_walk_flip_wl = snap.stats.ticks_walk_flip_wl;
        stats.ticks_walk_pick = snap.stats.ticks_walk_pick;
        stats.walk_broken = snap.stats.walk_broken;
        stats.walk_flips = snap.stats.walk_flips;
        stats.walk_flips_reducing = snap.stats.walk_flips_reducing;
        stats.walk_flips_sideways = snap.stats.walk_flips_sideways;
        stats.walk_flips_transfer = snap.stats.walk_flips_transfer;
        stats.walk_improved = snap.stats.walk_improved;
        boxed.stats = stats;
    }
    boxed.arena = crate::arena::Arena::new();
    boxed.profiles = crate::profile::Profiles::new();
    boxed.internal = ptr as usize;
    boxed.external = 0; // no extension stacks in the throwaway clone
    {
        let vsize = snap.vsize;
        boxed.vals = Vals::new(vsize);
        for idx in 1..=snap.max_var {
            let v = snap.vals[(idx + snap.max_var) as usize];
            if v != 0 {
                boxed.set_val(idx, v);
            }
        }
    }
    let mut remap: std::collections::HashMap<usize, *mut Clause> =
        std::collections::HashMap::with_capacity(snap.clauses.len());
    let mut new_clauses = Vec::with_capacity(snap.clauses.len());
    for sc in &snap.clauses {
        let c = Clause::new_alloc(sc.id, false, sc.glue, &sc.lits);
        unsafe {
            (*c).used = sc.used;
            (*c).flags = sc.flags;
            (*c).pos = sc.pos;
        }
        remap.insert(sc.old_ptr, c);
        new_clauses.push(c);
    }
    boxed.clauses = new_clauses;
    let resolve = |old: usize| -> *mut Clause {
        if old == 0 {
            std::ptr::null_mut()
        } else {
            remap.get(&old).copied().unwrap_or(std::ptr::null_mut())
        }
    };
    for v in boxed.vtab.iter_mut() {
        if let Some(reason) = v.reason.clause() {
            v.reason = match remap.get(&(reason.as_ptr() as usize)) {
                Some(&c) => Reason::from_clause(c),
                None => Reason::UNIT,
            };
        }
    }
    boxed.conflict = resolve(snap.conflict_ptr);
    boxed.newest_clause = resolve(snap.newest_clause_ptr);
    boxed.probe_reason = resolve(snap.probe_reason_ptr);
    boxed.ignore = resolve(snap.ignore_ptr);
    boxed.dummy_binary = std::ptr::null_mut();
    boxed.wtab = vec![Vec::new(); snap.wtab_len];
    boxed.otab = vec![Vec::new(); snap.otab_len];
    // The main thread already ran any pending garbage collection
    // before snapshotting (exactly as the serial round would), so
    // the worker must not collect again.
    boxed.last.collect.fixed = boxed.stats.vars_all_fixed;
    boxed
}

/// Free a worker clone's heap clauses and value array (mirroring the
/// clause/`vals` part of `Solver::drop`; worker clones have
/// `proof == 0`, no callbacks and an empty arena, and their
/// `dummy_binary` stays null, so nothing else needs freeing).  On a
/// worker panic this cleanup is skipped and the clone leaks.
fn walk_free_worker(mut boxed: Box<Internal>) {
    let clauses = std::mem::take(&mut boxed.clauses);
    for c in clauses {
        if !c.is_null() && !boxed.arena.contains(c as *const std::ffi::c_void) {
            unsafe { Clause::free_alloc(c) };
        }
    }
}

/// Number of imported clauses (same filter as
/// `WalkerDDFW::import_clauses`) falsified by `saved`.
fn walk_count_unsatisfied_saved(internal: &Internal, saved: &[i8]) -> usize {
    let mut count = 0usize;
    for &c in &internal.clauses {
        // SAFETY: 'c' is a live clause owned by the solver; the accesses
        // below only read its header and literals.
        let c_ref = unsafe { ClauseRef::from_raw(c) };
        if c_ref.garbage() {
            continue;
        }
        if c_ref.redundant() {
            if internal.opts.walkredundant == 0 {
                continue;
            }
            if !internal.likely_to_be_kept_clause(c) {
                continue;
            }
        }
        let mut satisfied = false;
        for lit in c_ref.lits_iter() {
            let idx = lit.unsigned_abs() as usize;
            if idx < saved.len() {
                let v = saved[idx];
                if (lit > 0 && v > 0) || (lit < 0 && v < 0) {
                    satisfied = true;
                    break;
                }
            }
        }
        if !satisfied {
            count += 1;
        }
    }
    count
}

fn walk_worker_run(
    snap: &WalkSnapshot,
    thread_id: usize,
    limit: i64,
    prev: bool,
    walk_stop: Arc<AtomicBool>,
) -> WalkWorkerResult {
    let mut boxed = walk_build_worker(snap, thread_id);
    // The stop signal lives only on this worker clone; the main
    // solver (and the serial path) keep `walk_stop == None`.
    boxed.walk_stop = Some(walk_stop);
    let (res, aborted) = boxed.walk_ddfw_round_serial_inner(limit, prev);
    let metric_saved = walk_count_unsatisfied_saved(&boxed, &boxed.phases.saved);
    let improved = boxed.phases.saved != snap.phases.saved;
    let result = WalkWorkerResult {
        thread_id,
        res,
        aborted,
        improved,
        saved: boxed.phases.saved.clone(),
        walk_minimum_after: boxed.stats.walk_minimum,
        metric_saved,
        ticks_delta: boxed.stats.ticks - snap.stats.ticks,
        ticks_walk_delta: boxed.stats.ticks_walk - snap.stats.ticks_walk,
        ticks_walk_break_delta: boxed.stats.ticks_walk_break - snap.stats.ticks_walk_break,
        ticks_walk_flip_delta: boxed.stats.ticks_walk_flip - snap.stats.ticks_walk_flip,
        ticks_walk_flip_broke_delta: boxed.stats.ticks_walk_flip_broke
            - snap.stats.ticks_walk_flip_broke,
        ticks_walk_flip_wl_delta: boxed.stats.ticks_walk_flip_wl
            - snap.stats.ticks_walk_flip_wl,
        ticks_walk_pick_delta: boxed.stats.ticks_walk_pick - snap.stats.ticks_walk_pick,
        walk_broken_delta: boxed.stats.walk_broken - snap.stats.walk_broken,
        walk_flips_delta: boxed.stats.walk_flips - snap.stats.walk_flips,
        walk_flips_reducing_delta: boxed.stats.walk_flips_reducing
            - snap.stats.walk_flips_reducing,
        walk_flips_sideways_delta: boxed.stats.walk_flips_sideways
            - snap.stats.walk_flips_sideways,
        walk_flips_transfer_delta: boxed.stats.walk_flips_transfer
            - snap.stats.walk_flips_transfer,
        walk_improved_delta: boxed.stats.walk_improved - snap.stats.walk_improved,
    };
    walk_free_worker(boxed);
    result
}

impl Internal {
    /*------------------------------------------------------------------------*/

    // Check whether to save the current phases as new global minimum.

    /// Whether the shared portfolio stop signal has been set by a
    /// worker that found a satisfying assignment.  Always false on
    /// the serial path (`walk_stop == None`).
    fn walk_stop_requested(&self) -> bool {
        matches!(&self.walk_stop, Some(stop) if stop.load(Ordering::Relaxed))
    }

    /// Signal the other portfolio workers to abort their rounds.
    /// A no-op on the serial path (`walk_stop == None`).
    fn walk_request_stop(&self) {
        if let Some(stop) = &self.walk_stop {
            stop.store(true, Ordering::Relaxed);
        }
    }

    pub fn walk_ddfw_save_minimum(&mut self, walker: &mut WalkerDDFW) {
        let broken = walker.broken.len();
        if broken >= walker.minimum {
            return;
        }
        if broken == 0 {
            // A satisfying assignment: tell the other portfolio
            // workers to abort promptly instead of burning their
            // remaining tick budget.  No-op when serial.
            self.walk_request_stop();
        }
        if broken as i64 <= self.stats.walk_minimum {
            self.stats.walk_minimum = broken as i64;
            crate::VERBOSE!(3, "new global minimum {}", broken);
        } else {
            crate::VERBOSE!(3, "new walk minimum {}", broken);
        }

        walker.minimum = broken;

        if walker.best_trail_pos == -1 {
            crate::VERBOSE!(3, "saving the new walk minimum {}", broken);
            for idx in 1..=self.max_var {
                let tmp = self.val(idx);
                if tmp != 0 {
                    walker.best_values[idx as usize] = tmp;
                }
            }
            walker.best_trail_pos = 0;
        } else {
            walker.best_trail_pos = walker.flips.len() as i32;
            crate::LOG!("new best trail position {}", walker.best_trail_pos);
        }
    }

    /*------------------------------------------------------------------------*/

    /// DDFW round entry point.  With `CADICAL_WALK_THREADS` unset/1
    /// (the default) this is exactly the serial round below; with
    /// N>1 it tries the parallel portfolio first and falls back to
    /// the serial round whenever a guard trips.  Hooking here (rather
    /// than in `walk_ddfw`) covers both callers: `rephase_walk`
    /// (via `walk_ddfw_inner`, `prev=false`) and `local_search_round`
    /// (`prev=true`).
    pub fn walk_ddfw_round(&mut self, limit: i64, prev: bool) -> i32 {
        let threads = walk_env_threads();
        if threads > 1 {
            if let Some(res) = self.walk_ddfw_round_parallel(limit, prev, threads) {
                return res;
            }
        }
        self.walk_ddfw_round_serial(limit, prev)
    }

    /// Parallel portfolio round: one serial round per thread on a
    /// private clone (distinct seed each), best result installed.
    /// Returns `None` to request the serial fallback (guards tripped
    /// or every worker failed).
    fn walk_ddfw_round_parallel(
        &mut self,
        limit: i64,
        prev: bool,
        threads: usize,
    ) -> Option<i32> {
        self.walk_ddfw_round_parallel_impl(limit, prev, threads)
            .map(|(res, _aborted)| res)
    }

    /// As `walk_ddfw_round_parallel`, additionally reporting how
    /// many workers aborted early via the shared stop signal after
    /// some other worker found a satisfying assignment (used by
    /// the early-exit test; the count has no effect on semantics).
    fn walk_ddfw_round_parallel_impl(
        &mut self,
        limit: i64,
        prev: bool,
        threads: usize,
    ) -> Option<(i32, usize)> {
        // Guards: anything that would make a throwaway clone diverge
        // from the serial round, or that connects outside state the
        // clone cannot (and must not) share, falls back to serial.
        if self.unsat || self.max_var <= 0 || self.level != 0 {
            return None;
        }
        if !self.assumptions.is_empty() || !self.constraint.is_empty() {
            return None; // assumption propagation is not cloned
        }
        if !self.imports.is_empty() {
            return None;
        }
        if self.terminator.is_some()
            || self.learner.is_some()
            || self.fixed_listener.is_some()
            || self.external_propagator.is_some()
            || self.propagator != 0
            || self.external_prop
        {
            return None; // connected callbacks: serial only
        }
        if self.proof != 0
            || !self.tracers.is_empty()
            || !self.file_tracers.is_empty()
            || !self.stat_tracers.is_empty()
        {
            return None; // proof tracing/checking: serial only
        }
        if self.termination_forced || self.lim.terminate.forced > 0 {
            return None;
        }
        if self.wtab.is_empty() || self.clauses.is_empty() {
            return None;
        }
        // Run any pending garbage collection on the main solver
        // first, exactly where the serial round would run it (entry
        // level is 0 and, with no assumptions, the serial round's
        // pre-collection propagation is a no-op, so `vars_all_fixed`
        // is unchanged).  Workers then snapshot the post-collection
        // clause set and skip collection entirely.  If collection
        // (or a later snapshot failure) makes us fall back, the
        // serial round simply finds collection already done.
        if self.last.collect.fixed < self.stats.vars_all_fixed {
            self.garbage_collection();
        }
        if self.unsat {
            return None;
        }
        let snapshot = walk_snapshot_build(self)?;
        // One shared early-exit signal per portfolio invocation: the
        // first worker to find a satisfying assignment sets it and
        // the others poll it in their flip loop (see the file
        // header).  The main solver's own `walk_stop` stays `None`.
        let walk_stop = Arc::new(AtomicBool::new(false));
        let results: Vec<Option<WalkWorkerResult>> = std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(threads);
            for thread_id in 0..threads {
                let snap = &snapshot;
                let stop = Arc::clone(&walk_stop);
                handles.push(scope.spawn(move || {
                    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                        walk_worker_run(snap, thread_id, limit, prev, stop)
                    }))
                    .ok()
                }));
            }
            handles
                .into_iter()
                .map(|h| h.join().ok().flatten())
                .collect()
        });
        let mut successes: Vec<WalkWorkerResult> = results.into_iter().flatten().collect();
        if successes.is_empty() {
            return None; // every worker failed: serial fallback
        }
        // Result 20 (inconsistent assumptions / unsatisfiable imported
        // clause) cannot occur on the guarded no-assumption path
        // except for an empty imported clause, which every worker
        // would report identically; propagate it only if unanimous.
        successes.retain(|r| r.res != 20);
        if successes.is_empty() {
            self.stats.walk += 1;
            return Some((20, 0));
        }
        // Aborted workers keep their abort-point minimum/results
        // below like any other worker; when one of them is the
        // best non-SAT worker its (truncated) deltas are installed
        // exactly as a full-budget worker's would be.  In practice
        // aborts only happen after some worker found SAT, which
        // then wins outright by the ranking key.
        let aborted = successes.iter().filter(|r| r.aborted).count();
        // Best worker: SAT (10) first, then lowest walk minimum,
        // then fewest unsatisfied clauses under its saved phases,
        // then lowest thread id (thread 0 = serial trajectory).
        let winner = successes
            .into_iter()
            .min_by_key(|r| (r.res != 10, r.walk_minimum_after, r.metric_saved, r.thread_id))?;
        self.stats.walk += 1;
        if winner.improved {
            // Install exactly as `WalkerDDFW::save_final_minimum`
            // would for this worker: non-zero saved phases, then
            // `prev` refreshed from `saved`.
            for idx in 1..=self.max_var {
                let v = winner.saved.get(idx as usize).copied().unwrap_or(0);
                if v != 0 && (idx as usize) < self.phases.saved.len() {
                    self.phases.saved[idx as usize] = v;
                }
            }
            let mut prev_phases = std::mem::take(&mut self.phases.prev);
            self.copy_phases(&mut prev_phases);
            self.phases.prev = prev_phases;
        }
        self.stats.walk_minimum = self.stats.walk_minimum.min(winner.walk_minimum_after);
        self.stats.ticks += winner.ticks_delta;
        self.stats.ticks_walk += winner.ticks_walk_delta;
        self.stats.ticks_walk_break += winner.ticks_walk_break_delta;
        self.stats.ticks_walk_flip += winner.ticks_walk_flip_delta;
        self.stats.ticks_walk_flip_broke += winner.ticks_walk_flip_broke_delta;
        self.stats.ticks_walk_flip_wl += winner.ticks_walk_flip_wl_delta;
        self.stats.ticks_walk_pick += winner.ticks_walk_pick_delta;
        self.stats.walk_broken += winner.walk_broken_delta;
        self.stats.walk_flips += winner.walk_flips_delta;
        self.stats.walk_flips_reducing += winner.walk_flips_reducing_delta;
        self.stats.walk_flips_sideways += winner.walk_flips_sideways_delta;
        self.stats.walk_flips_transfer += winner.walk_flips_transfer_delta;
        self.stats.walk_improved += winner.walk_improved_delta;
        Some((winner.res, aborted))
    }

    fn walk_ddfw_round_serial(&mut self, limit: i64, prev: bool) -> i32 {
        self.walk_ddfw_round_serial_inner(limit, prev).0
    }

    /// Serial DDFW round body, additionally reporting whether the
    /// round aborted early through the shared portfolio stop
    /// signal (`walk_stop`, only set on portfolio worker clones;
    /// see the file header).  An aborted round returns its current
    /// best minimum as an ordinary non-SAT result (`0`).
    fn walk_ddfw_round_serial_inner(&mut self, limit: i64, prev: bool) -> (i32, bool) {
        self.stats.walk += 1;

        let mut propagated: Vec<i32> = Vec::new();
        let mut failed = false; // Inconsistent assumptions?
        let mut res = self.walk_decide_and_propagate_all_assumptions(&mut propagated);
        if res != 0 {
            failed = true;
            let _ = failed;
            return (res, false);
        }

        // Remove all fixed variables first (assigned at decision level zero).
        if self.last.collect.fixed < self.stats.vars_all_fixed {
            self.garbage_collection();
        }

        self.reset_watches();

        crate::PHASE!(
            "walk",
            self.stats.walk,
            "random walk limit of {} ticks",
            limit
        );

        crate::PHASE!(
            "walk",
            self.stats.walk,
            "{} clauses over {} variables",
            self.clauses.len(),
            self.active()
        );

        // Instantiate data structures for this local search round.
        let mut walker = WalkerDDFW::new(self as *mut Internal, limit);

        self.level = 1; // Assumed variables assigned at level 1.

        if self.assumptions.is_empty() {
            crate::LOG!("no assumptions so assigning all variables to decision phase");
        } else {
            crate::LOG!("assigning assumptions and their propagations to their forced phase first");
            for lit in propagated {
                let tmp0 = self.val(lit);
                if tmp0 > 0 {
                    continue;
                }
                debug_assert!(tmp0 == 0);
                if !self.active(lit) {
                    continue;
                }
                let tmp = crate::util::sign(lit) as i8;
                let idx = lit.unsigned_abs() as i32;
                crate::LOG!("initial assign {} to assumption phase", lit);
                self.set_val(idx, tmp);
                debug_assert!(self.level == 1);
                self.var_mut(idx).level = 1;
            }
            if !failed {
                crate::LOG!("now assigning remaining variables to their decision phase");
            }
        }

        self.level = 2; // All other non assumed variables assigned at level 2.

        if !failed {
            let target = if self.opts.warmup != 0 {
                false
            } else {
                self.stable || self.opts.target == 2
            };
            for idx in 1..=self.max_var {
                if !self.active(idx) {
                    continue;
                }
                if self.val(idx) != 0 {
                    debug_assert!(self.var(idx).level == 1);
                    continue;
                }
                let mut tmp = 0i32;
                if prev {
                    tmp = self.phases.prev[idx as usize] as i32;
                }
                if tmp == 0 {
                    tmp = crate::util::sign(self.decide_phase(idx, target));
                }
                debug_assert!(tmp == 1 || tmp == -1);
                self.set_val(idx, tmp as i8);
                debug_assert!(self.level == 2);
                self.var_mut(idx).level = 2;
                walker.best_values[idx as usize] = tmp as i8;
                crate::LOG!("initial assign {} to decision phase", idx);
            }

            crate::LOG!("watching satisfied and registering broken clauses");
        }

        let successfully_imported = walker.import_clauses(self, &mut failed);
        if !successfully_imported {
            res = 0;
        } else if !failed {
            walker.check_all(self);

            let mut broken = walker.broken.len();
            let initial_minimum = broken;

            crate::PHASE!(
                "walk",
                self.stats.walk,
                "starting with {} unsatisfied clauses ({}% out of {})",
                broken,
                crate::util::percent(broken as f64, self.stats.clauses_now_irr as f64),
                self.stats.clauses_now_irr
            );

            self.walk_ddfw_save_minimum(&mut walker);
            debug_assert!(self.stats.walk_minimum <= walker.minimum as i64);

            let mut minimum = broken;
            #[allow(unused_assignments)]
            let mut flips: i64 = 0;
            const SIDEWAYS_PERCENT: f64 = 0.15; // probability for sideways flips
            let sideways_opt = self.opts.walkddfwstrat < 4;
            // Portfolio early exit: another worker may already have
            // found a satisfying assignment while this one was
            // still building its clone / importing clauses.  The
            // `walk_stop` check inside the loop (every 1024
            // iterations) handles the signal arriving later; on the
            // serial path `walk_stop` is `None`, `aborted_early`
            // stays false, and this costs one predictable branch.
            if !walker.broken.is_empty() && self.walk_stop_requested() {
                walker.aborted_early = true;
            }
            while !walker.aborted_early
                && !self.terminated_asynchronously()
                && !walker.broken.is_empty()
                && walker.ticks < walker.limit
            {
                flips += 1;
                // Poll the shared stop signal every 1024 loop
                // iterations (flips, sideways jumps and weight
                // transfers all count as iterations here).  The
                // modulo is only evaluated when `walk_stop` is
                // `Some` (short-circuit), so serial cost is ~zero.
                // On abort we fall through to `save_final_minimum`
                // below, returning the current best minimum as a
                // non-SAT result.
                if self.walk_stop.is_some() && flips % 1024 == 0 && self.walk_stop_requested() {
                    crate::LOG!("portfolio stop requested, aborting round at {} flips", flips);
                    walker.aborted_early = true;
                    break;
                }

                // first check if there is a weight reducing variable
                let (weight_reducing_lit, weight_reduction) =
                    walker.find_weight_reducing_variable(self);

                if weight_reducing_lit != 0 && weight_reduction > 0.1 {
                    self.stats.walk_flips_reducing += 1;
                    crate::LOG!("flipping one literal");
                    walker.walk_ddfw_flip_lit(self, weight_reducing_lit);
                    walker.push_flipped(self, weight_reducing_lit);
                    self.stats.walk_flips += 1;
                    self.stats.walk_broken += broken as i64;
                    broken = walker.broken.len();
                    crate::LOG!("now have {} broken clauses in total", broken);
                    if broken < minimum {
                        minimum = broken;
                        crate::VERBOSE!(
                            3,
                            "new phase minimum {} after {} flips",
                            minimum,
                            flips
                        );
                        self.walk_ddfw_save_minimum(&mut walker);
                    }

                    continue;
                }
                // otherwise, do a sideways flip with low probability
                if sideways_opt {
                    let perc = walker.random.generate_double();
                    if !walker.no_gain_literals.is_empty() && perc < SIDEWAYS_PERCENT {
                        crate::LOG!("sideways flip");
                        walker.do_sideways_jump(self);
                        broken = walker.broken.len();
                        crate::LOG!("now have {} broken clauses in total", broken);
                        if broken < minimum {
                            minimum = broken;
                            crate::VERBOSE!(
                                3,
                                "new phase minimum {} after {} flips",
                                minimum,
                                flips
                            );
                            self.walk_ddfw_save_minimum(&mut walker);
                        }

                        continue;
                    }
                }
                // transfer weights
                walker.transfer_weights(self);
            }

            walker.save_final_minimum(self, initial_minimum);
            let _ = flips; // only used by the (no-op) PHASE macro below

            crate::PHASE!(
                "walk",
                self.stats.walk,
                "minimum {} in {} flips and {} ticks",
                minimum,
                flips,
                walker.ticks
            );

            if minimum > 0 {
                crate::LOG!("minimum {} non-zero thus potentially continue", minimum);
                res = 0;
            } else {
                crate::LOG!("minimum is zero thus stop local search");
                // Satisfying assignment found: signal the other
                // portfolio workers to abort (already signalled
                // from `walk_ddfw_save_minimum` when the zero
                // minimum was first recorded; harmless to repeat,
                // and covers every path to this exact SAT site).
                // An aborted worker has `minimum > 0` here, so it
                // never signals or reports SAT spuriously.
                self.walk_request_stop();
                res = 10;
            }
        } else {
            res = 20;

            crate::PHASE!(
                "walk",
                self.stats.walk,
                "aborted due to inconsistent assumptions"
            );
        }

        for idx in 1..=self.max_var {
            if self.active(idx) {
                self.set_val(idx, 0);
            }
        }

        debug_assert!(self.level == 2);
        self.level = 0;

        self.init_watches();
        self.connect_watches(false);

        self.stats.ticks_walk += walker.ticks;
        self.stats.ticks += walker.ticks;
        (res, walker.aborted_early)
    }

    fn walk_ddfw_inner(&mut self) {
        self.backtrack(0);
        if self.propagated < self.trail.len() && !self.propagate() {
            crate::LOG!("empty clause after root level propagation");
            self.learn_empty_clause();
            return;
        }

        let mut res = 0;
        if self.opts.warmup != 0 {
            res = self.warmup();
        }
        if res != 0 {
            crate::LOG!("stopping walk due to warmup");
            return;
        }
        let ticks = self.stats.ticks_search_unstable + self.stats.ticks_search_stable;
        let mut limit = ticks - self.last.walk.ticks;
        crate::VERBOSE!(
            2,
            "walk scheduling: last {} current {} delta {}",
            self.last.walk.ticks,
            ticks,
            limit
        );
        self.last.walk.ticks = ticks;
        limit = (limit as f64 * 1e-3 * self.opts.walkeffort as f64) as i64;
        if limit < self.opts.walkmineff as i64 {
            limit = self.opts.walkmineff as i64;
        }
        // local search is very cache friendly, so we actually really go over a
        // lot of ticks
        if limit > 1_000i64 * self.opts.walkmaxeff as i64 {
            crate::MSG!("reached maximum efficiency {}", limit);
            limit = 1_000i64 * self.opts.walkmaxeff as i64;
        }
        let _ = self.walk_ddfw_round(limit, false);
    }

    pub fn walk_ddfw(&mut self) {
        // MODE_SCOPE_WALK (WALK): requires Search, adds Walk and
        // asserts !preprocessing, restoring the saved mode on exit.
        self.require_mode(Mode::Search);
        debug_assert!(!self.preprocessing);
        let saved_mode = self.mode;
        self.set_mode(Mode::Walk);
        // PROFILE_SCOPE_WALK (walk): profiling is not ported yet.
        self.walk_ddfw_inner();
        self.mode = saved_mode;
    }

    /*------------------------------------------------------------------------*/
    // Legacy full-occurrence names kept for the existing caller in
    // `rephase.rs` (see the file header).

    pub fn walk_full_occs(&mut self) {
        self.walk_ddfw()
    }

    pub fn walk_full_occs_round(&mut self, limit: i64, prev: bool) -> i32 {
        self.walk_ddfw_round(limit, prev)
    }

    pub fn walk_full_occs_save_minimum(&mut self, walker: &mut WalkerFO) {
        self.walk_ddfw_save_minimum(walker)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::internal::Vals;
    use crate::clause::{Clause, ClauseRef};
    use crate::var::Var;

    fn test_internal(max_var: i32) -> Internal {
        let mut internal = Internal::default();
        internal.max_var = max_var;
        internal.vtab = vec![Var::default(); max_var as usize + 1];
        internal
    }

    #[test]
    fn fitcbval_interpolates_and_extrapolates() {
        assert_eq!(fitcbval(0.0), 2.00);
        assert_eq!(fitcbval(3.0), 2.50);
        assert_eq!(fitcbval(4.0), 2.85);
        assert_eq!(fitcbval(5.0), 3.70);
        assert_eq!(fitcbval(6.0), 5.10);
        assert!((fitcbval(3.5) - 2.675).abs() < 1e-12);
        // beyond the last table entry the last segment is extrapolated
        assert!((fitcbval(10.0) - (5.10 + 4.0 * (7.40 - 5.10))).abs() < 1e-12);
    }

    #[test]
    fn walker_table_default_cb_is_halving() {
        let mut internal = test_internal(4);
        // stats.walk == 0 (even): default CB 2.0, base 0.5
        let mut walker = Walker::new(&mut internal as *mut Internal, 100);
        walker.populate_table(&internal, 3.0);
        assert_eq!(walker.table[0], 1.0);
        assert_eq!(walker.table[1], 0.5);
        assert_eq!(walker.table[10], 0.5f64.powi(10));
        assert!(walker.epsilon > 0.0);
        assert_eq!(walker.score(0), 1.0);
        assert_eq!(walker.score(10_000), walker.epsilon);
        assert_eq!(walker.minimum, usize::MAX);
        assert_eq!(walker.best_trail_pos, -1);
        assert_eq!(walker.best_values.len(), 5);
    }

    #[test]
    fn walker_table_size_based_cb_on_odd_round() {
        let mut internal = test_internal(4);
        internal.stats.walk = 1; // odd: use fitcbval(size)
        let mut walker = Walker::new(&mut internal as *mut Internal, 100);
        walker.populate_table(&internal, 3.0); // CB 2.5, base 0.4
        assert_eq!(walker.table[0], 1.0);
        assert!((walker.table[1] - 0.4).abs() < 1e-15);
    }

    #[test]
    fn walker_save_walker_trail_keep_and_flush() {
        let mut internal = test_internal(8);
        let mut walker = Walker::new(&mut internal as *mut Internal, 100);
        walker.flips = vec![1, -2, 3, -4];
        walker.best_trail_pos = 2;
        walker.save_walker_trail(&internal, true);
        assert_eq!(walker.best_values[1], 1);
        assert_eq!(walker.best_values[2], -1);
        assert_eq!(walker.best_values[3], 0);
        assert_eq!(walker.flips, vec![3, -4]);
        assert_eq!(walker.best_trail_pos, 0);

        walker.flips = vec![5, -6];
        walker.best_trail_pos = 1;
        walker.save_walker_trail(&internal, false);
        assert_eq!(walker.best_values[5], 1);
        assert_eq!(walker.flips, vec![5, -6]); // unchanged without keep
    }

    #[test]
    fn walker_push_flipped_invalidates_at_trail_limit() {
        let mut internal = test_internal(4); // trail limit = 4/4 + 1 = 2
        let mut walker = Walker::new(&mut internal as *mut Internal, 100);
        walker.best_trail_pos = 0;
        walker.flips = vec![1, 2];
        walker.push_flipped(&internal, 3);
        assert!(walker.flips.is_empty());
        assert_eq!(walker.best_trail_pos, -1);
        // further flips are not recorded on the invalid trail
        walker.push_flipped(&internal, 4);
        assert!(walker.flips.is_empty());
    }

    #[test]
    fn clause_or_binary_tagged_roundtrip() {
        let internal = test_internal(10);
        let binary = Clause::new_alloc(1, false, 0, &vec![-3, 5]);
        let cob = ClauseOrBinary::from_clause_internal(&internal, binary);
        assert!(cob.is_binary());
        let tagged = cob.tagged_binary();
        assert_eq!(tagged.lit(&internal), -3);
        assert_eq!(tagged.other, 5);
        assert_eq!(tagged.d, binary);

        let cob2 = ClauseOrBinary::from_binary_parts(&internal, binary, 5, -3);
        assert!(cob2.is_binary());
        assert_eq!(cob2.tagged_binary().lit(&internal), 5);
        assert_eq!(cob2.tagged_binary().other, -3);

        let long = Clause::new_alloc(2, false, 0, &vec![1, -2, 3]);
        let cob3 = ClauseOrBinary::from_clause_internal(&internal, long);
        assert!(!cob3.is_binary());
        assert_eq!(cob3.clause(), long);
        assert_eq!(ClauseOrBinary::from_clause(long).clause(), long);
    }

    #[test]
    fn walk_flip_broken_cache_charge_uses_upstream_clause_or_binary_size() {
        // Upstream 'walk_flip_lit' charges
        // '1 + cache_lines(broken_size, sizeof(*i))' with
        // 'sizeof(ClauseOrBinary) == 8' in release builds
        // ('walk.hpp' static_assert), not the 24 bytes of the Rust
        // enum.  With ten broken clauses that charge is
        // '1 + cache_lines(10, 8) = 2'; the flip below spends ten
        // further ticks (one per broken clause scan) plus one tick
        // for the empty watch list of '-lit', i.e. 13 in total.
        let mut internal = walk_test_internal(4);
        for idx in 1..=4 {
            internal.set_val(idx, -1);
        }
        let mut walker = Walker::new(&mut internal as *mut Internal, 1_000_000_000);
        for _ in 0..10 {
            let c = walk_add_clause(&mut internal, vec![2, 3, 4]);
            walker.broken.push(ClauseOrBinary::from_clause(c));
        }
        assert!(internal.walk_flip_lit(&mut walker, 1));
        assert_eq!(walker.ticks, 13);
        walk_drop_clauses(&mut internal);
    }

    #[test]
    fn ddfw_counter_binary_initialization() {
        let binary = Clause::new_alloc(1, false, 0, &vec![-3, 5]);
        let counter = DDFWCounter::new(1, DDFW_INVALID_POSITION, 3, binary, WalkerDDFW::BASE_WEIGHT);
        assert!(counter.binary);
        assert_eq!(counter.binary_clause.lit, -3);
        assert_eq!(counter.binary_clause.other, 5);
        assert_eq!(counter.always_clause, binary);
        assert!(counter.satisfied());

        let long = Clause::new_alloc(2, false, 0, &vec![1, -2, 3]);
        let counter2 = DDFWCounter::new_with_invalid_pos(0, long, WalkerDDFW::BASE_WEIGHT);
        assert!(!counter2.binary);
        assert_eq!(counter2.clause, long);
        assert!(!counter2.satisfied());
        assert_eq!(counter2.pos, DDFW_INVALID_POSITION);
    }

    fn walk_test_internal(max_var: i32) -> Internal {
        use crate::flags::Flags;
        let mut internal = Internal::default();
        let nvars = (max_var + 1) as usize;
        internal.max_var = max_var;
        internal.vals = Vals::new(nvars);
        internal.marks = vec![0i8; nvars];
        internal.ftab = vec![Flags::default(); nvars];
        for f in internal.ftab.iter_mut() {
            f.status = Flags::ACTIVE;
        }
        internal.vtab = vec![Var::default(); nvars];
        internal.btab = vec![0; nvars];
        internal.stab = vec![0.0; nvars];
        internal.phases.saved = vec![-1i8; nvars];
        internal.phases.forced = vec![0i8; nvars];
        internal.phases.target = vec![0i8; nvars];
        internal.phases.best = vec![0i8; nvars];
        internal.phases.prev = vec![0i8; nvars];
        internal.stats.vars_active = max_var as i64;
        internal.init_watches();
        internal.set_mode(Mode::Search);
        internal.set_mode(Mode::Walk);
        internal
    }

    fn walk_add_clause(internal: &mut Internal, literals: Vec<i32>) -> *mut Clause {
        internal.clause_id += 1;
        let id = internal.clause_id;
        let c = Clause::new_alloc(id, false, 0, &literals);
        // SAFETY: 'c' was just allocated by 'new_alloc'.
        let size = unsafe { ClauseRef::from_raw(c) }.size();
        internal.clauses.push(c);
        internal.stats.clauses_now_total += 1;
        internal.stats.clauses += 1;
        internal.stats.irredundant_literals += size as i64;
        internal.stats.clauses_now_irr += 1;
        internal.stats.clauses_irredundant += 1;
        internal.watch_clause(c);
        c
    }

    fn walk_drop_clauses(internal: &mut Internal) {
        for &c in internal.clauses.iter() {
            unsafe { crate::clause::Clause::free_alloc(c) };
        }
        internal.clauses.clear();
    }

    fn saved_assignment_satisfies_all(internal: &Internal) -> bool {
        for &c in internal.clauses.iter() {
            let mut satisfied = false;
            for lit in unsafe { ClauseRef::from_raw(c) }.lits_iter() {
                let var_val = internal.phases.saved[lit.unsigned_abs() as usize];
                if (lit > 0 && var_val > 0) || (lit < 0 && var_val < 0) {
                    satisfied = true;
                }
            }
            if !satisfied {
                return false;
            }
        }
        true
    }

    #[test]
    fn walk_round_finds_satisfying_assignment() {
        let mut internal = walk_test_internal(3);
        walk_add_clause(&mut internal, vec![1, 2]);
        walk_add_clause(&mut internal, vec![2, 3]);
        walk_add_clause(&mut internal, vec![1, 3]);
        // saved phases are all -1 above, so the initial assignment
        // falsifies all three binary clauses.
        let res = internal.walk_round(1_000_000, false);
        assert_eq!(res, 10); // minimum zero thus stop local search
        assert_eq!(internal.stats.walk, 1);
        assert_eq!(internal.stats.walk_minimum, 0);
        assert!(internal.stats.walk_flips > 0);
        assert_eq!(internal.level, 0);
        for idx in 1..=3 {
            assert_eq!(internal.val(idx), 0);
        }
        assert!(saved_assignment_satisfies_all(&internal));
        walk_drop_clauses(&mut internal);
    }

    #[test]
    fn walk_ddfw_round_finds_satisfying_assignment() {
        let mut internal = walk_test_internal(3);
        walk_add_clause(&mut internal, vec![1, 2]);
        walk_add_clause(&mut internal, vec![2, 3]);
        walk_add_clause(&mut internal, vec![1, 3]);
        let res = internal.walk_ddfw_round(1_000_000, false);
        assert_eq!(res, 10);
        assert_eq!(internal.stats.walk, 1);
        assert_eq!(internal.stats.walk_minimum, 0);
        assert!(internal.stats.walk_flips > 0);
        assert_eq!(internal.level, 0);
        for idx in 1..=3 {
            assert_eq!(internal.val(idx), 0);
        }
        assert!(saved_assignment_satisfies_all(&internal));
        walk_drop_clauses(&mut internal);
    }

    #[test]
    fn walk_parallel_env_parse_values() {
        assert_eq!(walk_parse_threads_env(None, 8), 1);
        assert_eq!(walk_parse_threads_env(Some(""), 8), 1);
        assert_eq!(walk_parse_threads_env(Some("0"), 8), 1);
        assert_eq!(walk_parse_threads_env(Some("1"), 8), 1);
        assert_eq!(walk_parse_threads_env(Some("-3"), 8), 1);
        assert_eq!(walk_parse_threads_env(Some("junk"), 8), 1);
        assert_eq!(walk_parse_threads_env(Some("4"), 8), 4);
        assert_eq!(walk_parse_threads_env(Some(" 4 "), 8), 4);
        // capped by hardware concurrency and by the sanity bound
        assert_eq!(walk_parse_threads_env(Some("8"), 2), 2);
        assert_eq!(walk_parse_threads_env(Some("1000"), 128), 64);
        assert_eq!(walk_parse_threads_env(Some("4"), 0), 1);
    }

    #[test]
    fn walk_parallel_portfolio_finds_satisfying_assignment() {
        let mut internal = walk_test_internal(3);
        walk_add_clause(&mut internal, vec![1, 2]);
        walk_add_clause(&mut internal, vec![2, 3]);
        walk_add_clause(&mut internal, vec![1, 3]);
        let res = internal.walk_ddfw_round_parallel(1_000_000, false, 4);
        assert_eq!(res, Some(10));
        assert_eq!(internal.stats.walk, 1);
        assert_eq!(internal.stats.walk_minimum, 0);
        assert_eq!(internal.level, 0);
        for idx in 1..=3 {
            assert_eq!(internal.val(idx), 0);
        }
        assert!(saved_assignment_satisfies_all(&internal));
        walk_drop_clauses(&mut internal);
    }

    #[test]
    fn walk_parallel_portfolio_via_env_finds_satisfying_assignment() {
        // End-to-end through the `CADICAL_WALK_THREADS` wrapper
        // (the test harness runs single-threaded, see
        // `scripts/test-rust.sh`, so temporarily setting the
        // variable cannot race other tests; restore it before
        // asserting).
        let saved_env = std::env::var("CADICAL_WALK_THREADS").ok();
        std::env::set_var("CADICAL_WALK_THREADS", "4");
        let threads = walk_env_threads();
        let mut internal = walk_test_internal(3);
        walk_add_clause(&mut internal, vec![1, 2]);
        walk_add_clause(&mut internal, vec![2, 3]);
        walk_add_clause(&mut internal, vec![1, 3]);
        let res = internal.walk_ddfw_round(1_000_000, false);
        match &saved_env {
            Some(v) => std::env::set_var("CADICAL_WALK_THREADS", v),
            None => std::env::remove_var("CADICAL_WALK_THREADS"),
        }
        assert!(threads >= 2);
        assert_eq!(res, 10);
        assert_eq!(internal.stats.walk, 1);
        assert_eq!(internal.stats.walk_minimum, 0);
        assert!(saved_assignment_satisfies_all(&internal));
        walk_drop_clauses(&mut internal);
    }

    #[test]
    fn walk_parallel_portfolio_on_unsatisfiable_core_keeps_minimum_one() {
        // All eight sign combinations: minimum broken count is 1,
        // so the portfolio must report "not SAT" (0), exactly like
        // the serial round (walk never proves UNSAT).
        let mut internal = walk_test_internal(3);
        for mask in 0..8 {
            let lits = vec![
                if mask & 1 != 0 { 1 } else { -1 },
                if mask & 2 != 0 { 2 } else { -2 },
                if mask & 4 != 0 { 3 } else { -3 },
            ];
            walk_add_clause(&mut internal, lits);
        }
        let res = internal.walk_ddfw_round_parallel(200_000, false, 4);
        assert_eq!(res, Some(0));
        assert_eq!(internal.stats.walk, 1);
        assert_eq!(internal.stats.walk_minimum, 1);
        assert_eq!(internal.level, 0);
        walk_drop_clauses(&mut internal);
    }

    #[test]
    fn walk_parallel_portfolio_early_exit_aborts_losers_after_sat() {
        // Early exit: with a planted random 3-SAT instance at the
        // phase-transition ratio and a tick budget far beyond what
        // the winning seed needs, a portfolio worker that finds a
        // satisfying assignment must set the shared stop signal and
        // the remaining workers must abort their rounds instead of
        // burning their full budgets.  The instance is generated
        // deterministically (small xorshift PRNG, planted
        // assignment); a handful of generator seeds are tried
        // because exactly how quickly each portfolio seed finds
        // the planted assignment varies, and at least one trial
        // must exhibit both SAT and an early abort.  The reported
        // abort count comes from `walk_ddfw_round_parallel_impl`
        // (the `aborted` flag each worker returns), so this does
        // not depend on wall-clock timing; the elapsed bound is a
        // generous sanity check that the full budget was not run.
        struct XorShift(u64);
        impl XorShift {
            fn next(&mut self) -> u64 {
                let mut x = self.0;
                x ^= x << 13;
                x ^= x >> 7;
                x ^= x << 17;
                self.0 = x;
                x
            }
            fn below(&mut self, n: u64) -> u64 {
                self.next() % n
            }
        }
        let start = std::time::Instant::now();
        let mut exhibited_early_exit = false;
        for gen_seed in 1..=12u64 {
            let n = 90i32;
            let m = (4.26 * n as f64) as usize;
            let mut rng = XorShift(0x9e37_79b9_7f4a_7c15u64 ^ gen_seed.wrapping_mul(0x2545_f491));
            let planted: Vec<bool> = (0..n).map(|_| rng.next() & 1 == 1).collect();
            let mut internal = walk_test_internal(n);
            for _ in 0..m {
                let mut vars: Vec<i32> = Vec::with_capacity(3);
                while vars.len() < 3 {
                    let v = rng.below(n as u64) as i32;
                    if !vars.contains(&v) {
                        vars.push(v);
                    }
                }
                let mut lits: Vec<i32> = vars
                    .iter()
                    .map(|&v| if rng.next() & 1 == 1 { v + 1 } else { -(v + 1) })
                    .collect();
                let satisfied = lits.iter().any(|&lit| {
                    let p = planted[(lit.unsigned_abs() - 1) as usize];
                    (lit > 0) == p
                });
                if !satisfied {
                    lits[0] = -lits[0];
                }
                walk_add_clause(&mut internal, lits);
            }
            // A budget far beyond the winning seed's needs: without
            // early exit every worker would burn all of it (or find
            // SAT on its own), with early exit the losers abort at
            // their next 1024-iteration poll.
            let (res, aborted) =
                internal
                    .walk_ddfw_round_parallel_impl(20_000_000, false, 4)
                    .unwrap_or((0, 0));
            let ok = res == 10
                && internal.stats.walk_minimum == 0
                && saved_assignment_satisfies_all(&internal)
                && internal.walk_stop.is_none() // main solver never carries the signal
                ;
            if ok && aborted >= 1 {
                exhibited_early_exit = true;
                walk_drop_clauses(&mut internal);
                break;
            }
            walk_drop_clauses(&mut internal);
        }
        assert!(
            exhibited_early_exit,
            "no trial exhibited SAT with an early-aborted portfolio worker"
        );
        assert!(
            start.elapsed() < std::time::Duration::from_secs(30),
            "portfolio took too long: {:?}",
            start.elapsed()
        );
    }

    #[test]
    fn walk_ddfw_round_aborts_on_preset_stop_signal() {
        // Deterministic abort-semantics check, complementing the
        // portfolio test above: with the shared stop signal already
        // set (as another worker that found SAT would leave it), a
        // round must abort without flipping, report its current
        // best minimum as a non-SAT result (0, never 10), and
        // clean up to level 0 exactly like a finished round.
        let mut internal = walk_test_internal(3);
        walk_add_clause(&mut internal, vec![1, 2]);
        walk_add_clause(&mut internal, vec![2, 3]);
        walk_add_clause(&mut internal, vec![1, 3]);
        internal.walk_stop = Some(Arc::new(AtomicBool::new(true)));
        let (res, aborted) = internal.walk_ddfw_round_serial_inner(1_000_000, false);
        assert_eq!(res, 0);
        assert!(aborted);
        assert_eq!(internal.stats.walk_flips, 0);
        assert_eq!(internal.level, 0);
        for idx in 1..=3 {
            assert_eq!(internal.val(idx), 0);
        }
        walk_drop_clauses(&mut internal);
    }

    #[test]
    fn walk_parallel_portfolio_falls_back_with_assumptions() {
        let mut internal = walk_test_internal(3);
        walk_add_clause(&mut internal, vec![1, 2]);
        internal.assumptions = vec![1];
        let res = internal.walk_ddfw_round_parallel(1_000_000, false, 4);
        assert_eq!(res, None);
        assert_eq!(internal.stats.walk, 0); // untouched: serial path
        walk_drop_clauses(&mut internal);
    }

    #[test]
    fn walk_round_on_unsatisfiable_core_keeps_minimum_one() {
        // All eight sign combinations over three variables: every
        // assignment falsifies exactly one clause, so the minimum
        // number of broken clauses is exactly one.
        let mut internal = walk_test_internal(3);
        for mask in 0..8 {
            let lits = vec![
                if mask & 1 != 0 { 1 } else { -1 },
                if mask & 2 != 0 { 2 } else { -2 },
                if mask & 4 != 0 { 3 } else { -3 },
            ];
            walk_add_clause(&mut internal, lits);
        }
        let res = internal.walk_round(200_000, false);
        assert_eq!(res, 0); // minimum non-zero thus potentially continue
        assert_eq!(internal.stats.walk_minimum, 1);
        assert_eq!(internal.level, 0);
        for idx in 1..=3 {
            assert_eq!(internal.val(idx), 0);
        }
        assert!(internal.watching());
        walk_drop_clauses(&mut internal);
    }

    #[test]
    fn ddfw_flip_and_transfer_keep_invariants() {
        // Same unsatisfiable core as above on three variables, plus a
        // repeated variable clause over a fourth variable.  Drive the
        // walker manually so the debug `check_all` invariants (broken
        // list, counters, occurrence lists, uvar list and the
        // critical-weight bookkeeping) are verified after every flip
        // and every weight transfer.
        let mut internal = walk_test_internal(4);
        for mask in 0..8 {
            let lits = vec![
                if mask & 1 != 0 { 1 } else { -1 },
                if mask & 2 != 0 { 2 } else { -2 },
                if mask & 4 != 0 { 3 } else { -3 },
            ];
            walk_add_clause(&mut internal, lits);
        }
        walk_add_clause(&mut internal, vec![1, 2, 4]);
        walk_add_clause(&mut internal, vec![-1, -4, 3]);
        for idx in 1..=4 {
            internal.var_mut(idx).level = 2;
            internal.set_val(idx, -1);
        }

        let mut walker = WalkerDDFW::new(&mut internal as *mut Internal, 1_000_000);
        let mut failed = false;
        assert!(walker.import_clauses(&mut internal, &mut failed));
        assert!(!failed);
        walker.check_all(&internal);
        assert!(!walker.broken.is_empty());

        let mut flips = 0;
        let mut transfers = 0;
        for _ in 0..500 {
            if walker.broken.is_empty() {
                break;
            }
            let (lit, gain) = walker.find_weight_reducing_variable(&internal);
            if lit != 0 && gain > 0.1 {
                walker.walk_ddfw_flip_lit(&mut internal, lit);
                flips += 1;
            } else {
                walker.transfer_weights(&mut internal);
                transfers += 1;
            }
            walker.check_all(&internal);
        }
        assert!(flips > 0);
        assert!(transfers > 0);
        walk_drop_clauses(&mut internal);
    }

    #[test]
    fn walk_ddfw_serial_round_matches_upstream_trajectory() {
        // Pin the exact DDFW trajectory (seed derivation, flip and
        // weight-transfer choices, RNG consumption and tick
        // accounting) against upstream CaDiCaL on a deterministic
        // planted 3-SAT instance.  Expected counters below are the
        // upstream '-L1 --walkmineffinit=2000000' walk-1 numbers for
        // this generator seed (gen_seed = 2 in the generator of
        // 'walk_parallel_portfolio_early_exit_aborts_losers_after_sat'):
        // starting from the all-positive saved phases above (the
        // upstream default phase, with 'prev' still zero), upstream
        // starts with 37 unsatisfied clauses and finds the minimum
        // 0 in 3156 loop iterations (1855 reducing flips and 1301
        // weight transfers) spending 36407 walk ticks.  Any change
        // to the transfer tick charge, the RNG stream, or the
        // tie-breaking scans changes these numbers, so this test
        // fails loudly if the serial round drifts from upstream.
        struct XorShift(u64);
        impl XorShift {
            fn next(&mut self) -> u64 {
                let mut x = self.0;
                x ^= x << 13;
                x ^= x >> 7;
                x ^= x << 17;
                self.0 = x;
                x
            }
            fn below(&mut self, n: u64) -> u64 {
                self.next() % n
            }
        }
        let n = 90i32;
        let m = (4.26 * n as f64) as usize;
        let mut rng = XorShift(0x9e37_79b9_7f4a_7c15u64 ^ 2u64.wrapping_mul(0x2545_f491));
        let planted: Vec<bool> = (0..n).map(|_| rng.next() & 1 == 1).collect();
        let mut internal = walk_test_internal(n);
        // Upstream initial saved phase is the default phase (+1);
        // the test helper uses -1, so override like a fresh solver.
        for idx in 1..=n {
            internal.phases.saved[idx as usize] = 1;
        }
        for _ in 0..m {
            let mut vars: Vec<i32> = Vec::with_capacity(3);
            while vars.len() < 3 {
                let v = rng.below(n as u64) as i32;
                if !vars.contains(&v) {
                    vars.push(v);
                }
            }
            let mut lits: Vec<i32> = vars
                .iter()
                .map(|&v| if rng.next() & 1 == 1 { v + 1 } else { -(v + 1) })
                .collect();
            let satisfied = lits.iter().any(|&lit| {
                let p = planted[(lit.unsigned_abs() - 1) as usize];
                (lit > 0) == p
            });
            if !satisfied {
                lits[0] = -lits[0];
            }
            walk_add_clause(&mut internal, lits);
        }
        let ticks_before = internal.stats.ticks_walk;
        // 'prev = true' mirrors upstream 'local_search_round', whose
        // initial assignment falls back to the saved phases because
        // 'prev' is still zero at solver start.
        let (res, aborted) = internal.walk_ddfw_round_serial_inner(2_000_000, true);
        assert!(!aborted);
        assert_eq!(res, 10);
        assert_eq!(internal.stats.walk, 1);
        assert_eq!(internal.stats.walk_minimum, 0);
        assert_eq!(internal.stats.walk_improved, 1);
        assert_eq!(internal.stats.walk_flips, 1855);
        assert_eq!(internal.stats.walk_flips_reducing, 1855);
        assert_eq!(internal.stats.walk_flips_sideways, 0);
        assert_eq!(internal.stats.walk_flips_transfer, 1301);
        assert_eq!(internal.stats.walk_broken, 3823);
        assert_eq!(internal.stats.ticks_walk - ticks_before, 36407);
        assert_eq!(internal.level, 0);
        assert!(saved_assignment_satisfies_all(&internal));
        walk_drop_clauses(&mut internal);
    }

    #[test]
    fn ddfw_uvar_add_remove_swaps_with_back() {
        let mut internal = test_internal(3);
        let mut walker = WalkerDDFW::new(&mut internal as *mut Internal, 100);
        walker.noccs_vars_in_broken = vec![0; 4];
        walker.position_vars_in_broken = vec![DDFW_INVALID_POSITION; 4];

        walker.add_uvar(&internal, -2);
        walker.add_uvar(&internal, -2);
        walker.add_uvar(&internal, 3);
        assert_eq!(walker.vars_in_broken, vec![2, 3]);
        assert_eq!(walker.uvar_count_ref(&internal, 2), 2);
        assert_eq!(walker.uvar_count_ref(&internal, -3), 1);

        walker.remove_uvar(&internal, 2);
        assert_eq!(walker.vars_in_broken, vec![2, 3]);
        assert_eq!(walker.uvar_count_ref(&internal, 2), 1);

        walker.remove_uvar(&internal, 2);
        assert_eq!(walker.vars_in_broken, vec![3]);
        assert_eq!(walker.position_vars_in_broken[3], 0);
        assert_eq!(walker.uvar_count_ref(&internal, 2), 0);
    }
}
