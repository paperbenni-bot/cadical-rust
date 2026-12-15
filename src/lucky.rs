// Ported from legacy/src/lucky.cpp
//
// Lucky phases: try to satisfy the formula by deciding all variables to
// the same polarity (trivially false/true, forward/backward) or, on a
// conflict at level 1, with discrepancy search (flip the current decision
// after learning the implied unit, as in probing).
//
// Deviations following the other ported modules (the Rust
// 'Options'/'Stats'/'Limit' structs lag the post-3.1.0 upstream names):
//  * Flattened upstream statistics are mapped onto the nested Rust
//    fields where they exist:
//      stats.lucky_tried           -> stats.lucky.tried
//      stats.lucky (succeeded)     -> stats.lucky.succeeded
//      stats.lucky_constant_one    -> stats.lucky.constant.one
//      stats.lucky_forward_one     -> stats.lucky.forward.one
//      stats.lucky_backward_one    -> stats.lucky.backward.one
//      stats.lucky.horn.positive (removed upstream, see below)
//                                  -> stats.lucky.horn.positive
//      stats.vars_active           -> stats.active
//      stats.clauses_now_irr       -> stats.current.irredundant
//    The Rust 'StatsAnon7'/'StatsAnon9' structs have no '_zero' counters
//    ('lucky_constant_zero', 'lucky_forward_zero',
//    'lucky_backward_zero'), no 'lucky_random', no 'lucky_units' and the
//    old nested 'horn.negative' is missing too; those increments are
//    dropped here (only the local unit accounting in 'lucky_phases' is
//    kept).  For the random shuffle the per-call counter needed to seed
//    'Random' differently every time is kept in a module-local atomic.
//  * The total 'stats.ticks' accumulator has no Rust field (see
//    'walk.rs'): the trivially_* tick counts are accumulated locally
//    exactly as in C++ and then dropped, and the schedule limit in
//    'lucky_phases' is computed from 'stats.ticks.search[0] +
//    stats.ticks.search[1]'.  Note 'propagate.rs' does not credit lucky
//    propagations to any ticks field either (C++ credits the total), so
//    that limit may not trigger during the schedule; the rounds/units
//    bound still applies.
//  * 'opts.luckylimitpercls' (8), 'opts.luckymininterval' (100000),
//    'opts.luckyrounds' (10), 'opts.luckyrandom' (0) and
//    'opts.varprioritizefirst' (1) do not exist in the Rust 'Options'
//    struct yet; the upstream defaults are used via the constants below
//    (as in 'walk.rs' for its missing options).  In particular
//    'random_lucky_assignment' therefore returns 0 by default.
//  * 'lim.lucky' has no field in the Rust 'Limit' struct, so updating
//    it in 'lucky_phases' only computes/logs the would-be value.
//  * 'terminated_asynchronously(factor)': the Rust version takes no
//    factor and there is no external terminator callback in the port,
//    so the factor (which only scales the callback polling interval in
//    C++) is ignored; see 'lucky_terminated_asynchronously'.
//  * 'analyze_wrapper'/'decide_wrapper' are the plain
//    'analyze'/'decide' here (without PROFILE_MODE the C++ macros map
//    to them, and the Rust stable/unstable variants are aliases).
//  * The watch prefetch in 'lucky_search_assign' is omitted, as in
//    'propagate.rs'.  Profiling scopes are not ported yet.
//  * 'positive_horn_satisfiable'/'negative_horn_satisfiable' were
//    removed upstream (replaced by the trivially_* tests) but are kept
//    as stubbed here, ported from the pre-3.1.0 'lucky.cpp' (see git
//    history); 'lucky_phases' does not call them.

use crate::clause::Clause;
use crate::internal::{Internal, Mode};
use crate::random::Random;
use std::sync::atomic::{AtomicI64, Ordering};

// Upstream defaults of the lucky options missing in 'options.rs' (see
// the header comment above).
const LUCKY_LIMIT_PER_CLS_DEFAULT: i64 = 8; // opts.luckylimitpercls
const LUCKY_MIN_INTERVAL_DEFAULT: i64 = 100_000; // opts.luckymininterval
const LUCKY_ROUNDS_DEFAULT: i32 = 10; // opts.luckyrounds
const LUCKY_RANDOM_DEFAULT: bool = false; // opts.luckyrandom (default 0)
const VARPRIORITIZEFIRST_DEFAULT: bool = true; // opts.varprioritizefirst (default 1)

// Per-instance 'stats.lucky_random' counter (seed variation for the
// random shuffle), kept module-locally since 'Stats' has no such field.
static LUCKY_RANDOM_COUNTER: AtomicI64 = AtomicI64::new(0);

/// One entry of the lucky schedule of 'lucky_phases' (the
/// 'std::function<int ()>' array in C++).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum LuckyAttempt {
    ForwardFalse,
    ForwardTrue,
    BackwardFalse,
    BackwardTrue,
    RandomFalse,
    RandomTrue,
}

impl Internal {
    /// 'terminated_asynchronously (factor)' in C++: the factor only
    /// scales the external-terminator polling interval, which the Rust
    /// port does not have, so it is ignored here (private copy of the
    /// call-site convention; the check itself is the canonical one).
    fn lucky_terminated_asynchronously(&mut self, _factor: i32) -> bool {
        self.terminated_asynchronously()
    }

    /// Approximation of the total 'stats.ticks' counter, which has no
    /// Rust field (see the header comment).
    fn lucky_total_ticks(&self) -> i64 {
        self.stats.ticks.search[0] + self.stats.ticks.search[1]
    }

    pub fn unlucky(&mut self, res: i32) -> i32 {
        if self.level > 0 {
            self.backtrack_without_updating_phases(0);
        }
        assert_eq!(self.propagated, self.trail.len());
        if !self.conflict.is_null() {
            self.conflict = std::ptr::null_mut();
        }
        res
    }

    pub fn lucky_search_assign(&mut self, lit: i32, reason_in: *mut Clause) {
        assert!(self.searching_lucky_phases);
        if self.level != 0 {
            self.require_mode(Mode::Search);
        }
        assert!(!self.flags(lit).unused());

        let idx = self.vidx(lit);
        let mut reason = reason_in;
        assert!(reason != self.external_reason);
        assert!(self.val(idx) == 0);
        assert!(
            !self.flags(idx).eliminated()
                || reason == self.decision_reason
                || reason == self.external_reason
        );
        debug_assert!(
            !self.lrat
                || self.level == 0
                || reason == self.external_reason
                || reason == self.decision_reason
                || !self.lrat_chain.is_empty()
        );
        // See the comment in 'search_assign' ('propagate.rs') for the
        // decision/unit reason cases.
        let lit_level;
        if reason.is_null() {
            lit_level = 0; // unit
        } else if reason == self.decision_reason {
            lit_level = self.level;
            reason = std::ptr::null_mut();
        } else {
            lit_level = self.level;
        }
        if lit_level == 0 {
            reason = std::ptr::null_mut();
        }

        {
            let trail_size = self.trail.len() as i32;
            let v = self.var_mut(idx);
            v.level = lit_level;
            v.trail = trail_size;
            v.reason = reason as usize;
        }
        assert!((self.num_assigned as i64) < self.max_var as i64);
        assert_eq!(self.num_assigned, self.trail.len());
        self.num_assigned += 1;
        if lit_level == 0 {
            self.learn_unit_clause(lit); // increases 'stats.fixed'
        }
        assert!(lit_level != 0);
        let tmp = crate::util::sign(lit) as i8;
        self.set_val(idx, tmp);
        assert!(self.val(lit) > 0); // Just a bit paranoid but useful.
        assert!(self.val(-lit) < 0); // Ditto.
        self.trail.push(lit);
        if crate::logging::LOGGING {
            if lit_level == 0 {
                crate::LOG!("root-level unit assign {} @ 0", lit);
            } else {
                crate::LOG!(reason, "search assign {} @ {}", lit, lit_level);
            }
        }

        // The C++ version prefetches the first watch of '-lit' here,
        // which is a pure performance hint and thus omitted (as in
        // 'propagate.rs').
        self.lrat_chain.clear();
    }

    pub fn lucky_assume_decision(&mut self, lit: i32) {
        self.require_mode(Mode::Search);
        assert_eq!(self.propagated, self.trail.len());
        self.new_trail_level(lit);
        crate::LOG!("lucky decide {}", lit);
        let decision_reason = self.decision_reason;
        self.lucky_search_assign(lit, decision_reason);
    }

    /*------------------------------------------------------------------------*/

    pub fn trivially_false_satisfiable(&mut self) -> i32 {
        let mut ticks: i64 = 0;
        self.trivially_false_satisfiable_ticks(&mut ticks)
    }

    fn trivially_false_satisfiable_ticks(&mut self, ticks: &mut i64) -> i32 {
        if self.lucky_terminated_asynchronously(1) {
            return -1;
        }
        crate::LOG!("checking that all clauses contain a negative literal");
        assert_eq!(self.level, 0);
        // ++stats.lucky_constant_zero: no Rust field (see header).
        let res = self.lucky_decide_assumptions();
        if res != 0 {
            return res;
        }
        *ticks += 1
            + self.cache_lines_of(
                self.clauses.len(),
                std::mem::size_of::<*mut Clause>(),
            );
        let clauses = self.clauses.clone();
        for &c in clauses.iter() {
            *ticks += 1;
            if self.lucky_terminated_asynchronously(100) {
                return self.unlucky(-1);
            }
            if unsafe { (*c).garbage } {
                continue;
            }
            if unsafe { (*c).redundant } {
                continue;
            }
            let mut satisfied = false;
            let mut found_negative_literal = false;
            let literals = unsafe { (*c).literals.clone() };
            for &lit in literals.iter() {
                let tmp = self.val(lit);
                if tmp > 0 {
                    satisfied = true;
                    break;
                }
                if tmp < 0 {
                    continue;
                }
                if lit > 0 {
                    continue;
                }
                found_negative_literal = true;
                break;
            }
            if satisfied || found_negative_literal {
                continue;
            }
            crate::LOG!(c, "found purely positively");
            return self.unlucky(0);
        }
        crate::VERBOSE!(1, "all clauses contain a negative literal");
        for idx in 1..=self.max_var {
            if self.lucky_terminated_asynchronously(10) {
                return self.unlucky(-1);
            }
            if self.val(idx) != 0 {
                continue;
            }
            if self.flags(idx).unused() {
                continue;
            }
            self.lucky_assume_decision(-idx);
            if self.propagate() {
                continue;
            }
            if self.flags(idx).unused() {
                continue;
            }
            assert!(self.level > 0);
            crate::LOG!("propagation failed including redundant clauses");
            return self.unlucky(0);
        }
        // stats.lucky_constant_zero++: no Rust field (see header).
        10
    }

    pub fn trivially_true_satisfiable(&mut self) -> i32 {
        let mut ticks: i64 = 0;
        self.trivially_true_satisfiable_ticks(&mut ticks)
    }

    fn trivially_true_satisfiable_ticks(&mut self, ticks: &mut i64) -> i32 {
        if self.lucky_terminated_asynchronously(1) {
            return -1;
        }
        crate::LOG!("checking that all clauses contain a positive literal");
        assert_eq!(self.level, 0);
        self.stats.lucky.constant.one += 1; // ++stats.lucky_constant_one
        let res = self.lucky_decide_assumptions();
        if res != 0 {
            return res;
        }
        *ticks += 1
            + self.cache_lines_of(
                self.clauses.len(),
                std::mem::size_of::<*mut Clause>(),
            );
        let clauses = self.clauses.clone();
        for &c in clauses.iter() {
            *ticks += 1;
            if self.lucky_terminated_asynchronously(100) {
                return self.unlucky(-1);
            }
            if unsafe { (*c).garbage } {
                continue;
            }
            if unsafe { (*c).redundant } {
                continue;
            }
            let mut satisfied = false;
            let mut found_positive_literal = false;
            let literals = unsafe { (*c).literals.clone() };
            for &lit in literals.iter() {
                let tmp = self.val(lit);
                if tmp > 0 {
                    satisfied = true;
                    break;
                }
                if tmp < 0 {
                    continue;
                }
                if lit < 0 {
                    continue;
                }
                found_positive_literal = true;
                break;
            }
            if satisfied || found_positive_literal {
                continue;
            }
            crate::LOG!(c, "found purely negatively");
            return self.unlucky(0);
        }
        crate::VERBOSE!(1, "all clauses contain a positive literal");
        for idx in 1..=self.max_var {
            if self.lucky_terminated_asynchronously(10) {
                return self.unlucky(-1);
            }
            if self.val(idx) != 0 {
                continue;
            }
            if self.flags(idx).unused() {
                continue;
            }
            self.lucky_assume_decision(idx);
            if self.propagate() {
                continue;
            }
            assert!(self.level > 0);
            crate::LOG!("propagation failed including redundant clauses");
            return self.unlucky(0);
        }
        10
    }

    /*------------------------------------------------------------------------*/

    pub fn lucky_propagate_discrepency(&mut self, dec: i32) -> bool {
        self.lucky_assume_decision(dec);
        let mut no_conflict = self.propagate();
        if no_conflict {
            return false;
        }
        if self.level > 1 {
            self.conflict = std::ptr::null_mut();
            let level = self.level - 1;
            self.backtrack_without_updating_phases(level);
            self.lucky_assume_decision(-dec);
            no_conflict = self.propagate();
            if no_conflict {
                return false;
            }
            return true;
        } else {
            self.analyze();
            assert_eq!(self.level, 0);
            no_conflict = self.propagate();
            if !no_conflict {
                self.analyze();
                crate::LOG!("lucky inconsistency backward assigning to true");
                return true;
            }
        }
        false
    }

    pub fn lucky_fixed_test(&mut self, indices: &[i32], pol: i8, _description: &str) -> i32 {
        if self.lucky_terminated_asynchronously(1) {
            return -1;
        }
        crate::LOG!(
            "checking forward variable index {} assignment",
            if pol == 1 { "true" } else { "false" }
        );
        assert!(!self.unsat);
        assert_eq!(self.level, 0);
        if pol == 1 {
            self.stats.lucky.forward.one += 1; // stats.lucky_forward_one++
        }
        // stats.lucky_forward_zero++: no Rust field (see header).
        let res = self.lucky_decide_assumptions();
        if res != 0 {
            return res;
        }
        for &idx in indices.iter() {
            if self.flags(idx).unused() {
                continue;
            }
            // START (in C++): retry this index after a discrepancy.
            loop {
                let lit = idx * pol as i32;
                if self.lucky_terminated_asynchronously(10) {
                    return self.unlucky(-1);
                }
                if self.val(idx) != 0 {
                    break;
                }
                if self.lucky_propagate_discrepency(lit) {
                    if self.unsat {
                        return 20;
                    } else {
                        return self.unlucky(0);
                    }
                }
                // else goto START
            }
        }
        crate::VERBOSE!(
            1,
            "forward assuming variables {} satisfies formula",
            if pol == 1 { "true" } else { "false" }
        );
        assert!(self.satisfied());
        10
    }

    pub fn forward_false_satisfiable(&mut self) -> i32 {
        let vars: Vec<i32> = (1..=self.max_var).collect();
        self.lucky_fixed_test(&vars, -1, "forward")
    }

    pub fn forward_true_satisfiable(&mut self) -> i32 {
        let vars: Vec<i32> = (1..=self.max_var).collect();
        self.lucky_fixed_test(&vars, 1, "forward")
    }

    /*------------------------------------------------------------------------*/

    pub fn backward_false_satisfiable(&mut self) -> i32 {
        if self.lucky_terminated_asynchronously(1) {
            return -1;
        }
        crate::LOG!("checking decreasing variable index false assignment");
        assert!(!self.unsat);
        assert_eq!(self.level, 0);
        // stats.lucky_backward_zero++: no Rust field (see header).
        let res = self.lucky_decide_assumptions();
        if res != 0 {
            return res;
        }
        for idx in (1..=self.max_var).rev() {
            if self.flags(idx).unused() {
                continue;
            }
            // START (in C++): retry this index after a discrepancy.
            loop {
                if self.lucky_terminated_asynchronously(10) {
                    return self.unlucky(-1);
                }
                if self.val(idx) != 0 {
                    break;
                }
                if self.lucky_propagate_discrepency(-idx) {
                    if self.unsat {
                        return 20;
                    } else {
                        return self.unlucky(0);
                    }
                }
                // else goto START
            }
        }
        crate::VERBOSE!(1, "backward assuming variables false satisfies formula");
        assert!(self.satisfied());
        10
    }

    pub fn backward_true_satisfiable(&mut self) -> i32 {
        if self.lucky_terminated_asynchronously(1) {
            return -1;
        }
        crate::LOG!("checking decreasing variable index true assignment");
        assert!(!self.unsat);
        assert_eq!(self.level, 0);
        self.stats.lucky.backward.one += 1; // stats.lucky_backward_one++
        let res = self.lucky_decide_assumptions();
        if res != 0 {
            return res;
        }
        for idx in (1..=self.max_var).rev() {
            if self.flags(idx).unused() {
                continue;
            }
            // START (in C++): retry this index after a discrepancy.
            loop {
                if self.lucky_terminated_asynchronously(10) {
                    return self.unlucky(-1);
                }
                if self.val(idx) != 0 {
                    break;
                }
                if self.lucky_propagate_discrepency(idx) {
                    if self.unsat {
                        return 20;
                    } else {
                        return self.unlucky(0);
                    }
                }
                // else goto START
            }
        }
        crate::VERBOSE!(1, "backward assuming variables true satisfies formula");
        assert!(self.satisfied());
        10
    }

    /*------------------------------------------------------------------------*/

    // The following two functions test if the formula is a satisfiable
    // horn formula.  They were removed upstream (replaced by the
    // trivially_* tests) and are kept here for the stubbed interface,
    // ported from the pre-3.1.0 'lucky.cpp'.  Already satisfied clauses
    // are skipped; a reverse function is not implemented upstream.

    pub fn positive_horn_satisfiable(&mut self) -> i32 {
        if self.lucky_terminated_asynchronously(1) {
            return -1;
        }
        crate::LOG!("checking that all clauses are positive horn satisfiable");
        assert_eq!(self.level, 0);
        let res = self.lucky_decide_assumptions();
        if res != 0 {
            return res;
        }
        let clauses = self.clauses.clone();
        for &c in clauses.iter() {
            if self.lucky_terminated_asynchronously(10) {
                return self.unlucky(-1);
            }
            if unsafe { (*c).garbage } {
                continue;
            }
            if unsafe { (*c).redundant } {
                continue;
            }
            let mut positive_literal = 0;
            let mut satisfied = false;
            let literals = unsafe { (*c).literals.clone() };
            for &lit in literals.iter() {
                let tmp = self.val(lit);
                if tmp > 0 {
                    satisfied = true;
                    break;
                }
                if tmp < 0 {
                    continue;
                }
                if lit < 0 {
                    continue;
                }
                positive_literal = lit;
                break;
            }
            if satisfied {
                continue;
            }
            if positive_literal == 0 {
                crate::LOG!(c, "no positive unassigned literal in");
                return self.unlucky(0);
            }
            assert!(positive_literal > 0);
            crate::LOG!(c, "found positive literal {} in", positive_literal);
            self.search_assume_decision(positive_literal);
            if self.propagate() {
                continue;
            }
            crate::LOG!(
                "propagation of positive literal {} leads to conflict",
                positive_literal
            );
            return self.unlucky(0);
        }
        for idx in 1..=self.max_var {
            if self.lucky_terminated_asynchronously(10) {
                return self.unlucky(-1);
            }
            if self.val(idx) != 0 {
                continue;
            }
            self.search_assume_decision(-idx);
            if self.propagate() {
                continue;
            }
            crate::LOG!(
                "propagation of remaining literal {} leads to conflict",
                -idx
            );
            return self.unlucky(0);
        }
        crate::VERBOSE!(1, "clauses are positive horn satisfied");
        assert!(self.conflict.is_null());
        assert!(self.satisfied());
        self.stats.lucky.horn.positive += 1;
        10
    }

    /*------------------------------------------------------------------------*/

    pub fn lucky_decide_assumptions(&mut self) -> i32 {
        assert_eq!(self.level, 0);
        assert!(self.constraint.is_empty());
        while (self.level as usize) < self.assumptions.len() {
            let res = self.decide();
            if res == 20 {
                self.marked_failed = false;
                return 20;
            }
            if !self.propagate() {
                break;
            }
        }

        if !self.conflict.is_null() {
            // analyze and learn from the conflict.
            let _conflict = self.conflict;
            crate::LOG!(_conflict, "setting assumption lead to conflict");
            self.analyze(); // analyze_wrapper
            self.backtrack_without_updating_phases(0);
            assert!(self.conflict.is_null());
            let mut res = 0;
            while res == 0 {
                assert!((self.level as usize) <= self.assumptions.len());
                if self.unsat {
                    res = 20;
                } else if !self.propagate() {
                    self.analyze(); // analyze_wrapper
                } else {
                    res = self.decide(); // decide_wrapper
                }
            }
            assert_eq!(res, 20);
            return 20;
        }
        0
    }

    pub fn negative_horn_satisfiable(&mut self) -> i32 {
        if self.lucky_terminated_asynchronously(1) {
            return -1;
        }
        assert_eq!(self.level, 0);
        crate::LOG!("checking that all clauses are negative horn satisfiable");
        let res = self.lucky_decide_assumptions();
        if res != 0 {
            return res;
        }
        let clauses = self.clauses.clone();
        for &c in clauses.iter() {
            if self.lucky_terminated_asynchronously(10) {
                return self.unlucky(-1);
            }
            if unsafe { (*c).garbage } {
                continue;
            }
            if unsafe { (*c).redundant } {
                continue;
            }
            let mut negative_literal = 0;
            let mut satisfied = false;
            let literals = unsafe { (*c).literals.clone() };
            for &lit in literals.iter() {
                let tmp = self.val(lit);
                if tmp > 0 {
                    satisfied = true;
                    break;
                }
                if tmp < 0 {
                    continue;
                }
                if lit > 0 {
                    continue;
                }
                negative_literal = lit;
                break;
            }
            if satisfied {
                continue;
            }
            if negative_literal == 0 {
                if self.level > 0 {
                    self.backtrack_without_updating_phases(0);
                }
                crate::LOG!(c, "no negative unassigned literal in");
                return self.unlucky(0);
            }
            assert!(negative_literal < 0);
            crate::LOG!(c, "found negative literal {} in", negative_literal);
            self.search_assume_decision(negative_literal);
            if self.propagate() {
                continue;
            }
            crate::LOG!(
                "propagation of negative literal {} leads to conflict",
                negative_literal
            );
            return self.unlucky(0);
        }
        for idx in 1..=self.max_var {
            if self.lucky_terminated_asynchronously(10) {
                return self.unlucky(-1);
            }
            if self.val(idx) != 0 {
                continue;
            }
            self.search_assume_decision(idx);
            if self.propagate() {
                continue;
            }
            crate::LOG!(
                "propagation of remaining literal {} leads to conflict",
                idx
            );
            return self.unlucky(0);
        }
        crate::VERBOSE!(1, "clauses are negative horn satisfied");
        assert!(self.conflict.is_null());
        assert!(self.satisfied());
        // stats.lucky.horn.negative++: no Rust field (see header).
        10
    }

    /*------------------------------------------------------------------------*/

    pub fn random_lucky_assignment(&mut self, pol: i8) -> i32 {
        if !LUCKY_RANDOM_DEFAULT {
            return 0;
        }
        // Dead with the upstream default (opts.luckyrandom == 0 and the
        // option is missing in the Rust port), kept faithful for when
        // the option is added.
        crate::LOG!(
            "checking random variable order {} assignment",
            if pol == 1 { "true" } else { "false" }
        );
        assert!(!self.unsat);
        assert_eq!(self.level, 0);
        // stats.lucky_random++: module-local counter (see header).
        let lucky_random = LUCKY_RANDOM_COUNTER.fetch_add(1, Ordering::SeqCst) + 1;

        // Shuffle the variables
        let mut shuffle: Vec<i32> = Vec::new();
        for idx in (1..=self.max_var).rev() {
            if self.val(idx) != 0 {
                continue;
            }
            if self.flags(idx).unused() {
                continue;
            }
            shuffle.push(idx);
        }
        let mut random = Random::from_seed(self.opts.seed as u64);
        random.add(lucky_random as u64); // different every time
        let highest_var = shuffle.len() as i32;
        if highest_var >= 2 {
            for i in 0..=(highest_var - 2) {
                let j = random.pick_int(i, highest_var - 1);
                shuffle.swap(i as usize, j as usize);
            }
        }

        let res = self.lucky_decide_assumptions();
        if res != 0 {
            return res;
        }

        for idx in shuffle.iter() {
            let idx = *idx;
            // START (in C++): retry this index after a discrepancy.
            'start: loop {
                if self.flags(idx).unused() {
                    break 'start;
                }
                if self.val(idx) != 0 {
                    break 'start;
                }
                if self.lucky_terminated_asynchronously(10) {
                    return self.unlucky(-1);
                }
                let lit = idx * pol as i32;
                if self.lucky_propagate_discrepency(lit) {
                    if self.unsat {
                        return 20;
                    } else {
                        return self.unlucky(0);
                    }
                }
                // else goto START
            }
        }
        crate::VERBOSE!(
            1,
            "random {} assignment satisfies formula",
            if pol == 1 { "true" } else { "false" }
        );
        assert!(self.satisfied());
        10
    }

    /*------------------------------------------------------------------------*/

    fn lucky_attempt(&mut self, attempt: LuckyAttempt) -> i32 {
        match attempt {
            LuckyAttempt::ForwardFalse => self.forward_false_satisfiable(),
            LuckyAttempt::ForwardTrue => self.forward_true_satisfiable(),
            LuckyAttempt::BackwardFalse => self.backward_false_satisfiable(),
            LuckyAttempt::BackwardTrue => self.backward_true_satisfiable(),
            LuckyAttempt::RandomFalse => self.random_lucky_assignment(-1),
            LuckyAttempt::RandomTrue => self.random_lucky_assignment(1),
        }
    }

    pub fn lucky_phases(&mut self) -> i32 {
        // Stubbed signature (no 'bool update_limit' argument as in
        // post-3.1.0 C++): a single call updates the (unported)
        // 'lim.lucky' schedule, as the late call in C++ does.
        self.lucky_phases_impl(true)
    }

    fn lucky_phases_impl(&mut self, update_limit: bool) -> i32 {
        assert_eq!(self.level, 0);
        self.require_mode(Mode::Search);
        if self.opts.lucky == 0 {
            return 0;
        }
        if self.opts.luckyassumptions == 0 && !self.assumptions.is_empty() {
            return 0;
        }
        if self.lucky_terminated_asynchronously(1) {
            return 0;
        }
        // TODO: Some of the lucky assignments can also be found if there are
        // constraint.
        // External propagator assumes a CDCL loop, so lucky is not tried here.
        if !self.constraint.is_empty() || self.external_prop {
            return 0;
        }
        if self.unsat {
            return 20;
        }
        if !self.propagate() {
            self.learn_empty_clause();
            return 20;
        }

        // PROFILE_SCOPE2 (search, lucky): not ported yet.
        crate::LOG!("starting lucky");
        assert!(!self.searching_lucky_phases);
        self.searching_lucky_phases = true;
        self.stats.lucky.tried += 1;
        let mut units: i64 = 0;
        let mut res: i32 = 0;
        let mut rounds: i32 = 0;
        let active_initially = self.stats.active;

        // The idea of the code is to:
        //
        //  1. check for the trivial solutions. The trivial solutions are
        //     tested only once, because the forward/backward true/false
        //     would solve the same model too (at higher cost).
        //
        //  2. a. use the order provided by the user (by default, the
        //        decisions are largest first)
        //
        //     b. then use first the phases provided by the user (by
        //        default '1')
        let mut schedule: Vec<LuckyAttempt> = Vec::with_capacity(6);
        if self.opts.phase != 0 {
            if !VARPRIORITIZEFIRST_DEFAULT {
                schedule.push(LuckyAttempt::BackwardTrue);
                schedule.push(LuckyAttempt::BackwardFalse);
                schedule.push(LuckyAttempt::ForwardTrue);
                schedule.push(LuckyAttempt::ForwardFalse);
            } else {
                schedule.push(LuckyAttempt::ForwardTrue);
                schedule.push(LuckyAttempt::ForwardFalse);
                schedule.push(LuckyAttempt::BackwardTrue);
                schedule.push(LuckyAttempt::BackwardFalse);
            }
            schedule.push(LuckyAttempt::RandomTrue);
            schedule.push(LuckyAttempt::RandomFalse);
        } else {
            if !VARPRIORITIZEFIRST_DEFAULT {
                schedule.push(LuckyAttempt::BackwardFalse);
                schedule.push(LuckyAttempt::BackwardTrue);
                schedule.push(LuckyAttempt::ForwardFalse);
                schedule.push(LuckyAttempt::ForwardTrue);
            } else {
                schedule.push(LuckyAttempt::ForwardFalse);
                schedule.push(LuckyAttempt::ForwardTrue);
                schedule.push(LuckyAttempt::BackwardFalse);
                schedule.push(LuckyAttempt::BackwardTrue);
            }
            schedule.push(LuckyAttempt::RandomFalse);
            schedule.push(LuckyAttempt::RandomTrue);
        }
        assert_eq!(schedule.len(), 6);

        // Vestigial in C++ ('res' is still 0 here).
        if res < 0 {
            assert!(self.termination_forced);
            res = 0;
        }
        if res == 10 {
            self.stats.lucky.succeeded += 1;
        }
        self.report('l', if res == 0 { 1 } else { 0 });
        assert!(self.searching_lucky_phases);

        assert!(res != 0 || self.level == 0);
        if res != 20 {
            if !self.propagate() {
                crate::LOG!("propagating units after elimination results in empty clause");
                self.learn_empty_clause();
            }
        }

        let mut ticks: i64 = 0;
        res = self.trivially_false_satisfiable_ticks(&mut ticks);
        if res == 0 {
            res = self.trivially_true_satisfiable_ticks(&mut ticks);
        }
        // stats.ticks += ticks: no total ticks field (see header).
        let _ = ticks;

        let old_active = self.stats.active;
        // abort the search if visit each clause too often
        let limit =
            self.lucky_total_ticks() + self.stats.current.irredundant * LUCKY_LIMIT_PER_CLS_DEFAULT;
        if res == 0 {
            loop {
                let active_before = self.stats.active;

                for &luck in schedule.iter() {
                    res = self.lucky_attempt(luck);
                    if res != 0 {
                        break;
                    }
                    if self.lucky_total_ticks() >= limit {
                        break;
                    }
                }
                if res < 0 {
                    assert!(self.termination_forced);
                    res = 0;
                }
                if res == 10 {
                    self.stats.lucky.succeeded += 1;
                }
                assert!(self.searching_lucky_phases);

                assert!(res != 0 || self.level == 0);
                assert!(res != 0 || self.propagated == self.trail.len());

                units = active_before - self.stats.active;
                // stats.lucky_units += units: no Rust field (see header).

                if res == 0 && units != 0 {
                    crate::VERBOSE!(
                        3,
                        "lucky-{} in round {} found {} units",
                        self.stats.lucky.tried,
                        rounds,
                        units
                    );
                }
                // do-while condition in C++:
                //   while (units && !res && ++rounds < opts.luckyrounds)
                if units == 0 || res != 0 {
                    break;
                }
                rounds += 1;
                if rounds >= LUCKY_ROUNDS_DEFAULT {
                    break;
                }
            }
        }

        self.report(
            'l',
            if res == 0 && old_active == self.stats.active {
                1
            } else {
                0
            },
        );
        self.searching_lucky_phases = false;
        let produced = active_initially - self.stats.active;
        crate::PHASE!(
            "lucky",
            self.stats.lucky.tried,
            " produced {} units after {} rounds",
            produced,
            rounds
        );
        let _ = produced;

        // Here we should reset lim.terminate.check since in a lucky run this
        // may be set to up to 1000 (for terminateint=10).
        // This then may lead to a high latency for external termination.
        self.lim.terminate.check = self.opts.terminateint;

        if update_limit && res == 0 && old_active == self.stats.active {
            // lim.lucky = stats.conflicts + opts.luckymininterval has
            // no Rust field (see header); keep the value for the log.
            let next_lucky = self.stats.conflicts + LUCKY_MIN_INTERVAL_DEFAULT;
            crate::VERBOSE!(
                3,
                "lucky-{} scheduled to be next after conflict {}",
                self.stats.lucky.tried,
                next_lucky
            );
            let _ = next_lucky;
        }

        res
    }
}

/*========================================================================*/

#[cfg(test)]
mod tests {
    use super::*;
    use crate::flags::Flags;
    use crate::var::Var;

    /// Minimal 'Internal' setup sufficient for lucky phases (all
    /// variables active, empty watches initially, 'vals' offset at 0
    /// as in the other module tests).
    fn new_internal(max_var: i32) -> Internal {
        let mut internal = Internal::default();
        let nvars = (max_var + 1) as usize;
        internal.max_var = max_var;
        let vals = vec![0i8; 2 * nvars].into_boxed_slice();
        internal.vals = unsafe { (Box::into_raw(vals) as *mut i8).offset(nvars as isize) };
        internal.marks = vec![0i8; nvars];
        internal.ftab = vec![Flags::default(); nvars];
        for f in internal.ftab.iter_mut() {
            f.status = Flags::ACTIVE;
        }
        internal.vtab = vec![Var::default(); nvars];
        internal.btab = vec![0i64; nvars];
        internal.stab = vec![0.0; nvars];
        internal.phases.saved = vec![-1i8; nvars];
        internal.phases.forced = vec![0i8; nvars];
        internal.phases.target = vec![0i8; nvars];
        internal.phases.best = vec![0i8; nvars];
        internal.phases.prev = vec![0i8; nvars];
        internal.stats.active = max_var as i64;
        internal.init_watches();
        internal.opts.quiet = 1;
        internal
    }

    fn add_clause(internal: &mut Internal, redundant: bool, literals: Vec<i32>) -> *mut Clause {
        internal.clause_id += 1;
        let id = internal.clause_id;
        let c = Box::into_raw(Box::new(Clause::new(id, redundant, 0, literals)));
        let size = unsafe { (*c).size };
        internal.clauses.push(c);
        internal.stats.current.total += 1;
        internal.stats.added.total += 1;
        if redundant {
            internal.stats.current.redundant += 1;
            internal.stats.added.redundant += 1;
        } else {
            internal.stats.irrlits += size as i64;
            internal.stats.current.irredundant += 1;
            internal.stats.added.irredundant += 1;
        }
        internal.watch_clause(c);
        c
    }

    fn set_assumptions(internal: &mut Internal, lits: &[i32]) {
        internal.assumptions = lits.to_vec();
        for &lit in lits.iter() {
            let bit = crate::util::bign(lit) as u8;
            internal.flags_mut(lit).assumed |= bit;
        }
    }

    fn drop_clauses(internal: &mut Internal) {
        for &c in internal.clauses.iter() {
            unsafe { drop(Box::from_raw(c)) };
        }
        internal.clauses.clear();
    }

    #[test]
    fn test_trivially_false_succeeds_and_unlucky_backtracks() {
        let mut internal = new_internal(2);
        add_clause(&mut internal, false, vec![-1, -2]);
        add_clause(&mut internal, false, vec![1, -2]);
        add_clause(&mut internal, false, vec![-1, 2]);
        internal.searching_lucky_phases = true;
        assert_eq!(internal.trivially_false_satisfiable(), 10);
        assert_eq!(internal.trail, vec![-1, -2]);
        // '-2' is propagated at level 1 by '(1 -2)' once '1' is false.
        assert_eq!(internal.level, 1);
        // 'unlucky' resets to the root level and returns its argument.
        assert_eq!(internal.unlucky(7), 7);
        assert_eq!(internal.level, 0);
        assert!(internal.trail.is_empty());
        assert!(internal.conflict.is_null());
        drop_clauses(&mut internal);
    }

    #[test]
    fn test_trivially_true_rejects_purely_negative_clause() {
        let mut internal = new_internal(2);
        add_clause(&mut internal, false, vec![-1, -2]);
        internal.searching_lucky_phases = true;
        assert_eq!(internal.trivially_true_satisfiable(), 0);
        assert_eq!(internal.level, 0);
        assert!(internal.trail.is_empty());
        assert_eq!(internal.stats.lucky.constant.one, 1);
        drop_clauses(&mut internal);
    }

    #[test]
    fn test_trivially_false_rejects_purely_positive_clause() {
        let mut internal = new_internal(2);
        add_clause(&mut internal, false, vec![1, 2]);
        internal.searching_lucky_phases = true;
        assert_eq!(internal.trivially_false_satisfiable(), 0);
        assert_eq!(internal.level, 0);
        assert!(internal.trail.is_empty());
        drop_clauses(&mut internal);
    }

    #[test]
    fn test_terminated_asynchronously_returns_minus_one() {
        let mut internal = new_internal(2);
        add_clause(&mut internal, false, vec![1, 2]);
        internal.searching_lucky_phases = true;
        internal.termination_forced = true;
        assert_eq!(internal.trivially_false_satisfiable(), -1);
        assert!(internal.trail.is_empty());
        drop_clauses(&mut internal);
    }

    #[test]
    fn test_forward_and_backward_true_assign_in_order() {
        let mut internal = new_internal(2);
        add_clause(&mut internal, false, vec![1, 2]);
        internal.searching_lucky_phases = true;
        assert_eq!(internal.forward_true_satisfiable(), 10);
        assert_eq!(internal.trail, vec![1, 2]);
        assert_eq!(internal.stats.lucky.forward.one, 1);
        assert_eq!(internal.unlucky(0), 0);

        assert_eq!(internal.backward_true_satisfiable(), 10);
        assert_eq!(internal.trail, vec![2, 1]);
        assert_eq!(internal.stats.lucky.backward.one, 1);
        assert_eq!(internal.unlucky(0), 0);

        // Assigning '-1' propagates '2' through the binary clause.
        assert_eq!(internal.forward_false_satisfiable(), 10);
        assert_eq!(internal.trail, vec![-1, 2]);
        assert_eq!(internal.unlucky(0), 0);
        // Assigning '-2' first propagates '1' through the binary clause.
        assert_eq!(internal.backward_false_satisfiable(), 10);
        assert_eq!(internal.trail, vec![-2, 1]);
        drop_clauses(&mut internal);
    }

    #[test]
    fn test_forward_true_discrepancy_learns_unit() {
        // (-1 2) (-1 -2): deciding 1 propagates 2 and -2 (a conflict at
        // level 1); discrepancy search analyzes it, learning the unit
        // -1 at the root, and then retries with the flipped decision.
        let mut internal = new_internal(2);
        add_clause(&mut internal, false, vec![-1, 2]);
        add_clause(&mut internal, false, vec![-1, -2]);
        internal.searching_lucky_phases = true;
        assert_eq!(internal.forward_true_satisfiable(), 10);
        assert!(internal.flags(1).fixed());
        assert_eq!(internal.stats.active, 1);
        assert_eq!(internal.trail, vec![-1, 2]);
        assert_eq!(internal.level, 1);
        drop_clauses(&mut internal);
    }

    #[test]
    fn test_lucky_decide_assumptions_no_assumptions() {
        let mut internal = new_internal(2);
        add_clause(&mut internal, false, vec![1, 2]);
        assert_eq!(internal.lucky_decide_assumptions(), 0);
        assert_eq!(internal.level, 0);
        drop_clauses(&mut internal);
    }

    #[test]
    fn test_lucky_decide_assumptions_satisfied_by_units() {
        let mut internal = new_internal(2);
        add_clause(&mut internal, false, vec![1, 2]);
        set_assumptions(&mut internal, &[1, 2]);
        assert_eq!(internal.lucky_decide_assumptions(), 0);
        assert_eq!(internal.level, 2);
        assert_eq!(internal.trail, vec![1, 2]);
        drop_clauses(&mut internal);
    }

    #[test]
    fn test_lucky_decide_assumptions_falsified_returns_20() {
        let mut internal = new_internal(2);
        add_clause(&mut internal, false, vec![1, 2]);
        internal.assign_unit(-1);
        set_assumptions(&mut internal, &[1]);
        assert_eq!(internal.lucky_decide_assumptions(), 20);
        assert!(!internal.marked_failed);
        drop_clauses(&mut internal);
    }

    #[test]
    fn test_positive_and_negative_horn() {
        let mut internal = new_internal(2);
        add_clause(&mut internal, false, vec![1, 2]);
        add_clause(&mut internal, false, vec![1, -2]);
        assert_eq!(internal.positive_horn_satisfiable(), 10);
        assert_eq!(internal.stats.lucky.horn.positive, 1);
        assert_eq!(internal.trail, vec![1, -2]);
        drop_clauses(&mut internal);

        let mut internal = new_internal(2);
        add_clause(&mut internal, false, vec![-1, 2]);
        add_clause(&mut internal, false, vec![1, -2]);
        assert_eq!(internal.negative_horn_satisfiable(), 10);
        assert_eq!(internal.trail, vec![-1, -2]);
        drop_clauses(&mut internal);
    }

    #[test]
    fn test_random_lucky_assignment_disabled_by_default() {
        let mut internal = new_internal(2);
        add_clause(&mut internal, false, vec![1, 2]);
        internal.searching_lucky_phases = true;
        assert_eq!(internal.random_lucky_assignment(1), 0);
        assert_eq!(internal.random_lucky_assignment(-1), 0);
        assert!(internal.trail.is_empty());
        drop_clauses(&mut internal);
    }

    #[test]
    fn test_lucky_phases_sat_via_trivially_true() {
        let mut internal = new_internal(2);
        add_clause(&mut internal, false, vec![1, 2]);
        assert_eq!(internal.lucky_phases(), 10);
        assert_eq!(internal.stats.lucky.tried, 1);
        assert!(!internal.searching_lucky_phases);
        assert_eq!(internal.trail, vec![1, 2]);
        assert_eq!(internal.lim.terminate.check, internal.opts.terminateint);
        drop_clauses(&mut internal);
    }

    #[test]
    fn test_lucky_phases_disabled() {
        let mut internal = new_internal(2);
        add_clause(&mut internal, false, vec![1, 2]);
        internal.opts.lucky = 0;
        assert_eq!(internal.lucky_phases(), 0);
        assert_eq!(internal.stats.lucky.tried, 0);
        drop_clauses(&mut internal);
    }

    #[test]
    fn test_lucky_phases_unsat_clauses() {
        // All four combinations of two variables: unsatisfiable, so
        // lucky phases must not report a satisfying assignment.
        let mut internal = new_internal(2);
        add_clause(&mut internal, false, vec![1, 2]);
        add_clause(&mut internal, false, vec![-1, 2]);
        add_clause(&mut internal, false, vec![1, -2]);
        add_clause(&mut internal, false, vec![-1, -2]);
        let res = internal.lucky_phases();
        assert!(res == 0 || res == 20, "unexpected lucky result {}", res);
        assert!(!internal.searching_lucky_phases);
        drop_clauses(&mut internal);
    }
}
