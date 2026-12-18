// Ported from legacy/src/decide.cpp and legacy/src/decide.hpp

#![forbid(unsafe_code)]

use crate::internal::Internal;
use crate::level::Level;
use crate::random::Random;

impl Internal {
    // This function determines the next decision variable on the queue, without
    // actually removing it from the decision queue, e.g., calling it multiple
    // times without any assignment will return the same result.  This is of
    // course used below in 'decide' but also in 'reuse_trail' to determine the
    // largest decision level to backtrack to during 'restart' without changing
    // the assigned variables (if 'opts.restartreusetrail' is non-zero).
    pub fn next_decision_variable_on_queue(&mut self) -> i32 {
        let mut searched: i64 = 0;
        let mut res = self.queue.unassigned;
        while self.val(res) != 0 {
            res = self.link(res).prev;
            searched += 1;
        }
        if searched != 0 {
            self.stats.decision_searched += searched;
            self.update_queue_unassigned(res);
        }
        crate::LOG!(
            "next queue decision variable {} bumped {}",
            res,
            self.bumped(res)
        );
        res
    }

    // This function determines the best decision with respect to score.
    //
    pub fn next_decision_variable_with_best_score(&mut self) -> i32 {
        let mut res;
        loop {
            res = self.scores.front() as i32;
            if self.val(res) == 0 {
                break;
            }
            self.scores.pop_front();
        }
        crate::LOG!("next decision variable {} with score {}", res, self.score(res));
        res
    }

    pub fn start_random_sequence(&mut self) {
        if self.opts.randec == 0 {
            return;
        }

        debug_assert!(!self.stable || self.opts.randecstable != 0);
        debug_assert!(self.stable || self.opts.randecfocused != 0);
        debug_assert!(self.randomized_deciding == 0);

        self.stats.decision_random_phase += 1;
        let count = self.stats.decision_random_phase as u64;
        let length = (self.opts.randeclength as f64 * ((count + 10) as f64).ln()) as u32;
        crate::VERBOSE!(
            3,
            "starting random decision sequence at {} conflicts for {} conflicts",
            self.stats.conflicts,
            length
        );
        self.randomized_deciding = length as u64;

        let delta = self.stats.decision_random_phase as f64
            * (self.stats.decision_random_phase as f64).ln();
        self.lim.random_decision =
            (self.stats.conflicts as f64 + delta * self.opts.randecint as f64) as i64;
        crate::VERBOSE!(
            3,
            "next random decision sequence at {} conflicts current conflict: {} conflicts",
            self.lim.random_decision,
            self.stats.conflicts
        );
    }

    pub fn next_random_decision(&mut self) -> i32 {
        debug_assert!(self.max_var != 0);
        if self.opts.randec == 0 {
            return 0;
        }
        if self.stable && self.opts.randecstable == 0 {
            return 0;
        }
        if !self.stable && self.opts.randecfocused == 0 {
            return 0;
        }
        if self.stats.conflicts < self.lim.random_decision {
            return 0;
        }
        if self.satisfied() {
            return 0;
        }

        if self.randomized_deciding == 0 {
            if self.level > self.assumptions.len() as i32 + (self.constraint.len() != 0) as i32 {
                crate::LOG!("random decision delayed because too deep");
                return 0;
            }
            self.start_random_sequence();
        }
        crate::LOG!("searching for random decision");
        let mut random = Random::from_seed(self.opts.seed as u64);
        random.add(self.stats.decisions as u64);
        self.stats.decision_random += 1;
        loop {
            let idx = 1 + (random.next() % self.max_var as u64) as i32;
            crate::LOG!("trying lit {}", crate::LOGLIT!(idx));
            // Kissat filters out active literals but we cannot do that because
            // eliminated variables are not actively removed.
            if self.val(idx) != 0 {
                continue;
            }
            if self.flags(idx).unused() {
                continue;
            }
            return idx;
        }
    }

    pub fn next_decision_variable(&mut self) -> i32 {
        let res = self.next_random_decision();
        if res != 0 {
            crate::LOG!("randomized decision {}", crate::LOGLIT!(res));
            return res;
        }
        if self.use_scores() {
            self.next_decision_variable_with_best_score()
        } else {
            self.next_decision_variable_on_queue()
        }
    }

    /*------------------------------------------------------------------------*/

    // Implements phase saving as well using a target phase during
    // stabilization unless decision phase is forced to the initial value
    // of a phase is forced through the 'phase' option.
    pub fn decide_phase(&mut self, idx: i32, target: bool) -> i32 {
        let initial_phase = if self.opts.phase != 0 { 1 } else { -1 };
        let mut phase = 0i32;
        if self.force_saved_phase {
            phase = self.phases.saved[idx as usize] as i32;
            crate::LOG!("trying force_saved_phase, i.e., {}", phase);
        }
        debug_assert!(self.force_saved_phase || phase == 0);
        if phase == 0 {
            phase = self.phases.forced[idx as usize] as i32; // swapped with opts.forcephase case!
            crate::LOG!("trying forced phase, i.e., {}", phase);
        }
        if phase == 0 && self.opts.forcephase != 0 {
            phase = initial_phase;
            crate::LOG!("trying initial phase, i.e., {}", phase);
        }
        if phase == 0 && target {
            phase = self.phases.target[idx as usize] as i32;
        }
        if phase == 0 {
            // ported from kissat where it does not seem very useful
            if self.opts.stubbornIOfocused != 0 && self.opts.rephase == 2 {
                match (self.stats.rephased >> 1) & 7 {
                    1 => phase = initial_phase,
                    5 => phase = -initial_phase, // kissat has 3 but 5 looks better
                    _ => phase = self.phases.saved[idx as usize] as i32,
                }
            } else {
                phase = self.phases.saved[idx as usize] as i32;
            }
        }

        // The following should not be necessary and in some version we had even
        // a hard 'COVER' assertion here to check for this.   Unfortunately it
        // triggered for some users and we could not get to the root cause of
        // 'phase' still not being set here.  The logic for phase and target
        // saving is pretty complex, particularly in combination with local
        // search, and to avoid running in such an issue in the future again, we
        // now use this 'defensive' code here, even though such defensive code is
        // considered bad programming practice.
        //
        if phase == 0 {
            phase = initial_phase;
        }

        phase * idx
    }

    // The likely phase of an variable used in 'collect' for optimizing
    // co-location of clauses likely accessed together during search.
    pub fn likely_phase(&mut self, idx: i32) -> i32 {
        self.decide_phase(idx, false)
    }

    /*------------------------------------------------------------------------*/

    // adds new level to control and trail
    //
    pub fn new_trail_level(&mut self, lit: i32) {
        self.level += 1;
        self.control.push(Level::new(lit, self.trail.len() as i32));
    }

    /*------------------------------------------------------------------------*/

    pub fn satisfied(&mut self) -> bool {
        self.check_var_stats();
        crate::LOG!("checking satisfied");
        if (self.level as usize) < self.assumptions.len() + (self.constraint.len() != 0) as usize {
            return false;
        }
        // Upstream post-3.1.0: 'stats.vars_unused' counts only gap
        // variables that were never declared (status 'UNUSED' up to
        // 'max_var'); declared-but-not-yet-activated variables are
        // counted in 'stats.vars_declared' instead and do not block
        // satisfiability here (they are activated by 'decide' below
        // and then decided on).
        let unused = self.stats.vars_unused as usize;
        if self.num_assigned + unused < self.max_var as usize {
            return false;
        }
        debug_assert!(self.num_assigned + unused == self.max_var as usize);
        if self.propagated < self.trail.len() {
            return false;
        }
        let assigned = self.num_assigned;
        assigned + unused == self.max_var as usize
    }

    pub fn better_decision(&mut self, lit: i32, other: i32) -> bool {
        let lit_idx = lit.unsigned_abs() as usize;
        let other_idx = other.unsigned_abs() as usize;
        if self.stable {
            self.stab[lit_idx] > self.stab[other_idx]
        } else {
            self.btab[lit_idx] > self.btab[other_idx]
        }
    }

    // Search for the next decision and assign it to the saved phase.  Requires
    // that not all variables are assigned.
    pub fn decide(&mut self) -> i32 {
        debug_assert!(!self.satisfied());
        // START (decide): time profiling is not ported yet.
        // During interaction with the user propagator, new variables
        // can be added (for example by 'add_observed_var').
        if !self.imports.is_empty() {
            self.activating_all_new_imported_literals();
        }
        // The debug-only 'check_queue ()' of upstream (in
        // legacy/src/queue.cpp, ported in 'internal.rs') is not called
        // here; 'CHECK_MISSED ()' is disabled upstream unless
        // 'CHECKMISSED' is defined.
        let mut res = 0i32;
        if (self.level as usize) < self.assumptions.len() {
            let lit = self.assumptions[self.level as usize];
            debug_assert!(self.assumed(lit));
            let tmp = self.val(lit);
            if tmp < 0 {
                crate::LOG!("assumption {} falsified", lit);
                res = 20;
            } else if tmp > 0 {
                crate::LOG!("assumption {} already satisfied", lit);
                self.new_trail_level(0);
                crate::LOG!("added pseudo decision level");
                self.notify_decision();
            } else {
                crate::LOG!("deciding assumption {}", lit);
                self.search_assume_decision(lit);
            }
        } else if (self.level as usize) == self.assumptions.len() && !self.constraint.is_empty() {
            let mut satisfied_lit = 0i32; // The literal satisfying the constrain.
            let mut unassigned_lit = 0i32; // Highest score unassigned literal.
            let mut previous_lit = 0i32; // Move satisfied literals to the front.

            let size_constraint = self.constraint.len();

            #[cfg(debug_assertions)]
            let mut sum: i64 = self.constraint.iter().map(|&lit| lit as i64).sum();

            let mut i = 0usize;
            while i != size_constraint {
                // Get literal and move 'constraint[i] = constraint[i-1]'.
                let lit = self.constraint[i];
                self.constraint[i] = previous_lit;
                previous_lit = lit;

                let tmp = self.val(lit);
                if tmp < 0 {
                    crate::LOG!("constraint literal {} falsified", lit);
                    i += 1;
                    continue;
                }

                if tmp > 0 {
                    crate::LOG!("constraint literal {} satisfied", lit);
                    satisfied_lit = lit;
                    break;
                }

                debug_assert!(tmp == 0);
                crate::LOG!("constraint literal {} unassigned", lit);

                if unassigned_lit == 0 || self.better_decision(lit, unassigned_lit) {
                    unassigned_lit = lit;
                }
                i += 1;
            }

            if satisfied_lit != 0 {
                self.constraint[0] = satisfied_lit; // Move satisfied to the front.

                crate::LOG!(
                    "literal {} satisfies constraint and is implied by assumptions",
                    satisfied_lit
                );

                self.new_trail_level(0);
                crate::LOG!("added pseudo decision level for constraint");
                self.notify_decision();
            } else {
                // Just move all the literals back.  If we found an unsatisfied
                // literal then it will be satisfied (most likely) at the next
                // decision and moved then to the first position.
                if size_constraint != 0 {
                    for i in 0..size_constraint - 1 {
                        self.constraint[i] = self.constraint[i + 1];
                    }
                    self.constraint[size_constraint - 1] = previous_lit;
                }

                if unassigned_lit != 0 {
                    crate::LOG!("deciding {} to satisfy constraint", unassigned_lit);
                    self.search_assume_decision(unassigned_lit);
                } else {
                    crate::LOG!("failing constraint");
                    self.unsat_constraint = true;
                    res = 20;
                }
            }

            #[cfg(debug_assertions)]
            {
                for &lit in self.constraint.iter() {
                    sum -= lit as i64;
                }
                debug_assert!(sum == 0); // Checksum of literal should not change!
            }
        } else {
            let decision = self.ask_decision();
            if (self.level as usize) < self.assumptions.len()
                || ((self.level as usize) == self.assumptions.len() && !self.constraint.is_empty())
            {
                // Forced backtrack below pseudo decision levels.
                // So one of the two branches above will handle it.
                return self.decide();
            }
            self.stats.decisions += 1;
            let mut decision = decision;
            if decision == 0 {
                let idx = self.next_decision_variable();
                let target = self.opts.target > 1 || (self.stable && self.opts.target != 0);
                decision = self.decide_phase(idx, target);
            }
            debug_assert!(!self.flags(decision).unused());
            self.search_assume_decision(decision);
        }
        if res != 0 {
            self.marked_failed = false;
        }
        self.check_var_stats();
        res
    }
}
