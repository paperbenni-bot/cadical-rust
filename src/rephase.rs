// Ported from legacy/src/rephase.cpp

use crate::internal::Internal;
use crate::random::Random;

impl Internal {
    /*------------------------------------------------------------------------*/

    // We experimented with resetting and reinitializing the saved phase with
    // many solvers. Actually RSAT had already such a scheme.  Our newest
    // version seems to be quite beneficial for satisfiable instances.  In an
    // arithmetic increasing interval in the number of conflicts we either use
    // the original phase (set by the option 'phase'), its inverted value, flip
    // the current phase, pick random phases, then pick the best since the last
    // time a best phase was picked and finally also use local search to find
    // phases which minimize the number of falsified clauses.  During
    // stabilization (see 'stabilizing' in 'restart.cpp' when 'stable' is true)
    // we execute a different rephasing schedule.  The same applies if local
    // search is disabled.

    /*------------------------------------------------------------------------*/

    pub fn rephasing(&mut self) -> bool {
        if self.opts.rephase == 0 {
            return false;
        }
        if self.opts.forcephase != 0 {
            return false;
        }
        if self.opts.rephase == 2 {
            if self.stable {
                return self.stats.stabconflicts > self.lim.rephase;
            } else {
                return false;
            }
        }
        self.stats.conflicts > self.lim.rephase
    }

    /*------------------------------------------------------------------------*/

    // Pick the original default phase.

    pub fn rephase_original(&mut self) -> char {
        self.stats.rephased.original += 1;
        let val: i8 = if self.opts.phase != 0 { 1 } else { -1 }; // original = initial
        crate::PHASE!(
            "rephase",
            self.stats.rephased.total,
            "switching to original phase {}",
            val
        );
        for idx in 1..=self.max_var {
            self.phases.saved[idx as usize] = val;
        }
        'O'
    }

    // Pick the inverted original default phase.

    pub fn rephase_inverted(&mut self) -> char {
        self.stats.rephased.inverted += 1;
        let val: i8 = if self.opts.phase != 0 { -1 } else { 1 }; // original = -initial
        crate::PHASE!(
            "rephase",
            self.stats.rephased.total,
            "switching to inverted original phase {}",
            val
        );
        for idx in 1..=self.max_var {
            self.phases.saved[idx as usize] = val;
        }
        'I'
    }

    // Flip the current phase.

    pub fn rephase_flipping(&mut self) -> char {
        self.stats.rephased.flipped += 1;
        crate::PHASE!(
            "rephase",
            self.stats.rephased.total,
            "flipping all phases individually"
        );
        for idx in 1..=self.max_var {
            let flipped = self.phases.saved[idx as usize].wrapping_mul(-1);
            self.phases.saved[idx as usize] = flipped;
        }
        'F'
    }

    // Complete random picking of phases.

    pub fn rephase_random(&mut self) -> char {
        self.stats.rephased.random += 1;
        crate::PHASE!(
            "rephase",
            self.stats.rephased.total,
            "resetting all phases randomly"
        );
        let mut random = Random::from_seed(self.opts.seed as u64); // global seed
        random.add(self.stats.rephased.random as u64); // different every time
        for idx in 1..=self.max_var {
            self.phases.saved[idx as usize] = if random.generate_bool() { -1 } else { 1 };
        }
        '#'
    }

    // Best phases are those saved at the largest trail height without conflict.
    // See code and comments in 'update_target_and_best' in 'backtrack.cpp'

    pub fn rephase_best(&mut self) -> char {
        self.stats.rephased.best += 1;
        crate::PHASE!(
            "rephase",
            self.stats.rephased.total,
            "overwriting saved phases by best phases"
        );
        for idx in 1..=self.max_var {
            let val = self.phases.best[idx as usize];
            if val != 0 {
                self.phases.saved[idx as usize] = val;
            }
        }
        'B'
    }

    // Trigger local search 'walk' in 'walk.cpp'.

    pub fn rephase_walk(&mut self) -> char {
        self.stats.rephased.walk += 1;
        crate::PHASE!(
            "rephase",
            self.stats.rephased.total,
            "starting local search to improve current phase"
        );
        if self.opts.walkfullocc != 0 {
            self.walk_full_occs();
        } else {
            self.walk();
        }
        'W'
    }

    /*------------------------------------------------------------------------*/

    pub fn rephase(&mut self) {
        self.stats.rephased.total += 1;
        self.last.stabilize.rephased += 1;
        assert!(self.last.stabilize.rephased <= self.stats.rephased.total);
        crate::PHASE!(
            "rephase",
            self.stats.rephased.total,
            "reached rephase limit {} after {} conflicts",
            self.lim.rephase,
            if self.opts.rephase == 2 {
                self.stats.stabconflicts
            } else {
                self.stats.conflicts
            }
        );

        // Report current 'target' and 'best' and then set 'rephased' below, which
        // will trigger reporting the new 'target' and 'best' after updating it in
        // the next 'update_target_and_best' called from the next 'backtrack'.
        //
        self.report('~', 1);

        self.backtrack(0);

        let count = self.lim.rephased[self.stable as usize];
        self.lim.rephased[self.stable as usize] += 1;

        let single: bool;
        if self.opts.stabilize != 0 && self.opts.stabilizeonly != 0 {
            single = true;
        } else {
            single = self.opts.stabilize == 0;
        }

        let typ: char;

        if single && self.opts.walk == 0 {
            // (inverted,best,flipping,best,random,best,original,best)^\omega
            match count % 8 {
                0 => typ = self.rephase_inverted(),
                1 => typ = self.rephase_best(),
                2 => typ = self.rephase_flipping(),
                3 => typ = self.rephase_best(),
                4 => typ = self.rephase_random(),
                5 => typ = self.rephase_best(),
                6 => typ = self.rephase_original(),
                7 => typ = self.rephase_best(),
                _ => typ = '\0',
            }
        } else if single && self.opts.walk != 0 {
            // (inverted,best,walk,
            //  flipping,best,walk,
            //    random,best,walk,
            //  original,best,walk)^\omega
            match count % 12 {
                0 => typ = self.rephase_inverted(),
                1 => typ = self.rephase_best(),
                2 => typ = self.rephase_walk(),
                3 => typ = self.rephase_flipping(),
                4 => typ = self.rephase_best(),
                5 => typ = self.rephase_walk(),
                6 => typ = self.rephase_random(),
                7 => typ = self.rephase_best(),
                8 => typ = self.rephase_walk(),
                9 => typ = self.rephase_original(),
                10 => typ = self.rephase_best(),
                11 => typ = self.rephase_walk(),
                _ => typ = '\0',
            }
        } else if self.opts.rephase == 2 && self.opts.walk != 0 {
            // (inverted,best,walk,
            //  flipping,best,walk,
            //    random,best,walk,
            //  original,best,walk)^\omega
            match count % 12 {
                0 => typ = self.rephase_inverted(),
                1 => typ = self.rephase_best(),
                2 => typ = self.rephase_walk(),
                3 => typ = self.rephase_flipping(),
                4 => typ = self.rephase_best(),
                5 => typ = self.rephase_walk(),
                6 => typ = self.rephase_random(),
                7 => typ = self.rephase_best(),
                8 => typ = self.rephase_walk(),
                9 => typ = self.rephase_original(),
                10 => typ = self.rephase_best(),
                11 => typ = self.rephase_walk(),
                _ => typ = '\0',
            }
        } else if self.stable && self.opts.walk == 0 {
            // original,inverted,(best,original,best,inverted)^\omega
            if count == 0 {
                typ = self.rephase_original();
            } else if count == 1 {
                typ = self.rephase_inverted();
            } else {
                match (count - 2) % 4 {
                    0 => typ = self.rephase_best(),
                    1 => typ = self.rephase_original(),
                    2 => typ = self.rephase_best(),
                    3 => typ = self.rephase_inverted(),
                    _ => typ = '\0',
                }
            }
        } else if self.stable && self.opts.walk != 0 {
            // original,inverted,(best,walk,original,best,walk,inverted)^\omega
            if count == 0 {
                typ = self.rephase_original();
            } else if count == 1 {
                typ = self.rephase_inverted();
            } else {
                match (count - 2) % 6 {
                    0 => typ = self.rephase_best(),
                    1 => typ = self.rephase_walk(),
                    2 => typ = self.rephase_original(),
                    3 => typ = self.rephase_best(),
                    4 => typ = self.rephase_walk(),
                    5 => typ = self.rephase_inverted(),
                    _ => typ = '\0',
                }
            }
        } else if !self.stable && (self.opts.walk == 0 || self.opts.walknonstable == 0) {
            // flipping,(random,best,flipping,best)^\omega
            if count == 0 {
                typ = self.rephase_flipping();
            } else {
                match (count - 1) % 4 {
                    0 => typ = self.rephase_random(),
                    1 => typ = self.rephase_best(),
                    2 => typ = self.rephase_flipping(),
                    3 => typ = self.rephase_best(),
                    _ => typ = '\0',
                }
            }
        } else {
            assert!(!self.stable && self.opts.walk != 0 && self.opts.walknonstable != 0);
            // flipping,(random,best,walk,flipping,best,walk)^\omega
            if count == 0 {
                typ = self.rephase_original();
            } else {
                match (count - 1) % 6 {
                    0 => typ = self.rephase_random(),
                    1 => typ = self.rephase_best(),
                    2 => typ = self.rephase_walk(),
                    3 => typ = self.rephase_flipping(),
                    4 => typ = self.rephase_best(),
                    5 => typ = self.rephase_walk(),
                    _ => typ = '\0',
                }
            }
        }
        assert!(typ != '\0');

        // clear after walk such that random walk can still access the target
        // by using the saved phases
        let mut target = std::mem::take(&mut self.phases.target);
        self.copy_phases(&mut target);
        self.phases.target = target;
        self.target_assigned = 0;

        let delta = self.opts.rephaseint as i64 * (self.stats.rephased.total + 1);
        self.lim.rephase = (if self.opts.rephase == 2 {
            self.stats.stabconflicts
        } else {
            self.stats.conflicts
        }) + delta;

        crate::PHASE!(
            "rephase",
            self.stats.rephased.total,
            "new rephase limit {} after {} conflicts",
            self.lim.rephase,
            delta
        );

        // This will trigger to report the effect of this new set of phases at the
        // 'backtrack' (actually 'update_target_and_best') after the next
        // conflict, as well as resetting 'best_assigned' then to allow to compute
        // a new "best" assignment at that point.
        //
        self.last.rephase.conflicts = self.stats.conflicts;
        self.rephased = typ as i8;

        if !self.marked_failed || self.unsat_constraint {
            assert!(self.opts.warmup != 0);
            return;
        }
        if self.stable {
            self.shuffle_scores();
        } else {
            self.shuffle_queue();
        }
    }
}
