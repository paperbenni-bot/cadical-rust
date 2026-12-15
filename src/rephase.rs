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
                return self.stats.stable_conflicts > self.lim.rephase;
            } else {
                return false;
            }
        }
        self.stats.conflicts > self.lim.rephase
    }

    /*------------------------------------------------------------------------*/

    // Pick the original default phase.

    pub fn rephase_original(&mut self) -> char {
        self.stats.rephased_original += 1;
        let val: i8 = if self.opts.phase != 0 { 1 } else { -1 }; // original = initial
        crate::PHASE!(
            "rephase",
            self.stats.rephased,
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
        self.stats.rephased_inverted += 1;
        let val: i8 = if self.opts.phase != 0 { -1 } else { 1 }; // original = -initial
        crate::PHASE!(
            "rephase",
            self.stats.rephased,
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
        self.stats.rephased_flipped += 1;
        crate::PHASE!(
            "rephase",
            self.stats.rephased,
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
        self.stats.rephased_random += 1;
        crate::PHASE!(
            "rephase",
            self.stats.rephased,
            "resetting all phases randomly"
        );
        let mut random = Random::from_seed(self.opts.seed as u64); // global seed
        random.add(self.stats.rephased_random as u64); // different every time
        for idx in 1..=self.max_var {
            self.phases.saved[idx as usize] = if random.generate_bool() { -1 } else { 1 };
        }
        '#'
    }

    // Best phases are those saved at the largest trail height without conflict.
    // See code and comments in 'update_target_and_best' in 'backtrack.cpp'

    pub fn rephase_best(&mut self) -> char {
        self.stats.rephased_best += 1;
        crate::PHASE!(
            "rephase",
            self.stats.rephased,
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
        self.stats.rephased_walk += 1;
        crate::PHASE!(
            "rephase",
            self.stats.rephased,
            "starting local search to improve current phase"
        );
        if self.opts.walkalgo == 1 {
            self.walk_ddfw();
        } else {
            self.walk();
        }
        'W'
    }

    /*------------------------------------------------------------------------*/

    pub fn rephase(&mut self) {
        self.stats.rephased += 1;
        self.last.stabilize.rephased += 1;
        assert!(self.last.stabilize.rephased <= self.stats.rephased);
        crate::PHASE!(
            "rephase",
            self.stats.rephased,
            "reached rephase limit {} after {} conflicts",
            self.lim.rephase,
            if self.opts.rephase == 2 {
                self.stats.stable_conflicts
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
                // Upstream (legacy/src/rephase.cpp:317-321): flip only on
                // the first search; later searches use the original phase.
                if self.stats.searches <= 1 {
                    typ = self.rephase_flipping();
                } else {
                    // seems important for BMC due to our unsynchronized rephasing
                    typ = self.rephase_original();
                }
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
                // Upstream (legacy/src/rephase.cpp:343-344) calls
                // 'rephase_flipping' here, matching the schedule comment.
                typ = self.rephase_flipping();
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
        // Upstream (legacy/src/rephase.cpp:372-375) only calls
        // 'copy_phases(phases.target)' here; it does not reset
        // 'target_assigned' ("resetting target_assigned is not in
        // `update_target_and_best`").
        let mut target = std::mem::take(&mut self.phases.target);
        self.copy_phases(&mut target);
        self.phases.target = target;

        let delta = self.opts.rephaseint as i64 * (self.stats.rephased + 1);
        self.lim.rephase = (if self.opts.rephase == 2 {
            self.stats.stable_conflicts
        } else {
            self.stats.conflicts
        }) + delta;

        crate::PHASE!(
            "rephase",
            self.stats.rephased,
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solver::Solver;
    use crate::var::Var;

    /// Minimal 'Internal' setup sufficient for 'rephase' at level 0
    /// (its initial 'backtrack(0)' is then a no-op and 'report' is
    /// disabled by default), as in the 'condition.rs' tests.
    fn new_internal(max_var: i32) -> Internal {
        let mut internal = Internal::default();
        let nvars = (max_var + 1) as usize;
        internal.max_var = max_var;
        let vals = vec![0i8; 2 * nvars].into_boxed_slice();
        internal.vals = unsafe { (Box::into_raw(vals) as *mut i8).offset(nvars as isize) };
        internal.vtab = vec![Var::default(); nvars];
        internal.phases.best = vec![0i8; nvars];
        internal.phases.forced = vec![0i8; nvars];
        internal.phases.prev = vec![0i8; nvars];
        internal.phases.saved = vec![0i8; nvars];
        internal.phases.target = vec![0i8; nvars];
        internal.opts.quiet = 1;
        internal.opts.phase = 1;
        internal.opts.rephase = 1;
        internal.opts.stabilize = 1;
        internal.opts.stabilizeonly = 0;
        internal.opts.walk = 1;
        internal.opts.walknonstable = 1;
        internal.opts.warmup = 1;
        internal
    }

    /// Upstream schedule for `!stable && walk && walknonstable` is
    /// `flipping,(random,best,walk,flipping,best,walk)^omega`
    /// (legacy/src/rephase.cpp:340-344): count 0 flips the phases.
    /// Also pins legacy/src/rephase.cpp:372-375: after the schedule,
    /// `copy_phases(phases.target)` runs but `target_assigned` is
    /// not reset there.
    #[test]
    fn rephase_unstable_walk_count0_flips() {
        let mut internal = new_internal(3);
        internal.phases.saved = vec![0, 1, -1, 1];
        internal.target_assigned = 42;
        assert!(!internal.stable);

        internal.rephase();

        assert_eq!(internal.stats.rephased_flipped, 1);
        assert_eq!(internal.stats.rephased_original, 0);
        assert_eq!(internal.rephased, b'F' as i8);
        assert_eq!(internal.phases.saved, vec![0, -1, 1, -1]);
        assert_eq!(internal.phases.target, vec![0, -1, 1, -1]);
        assert_eq!(internal.target_assigned, 42);
    }

    /// Upstream schedule for `!stable && (!walk || !walknonstable)`
    /// (legacy/src/rephase.cpp:315-321): count 0 flips only when
    /// `stats.searches <= 1`, otherwise it picks the original phase.
    #[test]
    fn rephase_unstable_nowalk_count0_searches_gate() {
        let mut internal = new_internal(3);
        internal.opts.walk = 0;
        internal.phases.saved = vec![0, 1, -1, 1];

        internal.stats.searches = 1;
        internal.rephase();
        assert_eq!(internal.rephased, b'F' as i8);
        assert_eq!(internal.phases.saved, vec![0, -1, 1, -1]);

        internal.phases.saved = vec![0, 1, -1, 1];
        internal.lim.rephased[0] = 0;
        internal.rephased = 0;
        internal.stats.searches = 2;
        internal.rephase();
        assert_eq!(internal.rephased, b'O' as i8);
        assert_eq!(internal.stats.rephased_original, 1);
        assert_eq!(internal.phases.saved, vec![0, 1, 1, 1]);
    }

    /*--------------------------------------------------------------------*/
    // Breakthrough-instance regression tests for the two upstream-parity
    // bugs fixed above ('save_assigned_phases' in 'backtrack.rs' and
    // the count-0 'flipping' branch here).  The instances are the
    // planted-free random 4-SAT formulas `rand4 n=150 ratio=9.88`
    // (1482 clauses) from the breaker sweep, regenerated in-test
    // rather than read from any external file.  Upstream CaDiCaL
    // solves them SAT at 28011 (seed 715002, file
    // `rand4_n150_s2_b.cnf`) and 28012 (seed 715016, file
    // `rand4_n150_s116_b.cnf`) conflicts; before the fixes the Rust
    // port needed 66025 / 91027 conflicts on this tree.  The
    // conflict range below is deterministic (the solver is), unlike
    // any wall-clock bound (debug test builds vary widely), so only
    // result and conflicts are asserted.

    /// CPython `random.Random(seed)` compatibility: MT19937 seeded
    /// via `init_by_array` with the little-endian words of the
    /// absolute seed value (a single word for the seeds used here).
    struct PyRandom {
        mt: [u32; 624],
        mti: usize,
    }

    impl PyRandom {
        fn new(seed: u32) -> Self {
            let mut mt = [0u32; 624];
            mt[0] = 19650218;
            for i in 1..624 {
                mt[i] = 1812433253u32
                    .wrapping_mul(mt[i - 1] ^ (mt[i - 1] >> 30))
                    .wrapping_add(i as u32);
            }
            let key = [seed];
            let mut i = 1usize;
            let mut j = 0usize;
            for _ in 0..624usize.max(key.len()) {
                mt[i] = (mt[i]
                    ^ (mt[i - 1] ^ (mt[i - 1] >> 30)).wrapping_mul(1664525))
                    .wrapping_add(key[j])
                    .wrapping_add(j as u32);
                i += 1;
                j += 1;
                if i >= 624 {
                    mt[0] = mt[623];
                    i = 1;
                }
                if j >= key.len() {
                    j = 0;
                }
            }
            for _ in 0..623 {
                mt[i] = (mt[i]
                    ^ (mt[i - 1] ^ (mt[i - 1] >> 30)).wrapping_mul(1566083941))
                    .wrapping_sub(i as u32);
                i += 1;
                if i >= 624 {
                    mt[0] = mt[623];
                    i = 1;
                }
            }
            mt[0] = 0x8000_0000;
            PyRandom { mt, mti: 624 }
        }

        fn twist(&mut self) {
            const MATRIX_A: u32 = 0x9908_b0df;
            for i in 0..227 {
                let y = (self.mt[i] & 0x8000_0000) | (self.mt[i + 1] & 0x7fff_ffff);
                self.mt[i] = self.mt[i + 397] ^ (y >> 1) ^ if y & 1 != 0 { MATRIX_A } else { 0 };
            }
            for i in 227..623 {
                let y = (self.mt[i] & 0x8000_0000) | (self.mt[i + 1] & 0x7fff_ffff);
                self.mt[i] = self.mt[i - 227] ^ (y >> 1) ^ if y & 1 != 0 { MATRIX_A } else { 0 };
            }
            let y = (self.mt[623] & 0x8000_0000) | (self.mt[0] & 0x7fff_ffff);
            self.mt[623] = self.mt[396] ^ (y >> 1) ^ if y & 1 != 0 { MATRIX_A } else { 0 };
            self.mti = 0;
        }

        fn genrand_uint32(&mut self) -> u32 {
            if self.mti >= 624 {
                self.twist();
            }
            let mut y = self.mt[self.mti];
            self.mti += 1;
            y ^= y >> 11;
            y ^= (y << 7) & 0x9d2c_5680;
            y ^= (y << 15) & 0xefc6_0000;
            y ^= y >> 18;
            y
        }

        fn getrandbits(&mut self, k: u32) -> u32 {
            assert!((1..=32).contains(&k));
            self.genrand_uint32() >> (32 - k)
        }

        /// CPython `_randbelow_with_getrandbits`.
        fn randbelow(&mut self, n: u32) -> u32 {
            let k = 32 - n.leading_zeros();
            loop {
                let r = self.getrandbits(k);
                if r < n {
                    return r;
                }
            }
        }

        /// CPython `choice((-1, 1))`.
        fn choice_sign(&mut self) -> i32 {
            if self.randbelow(2) == 0 { -1 } else { 1 }
        }
    }

    /// The unplanted `randk(n=150, k=4, ratio=9.88, seed)` branch of
    /// the breaker generator: per clause, `sample(range(1, 151), 4)`
    /// (CPython's set-based branch for n=150 > setsize=21) followed
    /// by one `choice((-1, 1))` sign per sampled variable, in order.
    fn gen_rand4_n150(seed: u32) -> Vec<[i32; 4]> {
        let mut rng = PyRandom::new(seed);
        let mut clauses = Vec::with_capacity(1482);
        for _ in 0..1482 {
            let mut selected = [false; 150];
            let mut vars = [0i32; 4];
            for slot in vars.iter_mut() {
                let mut j = rng.randbelow(150) as usize;
                while selected[j] {
                    j = rng.randbelow(150) as usize;
                }
                selected[j] = true;
                *slot = j as i32 + 1;
            }
            let mut clause = [0i32; 4];
            for t in 0..4 {
                clause[t] = if rng.choice_sign() > 0 { vars[t] } else { -vars[t] };
            }
            clauses.push(clause);
        }
        clauses
    }

    fn solve_rand4_n150(seed: u32, first_clause: [i32; 4]) -> i64 {
        let clauses = gen_rand4_n150(seed);
        assert_eq!(clauses.len(), 1482);
        assert_eq!(clauses[0], first_clause);
        let mut solver = Solver::new();
        for clause in &clauses {
            solver.clause(clause);
        }
        assert_eq!(solver.solve(), 10);
        solver.get_statistic_value("conflicts")
    }

    #[test]
    fn rand4_n150_s2_upstream_conflicts() {
        let conflicts = solve_rand4_n150(715002, [-17, -45, -9, 105]);
        assert!(
            (27000..=29000).contains(&conflicts),
            "rand4_n150_s2 conflicts = {conflicts}, expected in [27000, 29000] (upstream: 28011)"
        );
    }

    #[test]
    fn rand4_n150_s116_upstream_conflicts() {
        let conflicts = solve_rand4_n150(715016, [-143, 8, 47, 60]);
        assert!(
            (27000..=29000).contains(&conflicts),
            "rand4_n150_s116 conflicts = {conflicts}, expected in [27000, 29000] (upstream: 28012)"
        );
    }
}
