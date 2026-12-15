// Ported from legacy/src/restart.cpp (and 'score_smaller' from
// legacy/src/internal.hpp, needed by 'reuse_trail').

use crate::internal::Internal;

impl Internal {
    // The 'score_smaller' functor from 'internal.hpp' (used by 'reuse_trail'
    // and the scores heap).  Kept as a local helper to avoid clashing with the
    // variant in 'analyze.rs'; note the C++ tie-break of equal scores prefers
    // larger variable indices.
    fn score_smaller_internal(&self, a: i32, b: i32) -> bool {
        // Avoid computing twice 'abs' as in the C++ 'operator () (unsigned)'.
        assert!(1 <= a);
        assert!(a <= self.max_var);
        assert!(1 <= b);
        assert!(b <= self.max_var);
        let s = self.stab[a as usize];
        let t = self.stab[b as usize];
        if s < t {
            return true;
        }
        if s > t {
            return false;
        }
        a > b
    }

    // As observed by Chanseok Oh and implemented in MapleSAT solvers too,
    // various mostly satisfiable instances benefit from long quiet phases
    // with less or almost no restarts.  We implement this idea by prohibiting
    // the Glucose style restart scheme in a geometric fashion, which is very
    // similar to how originally restarts were scheduled in MiniSAT and earlier
    // solvers.  We start with say 1e3 = 1000 (opts.stabilizeinit) conflicts of
    // Glucose restarts.  Then in a "stabilizing" phase we disable these
    // until 1e4 = 2000 conflicts (if 'opts.stabilizefactor' is '200' percent)
    // have passed. After that we switch back to regular Glucose style restarts
    // until again 2 times more conflicts than the previous limit are reached.
    // Actually, in the latest version we still restarts during stabilization
    // but only in a reluctant doubling scheme with a rather high interval.

    pub fn stabilizing(&mut self) -> bool {
        if self.opts.stabilize == 0 {
            return false;
        }
        if self.stable && self.opts.stabilizeonly != 0 {
            return true;
        }
        let stable = self.stable as usize;
        if self.inc.stabilize == 0 {
            assert!(!self.stable);
            if self.stats.conflicts <= self.lim.stabilize {
                return false;
            }
        } else if self.stats.ticks.search[stable] <= self.lim.stabilize {
            return self.stable;
        }
        self.report(if self.stable { ']' } else { '}' }, 0);
        // STOP (stable) / STOP (unstable): time profiling is not ported yet.

        assert!(self.last.stabilize.ticks >= 0);
        assert!(
            self.last.stabilize.conflicts >= 0
                && self.last.stabilize.conflicts <= self.stats.conflicts
        );

        // Upstream post-3.1.0: 'stats.ticks_search_stable/unstable' (here the
        // pre-rename 'stats.ticks.search[stable]').
        let delta_ticks = self.stats.ticks.search[stable] - self.last.stabilize.ticks;
        assert!(delta_ticks >= 0);

        crate::PHASE!(
            "stabilizing",
            self.stats.stabphases,
            "reached {} stabilization limit {} after {} conflicts and {} ticks at {} conflicts and {} ticks",
            if self.stable { "stable" } else { "unstable" },
            self.lim.stabilize,
            self.stats.conflicts - self.last.stabilize.conflicts,
            delta_ticks,
            self.stats.conflicts,
            self.stats.ticks.search[stable]
        );

        if self.inc.stabilize == 0 {
            self.inc.stabilize = delta_ticks;
        }
        if self.inc.stabilize == 0 {
            // rare occurrence in incremental calls requiring no ticks
            self.inc.stabilize = 1;
        }

        let stabphases = self.stats.stabphases + 1;
        let next_delta_ticks = self
            .inc
            .stabilize
            .saturating_mul(stabphases.saturating_mul(stabphases));

        let next_stable = (!self.stable) as usize;
        let next_ticks = self.stats.ticks.search[next_stable];
        let mut next_delta_ticks = next_delta_ticks;
        if next_delta_ticks < 1 {
            next_delta_ticks = 1;
        }
        self.lim.stabilize = next_ticks.saturating_add(next_delta_ticks);
        self.last.stabilize.ticks = next_ticks;
        crate::PHASE!(
            "stabilizing",
            self.stats.stabphases,
            "next {} stabilization limit {} at ticks interval {}",
            if self.stable { "unstable" } else { "stable" },
            self.lim.stabilize,
            next_delta_ticks
        );

        self.stable = !self.stable; // Switch!!!!!

        if self.stable {
            // TODO(post-3.1.0): upstream splits this into
            // 'stable_phases_current' (reset per solve, used for the
            // quadratic growth above) and 'stable_phases_total' (used for
            // the PHASE numbering).  Blocked on the split fields in
            // 'stats.rs'/'internal.rs'; the single pre-rename field conflates
            // the two here.
            self.stats.stabphases += 1;
        }

        self.swap_averages();
        self.report(if self.stable { '[' } else { '{' }, 0);
        // START (stable) / START (unstable): time profiling is not ported yet.

        self.stable
    }

    // Restarts are scheduled by a variant of the Glucose scheme as presented
    // in our POS'15 paper using exponential moving averages.  There is a slow
    // moving average of the average recent glucose level of learned clauses
    // as well as a fast moving average of those glues.  If the end of a base
    // restart conflict interval has passed and the fast moving average is
    // above a certain margin over the slow moving average then we restart.

    pub fn restarting(&mut self) -> bool {
        if self.opts.restart == 0 {
            return false;
        }
        if (self.level as usize) < self.assumptions.len() + 2 {
            return false;
        }
        if self.stabilizing() && self.opts.reluctant != 0 {
            return self.reluctant.triggered();
        }
        if self.stats.conflicts <= self.lim.restart {
            return false;
        }
        let f = *self.averages.current.glue.fast;
        let p = if self.stable {
            self.opts.restartmarginstable
        } else {
            self.opts.restartmarginfocused
        };
        let m = (100.0 + p as f64) / 100.0;
        let s = *self.averages.current.glue.slow;
        let l = m * s;

        crate::VERBOSE!(
            3,
            "restart glue limit {} = {:.2} * {} (slow glue) {} {} (fast glue)",
            l,
            m,
            s,
            if l > f {
                '>'
            } else if l < f {
                '<'
            } else {
                '='
            },
            f
        );

        l <= f
    }

    // This is Marijn's reuse trail idea.  Instead of always backtracking to
    // the top we figure out which decisions will be made again anyhow and
    // only backtrack to the level of the last such decision or to the top if
    // no such decision exists top (in which case we do not reuse any level).

    pub fn reuse_trail(&mut self) -> i32 {
        let trivial_decisions = self.assumptions.len() as i32
            // Plus 1 if the constraint is satisfied via implications of
            // assumptions and a pseudo-decision level was introduced.
            + (self.control[self.assumptions.len() + 1].decision == 0) as i32;
        if self.opts.restartreusetrail == 0 {
            return trivial_decisions;
        }
        let next_decision = self.next_decision_variable();
        assert!(1 <= next_decision);
        let mut res = trivial_decisions;
        if self.use_scores() {
            while res < self.level {
                let decision = self.control[(res + 1) as usize].decision;
                if decision != 0 && self.score_smaller_internal(decision.abs(), next_decision) {
                    break;
                }
                res += 1;
            }
        } else {
            let limit = self.bumped(next_decision);
            while res < self.level {
                let decision = self.control[(res + 1) as usize].decision;
                if decision != 0 && self.bumped(decision) < limit {
                    break;
                }
                res += 1;
            }
        }
        let reused = (res - trivial_decisions) as i64;
        if reused > 0 {
            self.stats.reused += 1;
            self.stats.reusedlevels += reused;
            if self.stable {
                self.stats.reusedstable += 1;
            }
        }
        res
    }

    pub fn restart(&mut self) {
        // START (restart): time profiling is not ported yet.
        self.stats.restarts += 1;
        self.stats.restartlevels += self.level as i64;
        if self.stable {
            self.stats.restartstable += 1;
        }
        crate::LOG!("restart {}", self.stats.restarts);
        let target = self.reuse_trail();
        self.backtrack(target);

        self.lim.restart = self.stats.conflicts + self.opts.restartint as i64;
        crate::LOG!("new restart limit at {} conflicts", self.lim.restart);

        self.report('R', 2);
        // STOP (restart): time profiling is not ported yet.
    }
}
