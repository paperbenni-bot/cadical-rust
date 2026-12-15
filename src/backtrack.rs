// Ported from legacy/src/backtrack.cpp

use crate::internal::Internal;
use crate::level::Level;

impl Internal {
    // The global assignment stack can only be (partially) reset through
    // 'backtrack' which is the only function using 'unassign' (inlined and
    // thus local to this file).  It turns out that 'unassign' does not need a
    // specialization for 'probe' nor 'vivify' and thus it is shared.

    fn unassign(&mut self, lit: i32) {
        assert!(self.val(lit) > 0);
        self.set_val(lit, 0);

        let idx = self.vidx(lit);
        crate::LOG!("unassign {} @ {}", lit, self.var(lit).level);
        self.num_assigned -= 1;

        // A declared-but-not-yet-activated variable (queued in
        // 'imports', assigned e.g. as a unit before activation) is
        // not in the score heap or the decision queue yet, so there
        // is nothing to reinsert here (as upstream).
        if self.flags(idx).declared() {
            return;
        }

        // In the standard EVSIDS variable decision heuristic of MiniSAT, we need
        // to push variables which become unassigned back to the heap.
        //
        if !self.scores.contains(idx as u32) {
            self.scores.push_back(idx as u32);
        }

        // For VMTF we need to update the 'queue.unassigned' pointer in case this
        // variable sits after the variable to which 'queue.unassigned' currently
        // points.  See our SAT'15 paper for more details on this aspect.
        //
        if self.queue.bumped < self.btab[idx as usize] {
            self.update_queue_unassigned(idx);
        }
    }

    // ------------------------------------------------------------------

    // Update the current target maximum assignment and also the very best
    // assignment.  Whether a trail produces a conflict is determined during
    // propagation.  Thus that all functions in the 'search' loop after
    // propagation can assume that 'no_conflict_until' is valid.  If a conflict
    // is found then the trail before the last decision is used (see the end of
    // 'propagate').  During backtracking we can then save this largest
    // propagation conflict free assignment.  It is saved as both 'target'
    // assignment for picking decisions in 'stable' mode and if it is the
    // largest ever such assignment also as 'best' assignment. This 'best'
    // assignment can then be used in future stable decisions after the next
    // 'rephase_best' overwrites saved phases with it.

    pub fn update_target_and_best(&mut self) {
        if self.opts.rephase == 2 && !self.stable {
            return;
        }

        let reset = self.rephased != 0 && self.stats.conflicts > self.last.rephase.conflicts;

        if reset {
            self.target_assigned = 0;
            if self.rephased == b'B' as i8 {
                self.best_assigned = 0; // update it again
            }
        }

        // Upstream (legacy/src/backtrack.cpp:62-71) saves the phases of
        // the assigned trail literals below the current level via
        // 'save_assigned_phases' (legacy/src/phases.cpp:14-23), not the
        // 'saved' phases via 'copy_phases'.
        if self.no_conflict_until > self.target_assigned {
            let mut target = std::mem::take(&mut self.phases.target);
            self.save_assigned_phases(&mut target);
            self.phases.target = target;
            self.target_assigned = self.no_conflict_until;
            crate::LOG!("new target trail level {}", self.target_assigned);
        }

        if self.no_conflict_until > self.best_assigned {
            let mut best = std::mem::take(&mut self.phases.best);
            self.save_assigned_phases(&mut best);
            self.phases.best = best;
            self.best_assigned = self.no_conflict_until;
            crate::LOG!("new best trail level {}", self.best_assigned);
        }

        if reset {
            let typ = self.rephased as u8 as char;
            self.report(typ, 0);
            self.rephased = 0;
        }
    }

    // ------------------------------------------------------------------

    // Backtrack to the given level (by default 0), updating the target and
    // best levels if required.  Also handles out-of-order literals correctly
    // by reassigning them (but you have to repropagate afterwards).  For
    // inprocessing use 'backtrack_without_updating_phases' instead.
    pub fn backtrack(&mut self, new_level: i32) {
        assert!(new_level <= self.level);
        if new_level == self.level {
            return;
        }

        self.update_target_and_best();
        self.backtrack_without_updating_phases(new_level);
    }

    // Backtrack to the given level (by default 0) without updating the
    // target and best levels.  Also handles out-of-order literals correctly
    // by reassigning them (but you have to repropagate afterwards) if you
    // did out-of-order assignment.  Use 'backtrack' to also save the phases;
    // this one is mostly for inprocessing.
    pub fn backtrack_without_updating_phases(&mut self, new_level: i32) {
        assert!(new_level <= self.level);
        if new_level == self.level {
            return;
        }

        self.stats.backtracked += 1;

        assert_eq!(self.num_assigned, self.trail.len());

        let assigned = self.control[(new_level + 1) as usize].trail as usize;

        crate::LOG!(
            "backtracking to decision level {} with decision {} and trail {}",
            new_level,
            self.control[new_level as usize].decision,
            assigned
        );

        let end_of_trail = self.trail.len();
        let mut i = assigned;
        let mut j = i;

        let mut reassigned: i32 = 0;

        if self.external_prop
            && !self.external_prop_is_lazy
            && !self.private_steps
            && self.notified > assigned
        {
            crate::LOG!(
                "external propagator is notified about some unassignments (trail: {}, notified: {}).",
                self.trail.len(),
                self.notified
            );
            self.notified = assigned;
        }

        while i < end_of_trail {
            let lit = self.trail[i];
            i += 1;
            let lit_level = self.var(lit).level;
            if lit_level > new_level {
                self.unassign(lit);
            } else {
                // This is the essence of the SAT'18 paper on chronological
                // backtracking.  It is possible to just keep out-of-order assigned
                // literals on the trail without breaking the solver (after some
                // modifications to 'analyze' - see 'opts.chrono' guarded code there).
                // assert ((in_mode (BACKBONE)) || opts.chrono || external_prop ||
                //       did_external_prop);
                if lit_level == 0 {
                    crate::LOG!("reassign {} @ 0 unit clause {}", lit, lit);
                    assert!(!self.lrat || self.unit_id(lit) != 0);
                } else {
                    crate::LOG!(
                        self.var(lit).reason as *mut crate::clause::Clause,
                        "reassign {} @ {}",
                        lit,
                        lit_level
                    );
                }
                self.trail[j] = lit;
                self.var_mut(lit).trail = j as i32;
                j += 1;
                reassigned += 1;
            }
        }
        self.trail.resize(j, 0);

        // The number of unassigned literals is only used for logging (as in
        // the C++ version where the counter is guarded by 'LOGGING').
        crate::LOG!(
            "unassigned {} literals {:.0}%",
            end_of_trail - j,
            crate::util::percent(
                (end_of_trail - j) as f64,
                (end_of_trail - j + reassigned as usize) as f64
            )
        );
        crate::LOG!(
            "reassigned {} literals {:.0}%",
            reassigned,
            crate::util::percent(
                reassigned as f64,
                (end_of_trail - j + reassigned as usize) as f64
            )
        );

        if self.propagated > assigned {
            self.propagated = assigned;
        }
        if self.propagated2 > assigned {
            self.propagated2 = assigned;
        }
        if self.no_conflict_until > assigned {
            self.no_conflict_until = assigned;
        }

        self.propergated = 0; // Always go back to root-level.

        assert!(self.notified <= assigned + reassigned as usize);

        self.control.resize((new_level + 1) as usize, Level::default());
        // Upstream post-3.1.0: 'earliest_changed_val' (pre-rename name here).
        if self.changed_val != 0 {
            assert!(self.opts.ilb != 0);
            if self.val(self.changed_val) == 0 {
                self.changed_val = 0;
            }
        }
        assert_eq!(self.num_assigned, self.trail.len());
        self.notify_backtrack(new_level as usize);
        if reassigned != 0 {
            self.notify_assignments();
        }
        self.level = new_level;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::var::Var;

    /// Minimal 'Internal' setup (as in the 'condition.rs' tests).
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
        internal.opts.rephase = 1;
        internal
    }

    fn assign(internal: &mut Internal, lit: i32, level: i32) {
        internal.set_val(lit, 1);
        internal.var_mut(lit).level = level;
        internal.trail.push(lit);
    }

    /// 'update_target_and_best' must save the assigned trail phases
    /// below the current level (upstream 'save_assigned_phases',
    /// legacy/src/backtrack.cpp:62-71 and legacy/src/phases.cpp:14-23),
    /// not copy the 'saved' phases for all variables.
    #[test]
    fn update_target_and_best_saves_assigned_phases() {
        let mut internal = new_internal(4);
        internal.phases.saved = vec![0, -1, 1, -1, 1];
        assign(&mut internal, 1, 0);
        assign(&mut internal, -2, 1);
        assign(&mut internal, 3, 2);
        internal.level = 2;
        internal.no_conflict_until = 2;

        internal.update_target_and_best();
        assert_eq!(internal.phases.target, vec![0, 1, -1, 0, 0]);
        assert_eq!(internal.phases.best, vec![0, 1, -1, 0, 0]);
        assert_eq!(internal.target_assigned, 2);
        assert_eq!(internal.best_assigned, 2);

        // A later call whose conflict-free trail prefix is not longer
        // must not overwrite the saved target/best phases.
        internal.set_val(1, -1);
        internal.no_conflict_until = 1;
        internal.update_target_and_best();
        assert_eq!(internal.phases.target, vec![0, 1, -1, 0, 0]);
        assert_eq!(internal.phases.best, vec![0, 1, -1, 0, 0]);
    }
}
