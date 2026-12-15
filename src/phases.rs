// Ported from legacy/src/phases.hpp and phases.cpp

#[derive(Clone, Default)]
pub struct Phases {
    pub best: Vec<i8>,
    pub forced: Vec<i8>,
    pub prev: Vec<i8>,
    pub saved: Vec<i8>,
    pub target: Vec<i8>,
}

use crate::internal::Internal;

impl Internal {
    /// Copy the 'saved' phases over the destination phases
    /// ('copy_phases' in C++).  Note that only non-zero saved phases are
    /// copied, i.e., entries with zero saved phase are not reset in the
    /// destination.  ('START'/'STOP' copy profiling is not ported.)
    pub fn copy_phases(&mut self, dst: &mut Vec<i8>) {
        for i in 1..=self.max_var {
            let tmp = self.phases.saved[i as usize];
            if tmp != 0 {
                dst[i as usize] = tmp;
            }
        }
    }

    /// Save the phases of the currently assigned literals to 'dst'
    /// ('save_assigned_phases' in C++, legacy/src/phases.cpp:14-23).
    /// Only trail literals assigned at a level below the current
    /// decision level are saved, as
    /// `dst[vidx(lit)] = vals[vidx(lit)]` (the value of the positive
    /// literal, i.e. the variable's assignment sign -- not
    /// `val(lit)`, which is +1 for every trail literal).  Upstream
    /// comment: "discussion with Armin and Florian to only save value
    /// excluding the ones that lead to the conflict to avoid the order
    /// of propagation to lead to different conflicts."
    /// ('START'/'STOP' copy profiling is not ported, as above.)
    pub fn save_assigned_phases(&mut self, dst: &mut Vec<i8>) {
        for &lit in &self.trail {
            if self.var(lit).level < self.level {
                let idx = self.vidx(lit);
                dst[idx as usize] = self.val(idx);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::var::Var;

    /// Minimal 'Internal' setup (as in the 'condition.rs' tests):
    /// identity-sized value/phase tables for 'max_var' variables.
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
        internal
    }

    fn assign(internal: &mut Internal, lit: i32, level: i32) {
        internal.set_val(lit, 1);
        internal.var_mut(lit).level = level;
        internal.trail.push(lit);
    }

    /// Regression test for the upstream 'save_assigned_phases'
    /// (legacy/src/phases.cpp:14-23), previously missing here: the
    /// destination receives the assignment signs of trail literals
    /// below the current level -- not the 'saved' phases (which
    /// 'copy_phases' copies for all variables), and not literals
    /// assigned at the current level.
    #[test]
    fn save_assigned_phases_only_below_current_level() {
        let mut internal = new_internal(4);
        // 'saved' phases deliberately opposite to the assignments
        // below, so copying them would be caught.
        internal.phases.saved = vec![0, -1, 1, -1, 1];
        assign(&mut internal, 1, 0);
        assign(&mut internal, -2, 1);
        assign(&mut internal, 3, 2);
        internal.level = 2;

        let mut dst = vec![0i8, 7, 7, 7, 7];
        internal.save_assigned_phases(&mut dst);
        // Vars 1 (@0) and 2 (@1, assigned false) are below level 2 and
        // saved as their variable signs (+1 / -1); var 3 (@2, current
        // level) and unassigned var 4 keep the sentinel.
        assert_eq!(dst, vec![0, 1, -1, 7, 7]);

        // Contrast: 'copy_phases' (used by upstream walk/rephase, not
        // by 'update_target_and_best') copies 'saved' for every var.
        let mut copied = vec![0i8; 5];
        internal.copy_phases(&mut copied);
        assert_eq!(copied, vec![0, -1, 1, -1, 1]);
    }
}
