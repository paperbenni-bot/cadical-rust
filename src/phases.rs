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
}
