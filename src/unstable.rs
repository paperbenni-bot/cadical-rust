// Ported from legacy/src/unstable.cpp

#![forbid(unsafe_code)]

use crate::internal::Internal;

impl Internal {
    pub fn propagate_unstable(&mut self) -> bool {
        self.propagate()
    }

    pub fn analyze_unstable(&mut self) {
        self.analyze()
    }

    pub fn decide_unstable(&mut self) -> i32 {
        self.decide()
    }
}
