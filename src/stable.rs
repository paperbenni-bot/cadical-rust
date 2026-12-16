// Ported from legacy/src/stable.cpp

#![forbid(unsafe_code)]

use crate::internal::Internal;

impl Internal {
    pub fn propagate_stable(&mut self) -> bool {
        self.propagate()
    }

    pub fn analyze_stable(&mut self) {
        self.analyze();
    }

    pub fn decide_stable(&mut self) -> i32 {
        self.decide()
    }
}
