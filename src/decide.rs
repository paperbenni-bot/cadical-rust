// Ported from legacy/src/decide.cpp and legacy/src/decide.hpp

use crate::internal::Internal;
use crate::level::Level;

impl Internal {
    pub fn better_decision(&mut self, _lit: i32, _other: i32) -> bool {
        unimplemented!()
    }

    pub fn decide(&mut self) -> i32 {
        unimplemented!()
    }

    pub fn decide_phase(&mut self, _idx: i32, _target: bool) -> i32 {
        unimplemented!()
    }

    pub fn likely_phase(&mut self, _idx: i32) -> i32 {
        unimplemented!()
    }

    // adds new level to control and trail
    pub fn new_trail_level(&mut self, lit: i32) {
        self.level += 1;
        self.control.push(Level::new(lit, self.trail.len() as i32));
    }

    pub fn next_decision_variable(&mut self) -> i32 {
        unimplemented!()
    }

    pub fn next_decision_variable_on_queue(&mut self) -> i32 {
        unimplemented!()
    }

    pub fn next_decision_variable_with_best_score(&mut self) -> i32 {
        unimplemented!()
    }

    pub fn next_random_decision(&mut self) -> i32 {
        unimplemented!()
    }

    pub fn satisfied(&mut self) -> bool {
        unimplemented!()
    }

    pub fn start_random_sequence(&mut self) {
        unimplemented!()
    }
}
