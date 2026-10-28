// Ported from legacy/src/cadical.hpp and legacy/src/solver.cpp

use crate::internal::Internal;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(i32)]
pub enum State {
    Initializing = 1,
    Configuring = 2,
    Steady = 4,
    Adding = 8,
    Solving = 16,
    Satisfied = 32,
    Unsatisfied = 64,
    Deleting = 128,
    Inconclusive = 256,
}

impl State {
    pub const READY: i32 = State::Configuring as i32
        | State::Steady as i32
        | State::Satisfied as i32
        | State::Unsatisfied as i32
        | State::Inconclusive as i32;
    pub const VALID: i32 = Self::READY | State::Adding as i32;
    pub const INVALID: i32 = State::Initializing as i32 | State::Deleting as i32;
}

pub struct External;

pub struct Solver {
    pub internal: *mut Internal,
    pub external: usize,
    pub state: State,
    pub adding_clause: bool,
    pub adding_constraint: bool,
}

impl Default for Solver {
    fn default() -> Self {
        Self::new()
    }
}

impl Solver {
    pub fn new() -> Self {
        let internal = Box::into_raw(Box::new(Internal::default()));
        Self {
            internal,
            external: 0,
            state: State::Configuring,
            adding_clause: false,
            adding_constraint: false,
        }
    }

    pub fn signature() -> &'static str {
        "cadical"
    }

    pub fn version() -> &'static str {
        "3.0.1"
    }

    pub fn add(&mut self, _lit: i32) {
        unimplemented!()
    }

    pub fn inconsistent(&self) -> bool {
        unimplemented!()
    }

    pub fn assume(&mut self, _lit: i32) {
        unimplemented!()
    }

    pub fn solve(&mut self) -> i32 {
        unimplemented!()
    }

    pub fn val(&self, _lit: i32, _use_default: bool) -> i32 {
        unimplemented!()
    }

    pub fn flip(&mut self, _lit: i32) -> bool {
        unimplemented!()
    }

    pub fn flippable(&self, _lit: i32) -> bool {
        unimplemented!()
    }

    pub fn failed(&self, _lit: i32) -> bool {
        unimplemented!()
    }

    pub fn state(&self) -> State {
        self.state
    }

    pub fn status(&self) -> i32 {
        if self.state == State::Satisfied {
            10
        } else if self.state == State::Unsatisfied {
            20
        } else {
            0
        }
    }

    pub fn vars(&mut self) -> i32 {
        unimplemented!()
    }

    pub fn resize(&mut self, _min_max_var: i32) {
        unimplemented!()
    }

    pub fn declare_more_variables(&mut self, _n: i32) -> i32 {
        unimplemented!()
    }

    pub fn declare_one_more_variable(&mut self) -> i32 {
        unimplemented!()
    }

    pub fn is_valid_option(_name: &str) -> bool {
        unimplemented!()
    }

    pub fn get(&self, _name: &str) -> i32 {
        unimplemented!()
    }

    pub fn set(&mut self, _name: &str, _val: i32) -> bool {
        unimplemented!()
    }

    pub fn set_long_option(&mut self, _arg: &str) -> bool {
        unimplemented!()
    }

    pub fn is_valid_configuration(_name: &str) -> bool {
        unimplemented!()
    }

    pub fn configure(&mut self, _name: &str) -> bool {
        unimplemented!()
    }

    pub fn optimize(&mut self, _val: i32) {
        unimplemented!()
    }

    pub fn limit(&mut self, _name: &str, _val: i32) -> bool {
        unimplemented!()
    }

    pub fn is_valid_limit(_name: &str) -> bool {
        unimplemented!()
    }

    pub fn simplify(&mut self, _rounds: i32) -> i32 {
        unimplemented!()
    }

    pub fn terminate(&mut self) {
        unimplemented!()
    }

    pub fn propagate(&mut self) -> i32 {
        unimplemented!()
    }

    pub fn lookahead(&mut self) -> i32 {
        unimplemented!()
    }

    pub fn constrain(&mut self, _lit: i32) {
        unimplemented!()
    }

    pub fn constraint_failed(&self) -> bool {
        unimplemented!()
    }

    pub fn reset_assumptions(&mut self) {
        unimplemented!()
    }

    pub fn reset_constraint(&mut self) {
        unimplemented!()
    }

    pub fn active(&self) -> i32 {
        unimplemented!()
    }

    pub fn redundant(&self) -> i64 {
        unimplemented!()
    }

    pub fn irredundant(&self) -> i64 {
        unimplemented!()
    }

    pub fn frozen(&self, _lit: i32) -> bool {
        unimplemented!()
    }

    pub fn freeze(&mut self, _lit: i32) {
        unimplemented!()
    }

    pub fn melt(&mut self, _lit: i32) {
        unimplemented!()
    }

    pub fn fixed(&self, _lit: i32) -> i32 {
        unimplemented!()
    }

    pub fn phase(&mut self, _lit: i32) {
        unimplemented!()
    }

    pub fn unphase(&mut self, _lit: i32) {
        unimplemented!()
    }

    pub fn copy(&self, _other: &mut Solver) {
        unimplemented!()
    }

    pub fn usage() {
        unimplemented!()
    }

    pub fn configurations() {
        unimplemented!()
    }

    pub fn statistics(&mut self) {
        unimplemented!()
    }

    pub fn resources(&mut self) {
        unimplemented!()
    }

    pub fn options(&mut self) {
        unimplemented!()
    }

    pub fn conclude(&mut self) {
        unimplemented!()
    }

    pub fn prefix(&mut self, _p: &str) {
        unimplemented!()
    }

    pub fn transition_to_steady_state(&mut self) {
        unimplemented!()
    }
}

impl Drop for Solver {
    fn drop(&mut self) {
        if !self.internal.is_null() {
            unsafe {
                drop(Box::from_raw(self.internal));
            }
            self.internal = std::ptr::null_mut();
        }
    }
}
