// Ported from legacy/src/block.cpp and legacy/src/block.hpp

use crate::clause::Clause;
use crate::internal::Internal;

pub struct Blocker {
    pub candidates: Vec<*mut Clause>,
    pub reschedule: Vec<*mut Clause>,
    pub schedule: Vec<i32>,
}

impl Blocker {
    pub fn new() -> Self {
        Blocker {
            candidates: Vec::new(),
            reschedule: Vec::new(),
            schedule: Vec::new(),
        }
    }

    pub fn erase(&mut self) {
        self.candidates.clear();
        self.reschedule.clear();
        self.schedule.clear();
    }

    pub fn push_back(&mut self, lit: i32) {
        self.schedule.push(lit);
    }

    pub fn front(&self) -> i32 {
        self.schedule[0]
    }

    pub fn pop_front(&mut self) -> i32 {
        self.schedule.remove(0)
    }

    pub fn is_empty(&self) -> bool {
        self.schedule.is_empty()
    }

    pub fn contains(&self, _lit: i32) -> bool {
        false
    }

    pub fn update(&mut self, _lit: i32) {}
}

impl Internal {
    pub fn is_blocked_clause(&mut self, _c: *mut Clause, _lit: i32) -> bool {
        unimplemented!()
    }

    pub fn block_schedule(&mut self, _blocker: &mut Blocker) {
        unimplemented!()
    }

    pub fn block_pure_literal(&mut self, _blocker: &mut Blocker, _lit: i32) {
        unimplemented!()
    }

    pub fn block_literal_with_one_negative_occ(&mut self, _blocker: &mut Blocker, _lit: i32) {
        unimplemented!()
    }

    pub fn block_candidates(&mut self, _blocker: &mut Blocker, _lit: i32) -> usize {
        unimplemented!()
    }

    pub fn block_impossible(&mut self, _blocker: &mut Blocker, _lit: i32) -> *mut Clause {
        unimplemented!()
    }

    pub fn block_literal_with_at_least_two_negative_occs(&mut self, _blocker: &mut Blocker, _lit: i32) {
        unimplemented!()
    }

    pub fn block_reschedule_clause(&mut self, _blocker: &mut Blocker, _lit: i32, _c: *mut Clause) {
        unimplemented!()
    }

    pub fn block_reschedule(&mut self, _blocker: &mut Blocker, _lit: i32) {
        unimplemented!()
    }

    pub fn block_literal(&mut self, _blocker: &mut Blocker, _lit: i32) {
        unimplemented!()
    }

    pub fn block(&mut self) -> bool {
        unimplemented!()
    }
}
