// Ported from legacy/src/backward.cpp and backward.hpp

use crate::clause::Clause;
use crate::internal::Internal;

pub struct Eliminator {
    pub internal: usize,
    pub backward: Vec<*mut Clause>,
}

impl Eliminator {
    pub fn new(internal: usize) -> Self {
        Eliminator {
            internal,
            backward: Vec::new(),
        }
    }

    pub fn enqueue(&mut self, c: *mut Clause) {
        if c.is_null() {
            return;
        }
        unsafe {
            if (*c).enqueued {
                return;
            }
            (*c).enqueued = true;
        }
        self.backward.push(c);
    }

    pub fn dequeue(&mut self) -> *mut Clause {
        if self.backward.is_empty() {
            return std::ptr::null_mut();
        }
        let res = self.backward.remove(0);
        if !res.is_null() {
            unsafe {
                (*res).enqueued = false;
            }
        }
        res
    }
}

impl Drop for Eliminator {
    fn drop(&mut self) {
        while !self.backward.is_empty() {
            self.dequeue();
        }
    }
}

impl Internal {
    pub fn elim_backward_clause(&mut self, _eliminator: &mut Eliminator, _c: *mut Clause) {
        unimplemented!()
    }

    pub fn elim_backward_clauses(&mut self, _eliminator: &mut Eliminator) {
        unimplemented!()
    }
}
