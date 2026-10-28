// Ported from legacy/src/occs.hpp and legacy/src/occs.cpp

use crate::clause::Clause;
use crate::internal::Internal;

pub type Occs = Vec<*mut Clause>;

pub fn shrink_occs(os: &mut Occs) {
    if os.capacity() > os.len() {
        os.shrink_to_fit();
    }
}

pub fn erase_occs(os: &mut Occs) {
    if os.capacity() > 0 {
        *os = Vec::new();
    }
}

pub fn remove_occs(os: &mut Occs, c: *mut Clause) {
    let mut i = 0usize;
    for j in 0..os.len() {
        let d = os[j];
        os[i] = d;
        if c != d {
            i += 1;
        }
    }
    os.truncate(i);
}

impl Internal {
    pub fn init_occs(&mut self) {
        unimplemented!()
    }

    pub fn reset_occs(&mut self) {
        unimplemented!()
    }

    pub fn clear_occs(&mut self) {
        unimplemented!()
    }

    pub fn init_noccs(&mut self) {
        unimplemented!()
    }

    pub fn clear_noccs(&mut self) {
        unimplemented!()
    }

    pub fn reset_noccs(&mut self) {
        unimplemented!()
    }
}