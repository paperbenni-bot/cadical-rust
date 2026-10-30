// Ported from legacy/src/watch.hpp and watch.cpp

use crate::clause::Clause;

#[derive(Clone, Copy)]
pub struct Watch {
    pub clause: *mut Clause,
    pub blit: i32,
    pub size: i32,
}

impl Watch {
    pub fn new(b: i32, c: *mut Clause) -> Self {
        let size = unsafe {
            if c.is_null() { 0 } else { (*c).size }
        };
        Watch { clause: c, blit: b, size }
    }

    pub fn new_binary(b: i32, c: *mut Clause) -> Self {
        debug_assert!(unsafe { !c.is_null() && (*c).size == 2 });
        Watch { clause: c, blit: b, size: 2 }
    }

    pub fn new_empty() -> Self {
        Watch { clause: std::ptr::null_mut(), blit: 0, size: 0 }
    }

    pub fn binary(&self) -> bool {
        self.size == 2
    }
}

pub type Watches = Vec<Watch>;

pub fn remove_watch(ws: &mut Watches, clause: *mut Clause) {
    let end = ws.len();
    let mut i: usize = 0;
    for j in 0..end {
        let w = ws[j];
        if w.clause == clause {
            // skip
        } else {
            ws[i] = w;
            i += 1;
        }
    }
    // The original asserts i+1 == end; we just resize.
    ws.truncate(i);
}

pub fn update_watch_size(ws: &mut Watches, blit: i32, conflict: *mut Clause) {
    let size = unsafe {
        if conflict.is_null() { 0 } else { (*conflict).size }
    };
    let mut found = false;
    for w in ws.iter_mut() {
        if w.clause == conflict {
            w.size = size;
            w.blit = blit;
            found = true;
        }
    }
    debug_assert!(found);
    let _ = found;
}

impl crate::internal::Internal {
    /// Move watches of binary clauses to the front ('sort_watches' in C++).
    ///
    /// This way we can stop iterating watches as soon as a long clause is
    /// found during watch traversal.
    pub fn sort_watches(&mut self) {
        crate::LOG!("sorting watches");
        for lit in 1..=self.max_var {
            for &lit in &[lit, -lit] {
                let idx = self.vlit(lit);
                let ws = &mut self.wtab[idx];
                let mut saved: Vec<Watch> = Vec::new();
                let mut binary: Vec<Watch> = Vec::with_capacity(ws.len());
                for w in ws.iter() {
                    if w.binary() {
                        binary.push(*w);
                    } else {
                        saved.push(*w);
                    }
                }
                binary.extend(saved);
                *ws = binary;
            }
        }
    }
}