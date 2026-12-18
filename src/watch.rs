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

    #[inline(always)]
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
    /// Initialize the watch table ('init_watches' in C++).
    pub fn init_watches(&mut self) {
        debug_assert!(self.wtab.is_empty());
        // Upstream 'init_watches' sizes the watch table by the reserved
        // variable space 'vsize' (legacy/src/watch.cpp:7-10), not by the
        // currently used 'max_var': after preprocessing 'vsize' can be
        // much larger than 'max_var', and new variables imported later
        // are already covered by the reservation.  Sizing by 'max_var'
        // here left the watches of such later variables out of bounds.
        // The solver always maintains 'vsize > max_var'; minimal unit-test
        // setups do not, hence the fallback (which still covers every
        // literal of a variable up to 'max_var').
        let vsize = self.vsize.max(self.max_var as usize + 1);
        if self.wtab.len() < 2 * vsize {
            self.wtab.resize(2 * vsize, Vec::new());
        }
        crate::LOG!("initialized watcher tables");
    }

    /// Remove all watches from the watch table ('clear_watches' in C++).
    pub fn clear_watches(&mut self) {
        for idx in 1..=self.max_var {
            let i = 2 * idx as usize;
            if i + 1 >= self.wtab.len() {
                break;
            }
            self.wtab[i].clear();
            self.wtab[i + 1].clear();
        }
    }

    /// Reset the watch table ('reset_watches' in C++).
    pub fn reset_watches(&mut self) {
        debug_assert!(!self.wtab.is_empty());
        self.wtab.clear();
        crate::LOG!("reset watcher tables");
    }

    /// Connect binary watches for all non-garbage binary clauses
    /// ('connect_binary_watches' in C++).
    pub fn connect_binary_watches(&mut self) {
        // START (connect): time profiling is not ported yet.
        debug_assert!(self.watching());
        crate::LOG!("watching binary clauses");

        let clauses = self.clauses.clone();

        for &c in clauses.iter() {
            if unsafe { (*c).garbage() } || unsafe { (*c).size } > 2 {
                continue;
            }
            self.watch_clause(c);
        }
        // STOP (connect): time profiling is not ported yet.
    }

    /// Connect watches for all non-garbage clauses ('connect_watches' in C++).
    ///
    /// This can be quite costly since lots of memory is accessed in a rather
    /// random fashion, and thus we optionally profile it.
    pub fn connect_watches(&mut self, irredundant_only: bool) {
        // START (connect): time profiling is not ported yet.
        debug_assert!(self.watching());
        crate::LOG!(
            "watching all {}clauses",
            if irredundant_only { "irredundant " } else { "" }
        );

        let clauses = self.clauses.clone();

        // First connect binary clauses.
        //
        for &c in clauses.iter() {
            if irredundant_only && unsafe { (*c).redundant() } {
                continue;
            }
            if unsafe { (*c).garbage() } || unsafe { (*c).size } > 2 {
                continue;
            }
            self.watch_clause(c);
        }

        // Then connect non-binary clauses.
        //
        for &c in clauses.iter() {
            if irredundant_only && unsafe { (*c).redundant() } {
                continue;
            }
            if unsafe { (*c).garbage() } || unsafe { (*c).size } == 2 {
                continue;
            }
            self.watch_clause(c);
            if self.level == 0 {
                let lit0 = unsafe { (*c).lits()[0] };
                let lit1 = unsafe { (*c).lits()[1] };
                let tmp0 = self.val(lit0);
                let tmp1 = self.val(lit1);
                if tmp0 > 0 {
                    continue;
                }
                if tmp1 > 0 {
                    continue;
                }
                if tmp0 < 0 {
                    let pos0 = self.var(lit0).trail;
                    if (pos0 as usize) < self.propagated {
                        self.propagated = pos0 as usize;
                        crate::LOG!("literal {} resets propagated to {}", lit0, pos0);
                    }
                }
                if tmp1 < 0 {
                    let pos1 = self.var(lit1).trail;
                    if (pos1 as usize) < self.propagated {
                        self.propagated = pos1 as usize;
                        crate::LOG!("literal {} resets propagated to {}", lit1, pos1);
                    }
                }
            }
        }
        // STOP (connect): time profiling is not ported yet.
    }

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

#[cfg(test)]
mod tests {
    use super::*;

    /// Regression test for 'init_watches': the watch table has to cover
    /// the *reserved* variable space 'vsize' (legacy/src/watch.cpp:7-10),
    /// not just the currently used 'max_var'.  After preprocessing,
    /// 'max_var' can be much smaller than 'vsize'; sizing by 'max_var'
    /// left the watches of variables imported later out of bounds (the
    /// pushes went into unallocated slots and were lost when the table was
    /// rebuilt at the next search).
    #[test]
    fn init_watches_sizes_by_reserved_variables() {
        let mut internal = crate::internal::Internal::default();
        internal.max_var = 1;
        internal.vsize = 16;
        internal.init_watches();
        assert_eq!(internal.wtab.len(), 2 * 16);
    }

    /// Minimized API sequence from seed 357 of the differential fuzzer,
    /// which exposed the undersized watch table above: after
    /// 'simplify' only variable 1 (external 11, frozen) exists, then
    /// variables up to 5 are imported.  The binary clause (-10 -6) is
    /// watched on internal literal -5; the watch was lost, so the unit
    /// clause (6) did not propagate (-10) at the root and the solver
    /// returned a different (still valid) model: external 1 was false
    /// instead of true.
    #[test]
    fn watches_cover_variable_imported_after_preprocessing() {
        let mut solver = crate::solver::Solver::new();
        assert!(solver.set("quiet", 1));
        solver.freeze(-11);
        assert_eq!(solver.simplify(3), 0);
        solver.add(-1);
        solver.add(-10);
        solver.add(0);
        solver.constrain(5);
        solver.constrain(0);
        solver.add(-10);
        solver.add(-6);
        solver.add(0);
        solver.add(6);
        solver.add(0);
        assert_eq!(solver.solve(), 10);
        assert_eq!(solver.val(1, true), 1);
    }
}
