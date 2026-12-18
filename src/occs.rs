// Ported from legacy/src/occs.hpp and legacy/src/occs.cpp

use crate::clause::Clause;
use crate::internal::Internal;

pub type Occs = Vec<*mut Clause>;

pub fn shrink_occs(os: &mut Occs) {
    // Same gating as 'util::shrink_vector' (see there): shrink only
    // when 'capacity > 2 * len && capacity - len > 64', unlike C++
    // which shrinks eagerly.  Avoids realloc thrash in GC loops;
    // RSS retention is the only trade-off.
    let len = os.len();
    let capacity = os.capacity();
    if capacity > len.saturating_mul(2) && capacity - len > 64 {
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
    /// Initialize the occurrence lists ('init_occs' in C++).
    ///
    /// The occurrence lists are indexed by literals ('vlit'), i.e., we need
    /// two entries per variable.  The C++ version uses '2 * vsize', where
    /// 'vsize' is the number of allocated variables.  Since the Rust port
    /// does not maintain 'vsize' (yet), we use the maximum variable index
    /// instead, which is what 'vsize' is at least.
    pub fn init_occs(&mut self) {
        let size = 2 * std::cmp::max(self.vsize, self.max_var as usize + 1);
        if self.otab.len() < size {
            self.otab.resize(size, Occs::new());
        }
        crate::LOG!("initialized occurrence lists");
    }

    /// Reset the occurrence lists, i.e., deallocate them completely
    /// ('reset_occs' in C++).
    pub fn reset_occs(&mut self) {
        debug_assert!(self.occurring());
        crate::util::erase_vector(&mut self.otab);
        crate::LOG!("reset occurrence lists");
    }

    /// Clear the occurrence lists, but keep their allocated memory
    /// ('clear_occs' in C++).
    pub fn clear_occs(&mut self) {
        debug_assert!(self.occurring());
        for occ in self.otab.iter_mut() {
            occ.clear();
        }
        crate::LOG!("clear occurrence lists");
    }

    /// Initialize the one-sided occurrence counters ('init_noccs' in C++).
    ///
    /// Each literal has its own counter, thus we need two entries per
    /// variable as well.
    pub fn init_noccs(&mut self) {
        debug_assert!(self.ntab.is_empty());
        let size = 2 * std::cmp::max(self.vsize, self.max_var as usize + 1);
        if self.ntab.len() < size {
            self.ntab.resize(size, 0);
        }
        crate::LOG!("initialized two-sided occurrence counters");
    }

    /// One-sided occurrence counter of a literal ('noccs' in C++).
    pub fn noccs(&mut self, lit: i32) -> &mut i64 {
        let idx = self.vlit(lit);
        debug_assert!(idx < self.ntab.len());
        unsafe { self.ntab.get_unchecked_mut(idx) }
    }

    /// Read-only variant of 'noccs'.
    pub fn noccs_of(&self, lit: i32) -> i64 {
        let idx = self.vlit(lit);
        debug_assert!(idx < self.ntab.len());
        unsafe { *self.ntab.get_unchecked(idx) }
    }

    /// Clear the one-sided occurrence counters ('clear_noccs' in C++).
    pub fn clear_noccs(&mut self) {
        debug_assert!(!self.ntab.is_empty());
        for nt in self.ntab.iter_mut() {
            *nt = 0;
        }
        crate::LOG!("clear two-sided occurrence counters");
    }

    /// Reset the one-sided occurrence counters, i.e., deallocate them
    /// completely ('reset_noccs' in C++).
    pub fn reset_noccs(&mut self) {
        debug_assert!(self.max_var == 0 || !self.ntab.is_empty());
        crate::util::erase_vector(&mut self.ntab);
        crate::LOG!("reset two-sided occurrence counters");
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn new_internal(max_var: i32) -> Internal {
        let mut internal = Internal::default();
        internal.max_var = max_var;
        internal
    }

    fn new_clause(literals: Vec<i32>) -> *mut Clause {
        Clause::new_alloc(0, false, 0, &literals)
    }

    #[test]
    fn test_occs_lifecycle() {
        let mut internal = new_internal(3);
        assert!(!internal.occurring());
        internal.init_occs();
        assert!(internal.occurring());
        // Two entries per variable (positive and negative literal).
        assert!(internal.otab.len() >= 2 * 4);

        let c = new_clause(vec![1, -2]);
        internal.occs(1).push(c);
        internal.occs(-2).push(c);
        assert_eq!(internal.occs(1).len(), 1);
        assert_eq!(internal.occs(-2).len(), 1);
        assert_eq!(internal.occs(2).len(), 0);
        assert_eq!(internal.occs(-1).len(), 0);

        // Clearing keeps the table allocated but empties all lists.
        internal.clear_occs();
        assert!(internal.occurring());
        assert_eq!(internal.occs(1).len(), 0);
        assert_eq!(internal.occs(-2).len(), 0);

        // Resetting deallocates the whole table.
        internal.reset_occs();
        assert!(!internal.occurring());
        assert!(internal.otab.is_empty());

        unsafe { crate::clause::Clause::free_alloc(c) };
    }

    #[test]
    fn test_noccs_lifecycle() {
        let mut internal = new_internal(3);
        assert!(internal.ntab.is_empty());
        internal.init_noccs();
        assert!(internal.ntab.len() >= 2 * 4);
        assert!(internal.ntab.iter().all(|&n| n == 0));

        let pos = internal.vlit(1);
        let neg = internal.vlit(-1);
        internal.ntab[pos] = 7;
        internal.ntab[neg] = 3;
        assert_eq!(internal.ntab[pos], 7);
        assert_eq!(internal.ntab[neg], 3);

        // Clearing resets all counters but keeps the table allocated.
        internal.clear_noccs();
        assert!(!internal.ntab.is_empty());
        assert!(internal.ntab.iter().all(|&n| n == 0));

        // Resetting deallocates the table.
        internal.reset_noccs();
        assert!(internal.ntab.is_empty());
    }

    #[test]
    fn test_remove_occs() {
        let mut internal = new_internal(1);
        internal.init_occs();
        let c1 = new_clause(vec![1]);
        let c2 = new_clause(vec![1]);
        internal.occs(1).push(c1);
        internal.occs(1).push(c2);
        remove_occs(internal.occs(1), c1);
        assert_eq!(internal.occs(1).len(), 1);
        assert_eq!(internal.occs(1)[0], c2);
        unsafe {
            crate::clause::Clause::free_alloc(c1);
            crate::clause::Clause::free_alloc(c2);
        }
    }
}
