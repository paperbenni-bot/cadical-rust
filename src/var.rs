// Ported from legacy/src/var.hpp and var.cpp

#![forbid(unsafe_code)]

use crate::clause::Clause;

/// Reason for the assignment of a literal.
///
/// Upstream (C++) uses a `Clause*` plus two pseudo clauses for decisions and
/// external propagations.  We encode the same information in a single
/// pointer-sized value so that `Var` keeps its 16-byte layout:
///
/// * `0`          unit (root-level assignment, no reason clause),
/// * `1`          decision literal,
/// * `2`          external propagator (reason clause not known yet),
/// * otherwise    a live reason `Clause` pointer.
///
/// Real clauses are heap allocations and thus never at addresses `0..=2`.
/// The encoding is fully safe Rust: the sentinels are only compared and never
/// dereferenced.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(transparent)]
pub struct Reason(usize);

impl Default for Reason {
    #[inline(always)]
    fn default() -> Self {
        Self::UNIT
    }
}

impl Reason {
    /// No reason (root-level assignment).
    pub const UNIT: Reason = Reason(0);
    /// Pseudo reason of a decision literal.
    pub const DECISION: Reason = Reason(1);
    /// Pseudo reason of an external propagation step.
    pub const EXTERNAL: Reason = Reason(2);

    /// Wrap a raw encoded value (`0`, `1`, `2` or a clause address).
    #[inline(always)]
    pub fn from_raw(raw: usize) -> Self {
        Reason(raw)
    }

    /// Reason pointing at a live (non-null) clause.
    #[inline(always)]
    pub fn from_clause(clause: *mut Clause) -> Self {
        debug_assert!(!clause.is_null());
        let raw = clause as usize;
        debug_assert!(raw > Self::EXTERNAL.0);
        Self::from_raw(raw)
    }

    /// Legacy conversion: a null pointer means 'unit', everything else is
    /// treated as a clause pointer.
    #[inline(always)]
    pub fn from_ptr(clause: *mut Clause) -> Self {
        if clause.is_null() {
            Self::UNIT
        } else {
            Self::from_clause(clause)
        }
    }

    /// Raw encoded value (see the type documentation).
    #[inline(always)]
    pub fn raw(self) -> usize {
        self.0
    }

    #[inline(always)]
    pub fn is_unit(self) -> bool {
        self.0 == Self::UNIT.0
    }

    #[inline(always)]
    pub fn is_decision(self) -> bool {
        self.0 == Self::DECISION.0
    }

    #[inline(always)]
    pub fn is_external(self) -> bool {
        self.0 == Self::EXTERNAL.0
    }

    /// The reason clause, if this is a real clause reason.
    #[inline(always)]
    pub fn clause(self) -> Option<std::ptr::NonNull<Clause>> {
        if self.0 > Self::EXTERNAL.0 {
            std::ptr::NonNull::new(self.0 as *mut Clause)
        } else {
            None
        }
    }

    /// Legacy accessor: the clause pointer, or null for all pseudo reasons.
    #[inline(always)]
    pub fn as_ptr(self) -> *mut Clause {
        if self.0 > Self::EXTERNAL.0 {
            self.0 as *mut Clause
        } else {
            std::ptr::null_mut()
        }
    }
}

#[derive(Clone, Copy, Default)]
pub struct Var {
    pub level: i32,
    pub trail: i32,
    pub reason: Reason,
}

use crate::internal::Internal;

impl Internal {
    /// Reset the 'subsume' flags of all variables ('reset_subsume_bits' in
    /// legacy/src/var.cpp).
    pub fn reset_subsume_bits(&mut self) {
        crate::LOG!("marking all variables as not subsume");
        for idx in 1..=self.max_var {
            self.flags_mut(idx).subsume = false;
        }
    }

    /// Check that the variable status statistics are correctly maintained
    /// ('check_var_stats' in C++, only enabled in debug builds).
    pub fn check_var_stats(&mut self) {
        #[cfg(debug_assertions)]
        {
            let mut fixed = 0i64;
            let mut eliminated = 0i64;
            let mut substituted = 0i64;
            let mut pure = 0i64;
            let mut unused = 0i64;
            let mut declared = 0i64;
            for idx in 1..=self.max_var {
                let f = self.flags(idx);
                if f.active() {
                    continue;
                }
                if f.fixed() {
                    fixed += 1;
                }
                if f.eliminated() {
                    eliminated += 1;
                }
                if f.substituted() {
                    substituted += 1;
                }
                if f.unused() {
                    unused += 1;
                }
                if f.declared() {
                    declared += 1;
                }
                if f.pure() {
                    pure += 1;
                }
            }
            debug_assert!(self.stats.vars_now_fixed == fixed);
            debug_assert!(self.stats.vars_now_eliminated == eliminated);
            debug_assert!(self.stats.vars_now_substituted == substituted);
            debug_assert!(self.stats.vars_now_pure == pure);
            debug_assert!(self.stats.vars_declared == declared);
            let inactive = unused + declared + fixed + eliminated + substituted + pure;
            debug_assert!(self.stats.vars_inactive == inactive);
            debug_assert!(self.max_var as i64 == self.stats.vars_active + self.stats.vars_inactive);
        }
    }
}
