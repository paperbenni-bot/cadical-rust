// Ported from legacy/src/solution.cpp and legacy/src/solution.hpp

use crate::clause::Clause;
use crate::internal::Internal;

// Sam Buss suggested to debug the case where a solver incorrectly claims
// the formula to be unsatisfiable by checking every learned clause to be
// satisfied by a satisfying assignment.  Thus the first inconsistent
// learned clause will be immediately flagged without the need to generate
// proof traces and perform forward proof checking.  The incorrectly derived
// clause will raise an abort signal and thus allows to debug the issue with
// a symbolic debugger immediately.
//
// In the C++ code these methods are members of 'External'.  Since the Rust
// port keeps the state of the external solver in 'Internal' (see
// 'restore.rs'), the checks are implemented on 'Internal' here as well.

impl Internal {
    /// The value of an external literal in the stored solution ('sol' in
    /// C++).
    ///
    /// The solution is only used for debugging and testing.  Note that
    /// extension variables (i.e., literals beyond the solution size) are
    /// counted as satisfied regardless of their value.
    pub fn sol(&self, elit: i32) -> i32 {
        debug_assert!(elit != i32::MIN);
        let eidx = elit.unsigned_abs() as usize;
        if eidx > self.max_var as usize {
            return 0;
        }
        if eidx > self.solution_size as usize {
            return elit;
        }
        if eidx >= self.solution.len() {
            return 0;
        }
        let mut value = self.solution[eidx];
        if value == 0 {
            return 0;
        }
        if elit < 0 {
            value = -value;
        }
        if value > 0 {
            elit
        } else {
            -elit
        }
    }

    /// Whether a solution was provided for checking ('solution' in C++).
    pub fn has_solution(&self) -> bool {
        !self.solution.is_empty()
    }

    /// Check that the learned clause is satisfied by the solution
    /// ('check_solution_on_learned_clause' in C++).
    pub fn check_solution_on_learned_clause(&mut self) {
        debug_assert!(self.has_solution());
        for &lit in &self.clause.clone() {
            if self.sol(self.externalize(lit)) == lit {
                return;
            }
        }
        crate::message::fatal_message_start();
        eprintln!("learned clause unsatisfied by solution:");
        for &lit in &self.clause.clone() {
            eprint!("{} ", lit);
        }
        eprint!("0");
        crate::message::fatal_message_end();
    }

    /// Check that the shrunken clause is satisfied by the solution
    /// ('check_solution_on_shrunken_clause' in C++).
    pub fn check_solution_on_shrunken_clause(&mut self, c: *mut Clause) {
        debug_assert!(self.has_solution());
        if c.is_null() {
            return;
        }
        let lits = unsafe { (*c).lits().to_vec() };
        for &lit in &lits {
            if self.sol(self.externalize(lit)) == lit {
                return;
            }
        }
        crate::message::fatal_message_start();
        for &lit in &lits {
            eprint!("{} ", lit);
        }
        eprint!("0");
        crate::message::fatal_message_end();
    }

    /// Check that no solution exists although we learned the empty clause
    /// ('check_no_solution_after_learning_empty_clause' in C++).
    pub fn check_no_solution_after_learning_empty_clause(&mut self) {
        debug_assert!(self.has_solution());
        crate::message::fatal("learned empty clause but got solution");
    }

    /// Check that the learned unit is satisfied by the solution
    /// ('check_solution_on_learned_unit_clause' in C++).
    pub fn check_solution_on_learned_unit_clause(&mut self, unit: i32) {
        debug_assert!(self.has_solution());
        if self.sol(self.externalize(unit)) == unit {
            return;
        }
        crate::message::fatal(&format!("learned unit {} contradicts solution", unit));
    }
}
