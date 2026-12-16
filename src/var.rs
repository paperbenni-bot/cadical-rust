// Ported from legacy/src/var.hpp and var.cpp

// Opaque clause pointer placeholder.
#![forbid(unsafe_code)]

pub struct Clause;

#[derive(Clone, Copy, Default)]
pub struct Var {
    pub level: i32,
    pub trail: i32,
    pub reason: usize, // 0 means null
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
            assert!(self.stats.vars_now_fixed == fixed);
            assert!(self.stats.vars_now_eliminated == eliminated);
            assert!(self.stats.vars_now_substituted == substituted);
            assert!(self.stats.vars_now_pure == pure);
            assert!(self.stats.vars_declared == declared);
            let inactive = unused + declared + fixed + eliminated + substituted + pure;
            assert!(self.stats.vars_inactive == inactive);
            assert!(self.max_var as i64 == self.stats.vars_active + self.stats.vars_inactive);
        }
    }
}
