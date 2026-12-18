// Ported from legacy/src/condition.cpp
//
// Globally blocked clause elimination ('conditioning'): clauses which
// are satisfied by an autarky part of the current assignment, after
// unassigning conditional literals which are not negated in the clause
// (and turning further autarky literals conditional on demand), are
// removed and their autarky witness cube is pushed on the extension
// stack.
//
// Deviations from the C++ version, following other ported modules:
//  * The Rust 'Stats' fields keep their pre-3.1.0 names, mapped as
//    'condprops' = condition_propagated, 'condassinit' =
//    condition_pre_assign, 'condcondinit' = condition_pre_cond,
//    'condautinit' = condition_pre_autarky, 'condassvars' =
//    condition_active, 'condcands' = condition_candidates,
//    'condassrem' = conditioned_assign, 'condcondrem' = conditioned_cond,
//    'condautrem' = conditioned_autarky and 'condassirem' =
//    conditioned_initial.  'clauses_now_irr' is
//    'stats.clauses_now_irr', 'propagations_search' is
//    'stats.propagations_search' and the no-argument C++ 'active ()'
//    count is 'stats.vars_active'.
//  * 'MODE_SCOPE_SIMPLIFY (CONDITION)' and the profiling scope are not
//    macros here: 'condition' saves the mode bits, pauses 'Search',
//    enters 'Condition' and 'Simplify' and restores the saved bits
//    afterwards (like 'backbone.rs').
//  * The new upstream 'External::create_cube_stack' /
//    'push_cube_clause' / 'terminate_cube_stack' writing to the
//    separate 'clause_data'/'witness_data' stacks of 'extend.cpp' is
//    not ported yet ('External' is an empty struct and 'extend.rs' is
//    stubbed).  As in 'cover.rs' the witness cube is therefore pushed
//    on 'Internal::extension' in the format consumed by 'restore.rs':
//    0, witness literals, 0, id (hi/lo), 0, clause literals (all
//    externalized, and skipped when there is no external mapping).
//  * Private copies of helpers which 'internal.rs' does not provide
//    (yet) are kept in this file with a 'condition_' prefix:
//    'getbit'/'setbit'/'unsetbit' and 'marked67'/'mark67'/'unmark67'
//    from 'internal.hpp', plus the guarded externalize/witness-mark
//    helpers as in 'cover.rs'.

use crate::clause::{Clause, ClauseRef};
use crate::internal::{Internal, Mode};
use std::cmp::Ordering;

/*------------------------------------------------------------------------*/

/// The partition counts of an assignment ('struct { assigned,
/// conditional, autarky; }' in 'condition.cpp').
#[derive(Clone, Copy, Default)]
pub struct ConditionCounts {
    pub assigned: usize,
    pub conditional: usize,
    pub autarky: usize,
}

/// The next conditional/unassigned literals to process of a candidate
/// ('struct { conditional, unassigned; } next' in 'condition.cpp').
#[derive(Clone, Copy, Default)]
pub struct ConditionNext {
    pub conditional: usize,
    pub unassigned: usize,
}

/// The 'less_conditioned' functor of 'condition.cpp': clauses which
/// were not tried last time are scheduled first.
pub struct LessConditioned;

impl LessConditioned {
    pub fn call(&self, a: *mut Clause, b: *mut Clause) -> Ordering {
        // SAFETY: both pointers are live clauses from the candidate list;
        // only the 'conditioned' bit is read.
        let a_conditioned = unsafe { ClauseRef::from_raw(a) }.conditioned();
        let b_conditioned = unsafe { ClauseRef::from_raw(b) }.conditioned();
        if !a_conditioned && b_conditioned {
            Ordering::Less
        } else if a_conditioned && !b_conditioned {
            Ordering::Greater
        } else {
            Ordering::Equal
        }
    }
}

/// Mark the given external literal in the given 'witness' map (private
/// copy as in 'cover.rs').
fn condition_mark_ext(map: &mut Vec<bool>, elit: i32) {
    let a = elit.unsigned_abs() as usize;
    if a == 0 {
        return;
    }
    let ulit = 2 * (a - 1) + (elit < 0) as usize;
    if ulit >= map.len() {
        map.resize(ulit + 1, false);
    }
    map[ulit] = true;
}

impl Internal {
    /*------------------------------------------------------------------------*/

    // Private copies of the bit/mark67 helpers of 'internal.hpp' (see
    // the header comment).  The conditional-part bit is bit 0 of the
    // per-variable 'marks' byte; the candidate-clause marking uses the
    // signed upper two bits (6 and 7).

    fn condition_getbit(&self, lit: i32, bit: u32) -> bool {
        debug_assert!(bit < 6);
        let idx = self.vidx(lit) as usize;
        (self.marks[idx] & (1i8 << bit)) != 0
    }

    fn condition_setbit(&mut self, lit: i32, bit: u32) {
        debug_assert!(bit < 6);
        debug_assert!(!self.condition_getbit(lit, bit));
        let idx = self.vidx(lit) as usize;
        self.marks[idx] |= 1i8 << bit;
        debug_assert!(self.condition_getbit(lit, bit));
    }

    fn condition_unsetbit(&mut self, lit: i32, bit: u32) {
        debug_assert!(bit < 6);
        debug_assert!(self.condition_getbit(lit, bit));
        let idx = self.vidx(lit) as usize;
        self.marks[idx] &= !(1i8 << bit);
        debug_assert!(!self.condition_getbit(lit, bit));
    }

    fn condition_marked67(&self, lit: i32) -> i8 {
        let idx = self.vidx(lit) as usize;
        let mut res = self.marks[idx] >> 6;
        if lit < 0 {
            res = -res;
        }
        res
    }

    fn condition_mark67(&mut self, lit: i32) {
        let idx = self.vidx(lit) as usize;
        let mask: i8 = 0x3f;
        let bits = self.marks[idx] & mask;
        self.marks[idx] = (self.marks[idx] & mask) | ((crate::util::sign(lit) as i8) << 6);
        debug_assert!(self.marked_lit(lit) > 0);
        debug_assert!(self.marked_lit(-lit) < 0);
        debug_assert!((self.marks[idx] & mask) == bits);
        debug_assert!(self.condition_marked67(lit) > 0);
        debug_assert!(self.condition_marked67(-lit) < 0);
    }

    fn condition_unmark67(&mut self, lit: i32) {
        let idx = self.vidx(lit) as usize;
        let mask: i8 = 0x3f;
        let bits = self.marks[idx] & mask;
        self.marks[idx] &= mask;
        debug_assert!((self.marks[idx] & mask) == bits);
    }

    /// Map an internal literal to an external one, if possible (private
    /// copy as in 'cover.rs': without an external mapping there is
    /// nothing to reconstruct and the entry is skipped).
    fn condition_externalize(&self, lit: i32) -> i32 {
        let idx = lit.unsigned_abs() as usize;
        if idx == 0 || idx >= self.i2e.len() {
            return 0;
        }
        let mut res = self.i2e[idx];
        if lit < 0 {
            res = -res;
        }
        res
    }

    /// Push a witness cube and its clause on the extension stack (Rust
    /// counterpart of the new upstream
    /// 'External::create_cube_stack' + 'push_cube_clause' +
    /// 'terminate_cube_stack'; see the header comment for the format).
    fn condition_push_cube_on_extension_stack(&mut self, wits: &[i32], c: *mut Clause) {
        self.extension.push(0);
        for &lit in wits.iter() {
            let elit = self.condition_externalize(lit);
            if elit == 0 {
                continue;
            }
            self.extension.push(elit);
            if !self.marked_ext(&self.witness, elit) {
                condition_mark_ext(&mut self.witness, elit);
            }
        }
        self.stats.weakened += 1;
        // SAFETY: 'c' is a live clause owned by the solver; only its
        // header and literals are read here.
        let c = unsafe { ClauseRef::from_raw(c) };
        let (id, size) = (c.id(), c.size());
        self.stats.weakened_lengths += size as i64;
        self.extension.push(0);
        let higher_bits = (id << 32) as u32 as i32;
        let lower_bits = (id & ((1i64 << 32) - 1)) as u32 as i32;
        self.extension.push(higher_bits);
        self.extension.push(lower_bits);
        self.extension.push(0);
        for lit in c.lits_iter() {
            let elit = self.condition_externalize(lit);
            if elit == 0 {
                continue;
            }
            let eidx = elit.unsigned_abs() as usize;
            if eidx < self.ervars.len() && self.ervars[eidx] {
                self.flags_mut(lit).factored_but_on_reconstruction_stack = true;
            }
            self.extension.push(elit);
        }
    }

    /*------------------------------------------------------------------------*/

    pub fn conditioning(&mut self) -> bool {
        if self.opts.condition == 0 {
            return false;
        }
        if !self.preprocessing && self.opts.inprocessing == 0 {
            return false;
        }
        if self.preprocessing {
            debug_assert!(self.lim.preprocessing != 0);
        }

        // Triggered in regular 'opts.conditionint' conflict intervals.
        if self.lim.condition > self.stats.conflicts {
            return false;
        }

        if self.level == 0 {
            return false; // One decision necessary.
        }

        if (self.level as f64) <= *self.averages.current.jump {
            return false; // Main heuristic.
        }

        if self.stats.clauses_now_irr == 0 {
            return false;
        }
        let remain = self.stats.vars_active as f64; // 'active ()' in C++.
        if remain == 0.0 {
            return false;
        }
        let ratio = self.stats.clauses_now_irr as f64 / remain;
        ratio <= self.opts.conditionmaxrat as f64
    }

    /*------------------------------------------------------------------------*/

    // We start with the current assignment and then temporarily
    // unassign literals.  They are reassigned afterwards.  Only the
    // actual assignment (in 'vals') is changed.

    pub fn condition_unassign(&mut self, lit: i32) {
        crate::LOG!("condition unassign {}", lit);
        debug_assert!(self.val(lit) > 0);
        self.set_val(lit, 0);
    }

    pub fn condition_assign(&mut self, lit: i32) {
        crate::LOG!("condition assign {}", lit);
        debug_assert!(self.val(lit) == 0);
        self.set_val(lit, 1);
    }

    /*------------------------------------------------------------------------*/

    // The current partition into conditional part and autarky part
    // during refinement is represented through a conditional bit in
    // 'marks'.

    pub fn is_conditional_literal(&self, lit: i32) -> bool {
        self.val(lit) > 0 && self.condition_getbit(lit, 0)
    }

    pub fn is_autarky_literal(&self, lit: i32) -> bool {
        self.val(lit) > 0 && !self.condition_getbit(lit, 0)
    }

    pub fn mark_as_conditional_literal(&mut self, lit: i32) {
        crate::LOG!("marking {} as conditional literal", lit);
        debug_assert!(self.val(lit) > 0);
        self.condition_setbit(lit, 0);
        debug_assert!(self.is_conditional_literal(lit));
        debug_assert!(!self.is_autarky_literal(lit));
    }

    pub fn unmark_as_conditional_literal(&mut self, lit: i32) {
        crate::LOG!("unmarking {} as conditional literal", lit);
        debug_assert!(self.is_conditional_literal(lit));
        self.condition_unsetbit(lit, 0);
    }

    /*------------------------------------------------------------------------*/

    // We also need to know the literals which are in the current
    // clause.  These are just marked (also in 'marks' but with the
    // (signed) upper two bits).

    pub fn is_in_candidate_clause(&self, lit: i32) -> bool {
        self.condition_marked67(lit) > 0
    }

    pub fn mark_in_candidate_clause(&mut self, lit: i32) {
        crate::LOG!("marking {} as literal of the candidate clause", lit);
        self.condition_mark67(lit);
        debug_assert!(self.is_in_candidate_clause(lit));
        debug_assert!(!self.is_in_candidate_clause(-lit));
    }

    pub fn unmark_in_candidate_clause(&mut self, lit: i32) {
        crate::LOG!("unmarking {} as literal of the candidate clause", lit);
        debug_assert!(self.is_in_candidate_clause(lit));
        self.condition_unmark67(lit);
    }

    /*------------------------------------------------------------------------*/

    pub fn condition_round(&mut self, delta: i64) -> i64 {
        let limit: i64 = if delta >= 0 && i64::MAX - delta < self.stats.condition_propagated {
            i64::MAX
        } else {
            self.stats.condition_propagated.saturating_add(delta)
        };

        let initial_trail_level = self.trail.len();
        let initial_level = self.level;

        crate::LOG!("initial trail level {}", initial_trail_level);

        self.protect_reasons();

        let mut additionally_assigned: usize = 0;

        for idx in 1..=self.max_var {
            let tmp = self.val(idx);
            if tmp != 0 {
                if self.var(idx).level != 0 {
                    let lit = if tmp < 0 { -idx } else { idx };
                    if !self.active(idx) {
                        crate::LOG!("temporarily unassigning inactive literal {}", lit);
                        self.condition_unassign(lit);
                    }
                    if self.frozen(idx) {
                        crate::LOG!("temporarily unassigning frozen literal {}", lit);
                        self.condition_unassign(lit);
                    }
                }
            } else if self.frozen(idx) {
                crate::LOG!("keeping frozen literal {} unassigned", idx);
            } else if !self.active(idx) {
                crate::LOG!("keeping inactive literal {} unassigned", idx);
            } else {
                if initial_level == self.level {
                    self.level += 1;
                    crate::LOG!("new condition decision level");
                }
                let lit = self.decide_phase(idx, true);
                self.condition_assign(lit);
                let level = self.level;
                self.var_mut(idx).level = level;
                self.trail.push(lit);
                additionally_assigned += 1;
            }
        }
        crate::LOG!("assigned {} additional literals", additionally_assigned);

        // The initial assignment consists of the non-root-level
        // assigned literals split into a conditional and an autarky
        // part (see the C++ comment in 'condition_round').
        let mut initial = ConditionCounts::default();
        for idx in 1..=self.max_var {
            let tmp = self.val(idx);
            if tmp == 0 {
                continue;
            }
            if self.var(idx).level == 0 {
                continue;
            }
            crate::LOG!("initial assignment {}", if tmp < 0 { -idx } else { idx });
            initial.assigned += 1;
        }

        crate::PHASE!(
            "condition",
            self.stats.conditionings,
            "initial assignment of size {}",
            initial.assigned
        );

        // The conditional part is explicitly maintained; the autarky
        // part consists of all literals assigned true without their
        // conditional bit set.
        let mut conditional: Vec<i32> = Vec::new();
        let mut candidates: Vec<*mut Clause> = Vec::new();
        let mut watched: usize = 0;

        initial.autarky = initial.assigned; // Initially all are in autarky
        initial.conditional = 0; // and none in conditional part.

        // Upper bound on the number of occurrences of a watched literal.
        let size_max = self.clauses.len() + 1;

        // Initialize additional occurrence lists.
        self.init_occs();

        // Number of previously conditioned and unconditioned candidates.
        let mut conditioned: usize = 0;
        let mut unconditioned: usize = 0;

        // Go over all (non-garbage) irredundant clauses and check
        // whether they are candidates, have to be watched, or force
        // the negation of some of their literals to be conditional.
        let clauses_snapshot = self.clauses.clone();
        for &c in clauses_snapshot.iter() {
            // SAFETY: 'c' is a live clause owned by the solver; the
            // accesses below only read its header and literals.
            let c_ref = unsafe { ClauseRef::from_raw(c) };
            if c_ref.garbage() {
                continue; // Can already be ignored.
            }
            if c_ref.redundant() {
                continue; // Ignore redundant clauses too.
            }

            let mut positive: i32 = 0; // Number true literals.
            let mut negative: i32 = 0; // Number false literals.
            let mut watch: i32 = 0; // True literal to watch.
            let mut minsize = size_max; // Number of occurrences of 'watch'.
            let mut satisfied = false; // Root level satisfied.

            let lits: Vec<i32> = c_ref.lits_iter().collect();
            for &lit in lits.iter() {
                let tmp = self.val(lit);
                if tmp != 0 && self.var(lit).level == 0 {
                    satisfied = tmp > 0;
                } else if tmp < 0 {
                    negative += 1;
                } else if tmp > 0 {
                    let size = self.occs(lit).len();
                    if size < minsize {
                        watch = lit;
                        minsize = size;
                    }
                    positive += 1;
                }
                if satisfied {
                    break;
                }
            }
            if satisfied {
                // Ignore root-level satisfied clauses, but mark them
                // as garbage already now.
                self.mark_garbage(c);
                continue;
            }

            // Candidates are clauses with at least a positive literal.
            if positive > 0 {
                crate::LOG!(c, "found {} positive literals in candidate", positive);
                candidates.push(c);
                if c_ref.conditioned() {
                    conditioned += 1;
                } else {
                    unconditioned += 1;
                }
            }

            // Watch clauses with both a positive and a negative literal
            // by their least occurring positive literal.
            if negative > 0 && positive > 0 {
                crate::LOG!(c, "found {} negative literals in candidate", negative);
                debug_assert!(watch != 0);
                debug_assert!(self.val(watch) > 0);
                debug_assert!(self.occs(watch).len() == minsize);
                self.occs(watch).push(c);
                watched += 1;
                crate::LOG!(c, "watching {} with {} occurrences in", watch, minsize);
            }

            // Clauses with only negative literals seed the initial
            // global conditional part (the negation of each false
            // literal becomes conditional).
            if negative > 0 && positive == 0 {
                let mut new_conditionals: usize = 0;
                for &lit in lits.iter() {
                    let tmp = self.val(lit);
                    if tmp == 0 {
                        continue;
                    }
                    debug_assert!(tmp < 0);
                    if self.var(lit).level == 0 {
                        continue; // Not unassigned yet!
                    }
                    if self.is_conditional_literal(-lit) {
                        continue;
                    }
                    self.mark_as_conditional_literal(-lit);
                    conditional.push(-lit);
                    new_conditionals += 1;
                }
                if new_conditionals > 0 {
                    crate::LOG!(
                        c,
                        "marked {} negations of literals as conditional in",
                        new_conditionals
                    );
                }
                initial.conditional += new_conditionals;
                debug_assert!(initial.autarky >= new_conditionals);
                initial.autarky -= new_conditionals;
            }
        } // End of loop over all clauses to collect candidates etc.

        crate::PHASE!(
            "condition",
            self.stats.conditionings,
            "found {} candidate clauses",
            candidates.len()
        );
        crate::PHASE!(
            "condition",
            self.stats.conditionings,
            "watching {} literals and clauses",
            watched
        );
        crate::PHASE!(
            "condition",
            self.stats.conditionings,
            "initially {} conditional literals {:.0}%",
            initial.conditional,
            crate::util::percent(initial.conditional as f64, initial.assigned as f64)
        );
        crate::PHASE!(
            "condition",
            self.stats.conditionings,
            "initially {} autarky literals {:.0}%",
            initial.autarky,
            crate::util::percent(initial.autarky as f64, initial.assigned as f64)
        );
        let _ = watched; // Only used in the PHASE! message above.
        debug_assert!(initial.conditional == conditional.len());
        debug_assert!(initial.assigned == initial.conditional + initial.autarky);

        self.stats.condition_pre_assign += initial.assigned as i64;
        self.stats.condition_pre_cond += initial.conditional as i64;
        self.stats.condition_pre_autarky += initial.autarky as i64;
        self.stats.condition_active += self.stats.vars_active;

        // Temporarily unassign all root-level assigned literals, to
        // avoid checking the decision level of literals during the
        // procedure.
        let trail_snapshot = self.trail.clone();
        for &lit in trail_snapshot.iter() {
            if self.fixed(lit) != 0 {
                self.condition_unassign(lit);
            }
        }

        // Stack to save temporarily unassigned (conditional) literals.
        let mut unassigned: Vec<i32> = Vec::new();

        // Focus on clauses not tried before using the 'conditioned'
        // bit of clauses; reset it if all candidates have been tried.
        debug_assert!(conditioned + unconditioned == candidates.len());
        if conditioned > 0 && unconditioned > 0 {
            let less_conditioned = LessConditioned;
            candidates.sort_by(|&a, &b| less_conditioned.call(a, b));
            crate::PHASE!(
                "condition",
                self.stats.conditionings,
                "focusing on {} candidates {:.0}% not tried last time",
                unconditioned,
                crate::util::percent(unconditioned as f64, candidates.len() as f64)
            );
        } else if conditioned > 0 && unconditioned == 0 {
            for &c in candidates.iter() {
                debug_assert!(unsafe { ClauseRef::from_raw(c) }.conditioned());
                unsafe { (*c).set_conditioned(false); } // Reset 'conditioned' bit.
            }
            crate::PHASE!(
                "condition",
                self.stats.conditionings,
                "all {} candidates tried before",
                conditioned
            );
        } else {
            debug_assert!(conditioned == 0);
            crate::PHASE!(
                "condition",
                self.stats.conditionings,
                "all {} candidates are fresh",
                unconditioned
            );
        }

        // Now try to block all candidate clauses.
        let mut blocked: i64 = 0; // Number of successfully blocked clauses.
        let mut props: i64 = 0;
        let mut untried: usize = candidates.len();
        for ci in 0..candidates.len() {
            let c = candidates[ci];

            if initial.autarky == 0 {
                break;
            }

            // SAFETY: 'c' is a live candidate clause owned by the solver.
            let c_ref = unsafe { ClauseRef::from_raw(c) };
            if c_ref.reason() {
                continue;
            }

            let mut terminated_or_limit_hit = true;
            if self.terminated_asynchronously() {
                crate::LOG!("asynchronous termination detected");
            } else if self.stats.condition_propagated >= limit {
                crate::LOG!("condition propagation limit {} hit", limit);
            } else {
                terminated_or_limit_hit = false;
            }

            if terminated_or_limit_hit {
                crate::PHASE!(
                    "condition",
                    self.stats.conditionings,
                    "{} candidates {:.0}% not tried after {} propagations",
                    untried,
                    crate::util::percent(untried as f64, candidates.len() as f64),
                    props
                );
                break;
            }
            untried -= 1;

            debug_assert!(!c_ref.garbage());
            debug_assert!(!c_ref.redundant());

            crate::LOG!(c, "candidate");
            unsafe { (*c).set_conditioned(true); } // Next time later.

            // We watch an autarky literal in the clause, and can stop
            // trying to globally block the clause as soon it turns
            // into a conditional literal and we can not find another
            // one.
            let c_lits: Vec<i32> = c_ref.lits_iter().collect();
            let mut watched_autarky_literal: i32 = 0;

            // First mark all true literals in the candidate clause and
            // find an autarky witness literal.
            for &lit in c_lits.iter() {
                self.mark_in_candidate_clause(lit);
                if watched_autarky_literal != 0 {
                    continue;
                }
                if !self.is_autarky_literal(lit) {
                    continue;
                }
                watched_autarky_literal = lit;
            }

            if watched_autarky_literal == 0 {
                crate::LOG!("no initial autarky literal found");
                for &lit in c_lits.iter() {
                    self.unmark_in_candidate_clause(lit);
                }
                continue;
            }

            self.stats.condition_candidates += 1;

            crate::LOG!("watching first autarky literal {}", watched_autarky_literal);

            // Save assignment sizes for statistics, logging and checking.
            let mut remain = initial;

            // Position of next conditional and unassigned literal to
            // process in the 'conditional' and 'unassigned' stacks.
            let mut next = ConditionNext::default();

            debug_assert!(unassigned.is_empty());
            debug_assert!(conditional.len() == initial.conditional);

            while watched_autarky_literal != 0
                && self.stats.condition_propagated < limit
                && next.conditional < conditional.len()
            {
                debug_assert!(next.unassigned == unassigned.len());

                let conditional_lit = conditional[next.conditional];
                next.conditional += 1;
                crate::LOG!("processing next conditional {}", conditional_lit);
                debug_assert!(self.is_conditional_literal(conditional_lit));

                if self.is_in_candidate_clause(-conditional_lit) {
                    crate::LOG!("conditional {} negated in candidate clause", conditional_lit);
                    continue;
                }

                crate::LOG!(
                    "conditional {} does not occur negated in candidate clause",
                    conditional_lit
                );

                self.condition_unassign(conditional_lit);
                debug_assert!(!self.is_conditional_literal(conditional_lit));
                unassigned.push(conditional_lit);

                debug_assert!(remain.assigned > 0);
                debug_assert!(remain.conditional > 0);
                remain.conditional -= 1;
                remain.assigned -= 1;

                while watched_autarky_literal != 0
                    && self.stats.condition_propagated < limit
                    && next.unassigned < unassigned.len()
                {
                    let unassigned_lit = unassigned[next.unassigned];
                    next.unassigned += 1;
                    crate::LOG!("processing next unassigned {}", unassigned_lit);
                    debug_assert!(self.val(unassigned_lit) == 0);
                    props += 1;
                    self.stats.condition_propagated += 1;

                    let widx = self.vlit(unassigned_lit);
                    if self.otab[widx].is_empty() {
                        continue;
                    }

                    // Traverse all watched clauses of 'unassigned_lit'
                    // and find replacement watches, or turn the
                    // negation of all false autarky literals in that
                    // clause into conditional literals.  This is the
                    // in-place compaction of the C++ 'i'/'j' loop over
                    // the live occurrence list.
                    let mut i: usize = 0;
                    let mut j: usize = 0;
                    while watched_autarky_literal != 0 {
                        let eow = self.otab[widx].len();
                        if j >= eow {
                            break;
                        }
                        let d = self.otab[widx][j];
                        self.otab[widx][i] = d;
                        i += 1;
                        j += 1;

                        let mut replacement: i32 = 0; // New watched literal in 'd'.
                        let mut negative: i32 = 0; // Negative autarky literals in 'd'.

                        // SAFETY: 'd' is a live watched clause owned by
                        // the solver; only its literals are read.
                        for lit in unsafe { ClauseRef::from_raw(d) }.lits_iter() {
                            let tmp = self.val(lit);
                            if tmp > 0 {
                                replacement = lit;
                            }
                            if tmp < 0 && self.is_autarky_literal(-lit) {
                                negative += 1;
                            }
                        }

                        if replacement != 0 {
                            crate::LOG!(
                                "found replacement {} for unassigned {}",
                                replacement,
                                unassigned_lit
                            );
                            crate::LOG!(d, "unwatching {} in", unassigned_lit);
                            i -= 1; // Drop watch!
                            crate::LOG!(d, "watching {} in", replacement);

                            debug_assert!(replacement != unassigned_lit);
                            self.occs(replacement).push(d);

                            continue; // ... with next watched clause 'd'.
                        }

                        crate::LOG!("no replacement found for unassigned {}", unassigned_lit);

                        // Keep watching 'd' by 'unassigned_lit' if no
                        // replacement found.
                        if negative == 0 {
                            crate::LOG!(d, "no negative autarky literals left in");
                            continue; // ... with next watched clause 'd'.
                        }

                        crate::LOG!(d, "found {} negative autarky literals in", negative);

                        // SAFETY: 'd' is a live watched clause owned by the
                        // solver; only its literals are read.
                        for lit in unsafe { ClauseRef::from_raw(d) }.lits_iter() {
                            if watched_autarky_literal == 0 {
                                break;
                            }
                            if !self.is_autarky_literal(-lit) {
                                continue;
                            }
                            self.mark_as_conditional_literal(-lit);
                            conditional.push(-lit);

                            remain.conditional += 1;
                            debug_assert!(remain.autarky > 0);
                            remain.autarky -= 1;

                            if -lit != watched_autarky_literal {
                                continue;
                            }

                            crate::LOG!("need to replace autarky literal {} in candidate", -lit);
                            let mut replacement2: i32 = 0;
                            for &other in c_lits.iter() {
                                if self.is_autarky_literal(other) {
                                    replacement2 = other;
                                    break;
                                }
                            }
                            watched_autarky_literal = replacement2;
                        } // End of loop turning autarky literals into conditionals.
                    } // End of loop of all watched clauses of an unassigned literal.
                    //
                    // We might abort the occurrence traversal early but
                    // already removed some watches, thus have to just
                    // copy the rest.
                    //
                    if i < j {
                        let eow = self.otab[widx].len();
                        while j < eow {
                            let d = self.otab[widx][j];
                            self.otab[widx][i] = d;
                            i += 1;
                            j += 1;
                        }
                        crate::LOG!("flushed {} occurrences of {}", eow - i, unassigned_lit);
                        self.otab[widx].truncate(i);
                    }
                } // End of loop which goes over all unprocessed unassigned literals.
            } // End of loop which goes over all unprocessed conditional literals.

            crate::LOG!("remaining assignment of size {}", remain.assigned);
            crate::LOG!("remaining conditional part of size {}", remain.conditional);
            crate::LOG!("remaining autarky part of size {}", remain.autarky);
            debug_assert!(remain.assigned >= remain.conditional);
            debug_assert!(remain.assigned - remain.conditional == remain.autarky);

            #[cfg(debug_assertions)]
            {
                // Sanity check (compiled in under LOGGING/!NDEBUG in
                // C++): the implicit representation of the autarky
                // part must match the 'remain' counts.
                let mut check = ConditionCounts::default();
                let trail_snap = self.trail.clone();
                for &lit in trail_snap.iter() {
                    if self.val(lit) != 0 {
                        check.assigned += 1;
                        if self.is_conditional_literal(lit) {
                            crate::LOG!("remaining conditional {}", lit);
                            debug_assert!(!self.is_autarky_literal(lit));
                            check.conditional += 1;
                        } else {
                            debug_assert!(self.is_autarky_literal(lit));
                            crate::LOG!("remaining autarky {}", lit);
                            check.autarky += 1;
                        }
                    } else {
                        debug_assert!(!self.is_autarky_literal(lit));
                        debug_assert!(!self.is_conditional_literal(lit));
                    }
                }
                debug_assert!(remain.assigned == check.assigned);
                debug_assert!(remain.conditional == check.conditional);
                debug_assert!(remain.autarky == check.autarky);
            }

            // Success if an autarky literal is left in the clause and
            // we did not abort the loop too early because the
            // propagation limit was hit.
            if watched_autarky_literal != 0 && self.stats.condition_propagated < limit {
                debug_assert!(self.is_autarky_literal(watched_autarky_literal));
                debug_assert!(self.is_in_candidate_clause(watched_autarky_literal));

                blocked += 1;
                self.stats.conditioned += 1;
                crate::LOG!(
                    c,
                    "positive autarky literal {} globally blocks",
                    watched_autarky_literal
                );

                crate::LOG!(
                    "remaining {} assigned literals {:.0}%",
                    remain.assigned,
                    crate::util::percent(remain.assigned as f64, initial.assigned as f64)
                );
                crate::LOG!(
                    "remaining {} conditional literals {:.0}%",
                    remain.conditional,
                    crate::util::percent(
                        remain.conditional as f64,
                        remain.assigned as f64
                    )
                );
                crate::LOG!(
                    "remaining {} autarky literals {:.0}%",
                    remain.autarky,
                    crate::util::percent(remain.autarky as f64, remain.assigned as f64)
                );

                // Flip all literals in the autarky part during
                // reconstruction: save the autarky, in addition to
                // the removed clause, on the extension stack.
                let mut wits: Vec<i32> = Vec::new();
                let trail_snap = self.trail.clone();
                for &lit in trail_snap.iter() {
                    if self.is_autarky_literal(lit) {
                        wits.push(lit);
                    }
                }
                if self.proof != 0 {
                    let proof = self.proof as *mut crate::proof::Proof;
                    unsafe { (*proof).weaken_minus_clause(c) };
                }
                self.condition_push_cube_on_extension_stack(&wits, c);

                self.mark_garbage(c);

                self.stats.conditioned_assign += remain.assigned as i64;
                self.stats.conditioned_cond += remain.conditional as i64;
                self.stats.conditioned_autarky += remain.autarky as i64;
                self.stats.conditioned_initial += initial.assigned as i64;
            }

            // Get back to the initial assignment and reset
            // conditionals.  First reassign all unassigned literals.
            if !unassigned.is_empty() {
                crate::LOG!("reassigning {} literals", unassigned.len());
                while let Some(lit) = unassigned.pop() {
                    self.condition_assign(lit);
                }
            }

            // Then remove from the conditional stack autarky literals
            // which became conditional and reset their bit.
            if initial.conditional < conditional.len() {
                crate::LOG!(
                    "flushing {} autarky literals from conditional stack",
                    conditional.len() - initial.conditional
                );
                while initial.conditional < conditional.len() {
                    let lit = conditional.pop().unwrap();
                    self.unmark_as_conditional_literal(lit);
                }
            }

            // Finally unmark all literals in the candidate clause.
            for &lit in c_lits.iter() {
                self.unmark_in_candidate_clause(lit);
            }
        } // End of loop over all candidate clauses.

        crate::PHASE!(
            "condition",
            self.stats.conditionings,
            "globally blocked {} clauses {:.0}%",
            blocked,
            crate::util::percent(blocked as f64, candidates.len() as f64)
        );

        // Unmark initial conditional variables.
        for &lit in conditional.iter() {
            self.unmark_as_conditional_literal(lit);
        }

        crate::util::erase_vector(&mut unassigned);
        crate::util::erase_vector(&mut conditional);
        crate::util::erase_vector(&mut candidates);

        // Unassign additionally assigned literals.
        let mut additionally_unassigned: usize = 0;
        while self.trail.len() > initial_trail_level {
            let lit = self.trail.pop().unwrap();
            self.condition_unassign(lit);
            additionally_unassigned += 1;
        }
        crate::LOG!(
            "unassigned {} additionally assigned literals",
            additionally_unassigned
        );
        debug_assert!(additionally_unassigned == additionally_assigned);

        if self.level > initial_level {
            crate::LOG!("reset condition decision level");
            self.level = initial_level;
        }

        self.reset_occs();
        self.delete_garbage_clauses();

        // Reassign previously assigned variables again.
        crate::LOG!("reassigning previously assigned variables");
        for i in 0..initial_trail_level {
            let lit = self.trail[i];
            let tmp = self.val(lit);
            debug_assert!(tmp >= 0);
            if tmp == 0 {
                self.condition_assign(lit);
            }
        }

        #[cfg(debug_assertions)]
        {
            for i in 0..self.trail.len() {
                let lit = self.trail[i];
                debug_assert!(self.marked_lit(lit) == 0);
            }
        }

        self.unprotect_reasons();

        let _ = (props, untried); // Only used in PHASE! messages above.
        blocked
    }

    /*------------------------------------------------------------------------*/

    pub fn condition(&mut self, update_limits: bool) {
        if self.unsat {
            return;
        }
        if self.terminated_asynchronously() {
            return;
        }
        if self.stats.clauses_now_irr == 0 {
            return;
        }

        // MODE_SCOPE_SIMPLIFY (CONDITION): pause Search, enter
        // Condition and Simplify; restore the saved bits afterwards.
        // PROFILE_SCOPE_SIMPLIFY (condition) is not ported yet.
        let saved_mode = self.mode;
        self.reset_mode(Mode::Search);
        self.set_mode(Mode::Condition);
        self.set_mode(Mode::Simplify);

        self.stats.conditionings += 1;

        // Propagation limit to avoid too much work in 'condition'.
        let mut limit = self.stats.propagations_search;
        limit *= self.opts.conditioneffort as i64;
        limit /= 1000;
        if limit < self.opts.conditionmineff as i64 {
            limit = self.opts.conditionmineff as i64;
        }
        if limit > self.opts.conditionmaxeff as i64 {
            limit = self.opts.conditionmaxeff as i64;
        }
        debug_assert!(self.stats.clauses_now_irr != 0);
        limit = (limit as f64 * 2.0 * self.stats.vars_active as f64
            / self.stats.clauses_now_irr as f64) as i64;
        limit = std::cmp::max(limit, 2 * self.stats.vars_active);

        crate::PHASE!(
            "condition",
            self.stats.conditionings,
            "started after {} conflicts limited by {} propagations",
            self.stats.conflicts,
            limit
        );

        let blocked = self.condition_round(limit);
        self.report('g', if blocked == 0 { 1 } else { 0 });

        if update_limits {
            let delta = self.opts.conditionint as i64 * (self.stats.conditionings + 1);
            self.lim.condition = self.stats.conflicts + delta;

            crate::PHASE!(
                "condition",
                self.stats.conditionings,
                "next limit at {} after {} conflicts",
                self.lim.condition,
                delta
            );
        }

        self.mode = saved_mode;
    }
}

/*========================================================================*/

#[cfg(test)]
mod tests {
    use super::*;
    use crate::internal::Vals;
    use crate::flags::Flags;
    use crate::var::Var;

    /// Minimal 'Internal' setup sufficient for conditioning (identity
    /// external mapping, all variables active, saved phases zero).
    fn new_internal(max_var: i32) -> Internal {
        let mut internal = Internal::default();
        let nvars = (max_var + 1) as usize;
        internal.max_var = max_var;
        internal.vals = Vals::new(nvars);
        internal.marks = vec![0i8; nvars];
        internal.ftab = vec![Flags::default(); nvars];
        for f in internal.ftab.iter_mut() {
            f.status = Flags::ACTIVE;
        }
        internal.vtab = vec![Var::default(); nvars];
        internal.i2e = (0..nvars).map(|i| i as i32).collect();
        internal.phases.saved = vec![0i8; nvars];
        internal.phases.best = vec![0i8; nvars];
        internal.phases.forced = vec![0i8; nvars];
        internal.phases.prev = vec![0i8; nvars];
        internal.phases.target = vec![0i8; nvars];
        internal.stats.vars_active = max_var as i64;
        internal.opts.quiet = 1;
        internal
    }

    fn add_clause(internal: &mut Internal, literals: Vec<i32>) -> *mut Clause {
        internal.clause_id += 1;
        let id = internal.clause_id;
        let c = Clause::new_alloc(id, false, 0, &literals);
        // SAFETY: 'c' was just allocated by 'new_alloc'.
        let size = unsafe { ClauseRef::from_raw(c) }.size();
        internal.clauses.push(c);
        internal.stats.clauses_now_total += 1;
        internal.stats.clauses += 1;
        internal.stats.irredundant_literals += size as i64;
        internal.stats.clauses_now_irr += 1;
        internal.stats.clauses_irredundant += 1;
        c
    }

    fn drop_clauses(internal: &Internal) {
        for &c in internal.clauses.iter() {
            unsafe { crate::clause::Clause::free_alloc(c) };
        }
    }

    fn assign(internal: &mut Internal, lit: i32, level: i32) {
        internal.set_val(lit, 1);
        internal.var_mut(lit).level = level;
        internal.trail.push(lit);
    }

    /// Assignment '1', '-2' at level 1 (plus the additionally assigned
    /// '3' during the round); '(-1 2)' seeds the conditional part
    /// '{1, -2}' and '(1 3)' is the (globally blocked) candidate.
    fn setup_blocking_example(internal: &mut Internal) {
        assign(internal, 1, 1);
        assign(internal, -2, 1);
        internal.level = 1;
        internal.phases.saved[3] = 1;
        add_clause(internal, vec![-1, 2]);
        add_clause(internal, vec![1, 3]);
    }

    #[test]
    fn test_conditioning_predicate() {
        let mut internal = new_internal(4);
        internal.opts.condition = 1;
        internal.opts.inprocessing = 1;
        internal.lim.condition = 10;
        internal.stats.conflicts = 9;
        assert!(!internal.conditioning());

        internal.stats.conflicts = 10;
        assert!(!internal.conditioning()); // Still level 0.

        internal.level = 1;
        assert!(!internal.conditioning()); // No irredundant clauses yet.

        internal.stats.clauses_now_irr = 2;
        assert!(internal.conditioning());

        // Main heuristic: level not above the moving average jump level.
        internal.averages.current.jump.value = 2.0;
        assert!(!internal.conditioning());
        internal.averages.current.jump.value = 0.0;

        internal.opts.condition = 0;
        assert!(!internal.conditioning());
    }

    #[test]
    fn test_conditional_and_candidate_marks() {
        let mut internal = new_internal(3);
        assign(&mut internal, 1, 1);
        assign(&mut internal, -2, 1);

        assert!(internal.is_autarky_literal(1));
        assert!(internal.is_autarky_literal(-2));
        assert!(!internal.is_autarky_literal(-1));
        assert!(!internal.is_conditional_literal(1));

        internal.mark_as_conditional_literal(1);
        assert!(internal.is_conditional_literal(1));
        assert!(!internal.is_autarky_literal(1));
        assert!(internal.is_autarky_literal(-2));

        // The candidate marking (bits 6/7) and the conditional bit
        // (bit 0) of 'marks' coexist.
        internal.mark_in_candidate_clause(1);
        assert!(internal.is_in_candidate_clause(1));
        assert!(!internal.is_in_candidate_clause(-1));
        assert!(internal.is_conditional_literal(1));

        internal.mark_in_candidate_clause(-2);
        assert!(internal.is_in_candidate_clause(-2));
        assert!(!internal.is_in_candidate_clause(2));

        internal.unmark_in_candidate_clause(1);
        assert!(!internal.is_in_candidate_clause(1));
        assert!(internal.is_conditional_literal(1)); // Bit 0 preserved.

        internal.unmark_as_conditional_literal(1);
        assert!(!internal.is_conditional_literal(1));
        assert!(internal.is_autarky_literal(1));
        internal.unmark_in_candidate_clause(-2);

        internal.condition_unassign(1);
        assert_eq!(internal.val(1), 0);
        assert_eq!(internal.val(-1), 0);
        assert!(!internal.is_autarky_literal(1));
        internal.condition_assign(1);
        assert!(internal.val(1) > 0);
    }

    #[test]
    fn test_condition_round_blocks_globally_blocked_clause() {
        let mut internal = new_internal(3);
        setup_blocking_example(&mut internal);

        let blocked = internal.condition_round(1000);
        assert_eq!(blocked, 1);
        assert_eq!(internal.stats.conditioned, 1);
        assert_eq!(internal.stats.condition_candidates, 1);
        // Both initial conditionals (1 and -2) were unassigned and
        // processed against (empty) occurrence lists.
        assert_eq!(internal.stats.condition_propagated, 2);
        assert_eq!(internal.stats.condition_pre_assign, 3);
        assert_eq!(internal.stats.condition_pre_cond, 2);
        assert_eq!(internal.stats.condition_pre_autarky, 1);
        assert_eq!(internal.stats.condition_active, 3);
        // Fix-point sizes: only the autarky literal 3 remains.
        assert_eq!(internal.stats.conditioned_assign, 1);
        assert_eq!(internal.stats.conditioned_cond, 0);
        assert_eq!(internal.stats.conditioned_autarky, 1);
        assert_eq!(internal.stats.conditioned_initial, 3);

        // The candidate clause was marked garbage and collected; the
        // seeding clause remains.
        assert_eq!(internal.clauses.len(), 1);
        assert_eq!(
            unsafe { ClauseRef::from_raw(internal.clauses[0]) }
                .lits_iter()
                .collect::<Vec<_>>(),
            vec![-1, 2]
        );
        assert!(!unsafe { ClauseRef::from_raw(internal.clauses[0]) }.garbage());

        // The original assignment and decision level are restored and
        // no marks are left behind.
        assert_eq!(internal.trail, vec![1, -2]);
        assert_eq!(internal.level, 1);
        assert!(internal.val(1) > 0);
        assert!(internal.val(-2) > 0);
        assert_eq!(internal.val(3), 0);
        assert_eq!(internal.marked_lit(1), 0);
        assert_eq!(internal.marked_lit(-2), 0);
        assert_eq!(internal.marked_lit(3), 0);
        assert!(!internal.protected_reasons);
        assert!(internal.otab.is_empty());

        // Extension stack (identity external mapping): 0, witness
        // cube {3}, 0, id (0, 2), 0, clause literals {1, 3}.
        assert_eq!(internal.extension, vec![0, 3, 0, 0, 2, 0, 1, 3]);
        assert!(internal.marked_ext(&internal.witness, 3));

        drop_clauses(&internal);
    }

    #[test]
    fn test_condition_round_without_autarky_restores_assignment() {
        let mut internal = new_internal(3);
        assign(&mut internal, 1, 1);
        assign(&mut internal, -2, 1);
        internal.level = 1;
        internal.phases.saved[3] = 1;
        add_clause(&mut internal, vec![-1, 2]);
        add_clause(&mut internal, vec![1, 2]);

        // Candidate '(1 2)': '1' is conditional and '2' is false, so
        // there is no initial autarky literal and nothing is blocked.
        let blocked = internal.condition_round(1000);
        assert_eq!(blocked, 0);
        assert_eq!(internal.stats.conditioned, 0);
        assert_eq!(internal.stats.condition_candidates, 0);
        assert_eq!(internal.clauses.len(), 2);
        assert!(internal.clauses
            .iter()
            .all(|&c| !unsafe { ClauseRef::from_raw(c) }.garbage()));
        assert_eq!(internal.trail, vec![1, -2]);
        assert_eq!(internal.level, 1);
        assert!(internal.val(1) > 0);
        assert!(internal.val(-2) > 0);
        assert_eq!(internal.val(3), 0);
        assert_eq!(internal.marked_lit(1), 0);
        assert_eq!(internal.marked_lit(-2), 0);
        assert_eq!(internal.marked_lit(3), 0);
        assert!(!internal.protected_reasons);
        assert!(internal.extension.is_empty());

        drop_clauses(&internal);
    }

    #[test]
    fn test_condition_wrapper_updates_limit_and_restores_mode() {
        let mut internal = new_internal(3);
        setup_blocking_example(&mut internal);
        internal.stats.propagations_search = 10000;
        internal.opts.conditioneffort = 100;
        internal.opts.conditionmineff = 0;
        internal.opts.conditionmaxeff = 10000000;
        internal.opts.conditionint = 10000;
        assert!(internal.in_mode(Mode::Search));

        internal.condition(true);

        assert_eq!(internal.stats.conditionings, 1);
        assert_eq!(internal.stats.conditioned, 1);
        // delta = conditionint * (conditionings + 1) = 10000 * 2.
        assert_eq!(internal.lim.condition, 20000);
        assert!(!internal.in_mode(Mode::Condition));
        assert!(!internal.in_mode(Mode::Simplify));
        assert!(internal.in_mode(Mode::Search));
        assert_eq!(internal.trail, vec![1, -2]);

        drop_clauses(&internal);
    }
}
