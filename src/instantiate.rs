// Ported from legacy/src/instantiate.cpp and legacy/src/instantiate.hpp

use crate::clause::{Clause, ClauseRef};
use crate::internal::Internal;

// This provides an implementation of variable instantiation, a technique
// for removing literals with few occurrence (see also 'instantiate.hpp').

/// A literal clause candidate pair ('Instantiator::Candidate' in C++).
///
/// The literal is the candidate for instantiation, 'clause' is the clause
/// it occurs in, 'size' is the size of that clause and 'negoccs' the
/// number of negative occurrences of the literal.
#[derive(Clone, Copy)]
pub struct Candidate {
    pub lit: i32,
    pub size: i32,
    pub negoccs: usize,
    pub clause: *mut Clause,
}

impl Candidate {
    pub fn new(l: i32, c: *mut Clause, s: i32, n: usize) -> Self {
        Candidate {
            lit: l,
            size: s,
            negoccs: n,
            clause: c,
        }
    }
}

/// The set of literal clause candidate pairs which are tried to be
/// instantiated ('Instantiator' in C++).
pub struct Instantiator {
    pub candidates: Vec<Candidate>,
}

impl Instantiator {
    pub fn new() -> Self {
        Instantiator {
            candidates: Vec::new(),
        }
    }

    pub fn candidate(&mut self, l: i32, c: *mut Clause, s: i32, n: usize) {
        self.candidates.push(Candidate::new(l, c, s, n));
    }

    pub fn is_empty(&self) -> bool {
        self.candidates.is_empty()
    }
}

impl Default for Instantiator {
    fn default() -> Self {
        Self::new()
    }
}

impl Internal {
    /*------------------------------------------------------------------------*/

    // This is the implementation of variable instantiation, a technique for
    // removing literals with few occurrences.  The set of literal clause
    // candidate pairs is collected at the end of a variable elimination
    // round ('elim_round') and tried before returning.
    //
    // Triggered at the end of a variable elimination round ('elim_round').

    pub fn collect_instantiation_candidates(&mut self, instantiator: &mut Instantiator) {
        debug_assert!(self.occurring());
        for idx in 1..=self.max_var {
            if self.frozen(idx) {
                continue;
            }
            if !self.active(idx) {
                continue;
            }
            if self.flags(idx).elim {
                continue; // BVE attempt pending
            }
            for sign in [-1i32, 1] {
                let lit = sign * idx;
                if self.noccs_of(lit) > self.opts.instantiateocclim as i64 {
                    continue;
                }
                // The number of negative occurrences of the literal is the
                // size of the occurrence list of its negation.  It does not
                // change while we iterate over the occurrence list of 'lit'
                // and thus can be computed once before the loop.
                let negoccs = self.occs(-lit).len();
                let os = self.occs(lit).clone();
                for &c in os.iter() {
                    // SAFETY: 'c' is a live clause in an occurrence list;
                    // the accesses below only read its header and
                    // literals.
                    let c_ref = unsafe { ClauseRef::from_raw(c) };
                    if c_ref.garbage() {
                        continue;
                    }
                    if self.opts.instantiateonce != 0 && c_ref.instantiated() {
                        continue;
                    }
                    if c_ref.size() < self.opts.instantiateclslim {
                        continue;
                    }
                    let mut satisfied = false;
                    let mut unassigned = 0;
                    for other in c_ref.lits_iter() {
                        let tmp = self.val(other);
                        if tmp > 0 {
                            satisfied = true;
                        }
                        if tmp == 0 {
                            unassigned += 1;
                        }
                    }
                    if satisfied {
                        continue;
                    }
                    if unassigned < 3 {
                        continue; // avoid learning units
                    }
                    crate::LOG!(
                        c,
                        "instantiation candidate literal {} with {} negative occurrences in",
                        lit,
                        negoccs
                    );
                    instantiator.candidate(lit, c, c_ref.size(), negoccs);
                }
            }
        }
    }

    /*------------------------------------------------------------------------*/

    // Specialized propagation and assignment routines for instantiation.

    /// Assign a literal during instantiation ('inst_assign' in C++).
    ///
    /// In contrast to 'search_assign' this does not keep track of the
    /// assignment level or a reason clause, since the assignments are
    /// undone right after the instantiation attempt anyway.
    pub fn inst_assign(&mut self, lit: i32) {
        crate::LOG!("instantiate assign {}", lit);
        debug_assert!(self.val(lit) == 0);
        debug_assert!((self.num_assigned as i64) < self.max_var as i64);
        self.num_assigned += 1;
        self.set_val(lit, 1);
        self.trail.push(lit);
    }

    /// Specialized propagation routine for instantiation ('inst_propagate' in
    /// C++, adapted from 'propagate').
    ///
    /// Conflict analysis is only needed to do valid resolution proofs.
    /// We remember propagated clauses in order of assignment (in 'inst_chain')
    /// which allows us to do a variant of conflict analysis if the
    /// instantiation attempt succeeds.
    pub fn inst_propagate(&mut self) -> bool {
        // START (propagate): time profiling is not ported yet.
        let before = self.propagated as i64;
        let mut ok = true;
        while ok && self.propagated != self.trail.len() {
            let lit = -self.trail[self.propagated];
            self.propagated += 1;
            crate::LOG!("instantiate propagating {}", -lit);
            let widx = self.vlit(lit);

            // The watch list is taken out of the watch table to allow
            // modifying 'self' (assignments, other watch lists) while
            // compacting this list in place.
            let mut ws = std::mem::take(&mut self.wtab[widx]);

            let eow = ws.len();
            let mut i: usize = 0;
            let mut j: usize = 0;

            while i != eow {
                let w = ws[i];
                i += 1;
                ws[j] = w;
                j += 1;
                let b = self.val(w.blit);
                if b > 0 {
                    continue;
                }
                if w.binary() {
                    if b < 0 {
                        ok = false;
                        crate::LOG!(w.clause, "conflict");
                        if self.lrat {
                            self.inst_chain.push(w.clause);
                        }
                        break;
                    } else {
                        if self.lrat {
                            self.inst_chain.push(w.clause);
                        }
                        self.inst_assign(w.blit);
                    }
                } else {
                    let clause = w.clause;

                    // The literals of the clause are accessed through a raw
                    // pointer, since the clause is only modified in place
                    // (its size never changes during propagation).
                    //
                    let lits: *mut i32 = unsafe { (*clause).lits_mut().as_mut_ptr() };
                    // SAFETY: 'clause' is a live watched clause owned by
                    // the solver; the reads below only inspect its header,
                    // and 'set_pos' writes just the header field (no
                    // '&mut Clause' is held across them).
                    let clause_ref = unsafe { ClauseRef::from_raw(clause) };

                    // Simplify code by forcing 'lit' to be the second literal
                    // in the clause.
                    //
                    let other = unsafe { *lits } ^ unsafe { *lits.add(1) } ^ lit;
                    unsafe {
                        *lits = other;
                        *lits.add(1) = lit;
                    }
                    let u = self.val(other); // value of the other watch

                    if u > 0 {
                        ws[j - 1].blit = other; // satisfied, just replace blit
                    } else {
                        // This follows Ian Gent's (JAIR'13) idea of saving the
                        // position of the last watch replacement.  In essence
                        // it needs two copies of the default search for a
                        // watch replacement (in essence the code in the
                        // 'if (v < 0) { ... }' block below), one starting at
                        // the saved position until the end of the clause and
                        // then if that one failed to find a replacement
                        // another one starting at the first non-watched
                        // literal until the saved position.

                        let size = clause_ref.size() as usize;
                        let middle = clause_ref.pos() as usize;
                        let mut k = middle;

                        // Find replacement watch 'r' at position 'k' with
                        // value 'v'.
                        let mut r: i32 = 0;
                        let mut v: i8 = -1;

                        while k != size {
                            r = unsafe { *lits.add(k) };
                            v = self.val(r);
                            if v < 0 {
                                k += 1;
                            } else {
                                break;
                            }
                        }

                        if v < 0 {
                            // need second search starting at the head?

                            k = 2;
                            while k != middle {
                                r = unsafe { *lits.add(k) };
                                v = self.val(r);
                                if v < 0 {
                                    k += 1;
                                } else {
                                    break;
                                }
                            }
                        }

                        clause_ref.set_pos(k as i32); // always save position

                        debug_assert!(2 <= k);
                        debug_assert!(k <= size);

                        if v > 0 {
                            // Replacement satisfied, so just replace 'blit'.

                            ws[j - 1].blit = r;
                        } else if v == 0 {
                            // Found new unassigned replacement literal to be
                            // watched.

                            crate::LOG!(clause, "unwatch {} in", r);

                            unsafe {
                                *lits.add(1) = r;
                                *lits.add(k) = lit;
                            }

                            self.watch_literal(r, lit, clause);

                            j -= 1; // Drop this watch from the watch list of 'lit'.
                        } else if u == 0 {
                            debug_assert!(v < 0);

                            // The other watch is unassigned ('!u') and all
                            // other literals assigned to false (still
                            // 'v < 0'), thus we found a unit.
                            //
                            if self.lrat {
                                self.inst_chain.push(clause);
                            }
                            self.inst_assign(other);
                        } else {
                            debug_assert!(u < 0);
                            debug_assert!(v < 0);

                            // The other watch is assigned false ('u < 0') and
                            // all other literals as well (still 'v < 0'),
                            // thus we found a conflict.
                            //
                            if self.lrat {
                                self.inst_chain.push(clause);
                            }
                            crate::LOG!(clause, "conflict");
                            ok = false;
                            break;
                        }
                    }
                }
            }

            if j != i {
                while i != eow {
                    ws[j] = ws[i];
                    j += 1;
                    i += 1;
                }
                ws.truncate(j);
            }

            self.wtab[widx] = ws;
        }
        let delta = self.propagated as i64 - before;
        self.stats.propagations_inst += delta;
        self.stats.propagations += delta;
        // STOP (propagate): time profiling is not ported yet.
        ok
    }

    /*------------------------------------------------------------------------*/

    // Remove the watches of a clause ('unwatch_clause' in C++).

    fn unwatch_clause(&mut self, c: *mut Clause) {
        // SAFETY: 'c' is a live clause owned by the solver; only its first
        // two literals are read.
        let c = unsafe { ClauseRef::from_raw(c) };
        let l0 = c.lit(0);
        let l1 = c.lit(1);
        crate::watch::remove_watch(self.watches(l0), c.as_ptr());
        crate::watch::remove_watch(self.watches(l1), c.as_ptr());
    }

    /*------------------------------------------------------------------------*/

    // This is the instantiation attempt ('instantiate_candidate' in C++).

    pub fn instantiate_candidate(&mut self, lit: i32, c: *mut Clause) -> bool {
        self.stats.instantiate_tried += 1;
        // SAFETY: 'c' is a live candidate clause owned by the solver; the
        // header reads below and the literal snapshot stay valid across
        // the in-place modifications of this function (the allocation is
        // never freed here).
        let c_ref = unsafe { ClauseRef::from_raw(c) };
        if c_ref.garbage() {
            return false;
        }
        debug_assert!(self.level == 0);
        let mut found = false;
        let mut satisfied = false;
        let mut inactive = false;
        let mut unassigned = 0;
        let literals: Vec<i32> = c_ref.lits_iter().collect();
        for &other in literals.iter() {
            if other == lit {
                found = true;
            }
            let tmp = self.val(other);
            if tmp > 0 {
                satisfied = true;
                break;
            }
            if tmp == 0 && !self.active(other) {
                inactive = true;
                break;
            }
            if tmp == 0 {
                unassigned += 1;
            }
        }
        if !found {
            return false;
        }
        if inactive {
            return false;
        }
        if satisfied {
            return false;
        }
        if unassigned < 3 {
            return false;
        }
        let before = self.trail.len();
        debug_assert!(self.propagated == before);
        debug_assert!(self.active(lit));
        debug_assert!(self.inst_chain.is_empty());
        crate::LOG!(c, "trying to instantiate {} in", lit);
        debug_assert!(!c_ref.garbage());
        unsafe { (*c).set_instantiated(true) };
        debug_assert!(self.lrat_chain.is_empty());
        self.level += 1;
        self.inst_assign(lit); // Assume 'lit' to true.
        for &other in literals.iter() {
            if other == lit {
                continue;
            }
            let tmp = self.val(other);
            if tmp != 0 {
                debug_assert!(tmp < 0);
                continue;
            }
            self.inst_assign(-other); // Assume other to false.
        }
        let ok = self.inst_propagate(); // Propagate.
        debug_assert!(self.lrat_chain.is_empty()); // chain will be built here
        if ok {
            self.inst_chain.clear();
        } else if self.lrat {
            // analyze conflict for lrat
            debug_assert!(!self.inst_chain.is_empty());
            let reason = self.inst_chain.pop().unwrap();
            // SAFETY: 'reason' is a live reason clause owned by the solver;
            // only its id and literals are read.
            let reason_ref = unsafe { ClauseRef::from_raw(reason) };
            self.lrat_chain.push(reason_ref.id());
            for other in reason_ref.lits_iter() {
                debug_assert!(!self.flags(other).seen);
                self.flags_mut(other).seen = true;
                self.analyzed.push(other);
            }
        }
        while self.trail.len() > before {
            // Backtrack.
            let other = *self.trail.last().unwrap();
            crate::LOG!("instantiate unassign {}", other);
            self.trail.pop();
            debug_assert!(self.val(other) > 0);
            self.num_assigned -= 1;
            self.set_val(other, 0);
            // this is a variant of conflict analysis which is only needed for lrat
            if !ok && !self.inst_chain.is_empty() && self.lrat {
                if self.flags(other).seen {
                    let reason = *self.inst_chain.last().unwrap();
                    // SAFETY: 'reason' is a live reason clause owned by the
                    // solver; only its id and literals are read.
                    let reason_ref = unsafe { ClauseRef::from_raw(reason) };
                    self.lrat_chain.push(reason_ref.id());
                    for o in reason_ref.lits_iter() {
                        if self.flags(o).seen {
                            continue;
                        }
                        self.flags_mut(o).seen = true;
                        self.analyzed.push(o);
                    }
                    self.flags_mut(other).seen = false;
                }
                self.inst_chain.pop();
            }
        }
        debug_assert!(self.inst_chain.is_empty());
        // post processing step for lrat
        if !ok && self.lrat {
            if self.flags(lit).seen {
                self.lrat_chain.push(c_ref.id());
            }
            for &other in literals.iter() {
                self.flags_mut(other).seen = false;
            }
            let analyzed = std::mem::take(&mut self.analyzed);
            for &other in analyzed.iter() {
                if !self.flags(other).seen {
                    self.flags_mut(other).seen = true;
                    continue;
                }
                let id = self.unit_id(-other);
                self.lrat_chain.push(id);
            }
            self.analyzed = analyzed;
            self.clear_analyzed_literals();
            self.lrat_chain.reverse();
        }
        debug_assert!(self.analyzed.is_empty());
        self.propagated = before;
        debug_assert!(self.level == 1);
        self.level = 0;
        if ok {
            debug_assert!(self.lrat_chain.is_empty());
            crate::LOG!("instantiation failed");
            return false;
        }
        self.unwatch_clause(c);
        crate::LOG!("instantiate proof chain");
        self.strengthen_clause(c, lit);
        self.watch_clause(c);
        self.lrat_chain.clear();
        debug_assert!(c_ref.size() > 1);
        crate::LOG!("instantiation succeeded");
        self.stats.instantiated += 1;
        true
    }

    /*------------------------------------------------------------------------*/

    // Try to instantiate all candidates collected before through the
    // 'collect_instantiation_candidates' routine ('instantiate' in C++).

    pub fn instantiate(&mut self, instantiator: &mut Instantiator) {
        debug_assert!(self.opts.instantiate != 0);
        // START (instantiate): time profiling is not ported yet.
        self.stats.instantiations += 1;
        let candidates = instantiator.candidates.len() as i64;
        let mut tried = 0i64;
        let mut instantiated = 0i64;
        self.init_watches();
        self.connect_watches(false);
        if self.propagated < self.trail.len() {
            if !self.propagate() {
                crate::LOG!("propagation after connecting watches failed");
                self.learn_empty_clause();
                debug_assert!(self.unsat);
            }
        }
        crate::PHASE!(
            "instantiate",
            self.stats.instantiations,
            "attempting to instantiate {} candidate literal clause pairs",
            candidates
        );
        while !self.unsat
            && !self.terminated_asynchronously()
            && !instantiator.candidates.is_empty()
        {
            let cand = instantiator.candidates.pop().unwrap();
            tried += 1;
            if !self.active(cand.lit) {
                continue;
            }
            crate::LOG!(
                cand.clause,
                "trying to instantiate {} with {} negative occurrences in",
                cand.lit,
                cand.negoccs
            );
            if !self.instantiate_candidate(cand.lit, cand.clause) {
                continue;
            }
            instantiated += 1;
            crate::VERBOSE!(
                2,
                "instantiation {} ({:.1}%) succeeded ({:.1}%) with {} negative occurrences in size {} clause",
                tried,
                crate::util::percent(tried as f64, candidates as f64),
                crate::util::percent(instantiated as f64, tried as f64),
                cand.negoccs,
                cand.size
            );
        }
        crate::PHASE!(
            "instantiate",
            self.stats.instantiations,
            "instantiated {} candidate successfully out of {} tried {:.1}%",
            instantiated,
            tried,
            crate::util::percent(instantiated as f64, tried as f64)
        );
        self.report('I', if instantiated == 0 { 1 } else { 0 });
        self.reset_watches();
        // STOP (instantiate): time profiling is not ported yet.
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::internal::Vals;
    use crate::flags::Flags;
    use crate::var::Var;

    /// Minimal 'Internal' setup which is sufficient for the instantiation
    /// rounds (no assignments, all variables active).
    fn new_internal(max_var: i32) -> Internal {
        let mut internal = Internal::default();
        let nvars = (max_var + 1) as usize;
        internal.max_var = max_var;
        internal.vsize = nvars;
        // The values of the literals in the range '[-max_var,max_var]' are
        // accessed through 'vals' which is shifted accordingly.
        internal.vals = Vals::new(nvars);
        internal.marks = vec![0i8; nvars];
        internal.ftab = vec![Flags::default(); nvars];
        internal.vtab = vec![Var::default(); nvars];
        internal.stats.vars_active = max_var as i64;
        internal
    }

    /// Make all variables active and clear the 'elim' flag (which is set
    /// for all variables by default and would otherwise skip them).
    fn activate_all(internal: &mut Internal) {
        for idx in 1..=internal.max_var {
            let f = internal.flags_mut(idx);
            f.status = Flags::ACTIVE;
            f.elim = false;
        }
    }

    fn add_clause(internal: &mut Internal, redundant: bool, literals: Vec<i32>) -> *mut Clause {
        internal.clause_id += 1;
        let id = internal.clause_id;
        let c = Clause::new_alloc(id, redundant, 0, &literals);
        // SAFETY: 'c' was just allocated by 'new_alloc'.
        let size = unsafe { ClauseRef::from_raw(c) }.size();
        internal.clauses.push(c);
        internal.stats.clauses_now_total += 1;
        internal.stats.clauses += 1;
        if redundant {
            internal.stats.clauses_now_red += 1;
            internal.stats.clauses_redundant += 1;
        } else {
            internal.stats.irredundant_literals += size as i64;
            internal.stats.clauses_now_irr += 1;
            internal.stats.clauses_irredundant += 1;
        }
        c
    }

    fn literals_of(c: *mut Clause) -> Vec<i32> {
        // SAFETY: 'c' is a live clause owned by the caller.
        unsafe { ClauseRef::from_raw(c) }.lits_iter().collect()
    }

    /// Connect the occurrence lists and the one-sided occurrence counters
    /// as it is done at the end of a variable elimination round.
    fn connect_occs(internal: &mut Internal) {
        if internal.occurring() {
            internal.reset_occs();
        }
        if !internal.ntab.is_empty() {
            internal.reset_noccs();
        }
        internal.init_occs();
        internal.init_noccs();
        let clauses = internal.clauses.clone();
        for c in clauses {
            // SAFETY: 'c' is a live clause owned by the solver.
            let c_ref = unsafe { ClauseRef::from_raw(c) };
            if c_ref.garbage() {
                continue;
            }
            for lit in c_ref.lits_iter() {
                internal.occs(lit).push(c);
                *internal.noccs(lit) += 1;
            }
        }
    }

    #[test]
    fn test_collect_instantiation_candidates() {
        let mut internal = new_internal(3);
        activate_all(&mut internal);
        let c = add_clause(&mut internal, false, vec![1, 2, 3]);
        connect_occs(&mut internal);

        let mut instantiator = Instantiator::new();
        internal.collect_instantiation_candidates(&mut instantiator);

        // All three literals of the clause occur only once and the clause
        // is large enough, thus all of them are candidates.
        assert_eq!(instantiator.candidates.len(), 3);
        let lits: Vec<i32> = instantiator.candidates.iter().map(|c| c.lit).collect();
        assert_eq!(lits, vec![1, 2, 3]);
        for cand in instantiator.candidates.iter() {
            assert_eq!(cand.clause, c);
            assert_eq!(cand.size, 3);
            assert_eq!(cand.negoccs, 0);
        }

        unsafe { crate::clause::Clause::free_alloc(c) };
    }

    #[test]
    fn test_collect_instantiation_candidates_respects_limits() {
        let mut internal = new_internal(3);
        activate_all(&mut internal);
        // The clause is too small ('instantiateclslim' is three by default).
        let c = add_clause(&mut internal, false, vec![1, 2]);
        connect_occs(&mut internal);

        let mut instantiator = Instantiator::new();
        internal.collect_instantiation_candidates(&mut instantiator);
        assert!(instantiator.is_empty());

        // Now the literals '1' and '2' occur twice, which is more than the
        // default occurrence limit of one, but the literal '3' still occurs
        // only once and is thus a candidate in the larger clause.
        let d = add_clause(&mut internal, false, vec![1, 2, 3]);
        connect_occs(&mut internal);
        let mut instantiator = Instantiator::new();
        internal.collect_instantiation_candidates(&mut instantiator);
        assert_eq!(instantiator.candidates.len(), 1);
        assert_eq!(instantiator.candidates[0].lit, 3);
        assert_eq!(instantiator.candidates[0].clause, d);
        assert_eq!(instantiator.candidates[0].size, 3);

        unsafe {
            crate::clause::Clause::free_alloc(c);
            crate::clause::Clause::free_alloc(d);
        }
    }

    /// The formula used in the following two tests consists of the clause
    /// '(1 2 3 4)' and the two binary clauses '(-1 5)' and '(-5 -1)'.
    /// Assuming '1' to be true and all other literals of the clause to be
    /// false immediately leads to a conflict and thus the literal '1' can be
    /// removed from the clause.
    fn new_instantiation_formula() -> (Internal, *mut Clause) {
        let mut internal = new_internal(5);
        activate_all(&mut internal);
        let c = add_clause(&mut internal, false, vec![1, 2, 3, 4]);
        add_clause(&mut internal, false, vec![-1, 5]);
        add_clause(&mut internal, false, vec![-5, -1]);
        (internal, c)
    }

    #[test]
    fn test_instantiate_candidate_succeeds() {
        let (mut internal, c) = new_instantiation_formula();
        internal.init_watches();
        internal.connect_watches(false);

        assert!(internal.instantiate_candidate(1, c));

        // The literal '1' has been removed from the clause.
        assert_eq!(unsafe { ClauseRef::from_raw(c) }.size(), 3);
        assert_eq!(literals_of(c), vec![2, 3, 4]);
        assert_eq!(internal.stats.instantiate_tried, 1);
        assert_eq!(internal.stats.instantiated, 1);
        assert_eq!(internal.stats.strengthened, 1);
        assert!(unsafe { ClauseRef::from_raw(c) }.instantiated());

        // The trail and the assignments have been restored.
        assert!(internal.trail.is_empty());
        assert_eq!(internal.num_assigned, 0);
        assert_eq!(internal.level, 0);
        assert_eq!(internal.val(1), 0);
    }

    #[test]
    fn test_instantiate_candidate_fails() {
        let mut internal = new_internal(3);
        activate_all(&mut internal);
        // Without any other clause assuming '1' does not lead to a conflict.
        let c = add_clause(&mut internal, false, vec![1, 2, 3]);
        internal.init_watches();
        internal.connect_watches(false);

        assert!(!internal.instantiate_candidate(1, c));

        // The clause is unchanged.
        assert_eq!(unsafe { ClauseRef::from_raw(c) }.size(), 3);
        assert_eq!(literals_of(c), vec![1, 2, 3]);
        assert_eq!(internal.stats.instantiate_tried, 1);
        assert_eq!(internal.stats.instantiated, 0);
        assert_eq!(internal.stats.strengthened, 0);
        assert!(internal.trail.is_empty());
        assert_eq!(internal.num_assigned, 0);
        assert_eq!(internal.level, 0);

        unsafe { crate::clause::Clause::free_alloc(c) };
    }

    #[test]
    fn test_instantiate_driver() {
        let (mut internal, c) = new_instantiation_formula();
        internal.opts.instantiate = 1;

        let mut instantiator = Instantiator::new();
        instantiator.candidate(1, c, 4, 0);

        internal.instantiate(&mut instantiator);

        assert_eq!(unsafe { ClauseRef::from_raw(c) }.size(), 3);
        assert_eq!(literals_of(c), vec![2, 3, 4]);
        assert_eq!(internal.stats.instantiate_tried, 1);
        assert_eq!(internal.stats.instantiated, 1);
        assert_eq!(internal.stats.instantiations, 1);
        assert!(instantiator.candidates.is_empty());
    }
}
