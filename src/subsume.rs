// Ported from legacy/src/subsume.cpp

use crate::bins::Bin;
use crate::clause::{Clause, ClauseRef};
use crate::internal::Internal;
use std::cmp::Ordering;

// This file implements a global forward subsumption algorithm, which is run
// frequently during search.  It works both on original (irredundant)
// clauses and on 'sticky' learned clauses which are likely to be kept.
// This is abstracted away in the 'likely_to_be_kept_clause' function, which
// implicitly relies on 'opts.reducetier1glue' (glucose level of clauses
// which are not reduced) as well as dynamically determined size and glucose
// level ('lim.keptglue' and 'lim.keptsize') of clauses kept in 'reduce'.
//
// Note, that 'forward' means that the clause from which the subsumption
// check is started is checked for being subsumed by other (smaller or equal
// size) clauses.  Since 'vivification' is an extended version of subsume,
// more powerful, but also slower, we schedule 'vivify' right after
// 'subsume', which in contrast to 'subsume' is not run until to completion.
//
// This implementation is inspired by Bayardo's SDM'11 analysis of our
// subsumption algorithm in our SATeLite preprocessor in the context of
// finding extremal sets in data mining and his suggested improvements.
//
// Our original subsumption algorithm in 'Quantor' and 'SATeLite' (and in
// MiniSAT and descendants) is based on backward subsumption.  It uses the
// observation that only the occurrence list of one literal of a clause has
// to be traversed in order to find all potential clauses which are subsumed
// by the candidate.  Thus the literal with the smallest number of
// occurrences is used.  However, that scheme requires to connect all
// literals of surviving clauses, while forward algorithms only need to
// connect one literal. On the other hand forward checking requires to
// traverse the occurrence lists of all literals of the candidate clause to
// find subsuming clauses.  During connecting the single literal (similar to
// the one-watch scheme by Lintao Zhang) one can connect a literal with a
// minimal number of occurrence so far, which implicitly also reduces future
// occurrence list traversal time.
//
// Also the actual subsumption check is cheaper since during backward
// checking the short subsuming candidate clause is marked and all the
// literals in the larger subsume candidate clauses have to be traversed,
// while for our forward approach the long subsumed candidate clause is only
// marked once, while the literals of the shorter subsuming clauses have to be
// checked.  We also use a fixed special more cache friendly data
// structure for binary clauses, to avoid traversing them directly.
//
// In our forward scheme it is still possible to skip occurrence lists of
// literals which were not added since the last subsumption round, since
// only those can contain subsuming candidates.  Actually, clauses which
// contain at least one literal, which was not added since the last
// subsumption round do not have to be connected at all, even though they
// might still be subsumed them self.
//
// Bayardo suggests to sort the literals in clauses and perform some kind of
// partial merge-sort, while we mark literals, but do sort literals during
// connecting a clause w.r.t. the number of occurrences, in order to find
// literals which do not occur in the subsumed candidate fast with high
// probability (less occurring literals have a higher chance).

/// The 'ClauseSize' struct of legacy/src/congruence.hpp, which is used to
/// schedule clauses in increasing order of their size.
#[derive(Clone, Copy)]
pub struct ClauseSize {
    pub size: usize,
    pub clause: *mut Clause,
}

impl Internal {
    /*------------------------------------------------------------------------*/

    // The 'dummy_binary' is used in 'try_to_subsume_clause' to fake a real
    // clause (which then can be used to subsume or strengthen the given
    // clause in one routine for both binary and non binary clauses).  This
    // fake binary clause is always kept non-redundant (and not-moved etc.)
    // due to the zero-initialization.  Only literals will be changed.
    //
    // In the C++ version this clause is allocated in the constructor of
    // 'Internal'; here it is allocated lazily on first use.  As in C++ it is
    // zero-initialized (except for its size) and only its literals are
    // changed later on.
    fn dummy_binary_clause(&mut self) -> *mut Clause {
        if self.dummy_binary.is_null() {
            let c = Clause::new_alloc(0, false, 0, &[0, 0]);
            unsafe { (*c).pos = 0 };
            self.dummy_binary = c;
        }
        self.dummy_binary
    }

    /*------------------------------------------------------------------------*/

    // This is the actual subsumption and strengthening check.  We assume that
    // all the literals of the candidate clause to be subsumed or strengthened
    // are marked, so we only have to check that all the literals of the
    // argument clause 'subsuming', which is checked for subsuming the
    // candidate clause 'subsumed', has all its literals marked (in the
    // correct phase).
    // If exactly one is in the opposite phase we can still strengthen the
    // candidate clause by this single literal which occurs in opposite phase.
    //
    // The result is INT_MIN if all literals are marked and thus the candidate
    // clause can be subsumed.  It is zero if neither subsumption nor
    // strengthening is possible.  Otherwise the candidate clause can be
    // strengthened and as a result the negation of the literal which can be
    // removed is returned.

    pub fn subsume_check(&mut self, subsuming: *mut Clause, subsumed: *mut Clause) -> i32 {
        // Only use 'subsumed' for these following assertion checks.  Otherwise we
        // only require that 'subsumed' has all its literals marked.
        //
        // SAFETY: both are live clauses owned by the solver; the accesses
        // below only read their headers (the rotation of 'subsuming'
        // literals stays a raw in-place write).
        let subsumed_ref = unsafe { ClauseRef::from_raw(subsumed) };
        let subsuming_ref = unsafe { ClauseRef::from_raw(subsuming) };
        debug_assert!(!subsumed_ref.garbage());
        debug_assert!(!subsuming_ref.garbage());
        debug_assert!(subsuming != subsumed);
        debug_assert!(subsuming_ref.size() <= subsumed_ref.size());

        self.stats.subsume_checks += 1;
        if subsuming_ref.size() == 2 {
            self.stats.subsume_checks_binary += 1;
        }

        let mut flipped: i32 = 0;
        let mut prev: i32 = 0;
        let mut failed = false;
        let size = subsuming_ref.size() as usize;

        // The literals of the subsuming clause are rotated while they are
        // checked (the last literal is moved to the front), which avoids
        // copying them around.  The set of literals is preserved though.
        {
            let literals = unsafe { (*subsuming).lits_mut() };
            for i in 0..size {
                if failed {
                    break;
                }
                let lit = literals[i];
                literals[i] = prev;
                prev = lit;
                let tmp = self.marked_lit(lit);
                if tmp == 0 {
                    failed = true;
                } else if tmp > 0 {
                    continue;
                } else if flipped != 0 {
                    failed = true;
                } else {
                    flipped = lit;
                }
            }
        }
        debug_assert!(prev != 0);
        unsafe {
            debug_assert!((*subsuming).lits()[0] == 0);
            (*subsuming).lits_mut()[0] = prev;
        }
        if failed {
            return 0;
        }

        if flipped == 0 {
            return i32::MIN; // subsumed!!
        } else if self.opts.subsumestr == 0 {
            return 0;
        } else {
            return flipped; // strengthen!!
        }
    }

    /*------------------------------------------------------------------------*/

    // Candidate clause 'subsumed' is subsumed by 'subsuming'.

    pub fn subsume_clause(&mut self, subsuming: *mut Clause, subsumed: *mut Clause) {
        self.stats.subsumed += 1;
        // SAFETY: both are live clauses owned by the solver; the accesses
        // below only read their headers.
        let subsuming_ref = unsafe { ClauseRef::from_raw(subsuming) };
        let subsumed_ref = unsafe { ClauseRef::from_raw(subsumed) };
        debug_assert!(subsuming_ref.size() <= subsumed_ref.size());
        crate::LOG!(subsumed, "subsumed");
        if subsumed_ref.redundant() {
            self.stats.subsumed_redundant += 1;
        } else {
            self.stats.subsumed_irredundant += 1;
        }
        if subsumed_ref.redundant() || !subsuming_ref.redundant() {
            self.mark_garbage(subsumed);
            return;
        }
        crate::LOG!("turning redundant subsuming clause into irredundant clause");
        unsafe { (*subsuming).set_redundant(false) };
        if self.proof != 0 {
            let id = subsuming_ref.id();
            let proof = self.proof as *mut crate::proof::Proof;
            unsafe { (*proof).strengthen(id) };
        }
        self.mark_garbage(subsumed);
        self.stats.clauses_now_irr += 1;
        self.stats.clauses_irredundant += 1;
        self.stats.irredundant_literals += subsuming_ref.size() as i64;
        debug_assert!(self.stats.clauses_now_red > 0);
        self.stats.clauses_now_red -= 1;
        debug_assert!(self.stats.clauses_redundant > 0);
        self.stats.clauses_redundant -= 1;
        // ... and keep 'stats.clauses'.
    }

    /*------------------------------------------------------------------------*/

    // Candidate clause 'c' is strengthened by removing 'lit'.

    pub fn strengthen_clause(&mut self, c: *mut Clause, lit: i32) {
        // SAFETY: 'c' is a live clause owned by the solver; the accesses
        // below only read its header (the literal removal is a raw write).
        let c_ref = unsafe { ClauseRef::from_raw(c) };
        let id = c_ref.id();
        if self.opts.check != 0 && self.is_external_forgettable(id) {
            self.mark_garbage_external_forgettable(id);
        }
        self.stats.strengthened += 1;
        debug_assert!(c_ref.size() > 2);
        crate::LOG!(c, "removing {} in", lit);
        if self.proof != 0 {
            crate::LOG!("strengthening clause with chain");
            let proof = self.proof as *mut crate::proof::Proof;
            unsafe { (*proof).strengthen_clause(c, lit, &self.lrat_chain) };
        }
        if !c_ref.redundant() {
            self.mark_removed(lit);
        }
        unsafe {
            let literals = (*c).lits_mut();
            let pos = literals.iter().position(|&l| l == lit);
            debug_assert!(pos.is_some());
            if let Some(pos) = pos {
                let len = literals.len();
                literals.copy_within(pos + 1..len, pos);
            }
        }
        let new_size = c_ref.size() - 1;
        let _ = self.shrink_clause(c, new_size);
        // bump_clause2 (c);
        crate::LOG!(c, "strengthened");
        if c_ref.size() == 2 {
            self.new_binary_since_dedup = true;
        }
        // TODO: external->check_shrunken_clause (c);
    }

    /*------------------------------------------------------------------------*/

    // Candidate clause 'c' is strengthened by removing 'lit' and all
    // fixed literals ('strengthen_clause_and_remove_units' in
    // legacy/src/subsume.cpp; formerly a private copy in 'vivify.rs',
    // which was identical in body, including the
    // 'new_binary_since_dedup' setting below).

    pub fn strengthen_clause_and_remove_units(&mut self, c: *mut Clause, lit: i32) {
        // SAFETY: 'c' is a live clause owned by the solver; the accesses
        // below only read its header and literals (the literal update is
        // a raw write through the existing unsafe block).
        let c_ref = unsafe { ClauseRef::from_raw(c) };
        let id = c_ref.id();
        if self.opts.check != 0 && self.is_external_forgettable(id) {
            self.mark_garbage_external_forgettable(id);
        }
        self.stats.strengthened += 1;
        debug_assert!(c_ref.size() > 2);
        crate::LOG!(c, "removing {} and units in", lit);
        // `old_lits` is iterated in place: the scan only reads it and
        // `fixed()` does not mutate this clause; `kept` (assigned into
        // the clause below) and the proof `clause` copy are separate
        // Vecs built during the scan, so no owned snapshot is needed.
        let mut clause: Vec<i32> = Vec::with_capacity(c_ref.size().max(0) as usize);
        let mut kept: Vec<i32> = Vec::with_capacity(c_ref.size().max(0) as usize);
        for other in c_ref.lits_iter() {
            clause.push(other);
            if other == lit {
                continue;
            }
            if self.fixed(other) != 0 {
                continue;
            }
            kept.push(other);
        }
        let new_size = kept.len() as i32;
        unsafe {
            // Copy the kept literals inline (the old 'Vec'
            // assignment left 'size' untouched; the
            // 'shrink_clause' below sets it to 'new_size').
            (*c).replace_lits(&kept);
        }
        self.shrink_clause(c, new_size);
        if self.proof != 0 {
            crate::LOG!("strengthening clause with chain");
            let proof = self.proof as *mut crate::proof::Proof;
            unsafe { (*proof).otfs_strengthen_clause(c, &clause, &self.lrat_chain) };
        }
        if !c_ref.redundant() {
            self.mark_removed(lit);
        }
        crate::LOG!(c, "strengthened");
        if c_ref.size() == 2 {
            self.new_binary_since_dedup = true;
        }
        // TODO: external->check_shrunken_clause (c);
    }

    /*------------------------------------------------------------------------*/

    // Find clauses connected in the occurrence lists 'occs' which subsume the
    // candidate clause 'c' given as first argument.  If this is the case the
    // clause is subsumed and the result is positive.   If the clause was
    // strengthened the result is negative.  Otherwise the candidate clause
    // can not be subsumed nor strengthened and zero is returned.

    pub fn try_to_subsume_clause(&mut self, c: *mut Clause, shrunken: &mut Vec<*mut Clause>) -> i32 {
        self.stats.subsume_tried += 1;
        debug_assert!(self.level == 0);
        crate::LOG!(c, "trying to subsume");

        self.mark_clause_literals(c); // signed!

        let mut d: *mut Clause = std::ptr::null_mut();
        let mut flipped: i32 = 0;

        // Bounded iteration during the scan: `subsume_check` rotates
        // the *subsuming* clause (never `c`, asserted unequal there)
        // and the binary path only rewrites the dummy clause; `c`
        // itself is strengthened/subsumed after the loop.
        let c_ref = unsafe { ClauseRef::from_raw(c) };

        for lit in c_ref.lits_iter() {
            // Only clauses which have a variable which has recently been added are
            // checked for being subsumed.  The idea is that all these newly added
            // clauses are candidates for subsuming the clause.  Then we also only
            // need to check occurrences of these variables.  The occurrence lists
            // of other literal do not have to be checked.
            //
            if !self.flags(lit).subsume {
                continue;
            }

            let mut sign: i32 = -1;
            while d.is_null() && sign <= 1 {
                // First we check against all binary clauses.  The other literals of
                // all binary clauses of 'sign*lit' are stored in one consecutive
                // array, which is way faster than storing clause pointers and
                // dereferencing them.  Since this binary clause array is also not
                // shrunken, we also can bail out earlier if subsumption or
                // strengthening is determined.
                //
                // In both cases the (self-)subsuming clause is stored in 'd', which
                // makes it nonzero and forces aborting both the outer and inner loop.
                // If the binary clause can strengthen the candidate clause 'c'
                // (through self-subsuming resolution), then 'filled' is set to the
                // literal which can be removed in 'c', otherwise to 'INT_MIN' which
                // is a non-valid literal.

                // Snapshot-length index loop, re-fetching the element
                // each iteration: the body only rewrites the dummy
                // clause and reads marks; it never pushes to this
                // `bins` list (pushes elsewhere cannot reallocate it).
                let bins_len = self.bins(sign * lit).len();
                let bins_ptr = self.bins(sign * lit).as_ptr();
                for bi in 0..bins_len {
                    let bin = unsafe { *bins_ptr.add(bi) };
                    let other = bin.lit;
                    let tmp = self.marked_lit(other);
                    if tmp == 0 {
                        continue;
                    }
                    if tmp < 0 && sign < 0 {
                        continue;
                    }
                    let dummy = self.dummy_binary_clause();
                    if tmp < 0 {
                        if sign < 0 {
                            continue; // tautological resolvent
                        }
                        unsafe {
                            (*dummy).lits_mut()[0] = lit;
                            (*dummy).lits_mut()[1] = other;
                        }
                        flipped = other;
                    } else {
                        unsafe {
                            (*dummy).lits_mut()[0] = sign * lit;
                            (*dummy).lits_mut()[1] = other;
                        }
                        flipped = if sign < 0 { -lit } else { i32::MIN };
                    }

                    // This dummy binary clauses is initialized in 'Internal::Internal'
                    // and only changes it literals in the lines above.   By using such
                    // a faked binary clause we can simply reuse 'subsume_clause' as
                    // well as the code around 'strengthen_clause' uniform for both real
                    // clauses and this special case for binary clauses

                    unsafe { (*dummy).id = bin.id };
                    d = dummy;

                    break;
                }

                if !d.is_null() {
                    break;
                }

                // In this second loop we check for larger than binary clauses to
                // subsume or strengthen the candidate clause.   This is more costly,
                // and needs a call to 'subsume_check'.  Otherwise the same contract
                // as above for communicating 'subsumption' or 'strengthening' to the
                // code after the loop is used.
                //
                // Snapshot-length index loop: `subsume_check` rotates
                // the candidate subsuming clause's literals in place
                // but never pushes to this `occs` list.
                let occs_len = self.occs(sign * lit).len();
                let occs_ptr = self.occs(sign * lit).as_ptr();
                for oi in 0..occs_len {
                    let e = unsafe { *occs_ptr.add(oi) };
                    // SAFETY: 'e' is a live clause in an occurrence list;
                    // only its header is read.
                    if unsafe { ClauseRef::from_raw(e) }.garbage() {
                        continue; // defensive: not needed
                    }
                    flipped = self.subsume_check(e, c);
                    if flipped == 0 {
                        continue;
                    }
                    d = e; // leave also outer loop
                    break;
                }

                sign += 2;
            }

            if !d.is_null() {
                break;
            }
        }

        self.unmark_clause_literals(c);

        if flipped == i32::MIN {
            crate::LOG!(d, "subsuming");
            self.subsume_clause(d, c);
            return 1;
        }

        if flipped != 0 {
            crate::LOG!(d, "strengthening");
            if self.lrat {
                debug_assert!(self.lrat_chain.is_empty());
                let cid = c_ref.id();
                // SAFETY: 'd' is a live clause owned by the solver.
                let did = unsafe { ClauseRef::from_raw(d) }.id();
                self.lrat_chain.push(cid);
                self.lrat_chain.push(did);
            }
            // SAFETY: 'd' and 'c' are live clauses; only 'used' is read
            // (the update of 'c.used' stays a raw write).
            let d_used = unsafe { ClauseRef::from_raw(d) }.used();
            let c_used = c_ref.used();
            if d_used > c_used {
                unsafe { (*c).used = d_used };
            }
            self.strengthen_clause(c, -flipped);
            self.lrat_chain.clear();
            debug_assert!(self.likely_to_be_kept_clause(c));
            shrunken.push(c);
            return -1;
        }

        0
    }

    /*------------------------------------------------------------------------*/

    // Compare two literals of a clause with respect to the number of their
    // occurrences ('subsume_less_noccs' in C++).  Literals which are not
    // assigned yet come first, then literals which occur less often, and
    // finally the smaller absolute value is used as tie breaker.
    fn subsume_less_noccs(&self, a: i32, b: i32) -> bool {
        let u = self.val(a);
        let v = self.val(b);
        if u == 0 && v != 0 {
            return true;
        }
        if u != 0 && v == 0 {
            return false;
        }
        let m = self.noccs_of(a);
        let n = self.noccs_of(b);
        if m < n {
            return true;
        }
        if m > n {
            return false;
        }
        a.unsigned_abs() < b.unsigned_abs()
    }

    /*------------------------------------------------------------------------*/

    // Usually called from 'subsume' below if 'subsuming' triggered it.  Then
    // the idea is to subsume both redundant and irredundant clauses. It is also
    // called in the elimination loop in 'elim' in which case we focus on
    // irredundant clauses only to help bounded variable elimination.  The
    // function returns true of an irredundant clause was removed or
    // strengthened, which might then in the second usage scenario trigger new
    // variable eliminations.

    pub fn subsume_round(&mut self) -> bool {
        if self.opts.subsume == 0 {
            return false;
        }
        if self.unsat {
            return false;
        }
        if self.terminated_asynchronously() {
            return false;
        }
        if self.stats.clauses_now_red == 0 && self.stats.clauses_now_irr == 0 {
            return false;
        }

        // START_SIMPLIFIER (subsume, SUBSUME);
        self.stats.subsume_rounds += 1;

        let check_limit: i64;
        if self.opts.subsumelimited != 0 {
            let mut delta = self.stats.propagations_search;
            delta = (delta as f64 * (1e-3 * self.opts.subsumeeffort as f64)) as i64;
            if delta < self.opts.subsumemineff as i64 {
                delta = self.opts.subsumemineff as i64;
            }
            if delta > self.opts.subsumemaxeff as i64 {
                delta = self.opts.subsumemaxeff as i64;
            }
            delta = std::cmp::max(delta, 2 * self.stats.vars_active);

            crate::PHASE!(
                "subsume-round",
                self.stats.subsume_rounds,
                "limit of {} subsumption checks",
                delta
            );

            check_limit = self.stats.subsume_checks + delta;
        } else {
            crate::PHASE!(
                "subsume-round",
                self.stats.subsume_rounds,
                "unlimited subsumption checks"
            );
            check_limit = i64::MAX;
        }

        let old_marked_candidate_variables_for_elimination = self.stats.mark_elim;

        debug_assert!(self.level == 0);

        // Allocate schedule and occurrence lists.
        //
        let mut schedule: Vec<ClauseSize> = Vec::new();
        self.init_noccs();

        // Determine candidate clauses and sort them by size.
        //
        let mut left_over_from_last_subsumption_round: i64 = 0;

        // Snapshot-length index loop: the body only reads clauses,
        // increments `noccs` and pushes to the local schedule.
        let clauses_len = self.clauses.len();
        for ci in 0..clauses_len {
            let c = unsafe { *self.clauses.get_unchecked(ci) };
            if self.terminated_asynchronously() {
                break;
            }
            // SAFETY: 'c' is a live clause owned by the solver; the
            // accesses below only read its header and literals.
            let c_ref = unsafe { ClauseRef::from_raw(c) };
            if c_ref.garbage() {
                continue;
            }
            if c_ref.size() > self.opts.subsumeclslim {
                continue;
            }
            if !self.likely_to_be_kept_clause(c) {
                continue;
            }

            let mut fixed = false;
            let mut subsume = 0;
            // Both passes below only read `val`/`flags`.
            for lit in c_ref.lits_iter() {
                if self.val(lit) != 0 {
                    fixed = true;
                } else if self.flags(lit).subsume {
                    subsume += 1;
                }
            }

            // If the clause contains a root level assigned (fixed) literal we will
            // not work on it.  This simplifies the code substantially since we do
            // not have to care about assignments at all.  Strengthening becomes
            // much simpler too.
            //
            if fixed {
                crate::LOG!(c, "skipping (fixed literal)");
                continue;
            }

            // Further, if less than two variables in the clause were added since
            // the last subsumption round, the clause is ignored too.
            //
            if subsume < 2 {
                crate::LOG!(c, "skipping (only {} added literals)", subsume);
                continue;
            }

            if c_ref.subsume() {
                left_over_from_last_subsumption_round += 1;
            }
            schedule.push(ClauseSize {
                size: c_ref.size() as usize,
                clause: c,
            });
            for lit in c_ref.lits_iter() {
                *self.noccs(lit) += 1;
            }
        }
        crate::util::shrink_vector(&mut schedule);

        // Smaller clauses are checked and connected first.
        //
        crate::radix::rsort(&mut schedule, |cs| cs.size as u64);

        if left_over_from_last_subsumption_round == 0 {
            for cs in schedule.iter() {
                // SAFETY: the schedule holds live clauses; only the header
                // is read (the write stays raw).
                if unsafe { ClauseRef::from_raw(cs.clause) }.size() > 2 {
                    unsafe { (*cs.clause).set_subsume(true) };
                }
            }
        }

        let scheduled = schedule.len() as i64;
        crate::PHASE!(
            "subsume-round",
            self.stats.subsume_rounds,
            "scheduled {} clauses {:.0}% out of {} clauses",
            scheduled,
            crate::util::percent(
                scheduled as f64,
                (self.stats.clauses_now_irr + self.stats.clauses_now_red) as f64
            ),
            self.stats.clauses_now_irr + self.stats.clauses_now_red
        );

        // Now go over the scheduled clauses in the order of increasing size and
        // try to forward subsume and strengthen them. Forward subsumption tries
        // to find smaller or same size clauses which subsume or might strengthen
        // the candidate.  After the candidate has been processed connect one
        // of its literals (with smallest number of occurrences at this point) in
        // a one-watched scheme.

        let mut subsumed: i64 = 0;
        let mut strengthened: i64 = 0;
        let mut checked: i64 = 0;

        let mut shrunken: Vec<*mut Clause> = Vec::new();
        self.init_occs();
        self.init_bins();

        for s in schedule.iter() {
            if self.terminated_asynchronously() {
                break;
            }
            if self.stats.subsume_checks >= check_limit {
                break;
            }

            let c = s.clause;
            // SAFETY: 'c' is a live scheduled clause owned by the solver;
            // the accesses below only read its header and literals.
            let c_ref = unsafe { ClauseRef::from_raw(c) };
            debug_assert!(!c_ref.garbage());

            checked += 1;

            // First try to subsume or strengthen this candidate clause.  For binary
            // clauses this could be done much faster by hashing and is costly due
            // to a usually large number of binary clauses.  There is further the
            // issue, that strengthening binary clauses (through double
            // self-subsuming resolution) would produce units, which needs much more
            // care. In the same (lazy) spirit we also ignore clauses with fixed
            // literals (false or true).
            //
            if c_ref.size() > 2 && c_ref.subsume() {
                unsafe { (*c).set_subsume(false) };
                let tmp = self.try_to_subsume_clause(c, &mut shrunken);
                if tmp > 0 {
                    subsumed += 1;
                    continue;
                }
                if tmp < 0 {
                    strengthened += 1;
                }
            }

            // If not subsumed connect smallest occurring literal, where occurring
            // means the number of times it was used to connect (as a one-watch) a
            // previous smaller or equal sized clause.  This minimizes the length of
            // the occurrence lists traversed during 'try_to_subsume_clause'. Also
            // note that this number is usually way smaller than the number of
            // occurrences computed before and stored in 'noccs'.
            //
            let mut minlit: i32 = 0;
            let mut minoccs: i64 = 0;
            let mut minsize: usize = 0;
            let mut subsume = true;
            let binary = c_ref.size() == 2 && !c_ref.redundant();

            // The clause's literals are sorted (in place, below) strictly
            // after this loop, and the scan itself only reads
            // flags/`bins`/`occs` lengths and `noccs_of`.
            for lit in c_ref.lits_iter() {
                if !self.flags(lit).subsume {
                    subsume = false;
                }
                let size = if binary {
                    self.bins(lit).len()
                } else {
                    self.occs(lit).len()
                };
                if minlit != 0 && minsize <= size {
                    continue;
                }
                let tmp = self.noccs_of(lit);
                if minlit != 0 && minsize == size && tmp <= minoccs {
                    continue;
                }
                minlit = lit;
                minsize = size;
                minoccs = tmp;
            }

            // If there is a variable in a clause different from is not 'subsume'
            // (has been added since the last subsumption round), then this clause
            // can not serve to strengthen or subsume another clause, since all
            // shrunken or added clauses mark all their variables as 'subsume'.
            //
            if !subsume {
                continue;
            }

            if !binary {
                // If smallest occurring literal occurs too often do not connect.
                //
                if minsize > self.opts.subsumeocclim as usize {
                    continue;
                }

                crate::LOG!(
                    c,
                    "watching {} with {} current and total {} occurrences",
                    minlit,
                    minsize,
                    minoccs
                );

                self.occs(minlit).push(c);

                // This sorting should give faster failures for assumption checks
                // since the less occurring variables are put first in a clause and
                // thus will make it more likely to be found as witness for a clause
                // not to be subsuming.  One could in principle (see also the
                // discussion on 'subsumption' in our 'Splatz' solver) replace marking
                // by a kind of merge sort, as also suggested by Bayardo.  It would
                // avoid 'marked' calls and thus might be slightly faster but could
                // not take benefit of this sorting optimization.
                //
                let lits = unsafe { (*c).lits_mut() };
                lits.sort_by(|&a, &b| {
                    if self.subsume_less_noccs(a, b) {
                        Ordering::Less
                    } else if self.subsume_less_noccs(b, a) {
                        Ordering::Greater
                    } else {
                        Ordering::Equal
                    }
                });
            } else {
                // If smallest occurring literal occurs too often do not connect.
                //
                if minsize > self.opts.subsumebinlim as usize {
                    continue;
                }

                crate::LOG!(
                    c,
                    "watching {} with {} current binary and total {} occurrences",
                    minlit,
                    minsize,
                    minoccs
                );

                let minlit_pos = c_ref.lit(1) == minlit;
                let other = c_ref.lit(usize::from(!minlit_pos));
                let id = c_ref.id();
                self.bins(minlit).push(Bin { lit: other, id });
            }
        }

        crate::PHASE!(
            "subsume-round",
            self.stats.subsume_rounds,
            "subsumed {} and strengthened {} out of {} clauses {:.0}%",
            subsumed,
            strengthened,
            scheduled,
            crate::util::percent((subsumed + strengthened) as f64, scheduled as f64)
        );

        let remain = scheduled - checked;
        let completed = remain == 0;

        if completed {
            crate::PHASE!(
                "subsume-round",
                self.stats.subsume_rounds,
                "checked all {} scheduled clauses",
                checked
            );
        } else {
            crate::PHASE!(
                "subsume-round",
                self.stats.subsume_rounds,
                "checked {} clauses {:.0}% of scheduled ({} remain)",
                checked,
                crate::util::percent(checked as f64, scheduled as f64),
                remain
            );
        }

        // Release occurrence lists and schedule.
        //
        crate::util::erase_vector(&mut schedule);
        self.reset_noccs();
        self.reset_occs();
        self.reset_bins();

        // Reset all old 'added' flags and mark variables in shrunken
        // clauses as 'added' for the next subsumption round.
        //
        if completed {
            self.reset_subsume_bits();
        }

        for &c in shrunken.iter() {
            self.mark_added_clause(c);
        }
        crate::util::erase_vector(&mut shrunken);

        self.report(
            's',
            if self.opts.reportall == 0 && (subsumed + strengthened) == 0 {
                1
            } else {
                0
            },
        );

        // STOP_SIMPLIFIER (subsume, SUBSUME);

        old_marked_candidate_variables_for_elimination < self.stats.mark_elim
    }

    /*------------------------------------------------------------------------*/

    pub fn subsume(&mut self) {
        if self.stats.clauses_now_red == 0 && self.stats.clauses_now_irr == 0 {
            return;
        }

        if self.unsat {
            return;
        }

        self.backtrack(0);
        if !self.propagate() {
            self.learn_empty_clause();
            return;
        }

        self.stats.subsume_phases += 1;

        if self.external_prop {
            debug_assert!(self.level == 0);
            self.private_steps = true;
        }

        if self.opts.subsume != 0 {
            self.reset_watches();
            self.subsume_round();
            self.init_watches();
            self.connect_watches(false);
            if !self.unsat && !self.propagate() {
                crate::LOG!("propagation after subsume rounds results in inconsistency");
                self.learn_empty_clause();
            }
        }

        self.transred();
        if self.external_prop {
            debug_assert!(self.level == 0);
            self.private_steps = false;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::internal::Vals;
    use crate::flags::Flags;
    use crate::var::Var;

    /// Minimal 'Internal' setup which is sufficient for the subsumption
    /// rounds (no assignments, all variables active and marked as
    /// 'subsume' candidates).
    fn new_internal(max_var: i32) -> Internal {
        let mut internal = Internal::default();
        let nvars = (max_var + 1) as usize;
        internal.max_var = max_var;
        internal.vals = Vals::new(nvars);
        internal.marks = vec![0i8; nvars];
        internal.ftab = vec![Flags::default(); nvars];
        internal.vtab = vec![Var::default(); nvars];
        internal.stats.vars_active = max_var as i64;
        internal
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

    #[test]
    fn test_subsume_check_subsumes() {
        let mut internal = new_internal(4);
        let subsumed = add_clause(&mut internal, false, vec![1, 2, 3]);
        let subsuming = add_clause(&mut internal, false, vec![1, 2]);
        internal.mark_clause_literals(subsumed);
        // All literals of the subsuming clause are marked in the same phase.
        assert_eq!(internal.subsume_check(subsuming, subsumed), i32::MIN);
        assert_eq!(internal.stats.subsume_checks, 1);
        assert_eq!(internal.stats.subsume_checks_binary, 1);
        internal.unmark_clause_literals(subsumed);
        unsafe {
            crate::clause::Clause::free_alloc(subsumed);
            crate::clause::Clause::free_alloc(subsuming);
        }
    }

    #[test]
    fn test_subsume_check_strengthens() {
        let mut internal = new_internal(4);
        let subsumed = add_clause(&mut internal, false, vec![1, 2, 3]);
        let subsuming = add_clause(&mut internal, false, vec![1, -2]);
        internal.mark_clause_literals(subsumed);
        // The literal '-2' is marked in the opposite phase only, thus the
        // candidate clause can be strengthened by removing '2'.
        assert_eq!(internal.subsume_check(subsuming, subsumed), -2);
        internal.unmark_clause_literals(subsumed);
        unsafe {
            crate::clause::Clause::free_alloc(subsumed);
            crate::clause::Clause::free_alloc(subsuming);
        }
    }

    #[test]
    fn test_subsume_check_fails() {
        let mut internal = new_internal(4);
        let subsumed = add_clause(&mut internal, false, vec![1, 2, 3]);
        let subsuming = add_clause(&mut internal, false, vec![1, 4]);
        internal.mark_clause_literals(subsumed);
        // The literal '4' is not marked at all.
        assert_eq!(internal.subsume_check(subsuming, subsumed), 0);
        internal.unmark_clause_literals(subsumed);
        unsafe {
            crate::clause::Clause::free_alloc(subsumed);
            crate::clause::Clause::free_alloc(subsuming);
        }
    }

    #[test]
    fn test_subsume_round_subsumes_clause() {
        let mut internal = new_internal(4);
        let a = add_clause(&mut internal, false, vec![1, 2, 3]);
        let b = add_clause(&mut internal, false, vec![1, 2, 3]);
        internal.subsume_round();
        // The second clause is subsumed by the first one.
        assert!(!unsafe { ClauseRef::from_raw(a) }.garbage());
        assert!(unsafe { ClauseRef::from_raw(b) }.garbage());
        assert_eq!(internal.stats.subsumed, 1);
        assert_eq!(internal.stats.subsumed_irredundant, 1);
        assert_eq!(internal.stats.subsume_rounds, 1);
        assert_eq!(internal.stats.clauses_now_irr, 1);
        unsafe {
            crate::clause::Clause::free_alloc(a);
            crate::clause::Clause::free_alloc(b);
        }
    }

    #[test]
    fn test_subsume_round_strengthens_clause() {
        let mut internal = new_internal(4);
        let a = add_clause(&mut internal, false, vec![1, 2, 3]);
        let b = add_clause(&mut internal, false, vec![1, 2, -3]);
        internal.subsume_round();
        // The second clause is strengthened by the first one.
        assert!(!unsafe { ClauseRef::from_raw(a) }.garbage());
        assert!(!unsafe { ClauseRef::from_raw(b) }.garbage());
        assert_eq!(unsafe { ClauseRef::from_raw(b) }.size(), 2);
        assert_eq!(literals_of(b), vec![1, 2]);
        assert_eq!(internal.stats.strengthened, 1);
        assert_eq!(internal.stats.subsumed, 0);
        unsafe {
            crate::clause::Clause::free_alloc(a);
            crate::clause::Clause::free_alloc(b);
        }
    }

    // The expected results of this test were computed with the original C++
    // implementation ('legacy/src/subsume.cpp') on the very same fixture.
    //
    #[test]
    fn test_subsume_round_matches_cpp_reference() {
        let mut internal = new_internal(7);
        let fixture = [
            vec![1, 2, 3],
            vec![1, 2, 3],
            vec![1, 2, -3],
            vec![1, 2],
            vec![4, 5, 6],
            vec![4, 5],
            vec![4, 5, 6, 7],
        ];
        let mut clauses = Vec::new();
        for literals in fixture.iter() {
            let c = add_clause(&mut internal, false, literals.clone());
            internal.mark_added_clause(c);
            clauses.push(c);
        }

        internal.subsume_round();

        assert_eq!(internal.stats.subsumed, 5);
        assert_eq!(internal.stats.subsumed_irredundant, 5);
        assert_eq!(internal.stats.subsumed_redundant, 0);
        assert_eq!(internal.stats.strengthened, 0);
        assert_eq!(internal.stats.subsume_tried, 5);
        assert_eq!(internal.stats.subsume_checks, 0);
        assert_eq!(internal.stats.subsume_checks_binary, 0);
        assert_eq!(internal.stats.subsume_rounds, 1);
        assert_eq!(internal.stats.clauses_now_irr, 2);
        assert_eq!(internal.stats.clauses_now_red, 0);
        assert_eq!(internal.stats.irredundant_literals, 4);

        // Only the two binary clauses survive the subsumption round.
        let garbage = [true, true, true, false, true, false, true];
        for (i, &c) in clauses.iter().enumerate() {
            assert_eq!(unsafe { ClauseRef::from_raw(c) }.garbage(), garbage[i]);
        }

        for c in clauses {
            unsafe { crate::clause::Clause::free_alloc(c) };
        }
    }
}
