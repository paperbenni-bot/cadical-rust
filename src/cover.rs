// Ported from legacy/src/cover.cpp and legacy/src/cover.hpp

use crate::clause::{Clause, ClauseRef};
use crate::internal::{Internal, Mode};
use crate::watch::Watch;
use std::cmp::Ordering;

// Covered clause elimination (CCE) is described in our short LPAR-10 paper
// and later in more detail in our JAIR'15 article.  Actually implement
// the asymmetric version which adds asymmetric literals too but still call
// it 'CCE' in the following (and not 'ACCE').  This implementation provides
// a simplified and cleaner version of the one implemented before in
// Lingeling. We still follow quite closely the original description in the
// literature, which is based on asymmetric literal addition (ALA) and
// covered literal addition (CLA).  Both can be seen as kind of propagation,
// where the literals in the original and then extended clause are assigned
// to false, and the literals on the trail (actually we use our own 'added'
// stack for that) make up the extended clause.   The ALA steps can be
// implemented by simple propagation (copied from 'propagate.cpp') using
// watches, while the CLA steps need full occurrence lists to determine the
// resolution candidate clauses.  The CCE is successful if a conflict is
// found during ALA steps or if during a CLA step all resolution candidates
// of a literal on the trail are satisfied (the extended clause is blocked).

/// The 'next' struct of the 'Coveror' in legacy/src/cover.cpp, which keeps
/// track of the literals which still have to be propagated.
#[derive(Clone, Copy, Default)]
pub struct CoverorNext {
    pub added: usize,
    pub covered: usize,
}

/// State of one covered clause elimination round.
///
/// This is the Rust counterpart of the 'Coveror' struct in
/// legacy/src/cover.cpp.
pub struct Coveror {
    /// Acts as trail.
    pub added: Vec<i32>,
    /// Extension stack for witness.
    pub extend: Vec<i32>,
    /// Clause literals or added through CLA.
    pub covered: Vec<i32>,
    /// Intersection of literals in resolution candidates.
    pub intersection: Vec<i32>,
    /// Actual number of ALAs and CLAs.
    pub alas: usize,
    pub clas: usize,
    /// Propagate next ...
    pub next: CoverorNext,
}

impl Coveror {
    pub fn new() -> Self {
        Coveror {
            added: Vec::new(),
            extend: Vec::new(),
            covered: Vec::new(),
            intersection: Vec::new(),
            alas: 0,
            clas: 0,
            next: CoverorNext::default(),
        }
    }
}

impl Default for Coveror {
    fn default() -> Self {
        Self::new()
    }
}

/// Mark the given external literal in the given 'witness' map.
///
/// This mirrors the private helper of the same name in legacy/src/restore.cpp
/// which is not visible from this module.
fn cover_mark_ext(map: &mut Vec<bool>, elit: i32) {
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

/// The 'clause_covered_or_smaller' functor of legacy/src/cover.cpp.
///
/// Not yet tried and larger clauses are tried first.
fn clause_covered_or_smaller(a: ClauseRef, b: ClauseRef) -> bool {
    if a.covered() && !b.covered() {
        return true;
    }
    if !a.covered() && b.covered() {
        return false;
    }
    a.size() < b.size()
}

impl Internal {
    /*------------------------------------------------------------------------*/

    // The extension stack is used by the external solver to reconstruct the
    // original formula after eliminated clauses have been removed.  In the
    // C++ version this stack lives in the 'External' class, while the Rust
    // port keeps it in the 'Internal' struct (see 'restore.rs').  The
    // following four functions are therefore the Rust counterparts of the
    // 'External::push_*_on_extension_stack' methods in legacy/src/extend.cpp.

    // Map an internal literal to an external one, if possible.
    //
    // The extension stack is only meaningful if the solver is used through
    // the external solver API.  If there is no external literal mapping
    // (as e.g. in the unit tests) then there is nothing to reconstruct and
    // we simply skip the corresponding entries on the extension stack.
    //
    fn cover_externalize(&self, lit: i32) -> i32 {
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

    fn cover_push_zero_on_extension_stack(&mut self) {
        self.extension.push(0);
    }

    fn cover_push_id_on_extension_stack(&mut self, id: i64) {
        let higher_bits = (id << 32) as u32 as i32;
        let lower_bits = (id & ((1i64 << 32) - 1)) as u32 as i32;
        self.extension.push(higher_bits);
        self.extension.push(lower_bits);
    }

    fn cover_push_clause_literal_on_extension_stack(&mut self, lit: i32) {
        debug_assert!(lit != 0);
        let elit = self.cover_externalize(lit);
        if elit == 0 {
            return;
        }
        let eidx = elit.unsigned_abs() as usize;
        let is_extension_var = eidx < self.ervars.len() && self.ervars[eidx];
        if is_extension_var {
            self.flags_mut(lit).factored_but_on_reconstruction_stack = true;
        }
        self.extension.push(elit);
    }

    fn cover_push_witness_literal_on_extension_stack(&mut self, lit: i32) {
        debug_assert!(lit != 0);
        let elit = self.cover_externalize(lit);
        if elit == 0 {
            return;
        }
        self.extension.push(elit);
        if self.marked_ext(&self.witness, elit) {
            return;
        }
        cover_mark_ext(&mut self.witness, elit);
    }

    /*------------------------------------------------------------------------*/

    // Push on the extension stack a clause made up of the given literal, the
    // original clause (initially copied to 'covered') and all the added covered
    // literals so far.  The given literal will act as blocking literal for that
    // clause, if CCE is successful.  Only in this case, this private extension
    // stack is copied to the actual extension stack of the solver.  Note, that
    // even though all 'added' clauses correspond to the extended clause, we
    // only need to save the original and added covered literals.

    pub fn cover_push_extension(&mut self, lit: i32, coveror: &mut Coveror) {
        coveror.extend.push(0);
        coveror.extend.push(lit); // blocking literal comes first
        let mut found = false;
        for &other in &coveror.covered {
            if lit == other {
                debug_assert!(!found);
                found = true;
            } else {
                coveror.extend.push(other);
            }
        }
        debug_assert!(found);
    }

    // Successful covered literal addition (CLA) step.

    pub fn covered_literal_addition(&mut self, lit: i32, coveror: &mut Coveror) {
        self.require_mode(Mode::Cover);
        debug_assert!(self.level == 1);
        self.cover_push_extension(lit, coveror);
        for &other in &coveror.intersection {
            crate::LOG!("covered literal addition {}", other);
            debug_assert!(self.val(other) == 0);
            debug_assert!(self.val(-other) == 0);
            self.set_val(other, -1);
            coveror.covered.push(other);
            coveror.added.push(other);
            coveror.clas += 1;
        }
        coveror.next.covered = 0;
    }

    // Successful asymmetric literal addition (ALA) step.

    pub fn asymmetric_literal_addition(&mut self, lit: i32, coveror: &mut Coveror) {
        self.require_mode(Mode::Cover);
        debug_assert!(self.level == 1);
        crate::LOG!("initial asymmetric literal addition {}", lit);
        debug_assert!(self.val(lit) == 0);
        debug_assert!(self.val(-lit) == 0);
        self.set_val(lit, -1);
        coveror.added.push(lit);
        coveror.alas += 1;
        coveror.next.covered = 0;
    }

    /*------------------------------------------------------------------------*/

    // In essence copied and adapted from 'propagate' in 'propagate.cpp'. Since
    // this function is also a hot-spot here in 'cover' we specialize it in the
    // same spirit as 'probe_propagate' and 'vivify_propagate'.  Please refer to
    // the detailed comments for 'propagate' in 'propagate.cpp' for details.

    pub fn cover_propagate_asymmetric(
        &mut self,
        lit: i32,
        ignore: *mut Clause,
        coveror: &mut Coveror,
    ) -> bool {
        self.require_mode(Mode::Cover);
        self.stats.propagations_cover += 1;
        self.stats.propagations += 1;
        debug_assert!(self.val(lit) < 0);
        let mut subsumed = false;
        crate::LOG!("asymmetric literal propagation of {}", lit);

        // The watch list of 'lit' is taken out of the watch table, so that we
        // can modify the solver state (and the watched clauses) while
        // compacting this list in place.  No watch for 'lit' itself can be
        // added during the traversal (the replacement watch is always a
        // different literal), thus it is safe to put the list back afterwards.
        //
        let widx = self.vlit(lit);
        let mut ws: Vec<Watch> = std::mem::take(&mut self.wtab[widx]);

        let eow = ws.len();
        let mut j: usize = 0;
        let mut i: usize = 0;

        while !subsumed && i != eow {
            let w = ws[i];
            i += 1;
            ws[j] = w;
            j += 1;

            if w.clause == ignore {
                continue; // costly but necessary here ...
            }

            let b = self.val(w.blit);
            if b > 0 {
                continue;
            }

            // SAFETY: 'w.clause' is a live watched clause owned by the
            // solver; only its header is read here.
            if unsafe { ClauseRef::from_raw(w.clause) }.garbage() {
                j -= 1;
            } else if w.binary() {
                if b < 0 {
                    crate::LOG!(w.clause, "found subsuming");
                    subsumed = true;
                } else {
                    self.asymmetric_literal_addition(-w.blit, coveror);
                }
            } else {
                let clause = w.clause;
                let lits: *mut i32 = unsafe { (*clause).lits_mut().as_mut_ptr() };
                // SAFETY: 'clause' is a live watched clause owned by the
                // solver; the reads below only inspect its header, and
                // 'set_pos' writes just the header field (no '&mut Clause'
                // is held across them).
                let clause_ref = unsafe { ClauseRef::from_raw(clause) };
                let size = clause_ref.size() as usize;

                // Simplify code by forcing 'lit' to be the second literal in
                // the clause.  This goes back to MiniSAT.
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
                    // position of the last watch replacement.  In essence it
                    // needs two copies of the default search for a watch
                    // replacement (in essence the code in the 'if (v < 0)'
                    // block below), one starting at the saved position until
                    // the end of the clause and then if that one failed to
                    // find a replacement another one starting at the first
                    // non-watched literal until the saved position.
                    //
                    let middle = clause_ref.pos() as usize;
                    let mut k = middle;

                    // Find replacement watch 'r' at position 'k' with value 'v'.
                    let mut r: i32 = 0;
                    let mut v: i8 = -1;

                    while k < size {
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
                        debug_assert!(middle <= size);
                        while k < middle {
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

                        crate::LOG!(clause, "unwatch {} in", lit);

                        unsafe {
                            *lits.add(1) = r;
                            *lits.add(k) = lit;
                        }

                        self.watch_literal(r, lit, clause);

                        j -= 1; // Drop this watch from the watch list of 'lit'.
                    } else if u == 0 {
                        debug_assert!(v < 0);

                        // The other watch is unassigned ('!u') and all other
                        // literals assigned to false (still 'v < 0'), thus we
                        // found a unit.
                        //
                        self.asymmetric_literal_addition(-other, coveror);
                    } else {
                        debug_assert!(u < 0);
                        debug_assert!(v < 0);

                        // The other watch is assigned false ('u < 0') and all
                        // other literals as well (still 'v < 0'), thus we
                        // found a conflict.

                        crate::LOG!(clause, "found subsuming");
                        subsumed = true;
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

        self.wtab[widx].extend(ws);

        subsumed
    }

    // Covered literal addition (which needs full occurrence lists).  The
    // function returns 'true' if the extended clause is blocked on 'lit.'

    pub fn cover_propagate_covered(&mut self, lit: i32, coveror: &mut Coveror) -> bool {
        self.require_mode(Mode::Cover);

        debug_assert!(self.val(lit) < 0);
        if self.frozen(lit) {
            crate::LOG!("no covered propagation on frozen literal {}", lit);
            return false;
        }

        self.stats.propagations_cover += 1;
        self.stats.propagations += 1;

        crate::LOG!("covered propagation of {}", lit);
        debug_assert!(coveror.intersection.is_empty());

        // Compute the intersection of the literals in all the clauses with
        // '-lit'.  If all these clauses are double satisfied then we know that
        // the extended clauses (in 'added') is blocked.  All literals in the
        // intersection can be added as covered literal. As soon the intersection
        // becomes empty (during traversal of clauses with '-lit') we abort.

        let os = self.occs(-lit).to_vec();
        let mut first = true;
        let mut moved: Option<usize> = None;
        let mut idx = 0usize;

        while idx < os.len() {
            let c = os[idx];
            // SAFETY: 'c' is a live clause in an occurrence list; the
            // accesses below only read its header and literals.
            let c_ref = unsafe { ClauseRef::from_raw(c) };
            if c_ref.garbage() {
                idx += 1;
                continue;
            }

            // First check whether clause is 'blocked', i.e., is double satisfied.

            let mut blocked = false;
            for other in c_ref.lits_iter() {
                if other == -lit {
                    continue;
                }
                let tmp = self.val(other);
                if tmp < 0 {
                    continue;
                }
                if tmp > 0 {
                    blocked = true;
                    break;
                }
            }
            if blocked {
                // ... if 'c' is double satisfied.
                crate::LOG!(c, "blocked");
                idx += 1;
                continue; // with next clause with '-lit'.
            }

            if first {
                // Copy and mark literals of first clause.

                for other in c_ref.lits_iter() {
                    if other == -lit {
                        continue;
                    }
                    let tmp = self.val(other);
                    if tmp < 0 {
                        continue;
                    }
                    debug_assert!(tmp == 0);
                    coveror.intersection.push(other);
                    self.mark_lit(other);
                }

                first = false;
                idx += 1;
            } else {
                // Unmark all literals in current clause.

                for other in c_ref.lits_iter() {
                    if other == -lit {
                        continue;
                    }
                    let tmp = self.val(other);
                    if tmp < 0 {
                        continue;
                    }
                    debug_assert!(tmp == 0);
                    let tmp = self.marked_lit(other);
                    if tmp > 0 {
                        self.unmark_lit(other);
                    }
                }

                // Then remove from intersection all marked literals.

                let mut j = 0usize;
                for k in 0..coveror.intersection.len() {
                    let other = coveror.intersection[k];
                    coveror.intersection[j] = other;
                    j += 1;
                    let tmp = self.marked_lit(other);
                    debug_assert!(tmp >= 0);
                    if tmp > 0 {
                        j -= 1;
                        self.unmark_lit(other); // remove marked and unmark it
                    } else {
                        self.mark_lit(other); // keep unmarked and mark it
                    }
                }
                coveror.intersection.truncate(j);

                if !coveror.intersection.is_empty() {
                    idx += 1;
                    continue;
                }

                // No covered literal addition candidates in the intersection
                // left!  Move this clause triggering early abort to the
                // beginning.  This is a common move to front strategy to
                // minimize effort.

                moved = Some(idx);
                break; // early abort ...
            }
        }

        // Apply the 'move to front' strategy for the clause which triggered
        // the early abort above.
        //
        if let Some(k) = moved {
            let occs = self.occs(-lit);
            let c = occs[k];
            for j in (1..=k).rev() {
                occs[j] = occs[j - 1];
            }
            occs[0] = c;
        }

        let mut res = false;
        if first {
            crate::LOG!("all resolution candidates with {} blocked", -lit);
            debug_assert!(coveror.intersection.is_empty());
            self.cover_push_extension(lit, coveror);
            res = true;
        } else if coveror.intersection.is_empty() {
            crate::LOG!("empty intersection of resolution candidate literals");
        } else {
            crate::LOG!("non-empty intersection of resolution candidate literals");
            self.covered_literal_addition(lit, coveror);
            for &other in &coveror.intersection {
                self.unmark_lit(other);
            }
            coveror.intersection.clear();
            coveror.next.covered = 0; // Restart covering.
        }

        for &other in &coveror.intersection {
            self.unmark_lit(other);
        }
        coveror.intersection.clear();

        res
    }

    /*------------------------------------------------------------------------*/

    // Add the literals of the candidate clause which are not needed for
    // covering to the current clause (and to the extension stack).  These
    // literals are not required for the asymmetric tautological argument
    // (ATA) proof, but they are added to avoid RAT proofs.
    //
    fn cover_add_missing_literals(&mut self, c: *mut Clause, coveror: &Coveror) {
        // SAFETY: 'c' is a live candidate clause owned by the solver; only
        // its literals are read.
        let lits: Vec<i32> = unsafe { ClauseRef::from_raw(c) }.lits_iter().collect();
        let mut j: i32 = 0;
        for &lit in lits.iter() {
            debug_assert!(j >= 0);
            if j >= coveror.covered.len() as i32 || lit != coveror.covered[j as usize] {
                j -= 1;
                crate::LOG!("adding lit {} not needed for ATA", lit);
                self.clause.push(lit);
                self.cover_push_clause_literal_on_extension_stack(lit);
            }
            j += 1;
        }
    }

    pub fn cover_clause(&mut self, c: *mut Clause, coveror: &mut Coveror) -> bool {
        self.require_mode(Mode::Cover);
        // SAFETY: 'c' is a live candidate clause owned by the solver; the
        // accesses below only read its header and literals.
        let c_ref = unsafe { ClauseRef::from_raw(c) };
        debug_assert!(!c_ref.garbage());

        crate::LOG!(c, "trying covered clauses elimination on");
        let mut satisfied = false;
        for lit in c_ref.lits_iter() {
            if self.val(lit) > 0 {
                satisfied = true;
            }
        }

        if satisfied {
            crate::LOG!(c, "clause already satisfied");
            self.mark_garbage(c);
            return false;
        }

        debug_assert!(coveror.added.is_empty());
        debug_assert!(coveror.extend.is_empty());
        debug_assert!(coveror.covered.is_empty());

        debug_assert!(self.level == 0);
        self.level = 1;
        crate::LOG!("assuming literals of candidate clause");
        for lit in c_ref.lits_iter() {
            if self.val(lit) != 0 {
                continue;
            }
            self.asymmetric_literal_addition(lit, coveror);
            coveror.covered.push(lit);
        }

        let mut tautological = false;

        coveror.next.added = 0;
        coveror.next.covered = 0;

        while !tautological {
            if coveror.next.added < coveror.added.len() {
                let lit = coveror.added[coveror.next.added];
                coveror.next.added += 1;
                tautological = self.cover_propagate_asymmetric(lit, c, coveror);
            } else if coveror.next.covered < coveror.covered.len() {
                let lit = coveror.covered[coveror.next.covered];
                coveror.next.covered += 1;
                tautological = self.cover_propagate_covered(lit, coveror);
            } else {
                break;
            }
        }

        if tautological {
            if coveror.extend.is_empty() {
                self.stats.cover_asymmetric += 1;
                self.stats.cover_total += 1;
                crate::LOG!(c, "asymmetric tautological");
            } else {
                self.stats.cover_blocked += 1;
                self.stats.cover_total += 1;
                // Only copy extension stack if successful.
                let mut prev: i32 = i32::MIN;
                let mut already_pushed = false;
                let mut last_id: i64 = 0;
                crate::LOG!(c, "covered tautological");
                debug_assert!(self.clause.is_empty());
                crate::LOG!(coveror.extend.as_slice(), "extension = ");
                for &other in &coveror.extend {
                    if prev == 0 {
                        // are we finishing a clause?
                        if already_pushed {
                            // add missing literals that are not needed for covering
                            // but avoid RAT proofs
                            self.cover_add_missing_literals(c, coveror);
                        }
                        if self.proof != 0 && already_pushed {
                            if self.lrat {
                                self.lrat_chain.push(c_ref.id());
                            }
                            crate::LOG!("LEARNING clause with id {}", last_id);
                            let proof = self.proof as *mut crate::proof::Proof;
                            let chain = self.lrat_chain.clone();
                            let clause = self.clause.clone();
                            unsafe {
                                (*proof).add_derived_clause_literals(last_id, false, &clause, &chain);
                                (*proof).weaken_plus_literals(last_id, &clause);
                            }
                            self.lrat_chain.clear();
                        }
                        self.clause_id += 1;
                        last_id = self.clause_id;
                        self.cover_push_zero_on_extension_stack();
                        self.cover_push_witness_literal_on_extension_stack(other);
                        self.cover_push_zero_on_extension_stack();
                        self.cover_push_id_on_extension_stack(last_id);
                        self.cover_push_zero_on_extension_stack();
                        self.clause.clear();
                        already_pushed = true;
                    }
                    if other != 0 {
                        self.cover_push_clause_literal_on_extension_stack(other);
                        self.clause.push(other);
                        crate::LOG!(self.clause.as_slice(), "current clause is");
                    }
                    prev = other;
                }

                if self.proof != 0 {
                    // add missing literals that are not needed for covering
                    // but avoid RAT proofs
                    self.cover_add_missing_literals(c, coveror);
                    if self.lrat {
                        self.lrat_chain.push(c_ref.id());
                    }
                    let proof = self.proof as *mut crate::proof::Proof;
                    let chain = self.lrat_chain.clone();
                    let clause = self.clause.clone();
                    unsafe {
                        (*proof).add_derived_clause_literals(last_id, false, &clause, &chain);
                        (*proof).weaken_plus_literals(last_id, &clause);
                    }
                    self.lrat_chain.clear();
                }
                self.clause.clear();

                self.mark_garbage(c);
            }
        }

        // Backtrack and 'unassign' all literals.

        debug_assert!(self.level == 1);
        for &lit in &coveror.added {
            self.set_val(lit, 0);
        }
        self.level = 0;

        coveror.covered.clear();
        coveror.extend.clear();
        coveror.added.clear();

        tautological
    }

    /*------------------------------------------------------------------------*/

    pub fn cover_round(&mut self) -> i64 {
        if self.unsat {
            return 0;
        }

        // The 'cover' mode is normally entered in 'cover' below (the
        // counterpart of the 'START_SIMPLIFIER' macro), but this function can
        // also be called directly.
        //
        let had_cover_mode = self.in_mode(Mode::Cover);
        self.set_mode(Mode::Cover);

        self.init_watches();
        self.connect_watches(true); // irredundant watches only is enough

        let mut delta = self.stats.propagations_search;
        delta = (delta as f64 * (1e-3 * self.opts.covereffort as f64)) as i64;
        if delta < self.opts.covermineff as i64 {
            delta = self.opts.covermineff as i64;
        }
        if delta > self.opts.covermaxeff as i64 {
            delta = self.opts.covermaxeff as i64;
        }
        delta = std::cmp::max(delta, 2 * self.stats.vars_active);

        crate::PHASE!(
            "cover",
            self.stats.coverings,
            "covered clause elimination limit of {} propagations",
            delta
        );

        let limit = self.stats.propagations_cover + delta;

        self.init_occs();

        let mut schedule: Vec<*mut Clause> = Vec::new();
        let mut coveror = Coveror::new();

        // First connect all clauses and find all not yet tried clauses.
        //
        let mut untried: i64 = 0;

        for c in self.clauses.clone() {
            // SAFETY: 'c' is a live clause owned by the solver; the
            // accesses below only read its header and literals.
            let c_ref = unsafe { ClauseRef::from_raw(c) };
            debug_assert!(!c_ref.frozen());
            if c_ref.garbage() {
                continue;
            }
            if c_ref.redundant() {
                continue;
            }
            let mut satisfied = false;
            let mut allfrozen = true;
            for lit in c_ref.lits_iter() {
                if self.val(lit) > 0 {
                    satisfied = true;
                    break;
                } else if allfrozen && !self.frozen(lit) {
                    allfrozen = false;
                }
            }
            if satisfied {
                self.mark_garbage(c);
                continue;
            }
            if allfrozen {
                unsafe { (*c).set_frozen(true) };
                continue;
            }
            for lit in c_ref.lits_iter() {
                self.occs(lit).push(c);
            }
            if c_ref.size() < self.opts.coverminclslim {
                continue;
            }
            if c_ref.size() > self.opts.covermaxclslim {
                continue;
            }
            if c_ref.covered() {
                continue;
            }
            schedule.push(c);
            untried += 1;
        }

        if schedule.is_empty() {
            crate::PHASE!(
                "cover",
                self.stats.coverings,
                "no previously untried clause left"
            );

            for c in self.clauses.clone() {
                // SAFETY: 'c' is a live clause owned by the solver; the
                // accesses below only read its header.
                let c_ref = unsafe { ClauseRef::from_raw(c) };
                if c_ref.garbage() {
                    continue;
                }
                if c_ref.redundant() {
                    continue;
                }
                if c_ref.frozen() {
                    unsafe { (*c).set_frozen(false) };
                    continue;
                }
                if c_ref.size() < self.opts.coverminclslim {
                    continue;
                }
                if c_ref.size() > self.opts.covermaxclslim {
                    continue;
                }
                debug_assert!(c_ref.covered());
                unsafe { (*c).set_covered(false) };
                schedule.push(c);
            }
        } else {
            // Mix of tried and not tried clauses ....

            for c in self.clauses.clone() {
                // SAFETY: 'c' is a live clause owned by the solver; the
                // accesses below only read its header.
                let c_ref = unsafe { ClauseRef::from_raw(c) };
                if c_ref.garbage() {
                    continue;
                }
                if c_ref.redundant() {
                    continue;
                }
                if c_ref.frozen() {
                    unsafe { (*c).set_frozen(false) };
                    continue;
                }
                if c_ref.size() < self.opts.coverminclslim {
                    continue;
                }
                if c_ref.size() > self.opts.covermaxclslim {
                    continue;
                }
                if !c_ref.covered() {
                    continue;
                }
                schedule.push(c);
            }
        }

        schedule.sort_by(|a, b| {
            // SAFETY: the schedule holds live clauses; only headers are read.
            let (a, b) = unsafe { (ClauseRef::from_raw(*a), ClauseRef::from_raw(*b)) };
            if clause_covered_or_smaller(a, b) {
                Ordering::Less
            } else if clause_covered_or_smaller(b, a) {
                Ordering::Greater
            } else {
                Ordering::Equal
            }
        });

        let scheduled = schedule.len();

        crate::PHASE!(
            "cover",
            self.stats.coverings,
            "scheduled {} clauses {:.0}% with {} untried {:.0}%",
            scheduled,
            crate::util::percent(scheduled as f64, self.stats.clauses_now_irr as f64),
            untried,
            crate::util::percent(untried as f64, scheduled as f64)
        );

        // Heuristically it should be beneficial to intersect with smaller clauses
        // first, since then the chances are higher that the intersection of
        // resolution candidates becomes emptier earlier.

        for k in 1..=self.max_var {
            for lit in [k, -k] {
                if !self.active(lit) {
                    continue;
                }
                let os = self.occs(lit);
                os.sort_by(|a, b| {
                    // SAFETY: occurrence lists hold live clauses; only their
                    // sizes are read.
                    let (a, b) = unsafe { (ClauseRef::from_raw(*a), ClauseRef::from_raw(*b)) };
                    a.size().cmp(&b.size())
                });
            }
        }

        // This is the main loop of trying to do CCE of candidate clauses.
        //
        let mut covered: i64 = 0;

        while !self.terminated_asynchronously()
            && !schedule.is_empty()
            && self.stats.propagations_cover < limit
        {
            let c = schedule.pop().unwrap();
            unsafe { (*c).set_covered(true) };
            if self.cover_clause(c, &mut coveror) {
                covered += 1;
            }
        }

        let remain = schedule.len();
        let tried = scheduled - remain;
        crate::PHASE!(
            "cover",
            self.stats.coverings,
            "eliminated {} covered clauses out of {} tried {:.0}%",
            covered,
            tried,
            crate::util::percent(covered as f64, tried as f64)
        );
        if remain != 0 {
            crate::PHASE!(
                "cover",
                self.stats.coverings,
                "remaining {} clauses {:.0}% untried",
                remain,
                crate::util::percent(remain as f64, scheduled as f64)
            );
        } else {
            crate::PHASE!("cover", self.stats.coverings, "all scheduled clauses tried");
        }

        self.reset_occs();
        self.reset_watches();

        if !had_cover_mode {
            self.reset_mode(Mode::Cover);
        }

        covered
    }

    /*------------------------------------------------------------------------*/

    pub fn cover(&mut self) -> bool {
        if self.opts.cover == 0 {
            return false;
        }
        if self.unsat {
            return false;
        }
        if self.terminated_asynchronously() {
            return false;
        }
        if self.stats.clauses_now_irr == 0 {
            return false;
        }

        // NOTE: upstream removed the 'restoreflush' option, so the old
        // combination guard against flushing during restore (which
        // could produce incorrect witness reconstruction) is gone;
        // restoring satisfied clauses is no longer optional.

        // START_SIMPLIFIER (cover, COVER);
        //
        self.set_mode(Mode::Cover);

        self.stats.coverings += 1;

        // During variable elimination unit clauses can be generated which need to
        // be propagated properly over redundant clauses too.  Since variable
        // elimination avoids to have occurrence lists and watches at the same
        // time this propagation is delayed until the end of variable elimination.
        // Since we want to interleave CCE with it, we have to propagate here.
        // Otherwise this triggers inconsistencies.
        //
        if self.propagated < self.trail.len() {
            self.init_watches();
            self.connect_watches(false); // need to propagated over all clauses!
            crate::LOG!(
                "elimination produced {} units",
                self.trail.len() - self.propagated
            );
            if !self.propagate() {
                crate::LOG!("propagating units before covered clause elimination \
                             results in empty clause");
                self.learn_empty_clause();
                debug_assert!(self.unsat);
            }
            self.reset_watches();
        }
        debug_assert!(self.unsat || self.propagated == self.trail.len());

        let covered = self.cover_round();

        // STOP_SIMPLIFIER (cover, COVER);
        //
        self.reset_mode(Mode::Cover);

        self.report(
            'c',
            if self.opts.reportall == 0 && covered == 0 {
                1
            } else {
                0
            },
        );

        covered != 0
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::internal::Vals;
    use crate::flags::Flags;
    use crate::var::Var;

    /// Minimal 'Internal' setup which is sufficient for the covered clause
    /// elimination rounds (no assignments, all variables active).
    fn new_internal(max_var: i32) -> Internal {
        let mut internal = Internal::default();
        let nvars = (max_var + 1) as usize;
        internal.max_var = max_var;
        internal.vals = Vals::new(nvars);
        internal.marks = vec![0i8; nvars];
        internal.ftab = vec![Flags::default(); nvars];
        internal.vtab = vec![Var::default(); nvars];
        for f in internal.ftab.iter_mut() {
            f.status = Flags::ACTIVE;
        }
        internal.stats.vars_active = max_var as i64;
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

    /// Differential testing harness.
    ///
    /// Reads the DIMACS file given in the environment variable
    /// 'COVER_TEST_FILE', adds all its clauses and runs a single 'cover'
    /// round.  The output is identical to the one of the C++ harness in
    /// 'test/cover_test.cpp' and can thus be compared directly.
    #[test]
    fn test_cover_harness() {
        let path = match std::env::var("COVER_TEST_FILE") {
            Ok(path) => path,
            Err(_) => return,
        };
        let content = std::fs::read_to_string(&path).unwrap();
        let mut max_var = 0;
        let mut clauses: Vec<Vec<i32>> = Vec::new();
        for line in content.lines() {
            if line.starts_with('p') || line.trim().is_empty() {
                continue;
            }
            let mut c = Vec::new();
            for token in line.split_whitespace() {
                let lit: i32 = token.parse().unwrap();
                if lit == 0 {
                    break;
                }
                c.push(lit);
                max_var = std::cmp::max(max_var, lit.abs());
            }
            if !c.is_empty() {
                clauses.push(c);
            }
        }
        let mut internal = new_internal(max_var);
        for c in clauses {
            add_clause(&mut internal, c);
        }
        internal.opts.set("cover", 1);
        internal.opts.quiet = 1;
        let res = internal.cover();
        println!("result={}", i32::from(res));
        println!(
            "total={} asymmetric={} blocked={} count={} props={}",
            internal.stats.cover_total,
            internal.stats.cover_asymmetric,
            internal.stats.cover_blocked,
            internal.stats.coverings,
            internal.stats.propagations_cover
        );
        println!(
            "irredundant={} redundant={}",
            internal.stats.clauses_now_irr, internal.stats.clauses_now_red
        );
        for c in internal.clauses.clone() {
            // SAFETY: 'c' is a live clause owned by the test solver.
            let c = unsafe { ClauseRef::from_raw(c) };
            print!("clause {}:", c.id());
            for lit in c.lits_iter() {
                print!(" {}", lit);
            }
            println!("{}", if c.garbage() { " GARBAGE" } else { "" });
        }
    }
}
