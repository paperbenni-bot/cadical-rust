// Ported from legacy/src/gates.cpp

use crate::clause::{Clause, ClauseRef};
use crate::elim::Eliminator;
use crate::internal::Internal;

/// The 'GateType' enum of 'legacy/src/elim.hpp'.
///
/// The type of the gate which was found last is stored in the 'gatetype'
/// field of the 'Eliminator'.  As in the 'Internal' the 'mode' field is
/// stored as an 'i32' and the enum is only used to assign the values.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(i32)]
pub enum GateType {
    /// No gate was found.
    No = 0,
    /// An equivalence gate ('pivot' is equivalent to another literal).
    Equi = 1,
    /// An AND gate.
    And = 2,
    /// An if-then-else gate.
    Ite = 3,
    /// An XOR gate.
    Xor = 4,
    /// A definition gate (extracted with the 'kitten' sub-solver).
    Def = 5,
}

impl Internal {
    /*------------------------------------------------------------------------*/

    // As in our original SATeLite published at SAT'05 we are trying to find
    // gates in order to restrict the number of resolutions that need to be
    // tried.  If there is such a gate, we only need to consider resolvents
    // among gate and one non-gate clauses.  Resolvents between definitions
    // will be tautological anyhow and resolvents among non-gates can
    // actually be shown to be redundant too.

    /*------------------------------------------------------------------------*/

    // The next function returns a non-zero if the clause 'c', which is
    // assumed to contain the literal 'first', after removing falsified
    // literals is a binary clause.  Then the actual second literal is
    // returned.

    pub fn second_literal_in_binary_clause(
        &mut self,
        eliminator: &mut Eliminator,
        c: *mut Clause,
        first: i32,
    ) -> i32 {
        // SAFETY: 'c' is a live clause owned by the solver; the accesses
        // below only read its header and literals.
        let c_ref = unsafe { ClauseRef::from_raw(c) };
        debug_assert!(!c_ref.garbage());
        let mut second: i32 = 0;
        eliminator.ticks += 1;
        for lit in c_ref.lits_iter() {
            if lit == first {
                continue;
            }
            let tmp = self.val(lit);
            if tmp < 0 {
                continue;
            }
            if tmp > 0 {
                self.mark_garbage(c);
                self.elim_update_removed_clause(eliminator, c, 0);
                return 0;
            }
            if second != 0 {
                second = i32::MIN;
                break;
            }
            second = lit;
        }
        if second == 0 {
            return 0;
        }
        if second == i32::MIN {
            return 0;
        }
        debug_assert!(self.active(second));
        // SAFETY: 'c' is a live clause owned by the solver; only its
        // header is read.
        if c_ref.size() == 2 {
            crate::LOG!(c, "found binary");
        } else {
            crate::LOG!(c, "found actual binary {} {}", first, second);
        }
        second
    }

    /*------------------------------------------------------------------------*/

    // need a copy from above that does not care about garbage

    pub fn second_literal_in_binary_clause_lrat(&mut self, c: *mut Clause, first: i32) -> i32 {
        // SAFETY: 'c' is a live clause owned by the solver; the accesses
        // below only read its header and literals.
        let c_ref = unsafe { ClauseRef::from_raw(c) };
        if c_ref.garbage() {
            return 0;
        }
        let mut second: i32 = 0;
        for lit in c_ref.lits_iter() {
            if lit == first {
                continue;
            }
            let tmp = self.val(lit);
            if tmp < 0 {
                continue;
            }
            if tmp > 0 {
                return 0;
            }
            if tmp == 0 {
                if second != 0 {
                    second = i32::MIN;
                    break;
                }
                second = lit;
            }
        }
        if second == 0 {
            return 0;
        }
        if second == i32::MIN {
            return 0;
        }
        second
    }

    // I needed to find the second clause for hyper unary resolution to build
    // LRAT this is not efficient but I could not find a better way then just
    // finding the corresponding clause in all possible clauses

    pub fn find_binary_clause(&mut self, first: i32, second: i32) -> *mut Clause {
        let mut best = first;
        let mut other = second;
        let first_occs = self.occs(first).len();
        let second_occs = self.occs(second).len();
        if first_occs > second_occs {
            best = second;
            other = first;
        }
        let os = self.occs(best).clone();
        for &c in os.iter() {
            if self.second_literal_in_binary_clause_lrat(c, best) == other {
                return c;
            }
        }
        std::ptr::null_mut()
    }

    /*------------------------------------------------------------------------*/

    // Mark all other literals in binary clauses with 'first'.  During this
    // marking we might also detect hyper unary resolvents producing a unit.
    // If such a unit is found we propagate it and return immediately.

    pub fn mark_binary_literals(&mut self, eliminator: &mut Eliminator, first: i32) {
        if self.unsat {
            return;
        }
        if self.val(first) != 0 {
            return;
        }
        if !eliminator.gates.is_empty() {
            return;
        }

        debug_assert!(self.marked_lit(first) == 0);
        debug_assert!(eliminator.marked.is_empty());

        let os = self.occs(first).clone();
        for &c in os.iter() {
            // SAFETY: 'c' is a live clause in an occurrence list; the
            // accesses below only read its header and literals.
            let c_ref = unsafe { ClauseRef::from_raw(c) };
            if c_ref.garbage() {
                continue;
            }
            let second = self.second_literal_in_binary_clause(eliminator, c, first);
            if second == 0 {
                continue;
            }
            let tmp = self.marked_lit(second);
            if tmp < 0 {
                // had a bug where units could occur multiple times here
                // solved with flags
                crate::LOG!("found binary resolved unit {}", first);
                if self.lrat {
                    let d = self.find_binary_clause(first, -second);
                    debug_assert!(!d.is_null());
                    // SAFETY: 'd' is a live binary clause owned by the solver.
                    let d_ref = unsafe { ClauseRef::from_raw(d) };
                    for lit in d_ref.lits_iter() {
                        if lit == first || lit == -second {
                            continue;
                        }
                        debug_assert!(self.val(lit) < 0);
                        if self.flags(lit).seen {
                            continue;
                        }
                        self.analyzed.push(lit);
                        self.flags_mut(lit).seen = true;
                        let id = self.unit_id(-lit);
                        self.lrat_chain.push(id);
                    }
                    for lit in c_ref.lits_iter() {
                        if lit == first || lit == second {
                            continue;
                        }
                        debug_assert!(self.val(lit) < 0);
                        if self.flags(lit).seen {
                            continue;
                        }
                        self.analyzed.push(lit);
                        self.flags_mut(lit).seen = true;
                        let id = self.unit_id(-lit);
                        self.lrat_chain.push(id);
                    }
                    self.lrat_chain.push(c_ref.id());
                    self.lrat_chain.push(d_ref.id());
                    self.clear_analyzed_literals();
                }
                self.assign_unit(first);
                self.elim_propagate(eliminator, first);
                return;
            }
            if tmp > 0 {
                crate::LOG!(c, "duplicated actual binary clause");
                self.elim_update_removed_clause(eliminator, c, 0);
                self.mark_garbage(c);
                continue;
            }
            eliminator.marked.push(second);
            self.mark_lit(second);
            crate::LOG!(
                "marked second literal {} in binary clause {} {}",
                second,
                first,
                second
            );
        }
    }

    // Unmark all literals saved on the 'marked' stack.

    pub fn unmark_binary_literals(&mut self, eliminator: &mut Eliminator) {
        crate::LOG!("unmarking {} literals", eliminator.marked.len());
        let marked = eliminator.marked.clone();
        for &lit in marked.iter() {
            self.unmark_lit(lit);
        }
        eliminator.marked.clear();
    }

    /*------------------------------------------------------------------------*/

    // Find equivalence for 'pivot'.  Requires that all other literals in
    // binary clauses with 'pivot' are marked (through 'mark_binary_literals');

    pub fn find_equivalence(&mut self, eliminator: &mut Eliminator, pivot: i32) {
        if self.opts.elimequivs == 0 {
            return;
        }

        debug_assert!(self.opts.elimsubst != 0);

        if self.unsat {
            return;
        }
        if self.val(pivot) != 0 {
            return;
        }
        if !eliminator.gates.is_empty() {
            return;
        }

        self.mark_binary_literals(eliminator, pivot);
        if !self.unsat && self.val(pivot) == 0 {
            let os = self.occs(-pivot).clone();
            for &c in os.iter() {
                // SAFETY: 'c' is a live clause in an occurrence list; the
                // accesses below only read its header and literals.
                let c_ref = unsafe { ClauseRef::from_raw(c) };
                if c_ref.garbage() {
                    continue;
                }

                let second = self.second_literal_in_binary_clause(eliminator, c, -pivot);
                if second == 0 {
                    continue;
                }
                let tmp = self.marked_lit(second);
                if tmp > 0 {
                    crate::LOG!("found binary resolved unit {}", second);
                    // did not find a bug where units could occur multiple
                    // times here still solved potential issues with flags
                    if self.lrat {
                        let d = self.find_binary_clause(pivot, second);
                        debug_assert!(!d.is_null());
                        // SAFETY: 'd' is a live binary clause owned by the
                        // solver.
                        let d_ref = unsafe { ClauseRef::from_raw(d) };
                        for lit in d_ref.lits_iter() {
                            if lit == pivot || lit == second {
                                continue;
                            }
                            debug_assert!(self.val(lit) < 0);
                            if self.flags(lit).seen {
                                continue;
                            }
                            self.analyzed.push(lit);
                            self.flags_mut(lit).seen = true;
                            let id = self.unit_id(-lit);
                            self.lrat_chain.push(id);
                        }
                        for lit in c_ref.lits_iter() {
                            if lit == -pivot || lit == second {
                                continue;
                            }
                            debug_assert!(self.val(lit) < 0);
                            if self.flags(lit).seen {
                                continue;
                            }
                            self.analyzed.push(lit);
                            self.flags_mut(lit).seen = true;
                            let id = self.unit_id(-lit);
                            self.lrat_chain.push(id);
                        }
                        self.lrat_chain.push(c_ref.id());
                        self.lrat_chain.push(d_ref.id());
                        self.clear_analyzed_literals();
                    }
                    self.assign_unit(second);
                    self.elim_propagate(eliminator, second);
                    if self.val(pivot) != 0 {
                        break;
                    }
                    if self.unsat {
                        break;
                    }
                }
                if tmp >= 0 {
                    continue;
                }

                crate::LOG!("found equivalence {} = {}", pivot, -second);
                self.stats.eliminate_equivalence += 1;
                self.stats.eliminate_gates += 1;

                crate::LOG!(c, "first gate clause");
                debug_assert!(!c_ref.gate());
                unsafe { (*c).set_gate(true) };
                eliminator.gates.push(c);

                let mut d: *mut Clause = std::ptr::null_mut();
                let ps = self.occs(pivot).clone();
                for &e in ps.iter() {
                    if unsafe { ClauseRef::from_raw(e) }.garbage() {
                        continue;
                    }
                    let other = self.second_literal_in_binary_clause(eliminator, e, pivot);
                    if other == -second {
                        d = e;
                        break;
                    }
                }
                debug_assert!(!d.is_null());

                crate::LOG!(d, "second gate clause");
                debug_assert!(!unsafe { ClauseRef::from_raw(d) }.gate());
                unsafe { (*d).set_gate(true) };
                eliminator.gates.push(d);
                eliminator.gatetype = GateType::Equi as i32;

                break;
            }
        }

        self.unmark_binary_literals(eliminator);
    }

    /*------------------------------------------------------------------------*/

    // Find and gates for 'pivot' with a long clause, in which the pivot occurs
    // positively.  Requires that all other literals in binary clauses with
    // 'pivot' are marked (through 'mark_binary_literals');

    pub fn find_and_gate(&mut self, eliminator: &mut Eliminator, pivot: i32) {
        if self.opts.elimands == 0 {
            return;
        }

        debug_assert!(self.opts.elimsubst != 0);

        if self.unsat {
            return;
        }
        if self.val(pivot) != 0 {
            return;
        }
        if !eliminator.gates.is_empty() {
            return;
        }

        self.mark_binary_literals(eliminator, pivot);
        if !self.unsat && self.val(pivot) == 0 {
            for oidx in 0..self.occs(-pivot).len() {
                let c = self.occs(-pivot)[oidx];
                // SAFETY: 'c' is a live clause in an occurrence list; the
                // accesses below only read its header and literals.
                let c_ref = unsafe { ClauseRef::from_raw(c) };
                if c_ref.garbage() {
                    continue;
                }
                if c_ref.size() < 3 {
                    continue;
                }

                let mut all_literals_marked = true;
                let mut arity: u32 = 0;
                let mut satisfied: i32 = 0;

                for lit in c_ref.lits_iter() {
                    if lit == -pivot {
                        continue;
                    }
                    debug_assert!(lit != pivot);
                    let mut tmp = self.val(lit);
                    if tmp < 0 {
                        continue;
                    }
                    if tmp > 0 {
                        satisfied = lit;
                        break;
                    }
                    tmp = self.marked_lit(lit);
                    if tmp < 0 {
                        arity += 1;
                        continue;
                    }
                    all_literals_marked = false;
                    break;
                }

                if !all_literals_marked {
                    continue;
                }

                if satisfied != 0 {
                    crate::LOG!(c, "satisfied by {} candidate base clause", satisfied);
                    self.mark_garbage(c);
                    continue;
                }

                // The verbose message of the C++ version is only compiled in
                // when logging is enabled and thus is a no-op here.
                crate::LOG!("found arity {} AND gate {} =", arity, -pivot);

                self.stats.eliminate_and += 1;
                self.stats.eliminate_gates += 1;
                eliminator.gatetype = GateType::And as i32;

                debug_assert!(!c_ref.gate());
                unsafe { (*c).set_gate(true) };
                eliminator.gates.push(c);
                for lit in c_ref.lits_iter() {
                    if lit == -pivot {
                        continue;
                    }
                    debug_assert!(lit != pivot);
                    let tmp = self.val(lit);
                    if tmp < 0 {
                        continue;
                    }
                    debug_assert!(tmp == 0);
                    debug_assert!(self.marked_lit(lit) < 0);
                    let idx = self.vidx(lit) as usize;
                    self.marks[idx] *= 2;
                }

                let mut count: u32 = 0;
                let ps = self.occs(pivot).clone();
                for &d in ps.iter() {
                    if unsafe { ClauseRef::from_raw(d) }.garbage() {
                        continue;
                    }
                    let other = self.second_literal_in_binary_clause(eliminator, d, pivot);
                    if other == 0 {
                        continue;
                    }
                    let tmp = self.marked_lit(other);
                    if tmp != 2 {
                        continue;
                    }
                    crate::LOG!(d, "AND gate binary side clause");
                    debug_assert!(!unsafe { ClauseRef::from_raw(d) }.gate());
                    unsafe { (*d).set_gate(true) };
                    eliminator.gates.push(d);
                    count += 1;
                }
                debug_assert!(count >= arity);

                break;
            }
        }

        self.unmark_binary_literals(eliminator);
    }

    /*------------------------------------------------------------------------*/

    // Find and extract ternary clauses.

    pub fn get_ternary_clause(
        &mut self,
        d: *mut Clause,
        a: &mut i32,
        b: &mut i32,
        c: &mut i32,
    ) -> bool {
        // SAFETY: 'd' is a live clause owned by the solver; the accesses
        // below only read its header and literals.
        let d = unsafe { ClauseRef::from_raw(d) };
        if d.garbage() {
            return false;
        }
        if d.size() < 3 {
            return false;
        }
        let mut found = 0;
        *a = 0;
        *b = 0;
        *c = 0;
        for lit in d.lits_iter() {
            if self.val(lit) != 0 {
                continue;
            }
            found += 1;
            if found == 1 {
                *a = lit;
            } else if found == 2 {
                *b = lit;
            } else if found == 3 {
                *c = lit;
            } else {
                return false;
            }
        }
        found == 3
    }

    // This function checks whether 'd' exists as ternary clause.

    pub fn match_ternary_clause(&mut self, d: *mut Clause, a: i32, b: i32, c: i32) -> bool {
        // SAFETY: 'd' is a live clause owned by the solver; the accesses
        // below only read its header and literals.
        let d = unsafe { ClauseRef::from_raw(d) };
        if d.garbage() {
            return false;
        }
        let mut found = 0;
        for lit in d.lits_iter() {
            if self.val(lit) != 0 {
                continue;
            }
            if a != lit && b != lit && c != lit {
                return false;
            }
            found += 1;
        }
        found == 3
    }

    pub fn find_ternary_clause(&mut self, a: i32, b: i32, c: i32) -> *mut Clause {
        let (mut a, mut b, mut c) = (a, b, c);
        let b_occs = self.occs(b).len();
        let c_occs = self.occs(c).len();
        if b_occs > c_occs {
            std::mem::swap(&mut b, &mut c);
        }
        let a_occs = self.occs(a).len();
        let b_occs = self.occs(b).len();
        if a_occs > b_occs {
            std::mem::swap(&mut a, &mut b);
        }
        let os = self.occs(a).clone();
        for &d in os.iter() {
            if self.match_ternary_clause(d, a, b, c) {
                return d;
            }
        }
        std::ptr::null_mut()
    }

    /*------------------------------------------------------------------------*/

    // Find if-then-else gate.

    pub fn find_if_then_else(&mut self, eliminator: &mut Eliminator, pivot: i32) {
        if self.opts.elimites == 0 {
            return;
        }

        debug_assert!(self.opts.elimsubst != 0);

        if self.unsat {
            return;
        }
        if self.val(pivot) != 0 {
            return;
        }
        if !eliminator.gates.is_empty() {
            return;
        }

        let os = self.occs(pivot).clone();
        for i in 0..os.len() {
            let di = os[i];
            let (mut ai, mut bi, mut ci) = (0i32, 0i32, 0i32);
            if !self.get_ternary_clause(di, &mut ai, &mut bi, &mut ci) {
                continue;
            }
            if bi == pivot {
                std::mem::swap(&mut ai, &mut bi);
            }
            if ci == pivot {
                std::mem::swap(&mut ai, &mut ci);
            }
            debug_assert!(ai == pivot);
            for j in (i + 1)..os.len() {
                let dj = os[j];
                let (mut aj, mut bj, mut cj) = (0i32, 0i32, 0i32);
                if !self.get_ternary_clause(dj, &mut aj, &mut bj, &mut cj) {
                    continue;
                }
                if bj == pivot {
                    std::mem::swap(&mut aj, &mut bj);
                }
                if cj == pivot {
                    std::mem::swap(&mut aj, &mut cj);
                }
                debug_assert!(aj == pivot);
                if bi.abs() == cj.abs() {
                    std::mem::swap(&mut bj, &mut cj);
                }
                if ci.abs() == cj.abs() {
                    continue;
                }
                if bi != -bj {
                    continue;
                }
                let d1 = self.find_ternary_clause(-pivot, bi, -ci);
                if d1.is_null() {
                    continue;
                }
                let d2 = self.find_ternary_clause(-pivot, bj, -cj);
                if d2.is_null() {
                    continue;
                }
                crate::LOG!(di, "1st if-then-else");
                crate::LOG!(dj, "2nd if-then-else");
                crate::LOG!(d1, "3rd if-then-else");
                crate::LOG!(d2, "4th if-then-else");
                crate::LOG!("found ITE gate {} == ({} ? {} : {})", pivot, -bi, -ci, -cj);
                debug_assert!(!unsafe { ClauseRef::from_raw(di) }.gate());
                debug_assert!(!unsafe { ClauseRef::from_raw(dj) }.gate());
                debug_assert!(!unsafe { ClauseRef::from_raw(d1) }.gate());
                debug_assert!(!unsafe { ClauseRef::from_raw(d2) }.gate());
                unsafe { (*di).set_gate(true) };
                unsafe { (*dj).set_gate(true) };
                unsafe { (*d1).set_gate(true) };
                unsafe { (*d2).set_gate(true) };
                eliminator.gates.push(di);
                eliminator.gates.push(dj);
                eliminator.gates.push(d1);
                eliminator.gates.push(d2);
                self.stats.eliminate_gates += 1;
                self.stats.eliminate_ite += 1;
                eliminator.gatetype = GateType::Ite as i32;
                return;
            }
        }
    }

    /*------------------------------------------------------------------------*/

    // Find and extract clause.

    pub fn get_clause(&mut self, c: *mut Clause, l: &mut Vec<i32>) -> bool {
        // SAFETY: 'c' is a live clause owned by the solver; the accesses
        // below only read its header and literals.
        let c = unsafe { ClauseRef::from_raw(c) };
        if c.garbage() {
            return false;
        }
        l.clear();
        for lit in c.lits_iter() {
            let tmp = self.val(lit);
            if tmp < 0 {
                continue;
            }
            if tmp > 0 {
                l.clear();
                return false;
            }
            l.push(lit);
        }
        true
    }

    // Check whether 'c' contains only the literals in 'l'.

    pub fn is_clause(&mut self, c: *mut Clause, lits: &Vec<i32>) -> bool {
        // SAFETY: 'c' is a live clause owned by the solver; the accesses
        // below only read its header and literals.
        let c = unsafe { ClauseRef::from_raw(c) };
        if c.garbage() {
            return false;
        }
        let size = lits.len() as i32;
        if c.size() < size {
            return false;
        }
        let mut found = 0;
        for lit in c.lits_iter() {
            let tmp = self.val(lit);
            if tmp < 0 {
                continue;
            }
            if tmp > 0 {
                return false;
            }
            if !lits.contains(&lit) {
                return false;
            }
            found += 1;
            if found > size {
                return false;
            }
        }
        found == size
    }

    pub fn find_clause(&mut self, lits: &Vec<i32>) -> *mut Clause {
        let mut best = 0;
        let mut len = 0usize;
        for &lit in lits.iter() {
            let l = self.occs(lit).len();
            if best != 0 && l >= len {
                continue;
            }
            len = l;
            best = lit;
        }
        if best == 0 {
            return std::ptr::null_mut();
        }
        for oidx in 0..self.occs(best).len() {
            let c = self.occs(best)[oidx];
            if self.is_clause(c, lits) {
                return c;
            }
        }
        std::ptr::null_mut()
    }

    /*------------------------------------------------------------------------*/

    pub fn find_xor_gate(&mut self, eliminator: &mut Eliminator, pivot: i32) {
        if self.opts.elimxors == 0 {
            return;
        }

        debug_assert!(self.opts.elimsubst != 0);

        if self.unsat {
            return;
        }
        if self.val(pivot) != 0 {
            return;
        }
        if !eliminator.gates.is_empty() {
            return;
        }

        let mut lits: Vec<i32> = Vec::new();

        let os = self.occs(pivot).clone();
        for &d in os.iter() {
            if !self.get_clause(d, &mut lits) {
                continue;
            }

            let size = lits.len() as i32; // clause size
            let arity = size - 1; // arity of XOR

            if size < 3 {
                continue;
            }
            if arity > self.opts.elimxorlim {
                continue;
            }

            debug_assert!(eliminator.gates.is_empty());

            let mut needed: u32 = (1u32 << arity) - 1; // additional clauses
            let mut signs: u32 = 0; // literals to negate

            loop {
                let prev = signs;
                loop {
                    signs += 1;
                    if !crate::util::parity(signs) {
                        break;
                    }
                }
                for j in 0..(size as usize) {
                    let bit = 1u32 << j;
                    let lit = lits[j];
                    if (prev & bit) != (signs & bit) {
                        lits[j] = -lit;
                    }
                }
                let e = self.find_clause(&lits);
                if e.is_null() {
                    break;
                }
                eliminator.gates.push(e);
                needed -= 1;
                if needed == 0 {
                    break;
                }
            }

            if needed != 0 {
                eliminator.gates.clear();
                continue;
            }

            eliminator.gates.push(d);
            debug_assert!(eliminator.gates.len() == (1u32 << arity) as usize);

            // The verbose message of the C++ version is only compiled in
            // when logging is enabled and thus is a no-op here.
            crate::LOG!("found arity {} XOR gate {} =", arity, -pivot);

            self.stats.eliminate_gates += 1;
            self.stats.eliminate_xor += 1;

            // Remove those clauses from the list of gate clauses which have
            // already been marked as gates before (and thus do not
            // contribute to this gate).
            let mut j = 0usize;
            for i in 0..eliminator.gates.len() {
                let e = eliminator.gates[i];
                if unsafe { ClauseRef::from_raw(e) }.gate() {
                    continue;
                }
                unsafe { (*e).set_gate(true) };
                crate::LOG!(e, "contributing");
                eliminator.gates[j] = e;
                j += 1;
            }
            eliminator.gates.truncate(j);
            eliminator.gatetype = GateType::Xor as i32;
            break;
        }
    }

    /*------------------------------------------------------------------------*/

    // Find a gate for 'pivot'.  If such a gate is found, the gate clauses are
    // marked and pushed on the stack of gates.  Further hyper unary resolution
    // might detect units, which are propagated.  This might assign the pivot
    // or even produce the empty clause.

    pub fn find_gate_clauses(&mut self, eliminator: &mut Eliminator, pivot: i32) {
        if self.opts.elimsubst == 0 {
            return;
        }

        if self.unsat {
            return;
        }
        if self.val(pivot) != 0 {
            return;
        }

        debug_assert!(eliminator.gates.is_empty());

        self.find_equivalence(eliminator, pivot);
        self.find_and_gate(eliminator, pivot);
        self.find_and_gate(eliminator, -pivot);
        self.find_if_then_else(eliminator, pivot);
        self.find_xor_gate(eliminator, pivot);
        self.find_definition(eliminator, pivot);
    }

    pub fn unmark_gate_clauses(&mut self, eliminator: &mut Eliminator) {
        crate::LOG!("unmarking {} gate clauses", eliminator.gates.len());
        let gates = eliminator.gates.clone();
        for &c in gates.iter() {
            debug_assert!(unsafe { ClauseRef::from_raw(c) }.gate());
            unsafe { (*c).set_gate(false) };
        }
        eliminator.gates.clear();
        eliminator.definition_unit = 0;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::internal::Vals;
    use crate::flags::Flags;
    use crate::var::Var;

    /// Minimal 'Internal' setup which is sufficient for testing the gate
    /// detection (no assignments, all variables active).
    fn new_internal(max_var: i32) -> Internal {
        let mut internal = Internal::default();
        let nvars = (max_var + 1) as usize;
        internal.max_var = max_var;
        // As in the C++ version the 'vals' array is accessed with negative
        // indices as well, thus it is allocated with an offset into the
        // middle of the allocated block.
        internal.vals = Vals::new(nvars);
        internal.marks = vec![0i8; nvars];
        internal.ftab = vec![Flags::default(); nvars];
        internal.vtab = vec![Var::default(); nvars];
        for f in internal.ftab.iter_mut() {
            f.status = Flags::ACTIVE;
        }
        internal.stats.vars_active = max_var as i64;
        internal.init_occs();
        internal
    }

    fn new_clause(literals: Vec<i32>) -> *mut Clause {
        Clause::new_alloc(0, false, 0, &literals)
    }

    /// Add a clause to the occurrence lists of all its literals.
    fn add_clause(internal: &mut Internal, c: *mut Clause) {
        // SAFETY: 'c' is a live clause owned by the caller; only its
        // literals are read.
        for lit in unsafe { ClauseRef::from_raw(c) }.lits_iter() {
            internal.occs(lit).push(c);
        }
    }

    #[test]
    fn test_second_literal_in_binary_clause() {
        let mut internal = new_internal(3);
        let mut eliminator = Eliminator::new(&mut internal as *mut Internal);

        let binary = new_clause(vec![1, 2]);
        assert_eq!(
            internal.second_literal_in_binary_clause(&mut eliminator, binary, 1),
            2
        );
        assert_eq!(
            internal.second_literal_in_binary_clause(&mut eliminator, binary, 2),
            1
        );

        // A clause with more than one other literal is not binary.
        let ternary = new_clause(vec![1, 2, 3]);
        assert_eq!(
            internal.second_literal_in_binary_clause(&mut eliminator, ternary, 1),
            0
        );

        // Falsified literals are ignored, thus the clause becomes binary.
        internal.set_val(3, -1);
        let falsified = new_clause(vec![1, 2, 3]);
        assert_eq!(
            internal.second_literal_in_binary_clause(&mut eliminator, falsified, 1),
            2
        );

        unsafe {
            crate::clause::Clause::free_alloc(binary);
            crate::clause::Clause::free_alloc(ternary);
            crate::clause::Clause::free_alloc(falsified);
        }
    }

    #[test]
    fn test_second_literal_in_binary_clause_lrat() {
        let mut internal = new_internal(3);

        let binary = new_clause(vec![1, 2]);
        assert_eq!(internal.second_literal_in_binary_clause_lrat(binary, 1), 2);

        // Garbage clauses are ignored.
        unsafe { (*binary).set_garbage(true) };
        assert_eq!(internal.second_literal_in_binary_clause_lrat(binary, 1), 0);

        unsafe { crate::clause::Clause::free_alloc(binary) };
    }

    #[test]
    fn test_find_binary_clause() {
        let mut internal = new_internal(4);

        let c1 = new_clause(vec![1, 2]);
        let c2 = new_clause(vec![3, 4]);
        add_clause(&mut internal, c1);
        add_clause(&mut internal, c2);

        assert_eq!(internal.find_binary_clause(1, 2), c1);
        assert_eq!(internal.find_binary_clause(2, 1), c1);
        assert_eq!(internal.find_binary_clause(3, 4), c2);
        // There is no binary clause with the literals '1' and '4'.
        assert!(internal.find_binary_clause(1, 4).is_null());

        unsafe {
            crate::clause::Clause::free_alloc(c1);
            crate::clause::Clause::free_alloc(c2);
        }
    }

    #[test]
    fn test_mark_binary_literals() {
        let mut internal = new_internal(3);
        let mut eliminator = Eliminator::new(&mut internal as *mut Internal);

        let c1 = new_clause(vec![1, 2]);
        let c2 = new_clause(vec![1, 3]);
        add_clause(&mut internal, c1);
        add_clause(&mut internal, c2);

        internal.mark_binary_literals(&mut eliminator, 1);
        assert_eq!(eliminator.marked.len(), 2);
        assert!(internal.marked_lit(2) > 0);
        assert!(internal.marked_lit(3) > 0);

        internal.unmark_binary_literals(&mut eliminator);
        assert!(eliminator.marked.is_empty());
        assert_eq!(internal.marked_lit(2), 0);
        assert_eq!(internal.marked_lit(3), 0);

        unsafe {
            crate::clause::Clause::free_alloc(c1);
            crate::clause::Clause::free_alloc(c2);
        }
    }

    #[test]
    fn test_find_equivalence() {
        let mut internal = new_internal(3);
        let mut eliminator = Eliminator::new(&mut internal as *mut Internal);

        // The clauses '(1 2)' and '(-1 -2)' show that '1' is equivalent to
        // the negation of '2'.
        let c1 = new_clause(vec![1, 2]);
        let c2 = new_clause(vec![-1, -2]);
        add_clause(&mut internal, c1);
        add_clause(&mut internal, c2);

        internal.find_equivalence(&mut eliminator, 1);
        assert_eq!(eliminator.gates.len(), 2);
        assert!(unsafe { ClauseRef::from_raw(c1) }.gate());
        assert!(unsafe { ClauseRef::from_raw(c2) }.gate());
        assert_eq!(internal.stats.eliminate_equivalence, 1);
        assert_eq!(internal.stats.eliminate_gates, 1);
        assert_eq!(eliminator.gatetype, GateType::Equi as i32);

        internal.unmark_gate_clauses(&mut eliminator);
        assert!(eliminator.gates.is_empty());
        assert!(!unsafe { ClauseRef::from_raw(c1) }.gate());
        assert!(!unsafe { ClauseRef::from_raw(c2) }.gate());

        unsafe {
            crate::clause::Clause::free_alloc(c1);
            crate::clause::Clause::free_alloc(c2);
        }
    }

    #[test]
    fn test_find_and_gate() {
        let mut internal = new_internal(3);
        let mut eliminator = Eliminator::new(&mut internal as *mut Internal);

        // The clause '(-1 -2 -3)' together with the binary clauses '(1 2)'
        // and '(1 3)' forms an AND gate with arity two.
        let c1 = new_clause(vec![1, 2]);
        let c2 = new_clause(vec![1, 3]);
        let c3 = new_clause(vec![-1, -2, -3]);
        add_clause(&mut internal, c1);
        add_clause(&mut internal, c2);
        add_clause(&mut internal, c3);

        internal.find_and_gate(&mut eliminator, 1);
        assert_eq!(eliminator.gates.len(), 3);
        assert!(unsafe { ClauseRef::from_raw(c1) }.gate());
        assert!(unsafe { ClauseRef::from_raw(c2) }.gate());
        assert!(unsafe { ClauseRef::from_raw(c3) }.gate());
        assert_eq!(internal.stats.eliminate_and, 1);
        assert_eq!(internal.stats.eliminate_gates, 1);
        assert_eq!(eliminator.gatetype, GateType::And as i32);

        unsafe {
            crate::clause::Clause::free_alloc(c1);
            crate::clause::Clause::free_alloc(c2);
            crate::clause::Clause::free_alloc(c3);
        }
    }

    #[test]
    fn test_get_and_match_ternary_clause() {
        let mut internal = new_internal(4);

        let c = new_clause(vec![1, 2, 3]);
        let (mut a, mut b, mut cc) = (0, 0, 0);
        assert!(internal.get_ternary_clause(c, &mut a, &mut b, &mut cc));
        assert_eq!((a, b, cc), (1, 2, 3));
        assert!(internal.match_ternary_clause(c, 1, 2, 3));
        assert!(!internal.match_ternary_clause(c, 1, 2, 4));

        // Assigned literals are not part of the ternary clause.
        internal.set_val(3, 1);
        let assigned = new_clause(vec![1, 2, 3]);
        assert!(!internal.get_ternary_clause(assigned, &mut a, &mut b, &mut cc));
        assert!(!internal.match_ternary_clause(assigned, 1, 2, 3));

        unsafe {
            crate::clause::Clause::free_alloc(c);
            crate::clause::Clause::free_alloc(assigned);
        }
    }

    #[test]
    fn test_find_ternary_clause() {
        let mut internal = new_internal(4);

        let c = new_clause(vec![1, 2, 3]);
        add_clause(&mut internal, c);

        assert_eq!(internal.find_ternary_clause(1, 2, 3), c);
        assert_eq!(internal.find_ternary_clause(3, 2, 1), c);
        assert!(internal.find_ternary_clause(1, 2, 4).is_null());

        unsafe { crate::clause::Clause::free_alloc(c) };
    }

    #[test]
    fn test_get_and_is_clause() {
        let mut internal = new_internal(4);

        let c = new_clause(vec![1, 2, 3]);
        let mut lits: Vec<i32> = Vec::new();
        assert!(internal.get_clause(c, &mut lits));
        assert_eq!(lits, vec![1, 2, 3]);

        assert!(internal.is_clause(c, &vec![1, 2, 3]));
        assert!(internal.is_clause(c, &vec![3, 2, 1]));
        assert!(!internal.is_clause(c, &vec![1, 2]));
        assert!(!internal.is_clause(c, &vec![1, 2, 4]));

        // Falsified literals are removed, but a satisfied literal makes the
        // clause fail.
        internal.set_val(3, -1);
        let falsified = new_clause(vec![1, 2, 3]);
        let mut lits: Vec<i32> = Vec::new();
        assert!(internal.get_clause(falsified, &mut lits));
        assert_eq!(lits, vec![1, 2]);

        internal.set_val(3, 1);
        let satisfied = new_clause(vec![1, 2, 3]);
        let mut lits: Vec<i32> = Vec::new();
        assert!(!internal.get_clause(satisfied, &mut lits));
        assert!(lits.is_empty());

        unsafe {
            crate::clause::Clause::free_alloc(c);
            crate::clause::Clause::free_alloc(falsified);
            crate::clause::Clause::free_alloc(satisfied);
        }
    }

    #[test]
    fn test_find_clause() {
        let mut internal = new_internal(4);

        let c1 = new_clause(vec![1, 2]);
        let c2 = new_clause(vec![1, 2, 3]);
        add_clause(&mut internal, c1);
        add_clause(&mut internal, c2);

        assert_eq!(internal.find_clause(&vec![1, 2]), c1);
        assert_eq!(internal.find_clause(&vec![1, 2, 3]), c2);
        assert!(internal.find_clause(&vec![1, 4]).is_null());

        unsafe {
            crate::clause::Clause::free_alloc(c1);
            crate::clause::Clause::free_alloc(c2);
        }
    }

    #[test]
    fn test_find_xor_gate() {
        let mut internal = new_internal(4);
        let mut eliminator = Eliminator::new(&mut internal as *mut Internal);

        // The four clauses form an XOR gate with arity two.  The gate clauses
        // are those where an even number of the literals of the pivot
        // clause are negated.
        let c1 = new_clause(vec![1, 2, 3]);
        let c2 = new_clause(vec![-1, -2, 3]);
        let c3 = new_clause(vec![-1, 2, -3]);
        let c4 = new_clause(vec![1, -2, -3]);
        add_clause(&mut internal, c1);
        add_clause(&mut internal, c2);
        add_clause(&mut internal, c3);
        add_clause(&mut internal, c4);

        internal.find_xor_gate(&mut eliminator, 1);
        assert_eq!(eliminator.gates.len(), 4);
        assert_eq!(internal.stats.eliminate_xor, 1);
        assert_eq!(internal.stats.eliminate_gates, 1);
        assert_eq!(eliminator.gatetype, GateType::Xor as i32);
        for &c in [c1, c2, c3, c4].iter() {
            assert!(unsafe { ClauseRef::from_raw(c) }.gate());
        }

        unsafe {
            crate::clause::Clause::free_alloc(c1);
            crate::clause::Clause::free_alloc(c2);
            crate::clause::Clause::free_alloc(c3);
            crate::clause::Clause::free_alloc(c4);
        }
    }

    #[test]
    fn test_find_if_then_else() {
        let mut internal = new_internal(5);
        let mut eliminator = Eliminator::new(&mut internal as *mut Internal);

        // The if-then-else gate '1 == (2 ? 3 : 4)'.
        let di = new_clause(vec![1, 2, 3]);
        let dj = new_clause(vec![1, -2, 4]);
        let d1 = new_clause(vec![-1, 2, -3]);
        let d2 = new_clause(vec![-1, -2, -4]);
        add_clause(&mut internal, di);
        add_clause(&mut internal, dj);
        add_clause(&mut internal, d1);
        add_clause(&mut internal, d2);

        internal.find_if_then_else(&mut eliminator, 1);
        assert_eq!(eliminator.gates.len(), 4);
        assert_eq!(internal.stats.eliminate_ite, 1);
        assert_eq!(internal.stats.eliminate_gates, 1);
        assert_eq!(eliminator.gatetype, GateType::Ite as i32);
        for &c in [di, dj, d1, d2].iter() {
            assert!(unsafe { ClauseRef::from_raw(c) }.gate());
        }

        unsafe {
            crate::clause::Clause::free_alloc(di);
            crate::clause::Clause::free_alloc(dj);
            crate::clause::Clause::free_alloc(d1);
            crate::clause::Clause::free_alloc(d2);
        }
    }
}
