// Ported from legacy/src/proof.cpp and legacy/src/proof.hpp

use crate::clause::Clause;
use crate::internal::Internal;
use crate::tracer::ConclusionType;

pub struct Proof {
    pub internal: *mut Internal,
    pub clause: Vec<i32>,
    pub proof_chain: Vec<i64>,
    pub clause_id: i64,
    pub redundant: bool,
    pub witness: i32,
    pub tracers: Vec<usize>,
    pub file_tracers: Vec<usize>,
}

impl Proof {
    pub fn new(internal: *mut Internal) -> Self {
        Proof {
            internal,
            clause: Vec::new(),
            proof_chain: Vec::new(),
            clause_id: 0,
            redundant: false,
            witness: 0,
            tracers: Vec::new(),
            file_tracers: Vec::new(),
        }
    }

    pub fn connect(&mut self, t: usize) {
        self.tracers.push(t);
    }

    pub fn disconnect(&mut self, t: usize) {
        self.tracers.retain(|&x| x != t);
    }

    fn add_literal(&mut self, internal_lit: i32) {
        let external_lit = unsafe { (*self.internal).externalize(internal_lit) };
        self.clause.push(external_lit);
    }

    fn notify_add_original_clause(&mut self, _restore: bool) {
        self.clause.clear();
        self.clause_id = 0;
    }

    fn notify_add_derived_clause(&mut self) {
        self.proof_chain.clear();
        self.clause.clear();
        self.clause_id = 0;
        self.witness = 0;
    }

    fn notify_delete_clause(&mut self) {
        self.clause.clear();
        self.clause_id = 0;
    }

    fn notify_demote_clause(&mut self) {
        self.clause.clear();
        self.clause_id = 0;
    }

    fn notify_weaken_minus(&mut self) {
        self.clause.clear();
        self.clause_id = 0;
    }

    fn notify_strengthen(&mut self) {
        self.clause_id = 0;
    }

    fn notify_finalize_clause(&mut self) {
        self.clause.clear();
        self.clause_id = 0;
    }

    fn notify_add_assumption(&mut self) {
        self.clause.clear();
    }

    fn notify_add_constraint(&mut self) {
        self.clause.clear();
    }

    fn notify_add_assumption_clause(&mut self) {
        self.proof_chain.clear();
        self.clause.clear();
        self.clause_id = 0;
    }

    pub fn add_original_clause(&mut self, id: i64, r: bool, c: &[i32]) {
        assert!(self.clause.is_empty());
        for &lit in c {
            self.add_literal(lit);
        }
        self.clause_id = id;
        self.redundant = r;
        self.notify_add_original_clause(false);
    }

    pub fn add_external_original_clause(&mut self, id: i64, r: bool, c: &[i32], restore: bool) {
        assert!(self.clause.is_empty());
        for &lit in c {
            self.clause.push(lit);
        }
        self.clause_id = id;
        self.redundant = r;
        self.notify_add_original_clause(restore);
    }

    pub fn delete_external_original_clause(&mut self, id: i64, r: bool, c: &[i32]) {
        assert!(self.clause.is_empty());
        for &lit in c {
            self.clause.push(lit);
        }
        self.clause_id = id;
        self.redundant = r;
        self.notify_delete_clause();
    }

    pub fn add_derived_empty_clause(&mut self, id: i64, chain: &[i64]) {
        assert!(self.clause.is_empty());
        assert!(self.proof_chain.is_empty());
        for &cid in chain {
            self.proof_chain.push(cid);
        }
        self.clause_id = id;
        self.redundant = false;
        self.notify_add_derived_clause();
    }

    pub fn add_derived_unit_clause(&mut self, id: i64, unit: i32, chain: &[i64]) {
        assert!(self.proof_chain.is_empty());
        assert!(self.clause.is_empty());
        self.add_literal(unit);
        for &cid in chain {
            self.proof_chain.push(cid);
        }
        self.clause_id = id;
        self.redundant = false;
        self.notify_add_derived_clause();
    }

    pub fn add_derived_clause_clause(&mut self, c: *mut Clause, chain: &[i64]) {
        assert!(self.clause.is_empty());
        assert!(self.proof_chain.is_empty());
        let lits = unsafe { (*c).literals.clone() };
        for lit in lits {
            self.add_literal(lit);
        }
        for &cid in chain {
            self.proof_chain.push(cid);
        }
        unsafe {
            self.clause_id = (*c).id;
            self.redundant = (*c).redundant;
        }
        self.notify_add_derived_clause();
    }

    pub fn add_derived_clause_literals(&mut self, id: i64, r: bool, c: &[i32], chain: &[i64]) {
        assert!(self.clause.is_empty());
        assert!(self.proof_chain.is_empty());
        for &lit in c {
            self.add_literal(lit);
        }
        for &cid in chain {
            self.proof_chain.push(cid);
        }
        self.clause_id = id;
        self.redundant = r;
        self.notify_add_derived_clause();
    }

    pub fn add_derived_rat_clause_clause(&mut self, c: *mut Clause, w: i32, chain: &[i64]) {
        assert!(self.clause.is_empty());
        assert!(self.proof_chain.is_empty());
        let lits = unsafe { (*c).literals.clone() };
        for lit in lits {
            self.add_literal(lit);
        }
        for &cid in chain {
            self.proof_chain.push(cid);
        }
        unsafe {
            self.clause_id = (*c).id;
            self.redundant = (*c).redundant;
        }
        self.witness = w;
        self.notify_add_derived_clause();
    }

    pub fn add_derived_rat_clause_literals(&mut self, id: i64, r: bool, w: i32, c: &[i32], chain: &[i64]) {
        assert!(self.clause.is_empty());
        assert!(self.proof_chain.is_empty());
        for &lit in c {
            self.add_literal(lit);
        }
        for &cid in chain {
            self.proof_chain.push(cid);
        }
        self.clause_id = id;
        self.redundant = r;
        self.witness = w;
        self.notify_add_derived_clause();
    }

    pub fn add_assumption_clause_literals(&mut self, id: i64, c: &[i32], chain: &[i64]) {
        assert!(self.clause.is_empty());
        assert!(self.proof_chain.is_empty());
        for &lit in c {
            self.clause.push(lit);
        }
        for &cid in chain {
            self.proof_chain.push(cid);
        }
        self.clause_id = id;
        self.notify_add_assumption_clause();
    }

    pub fn add_assumption_clause_unit(&mut self, id: i64, lit: i32, chain: &[i64]) {
        assert!(self.clause.is_empty());
        assert!(self.proof_chain.is_empty());
        self.clause.push(lit);
        for &cid in chain {
            self.proof_chain.push(cid);
        }
        self.clause_id = id;
        self.notify_add_assumption_clause();
    }

    pub fn add_assumption(&mut self, a: i32) {
        assert!(self.clause.is_empty());
        assert!(self.proof_chain.is_empty());
        self.clause.push(a);
        self.notify_add_assumption();
    }

    pub fn add_constraint(&mut self, c: &[i32]) {
        assert!(self.clause.is_empty());
        assert!(self.proof_chain.is_empty());
        for &lit in c {
            self.clause.push(lit);
        }
        self.notify_add_constraint();
    }

    pub fn reset_assumptions(&mut self) {}

    pub fn delete_clause(&mut self, id: i64, r: bool, c: &[i32]) {
        assert!(self.clause.is_empty());
        for &lit in c {
            self.add_literal(lit);
        }
        self.clause_id = id;
        self.redundant = r;
        self.notify_delete_clause();
    }

    pub fn delete_clause_ptr(&mut self, c: *mut Clause) {
        self.clause.clear();
        let lits = unsafe { (*c).literals.clone() };
        for lit in lits {
            self.add_literal(lit);
        }
        unsafe {
            self.clause_id = (*c).id;
            self.redundant = (*c).redundant;
        }
        self.notify_delete_clause();
    }

    pub fn weaken_minus(&mut self, id: i64, c: &[i32]) {
        assert!(self.clause.is_empty());
        for &lit in c {
            self.add_literal(lit);
        }
        self.clause_id = id;
        self.notify_weaken_minus();
    }

    pub fn weaken_minus_clause(&mut self, c: *mut Clause) {
        assert!(self.clause.is_empty());
        let lits = unsafe { (*c).literals.clone() };
        for lit in lits {
            self.add_literal(lit);
        }
        unsafe {
            self.clause_id = (*c).id;
        }
        self.notify_weaken_minus();
    }

    pub fn weaken_plus_literals(&mut self, id: i64, c: &[i32]) {
        self.weaken_minus(id, c);
        self.delete_clause(id, false, c);
    }

    pub fn weaken_plus_clause(&mut self, c: *mut Clause) {
        self.weaken_minus_clause(c);
        self.delete_clause_ptr(c);
    }

    pub fn delete_unit_clause(&mut self, id: i64, lit: i32) {
        assert!(self.clause.is_empty());
        self.add_literal(lit);
        self.clause_id = id;
        self.redundant = false;
        self.notify_delete_clause();
    }

    pub fn finalize_unit(&mut self, id: i64, lit: i32) {
        assert!(self.clause.is_empty());
        self.add_literal(lit);
        self.clause_id = id;
        self.notify_finalize_clause();
    }

    pub fn finalize_external_unit(&mut self, id: i64, lit: i32) {
        assert!(self.clause.is_empty());
        self.clause.push(lit);
        self.clause_id = id;
        self.notify_finalize_clause();
    }

    pub fn finalize_clause(&mut self, id: i64, c: &[i32]) {
        assert!(self.clause.is_empty());
        for &lit in c {
            self.add_literal(lit);
        }
        self.clause_id = id;
        self.notify_finalize_clause();
    }

    pub fn finalize_clause_ptr(&mut self, c: *mut Clause) {
        assert!(self.clause.is_empty());
        let lits = unsafe { (*c).literals.clone() };
        for lit in lits {
            self.add_literal(lit);
        }
        unsafe {
            self.clause_id = (*c).id;
        }
        self.notify_finalize_clause();
    }

    pub fn report_status(&mut self, _status: i32, _id: i64) {}

    pub fn begin_proof(&mut self, _id: i64) {}

    pub fn conclude_unsat(&mut self, _con: ConclusionType, _conclusion: &[i64]) {}

    pub fn conclude_sat(&mut self, _model: &[i32]) {}

    pub fn conclude_unknown(&mut self, _trail: &[i32]) {}

    pub fn solve_query(&mut self) {}

    pub fn strengthen(&mut self, id: i64) {
        self.clause_id = id;
        self.notify_strengthen();
    }

    pub fn demote_clause(&mut self) {
        self.notify_demote_clause();
    }

    pub fn flush_clause(&mut self, c: *mut Clause) {
        assert!(self.clause.is_empty());
        let mut new_id = 0i64;
        unsafe {
            let antecedents = (*self.internal).lrat || (*self.internal).frat;
            let size = (*c).size as usize;
            let lits = (*c).literals.clone();
            for i in 0..size {
                let internal_lit = lits[i];
                if (*self.internal).fixed(internal_lit) < 0 {
                    if antecedents {
                        let id = (*self.internal).unit_id(-internal_lit);
                        self.proof_chain.push(id);
                    }
                    continue;
                }
                self.add_literal(internal_lit);
            }
            self.proof_chain.push((*c).id);
            self.redundant = (*c).redundant;
            new_id = (*self.internal).clause_id + 1;
            (*self.internal).clause_id = new_id;
            self.clause_id = new_id;
        }
        self.notify_add_derived_clause();
        // delete_clause (c)
        self.clause.clear();
        unsafe {
            let size = (*c).size as usize;
            let lits = (*c).literals.clone();
            for i in 0..size {
                self.add_literal(lits[i]);
            }
            self.clause_id = (*c).id;
            self.redundant = (*c).redundant;
        }
        self.notify_delete_clause();
        unsafe {
            (*c).id = new_id;
        }
    }

    pub fn strengthen_clause(&mut self, c: *mut Clause, remove: i32, chain: &[i64]) {
        assert!(self.clause.is_empty());
        unsafe {
            let size = (*c).size as usize;
            let lits = (*c).literals.clone();
            for i in 0..size {
                let internal_lit = lits[i];
                if internal_lit == remove {
                    continue;
                }
                self.add_literal(internal_lit);
            }
        }
        let new_id = unsafe { (*self.internal).clause_id + 1 };
        unsafe {
            (*self.internal).clause_id = new_id;
        }
        self.clause_id = new_id;
        self.redundant = unsafe { (*c).redundant };
        for &cid in chain {
            self.proof_chain.push(cid);
        }
        self.notify_add_derived_clause();
        // delete_clause (c)
        self.clause.clear();
        unsafe {
            let size = (*c).size as usize;
            let lits = (*c).literals.clone();
            for i in 0..size {
                self.add_literal(lits[i]);
            }
            self.clause_id = (*c).id;
            self.redundant = (*c).redundant;
        }
        self.notify_delete_clause();
        unsafe {
            (*c).id = new_id;
        }
    }

    pub fn otfs_strengthen_clause(&mut self, c: *mut Clause, old: &[i32], chain: &[i64]) {
        assert!(self.clause.is_empty());
        unsafe {
            let size = (*c).size as usize;
            let lits = (*c).literals.clone();
            for i in 0..size {
                self.add_literal(lits[i]);
            }
        }
        let new_id = unsafe { (*self.internal).clause_id + 1 };
        unsafe {
            (*self.internal).clause_id = new_id;
        }
        self.clause_id = new_id;
        self.redundant = unsafe { (*c).redundant };
        for &cid in chain {
            self.proof_chain.push(cid);
        }
        self.notify_add_derived_clause();
        let c_id = unsafe { (*c).id };
        let c_red = unsafe { (*c).redundant };
        self.delete_clause(c_id, c_red, old);
        unsafe {
            (*c).id = new_id;
        }
    }

    pub fn flush(&mut self) {}
}
