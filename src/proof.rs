// Ported from legacy/src/proof.cpp and legacy/src/proof.hpp
//
// The 'notify_*' helpers below dispatch to the connected tracers
// ('Proof::add_derived_clause()' and friends in C++), which were
// previously no-ops here: 'self.tracers' holds pointers to boxed
// 'crate::tracer::AnyTracer' values (see tracer.rs).
//
// Known gaps inherited from call sites outside this file (not
// fixed here, see src/solver.rs): conflict-analysis learned
// clauses ('clause.rs' 'new_learned_redundant_clause'), learned
// units/empty clauses ('analyze.rs') and elimination resolvents
// ('elim.rs') never call into 'Proof' (TODO stubs there), so
// streamed LRAT/FRAT/LIDRUP/IDRUP/VeriPB proofs are incomplete
// for UNSAT results that need those derivations.  The DRAT tracer
// compensates at 'report_status' time by replaying the clauses
// present in the internal database (see drattracer.rs); the other
// tracers do not.

use crate::clause::{Clause, ClauseRef};
use crate::internal::Internal;
use crate::tracer::{AnyTracer, ConclusionType, TracerKey};

pub struct Proof {
    /// Non-owning back-pointer to the solver state.  The owning 'Solver'
    /// keeps 'Internal' (and thus this 'Proof') alive, so the pointer is
    /// valid for the whole lifetime of the object; it is never freed here.
    pub internal: *mut Internal,
    pub clause: Vec<i32>,
    pub proof_chain: Vec<i64>,
    pub clause_id: i64,
    pub redundant: bool,
    pub witness: i32,
    /// Non-owning tracer keys connected through the legacy raw API
    /// ('connect').  The caller keeps ownership: in the solver this is
    /// 'Solver::drop' for the checker carriers, and unit tests free them
    /// after dropping the proof.  File tracers opened by the solver use
    /// 'owned_tracers' instead.
    pub tracers: Vec<TracerKey>,
    /// File tracers owned by this proof, with stable heap addresses used
    /// as keys by 'Internal::file_tracers'.  This is the single owner:
    /// they are closed and dropped with the proof, never by 'Solver::drop'.
    owned_tracers: Vec<Box<AnyTracer>>,
    /// External clauses in the order a DRAT checker would hold
    /// them after the streamed events so far (originals and
    /// derived additions inserted, deletions removed, weaken /
    /// finalize are no-ops for DRAT).  Used only by the DRAT
    /// replay fallback in 'drattracer.rs'.
    pub tracked_clauses: Vec<Vec<i32>>,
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
            owned_tracers: Vec::new(),
            tracked_clauses: Vec::new(),
        }
    }

    /// Connect a tracer through the legacy raw-pointer API.  The tracer
    /// allocation stays owned by the caller (see 'tracers').
    pub fn connect(&mut self, t: usize) {
        let key = TracerKey::from_addr(t);
        if !self.tracers.contains(&key) {
            self.tracers.push(key);
        }
    }

    pub fn disconnect(&mut self, t: usize) {
        let key = TracerKey::from_addr(t);
        self.tracers.retain(|&x| x != key);
        if let Some(pos) = self
            .owned_tracers
            .iter()
            .position(|x| TracerKey::from_ref(x) == key)
        {
            self.owned_tracers.remove(pos);
        }
    }

    /// Transfer ownership of 'tracer' to the proof and return its stable
    /// key.  Used for the file tracers opened by the solver.
    pub fn connect_owned(&mut self, tracer: AnyTracer) -> TracerKey {
        let boxed = Box::new(tracer);
        let key = TracerKey::from_ref(&boxed);
        self.owned_tracers.push(boxed);
        key
    }

    /// Take the non-owned tracer keys out (used by 'Solver::drop' to free
    /// them exactly once after the proof is gone).
    pub fn take_tracers(&mut self) -> Vec<TracerKey> {
        std::mem::take(&mut self.tracers)
    }

    fn add_literal(&mut self, internal_lit: i32) {
        let external_lit = unsafe { (*self.internal).externalize(internal_lit) };
        self.clause.push(external_lit);
    }

    fn for_each_tracer(&mut self, mut f: impl FnMut(&mut AnyTracer)) {
        // Owned file tracers first (they are connected before the checker
        // carriers in the solver), then the non-owned legacy keys.
        for t in &mut self.owned_tracers {
            f(t);
        }
        let tracers = self.tracers.clone();
        for t in tracers {
            if t.is_null() {
                continue;
            }
            // SAFETY: non-owned keys are live tracer allocations kept
            // alive by the caller for the whole proof lifetime (see
            // 'tracers'); they are never aliased by an owned tracer.
            f(unsafe { t.as_mut() });
        }
    }

    fn has_drat_tracer(&self) -> bool {
        self.owned_tracers
            .iter()
            .any(|t| matches!(&**t, AnyTracer::Drat(_)))
            || self.tracers.iter().any(|&t| {
                !t.is_null()
                    // SAFETY: see 'for_each_tracer'.
                    && matches!(unsafe { t.as_ref() }, AnyTracer::Drat(_))
            })
    }

    fn tracked_add(&mut self, clause: &[i32]) {
        if self.has_drat_tracer() {
            self.tracked_clauses.push(clause.to_vec());
        }
    }

    fn tracked_remove(&mut self, clause: &[i32]) {
        if !self.has_drat_tracer() {
            return;
        }
        let mut sorted = clause.to_vec();
        sorted.sort_unstable();
        if let Some(pos) = self.tracked_clauses.iter().position(|c| {
            let mut s = c.clone();
            s.sort_unstable();
            s == sorted
        }) {
            self.tracked_clauses.remove(pos);
        }
    }

    fn notify_add_original_clause(&mut self, restore: bool) {
        let clause = self.clause.clone();
        let id = self.clause_id;
        let redundant = self.redundant;
        self.tracked_add(&clause);
        self.for_each_tracer(|t| t.add_original_clause(id, redundant, &clause, restore));
        self.clause.clear();
        self.clause_id = 0;
    }

    fn notify_add_derived_clause(&mut self) {
        let clause = self.clause.clone();
        let chain = self.proof_chain.clone();
        let id = self.clause_id;
        let redundant = self.redundant;
        let witness = self.witness;
        self.tracked_add(&clause);
        self.for_each_tracer(|t| {
            t.add_derived_clause(id, redundant, witness, &clause, &chain)
        });
        self.proof_chain.clear();
        self.clause.clear();
        self.clause_id = 0;
        self.witness = 0;
    }

    fn notify_delete_clause(&mut self) {
        let clause = self.clause.clone();
        let id = self.clause_id;
        let redundant = self.redundant;
        self.tracked_remove(&clause);
        self.for_each_tracer(|t| t.delete_clause(id, redundant, &clause));
        self.clause.clear();
        self.clause_id = 0;
    }

    fn notify_demote_clause(&mut self) {
        // No file tracer in upstream overrides 'demote_clause'.
        self.clause.clear();
        self.clause_id = 0;
    }

    fn notify_weaken_minus(&mut self) {
        let clause = self.clause.clone();
        let id = self.clause_id;
        self.for_each_tracer(|t| t.weaken_minus(id, &clause));
        self.clause.clear();
        self.clause_id = 0;
    }

    fn notify_strengthen(&mut self) {
        let id = self.clause_id;
        self.for_each_tracer(|t| t.strengthen(id));
        self.clause_id = 0;
    }

    fn notify_finalize_clause(&mut self) {
        let clause = self.clause.clone();
        let id = self.clause_id;
        self.for_each_tracer(|t| t.finalize_clause(id, &clause));
        self.clause.clear();
        self.clause_id = 0;
    }

    fn notify_add_assumption(&mut self) {
        let lit = self.clause.last().copied().unwrap_or(0);
        self.for_each_tracer(|t| t.add_assumption(lit));
        self.clause.clear();
    }

    fn notify_add_constraint(&mut self) {
        let clause = self.clause.clone();
        self.for_each_tracer(|t| t.add_constraint(&clause));
        self.clause.clear();
    }

    fn notify_add_assumption_clause(&mut self) {
        let clause = self.clause.clone();
        let chain = self.proof_chain.clone();
        let id = self.clause_id;
        self.for_each_tracer(|t| t.add_assumption_clause(id, &clause, &chain));
        self.proof_chain.clear();
        self.clause.clear();
        self.clause_id = 0;
    }

    pub fn add_original_clause(&mut self, id: i64, r: bool, c: &[i32]) {
        debug_assert!(self.clause.is_empty());
        for &lit in c {
            self.add_literal(lit);
        }
        self.clause_id = id;
        self.redundant = r;
        self.notify_add_original_clause(false);
    }

    pub fn add_external_original_clause(&mut self, id: i64, r: bool, c: &[i32], restore: bool) {
        debug_assert!(self.clause.is_empty());
        for &lit in c {
            self.clause.push(lit);
        }
        self.clause_id = id;
        self.redundant = r;
        self.notify_add_original_clause(restore);
    }

    pub fn delete_external_original_clause(&mut self, id: i64, r: bool, c: &[i32]) {
        debug_assert!(self.clause.is_empty());
        for &lit in c {
            self.clause.push(lit);
        }
        self.clause_id = id;
        self.redundant = r;
        self.notify_delete_clause();
    }

    pub fn add_derived_empty_clause(&mut self, id: i64, chain: &[i64]) {
        debug_assert!(self.clause.is_empty());
        debug_assert!(self.proof_chain.is_empty());
        for &cid in chain {
            self.proof_chain.push(cid);
        }
        self.clause_id = id;
        self.redundant = false;
        self.notify_add_derived_clause();
    }

    pub fn add_derived_unit_clause(&mut self, id: i64, unit: i32, chain: &[i64]) {
        debug_assert!(self.proof_chain.is_empty());
        debug_assert!(self.clause.is_empty());
        self.add_literal(unit);
        for &cid in chain {
            self.proof_chain.push(cid);
        }
        self.clause_id = id;
        self.redundant = false;
        self.notify_add_derived_clause();
    }

    pub fn add_derived_clause_clause(&mut self, c: *mut Clause, chain: &[i64]) {
        debug_assert!(self.clause.is_empty());
        debug_assert!(self.proof_chain.is_empty());
        // SAFETY: 'c' is a live clause.
        let clause = unsafe { ClauseRef::from_raw(c) };
        for lit in clause.lits_iter() {
            self.add_literal(lit);
        }
        for &cid in chain {
            self.proof_chain.push(cid);
        }
        self.clause_id = clause.id();
        self.redundant = clause.redundant();
        self.notify_add_derived_clause();
    }

    pub fn add_derived_clause_literals(&mut self, id: i64, r: bool, c: &[i32], chain: &[i64]) {
        debug_assert!(self.clause.is_empty());
        debug_assert!(self.proof_chain.is_empty());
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
        debug_assert!(self.clause.is_empty());
        debug_assert!(self.proof_chain.is_empty());
        // SAFETY: 'c' is a live clause.
        let clause = unsafe { ClauseRef::from_raw(c) };
        for lit in clause.lits_iter() {
            self.add_literal(lit);
        }
        for &cid in chain {
            self.proof_chain.push(cid);
        }
        self.clause_id = clause.id();
        self.redundant = clause.redundant();
        self.witness = w;
        self.notify_add_derived_clause();
    }

    pub fn add_derived_rat_clause_literals(&mut self, id: i64, r: bool, w: i32, c: &[i32], chain: &[i64]) {
        debug_assert!(self.clause.is_empty());
        debug_assert!(self.proof_chain.is_empty());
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
        debug_assert!(self.clause.is_empty());
        debug_assert!(self.proof_chain.is_empty());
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
        debug_assert!(self.clause.is_empty());
        debug_assert!(self.proof_chain.is_empty());
        self.clause.push(lit);
        for &cid in chain {
            self.proof_chain.push(cid);
        }
        self.clause_id = id;
        self.notify_add_assumption_clause();
    }

    pub fn add_assumption(&mut self, a: i32) {
        debug_assert!(self.clause.is_empty());
        debug_assert!(self.proof_chain.is_empty());
        self.clause.push(a);
        self.notify_add_assumption();
    }

    pub fn add_constraint(&mut self, c: &[i32]) {
        debug_assert!(self.clause.is_empty());
        debug_assert!(self.proof_chain.is_empty());
        for &lit in c {
            self.clause.push(lit);
        }
        self.notify_add_constraint();
    }

    pub fn reset_assumptions(&mut self) {
        self.for_each_tracer(|t| t.reset_assumptions());
    }

    pub fn delete_clause(&mut self, id: i64, r: bool, c: &[i32]) {
        debug_assert!(self.clause.is_empty());
        for &lit in c {
            self.add_literal(lit);
        }
        self.clause_id = id;
        self.redundant = r;
        self.notify_delete_clause();
    }

    pub fn delete_clause_ptr(&mut self, c: *mut Clause) {
        self.clause.clear();
        // SAFETY: 'c' is a live clause.
        let clause = unsafe { ClauseRef::from_raw(c) };
        for lit in clause.lits_iter() {
            self.add_literal(lit);
        }
        self.clause_id = clause.id();
        self.redundant = clause.redundant();
        self.notify_delete_clause();
    }

    pub fn weaken_minus(&mut self, id: i64, c: &[i32]) {
        debug_assert!(self.clause.is_empty());
        for &lit in c {
            self.add_literal(lit);
        }
        self.clause_id = id;
        self.notify_weaken_minus();
    }

    pub fn weaken_minus_clause(&mut self, c: *mut Clause) {
        debug_assert!(self.clause.is_empty());
        // SAFETY: 'c' is a live clause.
        let clause = unsafe { ClauseRef::from_raw(c) };
        for lit in clause.lits_iter() {
            self.add_literal(lit);
        }
        self.clause_id = clause.id();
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
        debug_assert!(self.clause.is_empty());
        self.add_literal(lit);
        self.clause_id = id;
        self.redundant = false;
        self.notify_delete_clause();
    }

    pub fn finalize_unit(&mut self, id: i64, lit: i32) {
        debug_assert!(self.clause.is_empty());
        self.add_literal(lit);
        self.clause_id = id;
        self.notify_finalize_clause();
    }

    pub fn finalize_external_unit(&mut self, id: i64, lit: i32) {
        debug_assert!(self.clause.is_empty());
        self.clause.push(lit);
        self.clause_id = id;
        self.notify_finalize_clause();
    }

    pub fn finalize_clause(&mut self, id: i64, c: &[i32]) {
        debug_assert!(self.clause.is_empty());
        for &lit in c {
            self.add_literal(lit);
        }
        self.clause_id = id;
        self.notify_finalize_clause();
    }

    pub fn finalize_clause_ptr(&mut self, c: *mut Clause) {
        debug_assert!(self.clause.is_empty());
        // SAFETY: 'c' is a live clause.
        let clause = unsafe { ClauseRef::from_raw(c) };
        for lit in clause.lits_iter() {
            self.add_literal(lit);
        }
        self.clause_id = clause.id();
        self.notify_finalize_clause();
    }

    pub fn report_status(&mut self, status: i32, id: i64) {
        self.for_each_tracer(|t| t.report_status(status, id));
    }

    pub fn begin_proof(&mut self, id: i64) {
        self.for_each_tracer(|t| t.begin_proof(id));
    }

    pub fn conclude_unsat(&mut self, con: ConclusionType, conclusion: &[i64]) {
        self.for_each_tracer(|t| t.conclude_unsat(con, conclusion));
    }

    pub fn conclude_sat(&mut self, model: &[i32]) {
        self.for_each_tracer(|t| t.conclude_sat(model));
    }

    pub fn conclude_unknown(&mut self, trail: &[i32]) {
        self.for_each_tracer(|t| t.conclude_unknown(trail));
    }

    pub fn solve_query(&mut self) {
        self.for_each_tracer(|t| t.solve_query());
    }

    pub fn strengthen(&mut self, id: i64) {
        self.clause_id = id;
        self.notify_strengthen();
    }

    pub fn demote_clause(&mut self) {
        self.notify_demote_clause();
    }

    pub fn flush_clause(&mut self, c: *mut Clause) {
        debug_assert!(self.clause.is_empty());
        let mut new_id = 0i64;
        // SAFETY: 'c' is a live clause.
        let clause = unsafe { ClauseRef::from_raw(c) };
        unsafe {
            let antecedents = (*self.internal).lrat || (*self.internal).frat;
            for internal_lit in clause.lits_iter() {
                if (*self.internal).fixed(internal_lit) < 0 {
                    if antecedents {
                        let id = (*self.internal).unit_id(-internal_lit);
                        self.proof_chain.push(id);
                    }
                    continue;
                }
                self.add_literal(internal_lit);
            }
            self.proof_chain.push(clause.id());
            self.redundant = clause.redundant();
            new_id = (*self.internal).clause_id + 1;
            (*self.internal).clause_id = new_id;
            self.clause_id = new_id;
        }
        self.notify_add_derived_clause();
        // delete_clause (c)
        self.clause.clear();
        for lit in clause.lits_iter() {
            self.add_literal(lit);
        }
        self.clause_id = clause.id();
        self.redundant = clause.redundant();
        self.notify_delete_clause();
        // SAFETY: 'c' is a live clause, exclusively accessed here.
        unsafe {
            (*c).id = new_id;
        }
    }

    pub fn strengthen_clause(&mut self, c: *mut Clause, remove: i32, chain: &[i64]) {
        debug_assert!(self.clause.is_empty());
        // SAFETY: 'c' is a live clause.
        let clause = unsafe { ClauseRef::from_raw(c) };
        for internal_lit in clause.lits_iter() {
            if internal_lit == remove {
                continue;
            }
            self.add_literal(internal_lit);
        }
        let new_id = unsafe { (*self.internal).clause_id + 1 };
        unsafe {
            (*self.internal).clause_id = new_id;
        }
        self.clause_id = new_id;
        self.redundant = clause.redundant();
        for &cid in chain {
            self.proof_chain.push(cid);
        }
        self.notify_add_derived_clause();
        // delete_clause (c)
        self.clause.clear();
        for lit in clause.lits_iter() {
            self.add_literal(lit);
        }
        self.clause_id = clause.id();
        self.redundant = clause.redundant();
        self.notify_delete_clause();
        // SAFETY: 'c' is a live clause, exclusively accessed here.
        unsafe {
            (*c).id = new_id;
        }
    }

    pub fn otfs_strengthen_clause(&mut self, c: *mut Clause, old: &[i32], chain: &[i64]) {
        debug_assert!(self.clause.is_empty());
        // SAFETY: 'c' is a live clause.
        let clause = unsafe { ClauseRef::from_raw(c) };
        for lit in clause.lits_iter() {
            self.add_literal(lit);
        }
        let new_id = unsafe { (*self.internal).clause_id + 1 };
        unsafe {
            (*self.internal).clause_id = new_id;
        }
        self.clause_id = new_id;
        self.redundant = clause.redundant();
        for &cid in chain {
            self.proof_chain.push(cid);
        }
        self.notify_add_derived_clause();
        let c_id = clause.id();
        let c_red = clause.redundant();
        self.delete_clause(c_id, c_red, old);
        // SAFETY: 'c' is a live clause, exclusively accessed here.
        unsafe {
            (*c).id = new_id;
        }
    }

    /// Flush all connected file tracers (upstream 'Internal::
    /// flush_trace' iterates the file tracers; kept here without
    /// the 'print' argument for compatibility).
    pub fn flush(&mut self) {
        self.for_each_tracer(|t| t.flush(false));
    }

    /// Close all connected file tracers.
    pub fn close_tracers(&mut self, print: bool) {
        self.for_each_tracer(|t| t.close(print));
    }

    /// Flush the file tracers owned by this proof (the ones opened by
    /// 'Solver::trace_proof'), matching 'Internal::flush_trace'.
    pub fn flush_file_tracers(&mut self, print: bool) {
        for t in &mut self.owned_tracers {
            if !t.closed() {
                t.flush(print);
            }
        }
    }

    /// Close the file tracers owned by this proof (idempotent).
    pub fn close_file_tracers(&mut self, print: bool) {
        for t in &mut self.owned_tracers {
            if !t.closed() {
                t.close(print);
            }
        }
    }

    /// Whether the most recently connected owned file tracer is closed
    /// ('FileTracer::closed' of the back tracer in upstream).
    pub fn file_tracer_closed(&self) -> bool {
        self.owned_tracers.last().map_or(false, |t| t.closed())
    }
}

impl Drop for Proof {
    fn drop(&mut self) {
        // Single owner of the file tracers: close any still-open proof
        // file here so the stream is flushed on every exit path (the
        // explicit 'close_proof_trace' is optional).  The boxes and their
        // files are then dropped automatically.
        for t in &mut self.owned_tracers {
            if !t.closed() {
                t.close(false);
            }
        }
    }
}
