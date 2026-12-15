// Ported from legacy/src/clause.hpp and clause.cpp

use crate::internal::Internal;
use crate::util::align;

pub type LiteralIterator = *mut i32;
pub type ConstLiteralIterator = *const i32;

// Flexible array member replaced by Vec.
#[derive(Clone)]
pub struct Clause {
    // union { id; copy; } -> keep id; copy address stored separately if needed.
    pub id: i64,
    pub copy: usize,

    pub used: u32, // USED_SIZE bits, stored as u32
    pub conditioned: bool,
    pub covered: bool,
    pub enqueued: bool,
    pub frozen: bool,
    pub garbage: bool,
    pub gate: bool,
    pub hyper: bool,
    pub instantiated: bool,
    pub moved: bool,
    pub reason: bool,
    pub redundant: bool,
    pub transred: bool,
    pub subsume: bool,
    pub swept: bool,
    pub flushed: bool,
    pub vivified: bool,
    pub vivify: bool,

    pub glue: i32,
    pub size: i32,
    pub pos: i32,

    pub literals: Vec<i32>,
}

impl Clause {
    pub fn new(id: i64, redundant: bool, glue: i32, literals: Vec<i32>) -> Self {
        let size = literals.len() as i32;
        let mut glue = glue;
        if glue > size {
            glue = size;
        }
        Clause {
            id,
            copy: 0,
            used: 0,
            conditioned: false,
            covered: false,
            enqueued: false,
            frozen: false,
            garbage: false,
            gate: false,
            hyper: false,
            instantiated: false,
            moved: false,
            reason: false,
            redundant,
            transred: false,
            subsume: false,
            swept: false,
            flushed: false,
            vivified: false,
            vivify: false,
            glue,
            size,
            pos: 2,
            literals,
        }
    }

    pub fn bytes(size: usize) -> usize {
        // Memory sanitizer insists 8 byte aligned.
        assert!(size > 1);
        // C++-equivalent accounting: the C++ 'Clause' header is 24 bytes
        // (8-byte id/copy union, bitfields, glue/size/pos) with literals
        // in a flexible array member behind it, aligned to 8.  This is
        // deliberately decoupled from 'size_of::<Clause>()' (~80 in the
        // Rust port, where literals live in a separate 'Vec'): it is the
        // measure used for 'garbage_bytes'/'collected' statistics (added
        // in 'mark_garbage', subtracted in 'delete_clause', both via
        // this function) and for the arena 'moved_bytes' scheduling
        // totals in 'copy_non_garbage_clauses', for parity with C++.
        // It is *not* the physical arena slot size in the Rust port;
        // see 'copy_clause' in 'collect.rs'.
        align(24 + size * std::mem::size_of::<i32>(), 8)
    }

    pub fn bytes_instance(&self) -> usize {
        Clause::bytes(self.size as usize)
    }

    pub fn begin(&self) -> &[i32] {
        &self.literals
    }

    pub fn end(&self) -> &[i32] {
        &self.literals
    }

    pub fn collect(&self) -> bool {
        !self.reason && self.garbage
    }

    pub fn binary(&self) -> bool {
        self.size == 2
    }
}

// Helpers mirroring C++ functors.
pub fn clause_smaller_size(a: &Clause, b: &Clause) -> bool {
    a.size < b.size
}

pub fn clause_lit_less_than(a: i32, b: i32) -> bool {
    let s = a.unsigned_abs() as i32;
    let t = b.unsigned_abs() as i32;
    s < t || (s == t && a < b)
}

// Ensure align import usable (re-export util align already).
// Note: align takes usize; fine.

// Provide a type alias for raw clause pointers used by other modules.
pub type ClausePtr = *mut Clause;

// Must fit into the 'used' header field ('max_used' in C++).
pub const MAX_USED: u32 = 31;

impl Internal {
    /// Signed marking of all literals of a clause ('mark (Clause *)' in C++).
    pub fn mark_clause_literals(&mut self, c: *mut Clause) {
        let lits = unsafe { (*c).literals.clone() };
        for lit in lits {
            self.mark_lit(lit);
        }
    }

    /// ('unmark (Clause *)' in C++)
    pub fn unmark_clause_literals(&mut self, c: *mut Clause) {
        let lits = unsafe { (*c).literals.clone() };
        for lit in lits {
            self.unmark_lit(lit);
        }
    }

    /// We monitor the maximum size and glue of clauses during 'reduce' and
    /// thus can predict if a redundant extended clause is likely to be kept
    /// in the next 'reduce' phase ('likely_to_be_kept_clause' in C++).
    pub fn likely_to_be_kept_clause(&self, c: *const Clause) -> bool {
        unsafe {
            if !(*c).redundant {
                return true;
            }
            if (*c).glue <= self.tier2[0] {
                return true;
            }
            if (*c).glue > self.lim.keptglue {
                return false;
            }
            if (*c).size > self.lim.keptsize {
                return false;
            }
        }
        true
    }

    /// Mark the literals of an added or shrunken clause ('mark_added
    /// (int lit, int size, bool redundant)' in C++).
    pub fn mark_added_literal(&mut self, lit: i32, size: i32, redundant: bool) {
        self.mark_subsume(lit);
        if size == 3 {
            self.mark_ternary(lit);
        }
        if !redundant {
            self.mark_block(lit);
        }
        if !redundant || size == 2 {
            self.mark_factor(lit);
        }
    }

    /// ('mark_added (Clause *)' in C++)
    pub fn mark_added_clause(&mut self, c: *mut Clause) {
        let (size, redundant) = unsafe { ((*c).size, (*c).redundant) };
        // Snapshot ptr+len instead of cloning the literals 'Vec':
        // 'mark_added_literal' only marks variables, it does not mutate
        // (or reallocate) this clause's literals.
        let (lits_ptr, lits_len) = unsafe {
            let lits = &(*c).literals;
            (lits.as_ptr(), lits.len())
        };
        crate::LOG!(c, "marking added");
        assert!(self.likely_to_be_kept_clause(c));
        for i in 0..lits_len {
            let lit = unsafe { *lits_ptr.add(i) };
            self.mark_added_literal(lit, size, redundant);
        }
    }

    /// Allocate a new clause with the literals of the global 'clause'
    /// ('new_clause' in C++ with the default 'new_id = 0').
    ///
    /// Upstream 'new_clause(red, glue, new_id)' uses the explicit
    /// 'new_id' when it is non-zero and otherwise allocates
    /// '++clause_id' (legacy/src/clause.cpp line 92).  The explicit
    /// form is used by 'add_new_original_clause' (ported in
    /// 'solver.rs' as 'solver_add_new_original_clause'), which is
    /// also the finish path for restored clauses
    /// ('Internal::finish_added_clause_with_id' with 'restore =
    /// true' in legacy/src/internal.cpp, called from 'restore.rs'
    /// here with the clause's original id): it passes the
    /// pre-allocated / restored id explicitly via
    /// 'new_clause_with_id' below, so the internal clause id
    /// always equals the proof id.  In particular a
    /// non-shortened restored clause carries its restored id,
    /// while a shortened one carries the fresh '++clause_id' its
    /// derived proof line was emitted with.  This two-argument
    /// form therefore always allocates a fresh id, exactly as
    /// upstream; it must not guess an id from the 'original'
    /// buffer, since that buffer does not retain the restored
    /// clause's id and guessing would make the internal id
    /// differ from the proof id (breaking LRAT chains that
    /// reference restored clauses).
    pub fn new_clause(&mut self, red: bool, glue: i32) -> *mut Clause {
        self.new_clause_with_id(red, glue, 0)
    }

    /// ('new_clause' in C++ with an explicit 'new_id'; zero means
    /// allocate '++clause_id'.)
    pub fn new_clause_with_id(&mut self, red: bool, glue: i32, new_id: i64) -> *mut Clause {
        let size = self.clause.len() as i32;
        assert!(size >= 2);
        let glue = if glue > size { size } else { glue };

        let id = if new_id != 0 {
            new_id
        } else {
            self.clause_id += 1;
            self.clause_id
        };

        let c = Box::new(Clause::new(id, red, glue, self.clause.clone()));
        let ptr = Box::into_raw(c);

        self.stats.clauses_now_total += 1;
        self.stats.clauses += 1;

        if red {
            self.stats.clauses_now_red += 1;
            self.stats.clauses_redundant += 1;
        } else {
            self.stats.irredundant_literals += size as i64;
            self.stats.clauses_now_irr += 1;
            self.stats.clauses_irredundant += 1;
        }

        if size == 2 {
            self.new_binary_since_dedup = true;
        }

        self.clauses.push(ptr);
        crate::LOG!(ptr, "new clause");

        if self.likely_to_be_kept_clause(ptr) {
            self.mark_added_clause(ptr);
        }

        ptr
    }

    /// Makes a redundant clause irredundant and update the statistics
    /// ('make_irredundant' in legacy/src/clause.cpp).
    pub fn make_irredundant(&mut self, subsuming: *mut Clause) {
        assert!(unsafe { (*subsuming).redundant });
        assert!(!unsafe { (*subsuming).garbage });
        crate::LOG!("turning redundant subsuming clause into irredundant clause");
        unsafe { (*subsuming).redundant = false };
        if self.proof != 0 {
            let proof = self.proof as *mut crate::proof::Proof;
            let id = unsafe { (*subsuming).id };
            unsafe { (*proof).strengthen(id) };
        }
        self.stats.clauses_now_irr += 1;
        self.stats.clauses_irredundant += 1;
        self.stats.irredundant_literals += unsafe { (*subsuming).size } as i64;
        assert!(self.stats.clauses_now_red > 0);
        self.stats.clauses_now_red -= 1;
        assert!(self.stats.clauses_redundant > 0);
        self.stats.clauses_redundant -= 1;
        // ... and keep 'stats.clauses'.
    }

    /// Add a new clause with same glue and redundancy as 'orig' but literals
    /// are assumed to be in the global 'clause' buffer ('new_clause_as' in
    /// legacy/src/clause.cpp).
    pub fn new_clause_as(&mut self, orig: *const Clause) -> *mut Clause {
        if self.external != 0 {
            // TODO: external->check_learned_clause ();
        }
        let (new_glue, redundant) = unsafe { ((*orig).glue, (*orig).redundant) };
        let res = self.new_clause(redundant, new_glue);
        if self.proof != 0 {
            let proof = self.proof as *mut crate::proof::Proof;
            let chain = self.lrat_chain.clone();
            unsafe { (*proof).add_derived_clause_clause(res, &chain) };
        }
        assert!(self.watching());
        self.watch_clause(res);
        res
    }

    /// Add learned new clause during conflict analysis and watch it.
    /// Requires that the clause is at least of size 2, and the first two
    /// literals are assigned at the highest decision level
    /// ('new_learned_redundant_clause' in C++).
    pub fn new_learned_redundant_clause(&mut self, glue: i32) -> *mut Clause {
        assert!(self.clause.len() > 1);
        #[cfg(debug_assertions)]
        {
            let c0 = self.clause[0];
            let c1 = self.clause[1];
            for i in 2..self.clause.len() {
                let lit = self.clause[i];
                assert!(self.var(c0).level >= self.var(lit).level);
                assert!(self.var(c1).level >= self.var(lit).level);
            }
        }
        if self.external != 0 {
            // TODO: external->check_learned_clause ();
        }
        let res = self.new_clause(true, glue);
        if self.proof != 0 {
            let proof = self.proof as *mut crate::proof::Proof;
            let chain = self.lrat_chain.clone();
            unsafe { (*proof).add_derived_clause_clause(res, &chain) };
        }
        assert!(self.watching());
        self.watch_clause(res);
        res
    }

    /// Promote the glue of a clause, possibly moving it to another tier
    /// ('promote_clause' in C++).
    pub fn promote_clause(&mut self, c: *mut Clause, new_glue: i32) {
        assert!(unsafe { (*c).redundant });
        assert!(new_glue != 0);
        let tier1limit = self.tier1[0];
        let tier2limit = std::cmp::max(tier1limit, self.tier2[0]);
        if !unsafe { (*c).redundant } {
            return;
        }
        if unsafe { (*c).hyper } {
            return;
        }
        let old_glue = unsafe { (*c).glue };
        if new_glue >= old_glue {
            return;
        }
        unsafe { (*c).used = MAX_USED };
        if old_glue > tier1limit && new_glue <= tier1limit {
            crate::LOG!(c, "promoting with new glue {} to tier1", new_glue);
            self.stats.clause_promoted_tier1 += 1;
        } else if old_glue > tier2limit && new_glue <= tier2limit {
            crate::LOG!(c, "promoting with new glue {} to tier2", new_glue);
            self.stats.clause_promoted_tier2 += 1;
        } else if old_glue <= tier2limit {
            crate::LOG!(c, "keeping with new glue {} in tier2", new_glue);
        } else {
            crate::LOG!(c, "keeping with new glue {} in tier3", new_glue);
        }
        self.stats.clause_improved_glue += 1;
        unsafe { (*c).glue = new_glue };
    }

    /// Like 'promote_clause' but without resetting 'used' ('promote_clause_glue_only' in C++).
    pub fn promote_clause_glue_only(&mut self, c: *mut Clause, new_glue: i32) {
        assert!(unsafe { (*c).redundant });
        assert!(new_glue != 0);
        if unsafe { (*c).hyper } {
            return;
        }
        let old_glue = unsafe { (*c).glue };
        let tier1limit = self.tier1[0];
        let tier2limit = std::cmp::max(tier1limit, self.tier2[0]);
        if new_glue >= old_glue {
            return;
        }
        if new_glue <= tier1limit {
            crate::LOG!(c, "promoting with new glue {} to tier1", new_glue);
            self.stats.clause_promoted_tier1 += 1;
        } else if old_glue > tier2limit && new_glue <= tier2limit {
            crate::LOG!(c, "promoting with new glue {} to tier2", new_glue);
            self.stats.clause_promoted_tier2 += 1;
        } else if old_glue <= tier2limit {
            crate::LOG!(c, "keeping with new glue {} in tier2", new_glue);
        } else {
            crate::LOG!(c, "keeping with new glue {} in tier3", new_glue);
        }
        self.stats.clause_improved_glue += 1;
        unsafe { (*c).glue = new_glue };
    }

    /// Shrinking a clause, e.g., removing one or more literals, requires to
    /// fix the 'pos' field, if it exists and points after the new last
    /// literal.  We also have to adjust the global statistics counter of
    /// irredundant literals for irredundant clauses, and also adjust the
    /// glue value of redundant clauses if the size becomes smaller than the
    /// glue.  Also mark the literals in the resulting clause as 'added'.
    /// The result is the number of (aligned) removed bytes, resulting from
    /// shrinking the clause ('shrink_clause' in C++).
    pub fn shrink_clause(&mut self, c: *mut Clause, new_size: i32) -> usize {
        let id = unsafe { (*c).id };
        if self.opts.check != 0 && self.is_external_forgettable(id) {
            self.mark_garbage_external_forgettable(id);
        }
        assert!(new_size >= 2);
        let old_size = unsafe { (*c).size };
        assert!(new_size < old_size);

        unsafe {
            if (*c).pos >= new_size {
                (*c).pos = 2;
            }
            (*c).literals.truncate(new_size as usize);
            (*c).size = new_size;
        }

        let old_bytes = Clause::bytes(old_size as usize);
        let new_bytes = Clause::bytes(new_size as usize);
        let res = old_bytes - new_bytes;

        let (redundant, size, glue) = unsafe { ((*c).redundant, (*c).size, (*c).glue) };
        if redundant {
            self.promote_clause_glue_only(c, std::cmp::min(size - 1, glue));
        } else {
            let delta_size = (old_size - new_size) as i64;
            assert!(self.stats.irredundant_literals >= delta_size);
            self.stats.irredundant_literals -= delta_size;
        }

        if self.likely_to_be_kept_clause(c) {
            self.mark_added_clause(c);
        }

        res
    }

    /// Mark the variables of an irredundant clause to 'have been removed',
    /// which will trigger these variables to be considered again in the
    /// next bounded variable elimination phase ('mark_removed (Clause *,
    /// int)' in C++).
    pub fn mark_removed_clause(&mut self, c: *mut Clause, except: i32) {
        crate::LOG!(c, "marking removed");
        assert!(!unsafe { (*c).redundant });
        let lits = unsafe { (*c).literals.clone() };
        for lit in lits {
            if lit != except {
                self.mark_removed(lit);
            }
        }
    }

    /// We want to eagerly update statistics as soon clauses are marked
    /// garbage.  Otherwise 'report' for instance gives wrong numbers after
    /// 'subsume' before the next 'reduce'.  Thus we factored out marking
    /// and accounting for garbage clauses ('mark_garbage' in C++).
    pub fn mark_garbage(&mut self, c: *mut Clause) {
        assert!(!unsafe { (*c).garbage });
        let (id, size, redundant) = unsafe { ((*c).id, (*c).size, (*c).redundant) };

        // Delay tracing deletion of binary clauses.  See the discussion in
        // 'delete_clause' and also in 'propagate'.
        //
        if self.proof != 0 && (size != 2 || !self.watching()) {
            unsafe { (*c).flushed = true };
            let proof = self.proof as *mut crate::proof::Proof;
            unsafe { (*proof).delete_clause_ptr(c) };
        }

        // Because of the internal model checking, external forgettable
        // clauses must be marked as removed already upon mark_garbage, can
        // not wait until actual deletion.
        if self.opts.check != 0 && self.is_external_forgettable(id) {
            self.mark_garbage_external_forgettable(id);
        }

        assert!(self.stats.clauses_now_total > 0);
        self.stats.clauses_now_total -= 1;

        let bytes = Clause::bytes(size as usize) as i64;
        if redundant {
            assert!(self.stats.clauses_now_red > 0);
            self.stats.clauses_now_red -= 1;
        } else {
            assert!(self.stats.clauses_now_irr > 0);
            self.stats.clauses_now_irr -= 1;
            assert!(self.stats.irredundant_literals >= size as i64);
            self.stats.irredundant_literals -= size as i64;
            self.mark_removed_clause(c, 0);
        }
        self.stats.garbage_bytes += bytes;
        self.stats.garbage_clauses += 1;
        self.stats.garbage_literals += size as i64;
        unsafe {
            (*c).garbage = true;
            (*c).used = 0;
        }

        crate::LOG!(c, "marked garbage");
    }

    /// This is the 'raw' deallocation of a clause.  If the clause is in the
    /// arena nothing happens (its memory is reclaimed in bulk when the arena
    /// space is swapped); only the owned literal buffer is released here,
    /// which in C++ is part of the clause memory itself.  If the clause is
    /// not in the arena its memory is reclaimed immediately
    /// ('deallocate_clause' in C++).  After 'copy_clause' has stolen the
    /// literals 'Vec' into the arena copy, the source slot holds an empty
    /// 'Vec', so dropping it here frees no literal buffer (no double free).
    pub fn deallocate_clause(&mut self, c: *mut Clause) {
        crate::LOG!(c, "deallocate pointer {:p}", c);
        if self.arena.contains(c as *const std::ffi::c_void) {
            unsafe { std::ptr::drop_in_place(c) };
            return;
        }
        unsafe { drop(Box::from_raw(c)) };
    }

    /// Free the memory of a (usually garbage) clause and update the
    /// statistics accordingly ('delete_clause' in C++).
    pub fn delete_clause(&mut self, c: *mut Clause) {
        crate::LOG!(c, "delete pointer {:p}", c);
        // Same 'Clause::bytes(size)' measure 'mark_garbage' added to
        // 'garbage_bytes' (clause size does not change while garbage),
        // so the assertion/subtraction below stays consistent.
        let bytes = unsafe { (*c).bytes_instance() } as i64;
        self.stats.collected += bytes;
        if unsafe { (*c).garbage } {
            assert!(self.stats.garbage_bytes >= bytes);
            self.stats.garbage_bytes -= bytes;
            assert!(self.stats.garbage_clauses > 0);
            self.stats.garbage_clauses -= 1;
            let size = unsafe { (*c).size } as i64;
            assert!(self.stats.garbage_literals >= size);
            self.stats.garbage_literals -= size;

            // See the discussion in 'propagate' on avoiding to eagerly trace
            // binary clauses as deleted (produce 'd ...' lines) as soon they
            // are marked garbage.  We avoid this and only trace them as
            // deleted when they are actually deleted here.  This allows the
            // solver to propagate binary garbage clauses without producing
            // incorrect 'd' lines.  The effect from the proof perspective is
            // that the deletion of these binary clauses occurs later in the
            // proof file.
            //
            if self.proof != 0 && unsafe { (*c).size == 2 && !(*c).flushed } {
                let proof = self.proof as *mut crate::proof::Proof;
                unsafe { (*proof).delete_clause_ptr(c) };
            }
        }
        self.deallocate_clause(c);
    }
}

#[cfg(test)]
mod tests {
    use crate::solver::Solver;
    use std::collections::{HashMap, HashSet};

    // Unit-propagation (RUP) check of 'clause' against the live
    // clause set: negating 'clause' must propagate to a conflict.
    fn rup(live: &HashMap<i64, Vec<i32>>, clause: &[i32]) -> bool {
        // 'assign' maps a variable to the truth value of its
        // positive literal.
        let mut assign: HashMap<i32, bool> = HashMap::new();
        for &lit in clause {
            assign.insert(lit.unsigned_abs() as i32, lit < 0);
        }
        loop {
            let mut changed = false;
            for c in live.values() {
                let mut satisfied = false;
                let mut unassigned: Vec<i32> = Vec::new();
                for &lit in c {
                    match assign.get(&(lit.unsigned_abs() as i32)) {
                        Some(&v) => {
                            if v == (lit > 0) {
                                satisfied = true;
                                break;
                            }
                        }
                        None => unassigned.push(lit),
                    }
                }
                if satisfied {
                    continue;
                }
                if unassigned.is_empty() {
                    return true;
                }
                if unassigned.len() == 1 {
                    let lit = unassigned[0];
                    assign.insert(lit.unsigned_abs() as i32, lit > 0);
                    changed = true;
                }
            }
            if !changed {
                return false;
            }
        }
    }

    // RAT check (fallback for blocked clauses): some literal of
    // 'clause' such that every resolvent with a live clause
    // containing its negation is RUP (or tautological).
    fn rat(live: &HashMap<i64, Vec<i32>>, clause: &[i32]) -> bool {
        for &pivot in clause {
            let mut ok = true;
            for d in live.values() {
                if !d.contains(&-pivot) {
                    continue;
                }
                let mut resolvent: Vec<i32> = clause
                    .iter()
                    .copied()
                    .filter(|&l| l != pivot)
                    .collect();
                for &l in d.iter().filter(|&&l| l != -pivot) {
                    if !resolvent.contains(&l) {
                        resolvent.push(l);
                    }
                }
                if resolvent.iter().any(|&l| resolvent.contains(&-l)) {
                    continue;
                }
                if !rup(live, &resolvent) {
                    ok = false;
                    break;
                }
            }
            if ok {
                return true;
            }
        }
        false
    }

    // Fully check a plain-text LRAT proof against 'cnf' (original
    // clauses implicitly numbered 1..=cnf.len() in order, as in the
    // DIMACS/reserved-ids assignment): every derived clause must
    // be RUP or RAT w.r.t. the live clauses, every chain id must
    // reference an earlier clause, and exactly one empty clause
    // must be derived.
    fn check_lrat(cnf: &[Vec<i32>], text: &str) {
        let mut clauses: HashMap<i64, Vec<i32>> = HashMap::new();
        let mut live: HashSet<i64> = HashSet::new();
        for (i, c) in cnf.iter().enumerate() {
            clauses.insert(i as i64 + 1, c.clone());
            live.insert(i as i64 + 1);
        }
        let mut derived = 0usize;
        let mut empty = 0usize;
        for line in text.lines() {
            let line = line.trim();
            if line.is_empty() {
                continue;
            }
            let toks: Vec<&str> = line.split_whitespace().collect();
            if toks.len() > 1 && toks[1] == "d" {
                for t in &toks[2..] {
                    let id: i64 = t.parse().unwrap();
                    if id == 0 {
                        break;
                    }
                    live.remove(&id);
                }
                continue;
            }
            if toks[0] == "d" {
                for t in &toks[1..] {
                    let id: i64 = t.parse().unwrap();
                    if id == 0 {
                        break;
                    }
                    live.remove(&id);
                }
                continue;
            }
            let nums: Vec<i64> = toks
                .iter()
                .map(|t| t.parse::<i64>().expect("bad LRAT token"))
                .collect();
            let id = nums[0];
            assert!(id > 0, "non-positive LRAT id: {}", line);
            assert!(
                !clauses.contains_key(&id),
                "duplicate LRAT id: {}\nfull proof:\n{}",
                line,
                text
            );
            let z = nums[1..]
                .iter()
                .position(|&v| v == 0)
                .expect("LRAT line lacks clause terminator")
                + 1;
            let clause: Vec<i32> = nums[1..z].iter().map(|&v| v as i32).collect();
            let clause = clause.as_slice();
            assert_eq!(nums.last(), Some(&0), "LRAT line lacks final 0: {}", line);
            let chain = if nums.len() > z + 1 {
                &nums[z + 1..nums.len() - 1]
            } else {
                &[]
            };
            for &ch in chain {
                assert!(
                    clauses.contains_key(&ch.abs()),
                    "LRAT chain id {} unknown: {}",
                    ch,
                    line
                );
            }
            let live_clauses: HashMap<i64, Vec<i32>> = live
                .iter()
                .map(|&cid| (cid, clauses[&cid].clone()))
                .collect();
            assert!(
                rup(&live_clauses, clause) || rat(&live_clauses, clause),
                "LRAT clause {} {:?} not RUP/RAT (chain {:?})",
                id,
                clause,
                chain
            );
            if clause.is_empty() {
                empty += 1;
            }
            clauses.insert(id, clause.to_vec());
            live.insert(id);
            derived += 1;
        }
        assert!(derived > 1, "LRAT proof not streamed ({} lines): {:?}", derived, text);
        assert_eq!(empty, 1, "expected exactly one empty clause: {:?}", text);
    }

    fn php32_cnf() -> Vec<Vec<i32>> {
        let var = |p: i32, h: i32| p * 2 + h + 1;
        let mut cnf = Vec::new();
        for p in 0..3 {
            cnf.push((0..2).map(|h| var(p, h)).collect());
        }
        for h in 0..2 {
            for p in 0..3 {
                for q in (p + 1)..3 {
                    cnf.push(vec![-var(p, h), -var(q, h)]);
                }
            }
        }
        cnf
    }

    fn solve_with_lrat(cnf: &[Vec<i32>], tag: &str, reserve: bool) -> String {
        let mut path = std::env::temp_dir();
        path.push(format!("cadical-clause-test-{}-{}.lrat", tag, std::process::id()));
        let _ = std::fs::remove_file(&path);
        let path_str = path.to_str().unwrap().to_string();
        let mut solver = Solver::new();
        assert!(solver.set("binary", 0));
        assert!(solver.set("lrat", 1));
        assert!(solver.trace_proof(&path_str));
        if reserve {
            solver.reserve_ids(cnf.len() as i64);
        }
        for clause in cnf {
            solver.clause(clause);
        }
        assert_eq!(solver.solve(), 20);
        solver.close_proof_trace(false);
        let text = std::fs::read_to_string(&path).unwrap();
        let _ = std::fs::remove_file(&path);
        text
    }

    #[test]
    fn test_lrat_proof_validates_on_php32() {
        // Regression test for the streamed LRAT proof calls in
        // 'analyze.rs' (learned unit/empty clauses) and
        // 'clause.rs' ('new_learned_redundant_clause'): before
        // them, PHP(3,2) produced only the final empty line with
        // an empty chain, which does not check.
        let cnf = php32_cnf();
        let text = solve_with_lrat(&cnf, "php32", false);
        check_lrat(&cnf, &text);
    }

    #[test]
    fn test_lrat_proof_validates_on_php32_with_reserved_ids() {
        // Same, with DIMACS-style reserved original ids
        // ('reserve_ids'): internal original clause ids must be
        // exactly the reserved ids 1..=N for LRAT chains to
        // reference the right clauses.
        let cnf = php32_cnf();
        let text = solve_with_lrat(&cnf, "php32-reserved", true);
        check_lrat(&cnf, &text);
    }

    #[test]
    fn test_lrat_proof_validates_on_units_conflict() {
        // With reserved ids (the DIMACS path): original unit
        // clauses keep ids 2 and 3 even though propagating the
        // first unit already learns the derived unit '[2]'.
        let cnf = vec![vec![1, 2], vec![-1], vec![-2]];
        let text = solve_with_lrat(&cnf, "units", true);
        check_lrat(&cnf, &text);
    }
}