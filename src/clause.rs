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
        let header_bytes = std::mem::size_of::<Clause>();
        let actual_literal_bytes = size * std::mem::size_of::<i32>();
        let mut combined_bytes = header_bytes + actual_literal_bytes;
        // no faked flexible array member in this port
        let aligned_bytes = align(combined_bytes, std::mem::align_of::<*const ClausePlaceholder>());
        aligned_bytes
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

// Placeholder for pointer alignment type.
struct ClausePlaceholder;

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
        let lits = unsafe { (*c).literals.clone() };
        crate::LOG!(c, "marking added");
        assert!(self.likely_to_be_kept_clause(c));
        for lit in lits {
            self.mark_added_literal(lit, size, redundant);
        }
    }

    /// Allocate a new clause with the literals of the global 'clause'
    /// ('new_clause' in C++).
    pub fn new_clause(&mut self, red: bool, glue: i32) -> *mut Clause {
        let size = self.clause.len() as i32;
        assert!(size >= 2);
        let glue = if glue > size { size } else { glue };

        self.clause_id += 1;
        let id = self.clause_id;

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

        self.clauses.push(ptr);
        crate::LOG!(ptr, "new clause");

        if self.likely_to_be_kept_clause(ptr) {
            self.mark_added_clause(ptr);
        }

        ptr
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
            // TODO: proof->add_derived_clause (res, lrat_chain);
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
            // TODO: proof->delete_clause (c);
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
    /// ('deallocate_clause' in C++).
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
                // TODO: self.proof.delete_clause (c);
            }
        }
        self.deallocate_clause(c);
    }
}