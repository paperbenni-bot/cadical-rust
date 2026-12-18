// Ported from legacy/src/block.cpp and legacy/src/block.hpp
//
// Blocked clause elimination (inprocessing, triggered from bounded
// variable elimination in 'elim.rs').  It has a separate 'block' flag
// while variable elimination uses 'elim', so it only tries to block
// clauses on a literal which was removed in an irredundant clause in
// negated form before and has not been tried as blocking literal since.
//
// Deviations from C++, following other ported modules:
//  * 'MODE_SCOPE_SIMPLIFY (BLOCK)' / profiling are not macros here:
//    'block' saves the mode bits it replaces (pause 'Search', enter
//    'Block' and 'Simplify') and restores them afterwards, like the
//    C++ RAII mode contexts (see 'backbone.rs').
//  * 'external->push_clause_on_extension (lit, c)' is implemented
//    in 'extend.rs' (new-format extension stacks), guarded by
//    'external != 0' as in 'elim.rs' (the 'External' state is
//    allocated by 'Solver::new'; internal-only uses with a default
//    'Internal' have no external mapping to reconstruct and skip
//    the pushes).  Proof weakening uses 'weaken_minus_clause'.
//  * Stats fields use the post-3.1.0 flattened names
//    ('blocked_resolutions', 'blocked_candidates',
//    'blocked_pure_clauses', 'blocked_pure_literals',
//    'stats.clauses_now_irr').
//  * Private copies of helpers that are not (yet) provided canonically
//    elsewhere are given a 'block_' prefix (like 'elim_' in 'elim.rs')
//    to avoid colliding with a canonical version added later:
//    'mark_skip'/'marked_skip', 'marked_block'/'unmark_block'
//    (from 'internal.hpp') and 'mark_pure' (from 'flags.cpp').
//    The remaining helpers use their canonical homes:
//    'mark2'/'marked2' for literals and clauses are
//    'Internal::mark2_lit'/'marked2_lit' in 'internal.rs' and
//    'mark2_clause_literals' in 'clause.rs' (operating on the 'marks'
//    bytes; formerly identical private 'block_' copies here), and
//    'mark_redundant_clauses_with_eliminated_variables_as_garbage'
//    is the canonical copy in 'elim.rs' (formerly a private copy
//    here whose extra 'ticks' accounting its sole caller discarded,
//    exactly as upstream 'block.cpp' leaves 'ticks' uncounted).
//  * The schedule is a 'Heap' ordered by 'BlockMoreOccsSize' (the
//    'block_more_occs_size' functor of 'block.hpp'/'block.cpp'),
//    stored like the elimination schedule in 'elim.rs'.  The stub's
//    signed-literal 'push_back'/'front'/'pop_front'/'contains'/'update'
//    API is kept (converting via 'vlit'/'u2i'); 'Blocker::new' keeps
//    its stub signature (null internal, comparator falls back to the
//    unsigned literal order) and 'Blocker::with_internal' is what
//    'block' uses.
//  * Upstream 'block.cpp' has no 'inblocking' predicate and no
//    separate 'block_round': 'block' itself is one round.

use crate::clause::{Clause, ClauseRef};
use crate::flags::Flags;
use crate::heap::Heap;
use crate::internal::{Internal, Mode};

/*------------------------------------------------------------------------*/

/// Convert a signed literal to its unsigned representation ('vlit' in
/// legacy/src/internal.hpp).
fn vlit_of(lit: i32) -> u32 {
    debug_assert!(lit != 0);
    ((lit < 0) as u32) + 2 * lit.unsigned_abs()
}

/// Convert an unsigned literal back to a signed one ('u2i' in
/// legacy/src/internal.hpp).
fn u2i(u: u32) -> i32 {
    debug_assert!(u > 1);
    let mut res = (u / 2) as i32;
    if u & 1 != 0 {
        res = -res;
    }
    res
}

/// Read 'noccs (lit)' through a raw 'Internal' pointer for the schedule
/// comparator (scalar fallback 0 if unavailable, as in 'elim.rs').
fn block_noccs_of(internal: *mut Internal, lit: i32) -> i64 {
    if internal.is_null() {
        return 0;
    }
    unsafe {
        let idx = ((lit < 0) as usize) + 2 * lit.unsigned_abs() as usize;
        (&(*internal).ntab).get(idx).copied().unwrap_or(0)
    }
}

/// The 'block_more_occs_size' functor of legacy/src/block.hpp: it
/// returns true if 'a' has more negative occurrences than 'b' (then more
/// positive occurrences, then the larger unsigned literal).  As with
/// 'elim_more' in 'elim.rs', feeding this 'more' functor to the heap
/// (whose invariant is '!less (parent, child)') makes 'front' yield the
/// scheduled literal with the fewest negative occurrences first.
pub struct BlockMoreOccsSize {
    pub internal: *mut Internal,
}

impl BlockMoreOccsSize {
    pub fn new(internal: *mut Internal) -> Self {
        BlockMoreOccsSize { internal }
    }

    /// ('operator()' in C++)
    pub fn more_occs_size(&self, a: u32, b: u32) -> bool {
        let mut s = block_noccs_of(self.internal, -u2i(a));
        let mut t = block_noccs_of(self.internal, -u2i(b));
        if s > t {
            return true;
        }
        if s < t {
            return false;
        }
        s = block_noccs_of(self.internal, u2i(a));
        t = block_noccs_of(self.internal, u2i(b));
        if s > t {
            return true;
        }
        if s < t {
            return false;
        }
        a > b
    }
}

/// The schedule heap of 'Blocker' ('BlockSchedule' in 'block.hpp').
pub type BlockSchedule = Heap<Box<dyn Fn(u32, u32) -> bool>>;

pub struct Blocker {
    pub candidates: Vec<*mut Clause>,
    pub reschedule: Vec<*mut Clause>,
    pub schedule: BlockSchedule,
}

impl Blocker {
    fn make_schedule(internal: *mut Internal) -> BlockSchedule {
        let more = BlockMoreOccsSize::new(internal);
        let less: Box<dyn Fn(u32, u32) -> bool> =
            Box::new(move |a: u32, b: u32| more.more_occs_size(a, b));
        Heap::new(less)
    }

    /// Stub-compatible constructor without an 'Internal' (the schedule
    /// comparator then only uses the unsigned-literal tie-break).
    pub fn new() -> Self {
        Blocker {
            candidates: Vec::new(),
            reschedule: Vec::new(),
            schedule: Self::make_schedule(std::ptr::null_mut()),
        }
    }

    /// Constructor used by 'block' (the C++ 'Blocker (Internal *)').
    pub fn with_internal(internal: *mut Internal) -> Self {
        Blocker {
            candidates: Vec::new(),
            reschedule: Vec::new(),
            schedule: Self::make_schedule(internal),
        }
    }

    pub fn erase(&mut self) {
        crate::util::erase_vector(&mut self.candidates);
        crate::util::erase_vector(&mut self.reschedule);
        self.schedule.erase();
    }

    pub fn push_back(&mut self, lit: i32) {
        self.schedule.push_back(vlit_of(lit));
    }

    pub fn front(&self) -> i32 {
        u2i(self.schedule.front())
    }

    pub fn pop_front(&mut self) -> i32 {
        u2i(self.schedule.pop_front())
    }

    pub fn is_empty(&self) -> bool {
        self.schedule.empty()
    }

    pub fn size(&self) -> usize {
        self.schedule.size()
    }

    pub fn contains(&self, lit: i32) -> bool {
        self.schedule.contains(vlit_of(lit))
    }

    pub fn update(&mut self, lit: i32) {
        let u = vlit_of(lit);
        if self.schedule.contains(u) {
            self.schedule.update(u);
        }
    }
}

impl Internal {
    /*--------------------------------------------------------------------*/

    // Private copies of helpers not provided canonically elsewhere in
    // the port (see the file header), prefixed with 'block_'.

    /// ('marked_skip' in legacy/src/internal.hpp)
    fn block_marked_skip(&self, lit: i32) -> bool {
        let bit = crate::util::bign(lit);
        (self.flags(lit).skip as u32 & bit) != 0
    }

    /// ('mark_skip' in legacy/src/internal.hpp)
    fn block_mark_skip(&mut self, lit: i32) {
        let bit = crate::util::bign(lit);
        if (self.flags(lit).skip as u32 & bit) != 0 {
            return;
        }
        crate::LOG!("marking {} to be skipped as blocking literal", lit);
        self.flags_mut(lit).skip |= bit as u8;
    }

    /// ('marked_block' in legacy/src/internal.hpp)
    fn block_marked_block(&self, lit: i32) -> bool {
        let bit = crate::util::bign(lit);
        (self.flags(lit).block as u32 & bit) != 0
    }

    /// ('unmark_block' in legacy/src/internal.hpp)
    fn block_unmark_block(&mut self, lit: i32) {
        let bit = crate::util::bign(lit);
        self.flags_mut(lit).block &= !(bit as u8);
    }

    /// ('mark_pure' in legacy/src/flags.cpp)
    fn block_mark_pure(&mut self, lit: i32) {
        {
            let f = self.flags_mut(lit);
            debug_assert!(f.active());
            f.status = Flags::PURE;
        }
        crate::LOG!("pure {}", lit.abs());
        self.stats.vars_all_pure += 1;
        self.stats.vars_now_pure += 1;
        self.stats.vars_inactive += 1;
        debug_assert!(self.stats.vars_active > 0);
        self.stats.vars_active -= 1;
        debug_assert!(!self.active(lit));
        debug_assert!(self.flags(lit).pure());
    }

    /*--------------------------------------------------------------------*/

    // Determine whether 'c' is blocked on 'lit', by first marking all its
    // literals and then checking all resolvents with negative clauses
    // (with '-lit') are tautological.  We use a move-to-front scheme for
    // both the occurrence list of negative clauses (with '-lit') and then
    // for literals within each such clause.  The clause move-to-front
    // scheme has the goal to find non-tautological clauses faster in the
    // future, while the literal move-to-front scheme has the goal to
    // faster find the matching literal, which makes the resolvent
    // tautological (again in the future).

    pub fn is_blocked_clause(&mut self, c: *mut Clause, lit: i32) -> bool {
        crate::LOG!(c, "trying to block on {}", lit);

        // SAFETY: 'c' is a live candidate clause owned by the solver; the
        // accesses below only read its header.
        let c_ref = unsafe { ClauseRef::from_raw(c) };
        debug_assert!(c_ref.size() >= self.opts.blockminclslim);
        debug_assert!(c_ref.size() <= self.opts.blockmaxclslim);
        debug_assert!(self.active(lit));
        debug_assert!(self.val(lit) == 0);
        debug_assert!(!c_ref.garbage());
        debug_assert!(!c_ref.redundant());
        debug_assert!(self.level == 0);

        self.mark_clause_literals(c); // First mark all literals in 'c'.

        let os_idx = self.vlit(-lit);
        crate::LOG!(
            "resolving against at most {} clauses with {}",
            self.otab[os_idx].len(),
            -lit
        );

        let mut res = true; // Result is true if all resolvents tautological.
        let end_of_os = self.otab[os_idx].len();
        let mut i = 0usize;
        let mut prev_d: *mut Clause = std::ptr::null_mut();

        while i != end_of_os {
            // Move the first clause with non-tautological resolvent to
            // the front of the occurrence list to improve finding it
            // faster later.
            let d = self.otab[os_idx][i];

            // SAFETY: 'd' is a live clause in an occurrence list; the
            // accesses below only read its header and literals.
            let d_ref = unsafe { ClauseRef::from_raw(d) };
            debug_assert!(!d_ref.garbage());
            debug_assert!(!d_ref.redundant());
            debug_assert!(d_ref.size() <= self.opts.blockmaxclslim);

            self.otab[os_idx][i] = prev_d; // Move previous non-tautological clause
            prev_d = d; // backwards but remember clause at this position.

            crate::LOG!(d, "resolving on {} against", lit);
            self.stats.blocked_resolutions += 1;

            let mut prev_other: i32 = 0; // Previous non-tautological literal.
            let end_of_d = d_ref.size() as usize;
            let mut l = 0usize;
            let mut found = false;

            while l != end_of_d {
                // Same move-to-front mechanism for literals within a
                // clause: moves the first negatively marked literal to
                // the front to find it faster in the future.
                let other = d_ref.lit(l);
                unsafe { (*d).lits_mut()[l] = prev_other };
                prev_other = other;
                l += 1;
                if other == -lit {
                    continue;
                }
                debug_assert!(other != lit);
                debug_assert!(self.active(other));
                debug_assert!(self.val(other) == 0);
                if self.marked_lit(other) < 0 {
                    crate::LOG!("found tautological literal {}", other);
                    unsafe { (*d).lits_mut()[0] = other }; // Move to front of 'd'.
                    found = true;
                    break;
                }
            }

            if !found {
                crate::LOG!("no tautological literal found");
                // Since we did not find a tautological literal we restore
                // the old order of literals in the clause.
                while l > 0 {
                    l -= 1;
                    let other = d_ref.lit(l);
                    unsafe { (*d).lits_mut()[l] = prev_other };
                    prev_other = other;
                }
                res = false; // Now 'd' is a witness that 'c' is not blocked.
                self.otab[os_idx][0] = d; // Move it to the front of the occurrence list.
                break;
            }
            i += 1;
        }
        self.unmark_clause_literals(c); // ... all literals of the candidate clause.

        // If all resolvents are tautological and thus the clause is
        // blocked we restore the old order of clauses in the occurrence
        // list of '-lit'.
        if res {
            debug_assert!(i == end_of_os);
            while i != 0 {
                i -= 1;
                let d = self.otab[os_idx][i];
                self.otab[os_idx][i] = prev_d;
                prev_d = d;
            }
        }

        res
    }

    /*--------------------------------------------------------------------*/

    pub fn block_schedule(&mut self, blocker: &mut Blocker) {
        // Set skip flags for all literals in too large clauses.
        let clauses = self.clauses.clone();
        for &c in clauses.iter() {
            // SAFETY: 'c' is a live clause owned by the solver; the
            // accesses below only read its header and literals.
            let c_ref = unsafe { ClauseRef::from_raw(c) };
            if c_ref.garbage() {
                continue;
            }
            if c_ref.redundant() {
                continue;
            }
            if c_ref.size() <= self.opts.blockmaxclslim {
                continue;
            }
            for lit in c_ref.lits_iter() {
                self.block_mark_skip(-lit);
            }
        }

        // Connect all literal occurrences in irredundant clauses.
        for &c in clauses.iter() {
            // SAFETY: as above.
            let c_ref = unsafe { ClauseRef::from_raw(c) };
            if c_ref.garbage() {
                continue;
            }
            if c_ref.redundant() {
                continue;
            }
            for lit in c_ref.lits_iter() {
                debug_assert!(self.active(lit));
                debug_assert!(self.val(lit) == 0);
                self.occs(lit).push(c);
            }
        }

        // We establish the invariant that 'noccs' gives the number of
        // actual occurrences of 'lit' in non-garbage clauses, while
        // 'occs' might still refer to garbage clauses, thus
        // 'noccs (lit) <= occs (lit).size ()'.
        for idx in 1..=self.max_var {
            for lit in [-idx, idx] {
                if !self.active(lit) {
                    continue;
                }
                debug_assert!(self.val(lit) == 0);
                let n = self.occs(lit).len() as i64;
                *self.noccs(lit) = n;
            }
        }

        // Now fill the schedule (priority queue) of candidate literals
        // to be tried as blocking literals.
        let mut skipped: i64 = 0;

        for idx in 1..=self.max_var {
            if !self.active(idx) {
                continue;
            }
            if self.frozen(idx) {
                skipped += 2;
                continue;
            }
            debug_assert!(self.val(idx) == 0);
            for lit in [-idx, idx] {
                if self.block_marked_skip(lit) {
                    skipped += 1;
                    continue;
                }
                if !self.block_marked_block(lit) {
                    continue;
                }
                self.block_unmark_block(lit);
                crate::LOG!(
                    "scheduling {} with {} positive and {} negative occurrences",
                    lit,
                    self.noccs_of(lit),
                    self.noccs_of(-lit)
                );
                blocker.push_back(lit);
            }
        }

        crate::PHASE!(
            "block",
            self.stats.blockings,
            "scheduled {} candidate literals {:.2}% ({} skipped {:.2}%)",
            blocker.size(),
            crate::util::percent(blocker.size() as f64, 2.0 * self.stats.vars_active as f64),
            skipped,
            crate::util::percent(skipped as f64, 2.0 * self.stats.vars_active as f64)
        );
        let _ = skipped;
    }

    /*--------------------------------------------------------------------*/

    // A literal is pure if it only occurs positive.  Then all clauses in
    // which it occurs are blocked on it.  This special case can be
    // implemented faster than trying to block literals with at least one
    // negative occurrence and is thus handled separately.  It also allows
    // to avoid pushing blocked clauses onto the extension stack.

    pub fn block_pure_literal(&mut self, blocker: &mut Blocker, lit: i32) {
        if self.frozen(lit) {
            return;
        }
        debug_assert!(self.active(lit));

        let pos = self.occs(lit).clone();

        debug_assert!(self.noccs_of(-lit) == 0);
        self.stats.blocked_pure_literals += 1;
        crate::LOG!("found pure literal {}", lit);
        let mut pured: i64 = 0;
        for &c in pos.iter() {
            // SAFETY: 'c' is a live clause in an occurrence list; the
            // accesses below only read its header.
            let c_ref = unsafe { ClauseRef::from_raw(c) };
            if c_ref.garbage() {
                continue;
            }
            debug_assert!(!c_ref.redundant());
            crate::LOG!(c, "pure literal {} in", lit);
            blocker.reschedule.push(c);
            if self.proof != 0 {
                let proof = self.proof as *mut crate::proof::Proof;
                unsafe { (*proof).weaken_minus_clause(c) };
            }
            if self.external != 0 {
                self.push_clause_on_extension(lit, c);
            }
            self.stats.blocked_pure_clauses += 1;
            self.mark_garbage(c);
            pured += 1;
        }

        crate::occs::erase_occs(self.occs(lit));
        crate::occs::erase_occs(self.occs(-lit));

        self.block_mark_pure(lit);
        self.stats.blocked_pure_clauses += 1;
        let _ = pured; // only used by the (no-op) LOG below, as in C++
        crate::LOG!("blocking {} clauses on pure literal {}", pured, lit);
    }

    /*--------------------------------------------------------------------*/

    // If there is only one negative clause with '-lit' it is faster to
    // mark it instead of marking all the positive clauses with 'lit' one
    // after the other and then resolving against the negative clause.

    pub fn block_literal_with_one_negative_occ(&mut self, blocker: &mut Blocker, lit: i32) {
        debug_assert!(self.active(lit));
        debug_assert!(!self.frozen(lit));
        debug_assert!(self.noccs_of(lit) > 0);
        debug_assert!(self.noccs_of(-lit) == 1);

        let nos_idx = self.vlit(-lit);
        debug_assert!(self.otab[nos_idx].len() >= 1);

        let mut d: *mut Clause = std::ptr::null_mut();
        let nos_snapshot = self.otab[nos_idx].clone();
        for &c in nos_snapshot.iter() {
            // SAFETY: 'c' is a live clause in an occurrence list; the
            // accesses below only read its header.
            if unsafe { ClauseRef::from_raw(c) }.garbage() {
                continue;
            }
            debug_assert!(d.is_null());
            d = c;
        }
        self.otab[nos_idx].resize(1, std::ptr::null_mut());
        self.otab[nos_idx][0] = d;

        if !d.is_null() && unsafe { ClauseRef::from_raw(d) }.size() > self.opts.blockmaxclslim {
            crate::LOG!(d, "skipped common antecedent");
            return;
        }

        debug_assert!(!d.is_null());
        // SAFETY: 'd' is a live clause (checked non-null above).
        let d_ref = unsafe { ClauseRef::from_raw(d) };
        debug_assert!(!d_ref.garbage());
        debug_assert!(!d_ref.redundant());
        debug_assert!(d_ref.size() <= self.opts.blockmaxclslim);

        crate::LOG!(d, "common {} antecedent", lit);
        self.mark_clause_literals(d);
        let mut blocked: i64 = 0;
        let mut skipped: i64 = 0;
        let pos_idx = self.vlit(lit);

        // Again no 'auto' since 'pos' is updated during traversal:
        // in-place compaction of the occurrence list (garbage clauses
        // and blocked clauses are dropped, too large/small clauses are
        // kept), exactly as in C++.
        let eop = self.otab[pos_idx].len();
        let mut j = 0usize;
        for i in 0..eop {
            let c = self.otab[pos_idx][i];
            self.otab[pos_idx][j] = c;
            j += 1;

            // SAFETY: 'c' is a live clause in an occurrence list; the
            // accesses below only read its header and literals.
            let c_ref = unsafe { ClauseRef::from_raw(c) };
            if c_ref.garbage() {
                j -= 1;
                continue;
            }
            if c_ref.size() > self.opts.blockmaxclslim {
                skipped += 1;
                continue;
            }
            if c_ref.size() < self.opts.blockminclslim {
                skipped += 1;
                continue;
            }

            crate::LOG!(c, "trying to block on {}", lit);

            // Same literal move-to-front strategy as in
            // 'is_blocked_clause'.
            let mut prev_other: i32 = 0; // Previous non-tautological literal.
            let end_of_c = c_ref.size() as usize;
            let mut l = 0usize;
            let mut found = false;
            while l != end_of_c {
                let other = c_ref.lit(l);
                unsafe { (*c).lits_mut()[l] = prev_other };
                prev_other = other;
                l += 1;
                if other == lit {
                    continue;
                }
                debug_assert!(other != -lit);
                debug_assert!(self.active(other));
                debug_assert!(self.val(other) == 0);
                if self.marked_lit(other) < 0 {
                    crate::LOG!("found tautological literal {}", other);
                    unsafe { (*c).lits_mut()[0] = other }; // Move to front of 'c'.
                    found = true;
                    break;
                }
            }

            if !found {
                crate::LOG!("no tautological literal found");
                // Restore old literal order in the clause.
                while l > 0 {
                    l -= 1;
                    let other = c_ref.lit(l);
                    unsafe { (*c).lits_mut()[l] = prev_other };
                    prev_other = other;
                }
                continue; // ... with next candidate 'c' in 'pos'.
            }

            blocked += 1;
            crate::LOG!(c, "blocked");
            if self.proof != 0 {
                let proof = self.proof as *mut crate::proof::Proof;
                unsafe { (*proof).weaken_minus_clause(c) };
            }
            if self.external != 0 {
                self.push_clause_on_extension(lit, c);
            }
            blocker.reschedule.push(c);
            self.mark_garbage(c);
            j -= 1;
        }
        if j == 0 {
            crate::occs::erase_occs(&mut self.otab[pos_idx]);
        } else {
            self.otab[pos_idx].resize(j, std::ptr::null_mut());
        }

        self.stats.blocked += blocked;
        crate::LOG!(
            "blocked {} clauses on {} (skipped {})",
            blocked,
            lit,
            skipped
        );
        let _ = skipped;

        self.unmark_clause_literals(d);
    }

    /*--------------------------------------------------------------------*/

    // Determine the set of candidate clauses with 'lit', which are checked
    // to be blocked by 'lit'.  Filter out too large and small clauses and
    // which do not have any negated other literal in any of the clauses
    // with '-lit'.

    pub fn block_candidates(&mut self, blocker: &mut Blocker, lit: i32) -> usize {
        debug_assert!(blocker.candidates.is_empty());

        let pos_idx = self.vlit(lit);
        let nos_idx = self.vlit(-lit);

        debug_assert!(self.noccs_of(lit) <= self.otab[pos_idx].len() as i64);
        debug_assert!(self.noccs_of(-lit) == self.otab[nos_idx].len() as i64); // Already flushed.

        // Mark all literals in clauses with '-lit'.  Note that 'mark2'
        // uses separate bits for 'lit' and '-lit'.
        let nos = self.otab[nos_idx].clone();
        for &c in nos.iter() {
            self.mark2_clause_literals(c);
        }

        let eop = self.otab[pos_idx].len();
        let mut j = 0usize;
        for i in 0..eop {
            let c = self.otab[pos_idx][i];
            self.otab[pos_idx][j] = c;
            j += 1;
            // SAFETY: 'c' is a live clause in an occurrence list; the
            // accesses below only read its header and literals.
            let c_ref = unsafe { ClauseRef::from_raw(c) };
            if c_ref.garbage() {
                j -= 1;
                continue;
            }
            debug_assert!(!c_ref.redundant());
            if c_ref.size() > self.opts.blockmaxclslim {
                continue;
            }
            if c_ref.size() < self.opts.blockminclslim {
                continue;
            }
            let mut candidate = false;
            for other in c_ref.lits_iter() {
                if other == lit {
                    continue;
                }
                debug_assert!(other != -lit);
                debug_assert!(self.active(other));
                debug_assert!(self.val(other) == 0);
                if self.marked2_lit(-other) {
                    candidate = true;
                    break;
                }
            }
            if candidate {
                blocker.candidates.push(c);
            }
        }
        if j == 0 {
            crate::occs::erase_occs(&mut self.otab[pos_idx]);
        } else {
            self.otab[pos_idx].resize(j, std::ptr::null_mut());
        }

        debug_assert!(self.otab[pos_idx].len() == self.noccs_of(lit) as usize); // Now also flushed.

        for &c in nos.iter() {
            self.unmark_clause_literals(c);
        }

        blocker.candidates.len()
    }

    /*--------------------------------------------------------------------*/

    // Try to find a clause with '-lit' which does not have any literal in
    // clauses with 'lit'.  If such a clause exists no candidate clause can
    // be blocked on 'lit' since all candidates would produce a
    // non-tautological resolvent with that clause.

    pub fn block_impossible(&mut self, blocker: &mut Blocker, lit: i32) -> *mut Clause {
        debug_assert!(self.noccs_of(-lit) > 1);
        debug_assert!(blocker.candidates.len() > 1);

        let candidates = blocker.candidates.clone();
        for &c in candidates.iter() {
            self.mark2_clause_literals(c);
        }

        let nos_idx = self.vlit(-lit);
        let mut res: *mut Clause = std::ptr::null_mut();

        let nos = self.otab[nos_idx].clone();
        for &c in nos.iter() {
            // SAFETY: 'c' is a live clause in an occurrence list; the
            // accesses below only read its header and literals.
            let c_ref = unsafe { ClauseRef::from_raw(c) };
            debug_assert!(!c_ref.garbage());
            debug_assert!(!c_ref.redundant());
            debug_assert!(c_ref.size() <= self.opts.blockmaxclslim);
            let mut found = false;
            for other in c_ref.lits_iter() {
                if other == -lit {
                    continue;
                }
                debug_assert!(other != lit);
                debug_assert!(self.active(other));
                debug_assert!(self.val(other) == 0);
                if self.marked2_lit(-other) {
                    found = true;
                    break;
                }
            }
            if !found {
                res = c;
            }
        }

        for &c in candidates.iter() {
            self.unmark_clause_literals(c);
        }

        if !res.is_null() {
            crate::LOG!(res, "common non-tautological resolvent producing");
            blocker.candidates.clear();
        }

        res
    }

    /*--------------------------------------------------------------------*/

    // In the general case we have at least two negative occurrences.

    pub fn block_literal_with_at_least_two_negative_occs(
        &mut self,
        blocker: &mut Blocker,
        lit: i32,
    ) {
        debug_assert!(self.active(lit));
        debug_assert!(!self.frozen(lit));
        debug_assert!(self.noccs_of(lit) > 0);
        debug_assert!(self.noccs_of(-lit) > 1);

        let nos_idx = self.vlit(-lit);
        debug_assert!(self.noccs_of(-lit) <= self.otab[nos_idx].len() as i64);

        let mut max_size: i32 = 0;

        // Flush all garbage clauses in occurrence list 'nos' of '-lit'
        // and determine the maximum size of negative clauses (with '-lit').
        let eon = self.otab[nos_idx].len();
        let mut j = 0usize;
        for i in 0..eon {
            let c = self.otab[nos_idx][i];
            self.otab[nos_idx][j] = c;
            j += 1;
            // SAFETY: 'c' is a live clause in an occurrence list; the
            // accesses below only read its header.
            let c_ref = unsafe { ClauseRef::from_raw(c) };
            if c_ref.garbage() {
                j -= 1;
            } else if c_ref.size() > max_size {
                max_size = c_ref.size();
            }
        }
        if j == 0 {
            crate::occs::erase_occs(&mut self.otab[nos_idx]);
        } else {
            self.otab[nos_idx].resize(j, std::ptr::null_mut());
        }

        debug_assert!(self.otab[nos_idx].len() == self.noccs_of(-lit) as usize);
        debug_assert!(self.otab[nos_idx].len() > 1);

        // If the maximum size of a negative clause (with '-lit') exceeds
        // the maximum clause size limit ignore this candidate literal.
        if max_size > self.opts.blockmaxclslim {
            crate::LOG!(
                "maximum size {} of clauses with {} exceeds clause size limit {}",
                max_size,
                -lit,
                self.opts.blockmaxclslim
            );
            return;
        }

        crate::LOG!(
            "maximum size {} of clauses with {}",
            max_size,
            -lit
        );

        // Filter candidate clauses with positive occurrence of 'lit' in
        // 'blocker.candidates' and return if no candidate clause remains.
        let candidates = self.block_candidates(blocker, lit);
        if candidates == 0 {
            crate::LOG!("no candidate clauses found");
            return;
        }

        crate::LOG!("found {} candidate clauses", candidates);

        // Search for a clause with '-lit' that has no literal negated in
        // any of the candidate clauses (except 'lit').  If such a clause
        // exists, we know that none of the candidates is blocked.
        if candidates > 1 {
            let impossible = self.block_impossible(blocker, lit);
            if !impossible.is_null() {
                crate::LOG!("impossible to block any candidate clause on {}", lit);
                debug_assert!(blocker.candidates.is_empty());
                return;
            }
        }

        crate::LOG!(
            "trying to block {} clauses out of {} with literal {}",
            candidates,
            self.noccs_of(lit),
            lit
        );

        let mut blocked: i64 = 0;

        // Go over all remaining candidates and try to block them on 'lit'.
        let cand_snapshot = blocker.candidates.clone();
        for &c in cand_snapshot.iter() {
            // SAFETY: 'c' is a live candidate clause owned by the solver;
            // the accesses below only read its header.
            let c_ref = unsafe { ClauseRef::from_raw(c) };
            debug_assert!(!c_ref.garbage());
            debug_assert!(!c_ref.redundant());
            if !self.is_blocked_clause(c, lit) {
                continue;
            }
            blocked += 1;
            crate::LOG!(c, "blocked");
            if self.proof != 0 {
                let proof = self.proof as *mut crate::proof::Proof;
                unsafe { (*proof).weaken_minus_clause(c) };
            }
            if self.external != 0 {
                self.push_clause_on_extension(lit, c);
            }
            blocker.reschedule.push(c);
            self.mark_garbage(c);
        }

        crate::LOG!(
            "blocked {} clauses on {} out of {} candidates in {} occurrences",
            blocked,
            lit,
            blocker.candidates.len(),
            self.otab[self.vlit(lit)].len()
        );

        blocker.candidates.clear();
        self.stats.blocked += blocked;
        if blocked != 0 {
            self.flush_occs(lit);
        }
    }

    /*--------------------------------------------------------------------*/

    // Reschedule literals in a clause (except 'lit') which was blocked.

    pub fn block_reschedule_clause(&mut self, blocker: &mut Blocker, lit: i32, c: *mut Clause) {
        // SAFETY: 'c' is a live (garbage) clause owned by the solver; only
        // its header and literals are read.
        let c_ref = unsafe { ClauseRef::from_raw(c) };
        debug_assert!(c_ref.garbage());

        for other in c_ref.lits_iter() {
            let n = self.noccs(other);
            debug_assert!(*n > 0);
            *n -= 1;

            crate::LOG!(
                "updating {} with {} positive and {} negative occurrences",
                other,
                self.noccs_of(other),
                self.noccs_of(-other)
            );

            if blocker.contains(-other) {
                blocker.update(-other);
            } else if self.active(other) && !self.frozen(other) && !self.block_marked_skip(-other) {
                crate::LOG!("rescheduling to block clauses on {}", -other);
                blocker.push_back(-other);
            }

            if blocker.contains(other) {
                debug_assert!(other != lit);
                blocker.update(other);
            }
        }
    }

    // Reschedule all literals in clauses blocked by 'lit' (except 'lit').

    pub fn block_reschedule(&mut self, blocker: &mut Blocker, lit: i32) {
        while let Some(c) = blocker.reschedule.pop() {
            self.block_reschedule_clause(blocker, lit, c);
        }
    }

    /*--------------------------------------------------------------------*/

    pub fn block_literal(&mut self, blocker: &mut Blocker, lit: i32) {
        debug_assert!(!self.block_marked_skip(lit));

        if !self.active(lit) {
            return; // Pure literal '-lit'.
        }
        if self.frozen(lit) {
            return;
        }

        debug_assert!(self.val(lit) == 0);

        // If the maximum number of negative clauses (with '-lit') exceeds
        // the occurrence limit ignore this candidate literal.
        if self.noccs_of(-lit) > self.opts.blockocclim as i64 {
            return;
        }

        crate::LOG!(
            "blocking literal candidate {} with {} positive and {} negative occurrences",
            lit,
            self.noccs_of(lit),
            self.noccs_of(-lit)
        );

        self.stats.blocked_candidates += 1;

        debug_assert!(blocker.reschedule.is_empty());
        debug_assert!(blocker.candidates.is_empty());

        if self.noccs_of(-lit) == 0 {
            self.block_pure_literal(blocker, lit);
        } else if self.noccs_of(lit) == 0 {
            // Rare situation, where the clause length limit was hit for
            // 'lit' and '-lit' is skipped and then it becomes pure.  Can
            // be ignored.
        } else if self.noccs_of(-lit) == 1 {
            self.block_literal_with_one_negative_occ(blocker, lit);
        } else {
            self.block_literal_with_at_least_two_negative_occs(blocker, lit);
        }

        // Done with blocked clause elimination on this literal and we do
        // not have to try blocked clause elimination on it again until
        // irredundant clauses with its negation are removed.
        debug_assert!(!self.frozen(lit)); // just to be sure ...
        self.block_unmark_block(lit);
    }

    /*--------------------------------------------------------------------*/

    pub fn block(&mut self) -> bool {
        if self.opts.block == 0 {
            return false;
        }
        if self.unsat {
            return false;
        }
        if self.stats.clauses_now_irr == 0 {
            return false;
        }
        if self.terminated_asynchronously() {
            return false;
        }

        // See the long comment in legacy/src/block.cpp on why units have
        // to be propagated (with watches connected) before blocking.
        if self.propagated < self.trail.len() {
            crate::LOG!(
                "need to propagate {} units first",
                self.trail.len() - self.propagated
            );
            self.init_watches();
            self.connect_watches(false);
            if !self.propagate() {
                crate::LOG!("propagating units results in empty clause");
                self.learn_empty_clause();
                debug_assert!(self.unsat);
            }
            self.clear_watches();
            self.reset_watches();
            if self.unsat {
                return false;
            }
        }

        // MODE_SCOPE_SIMPLIFY (BLOCK): pause 'Search', enter 'Block' and
        // 'Simplify'; the saved mode bits are restored at the end (as in
        // 'backbone.rs').  Profiling scope is not ported yet.
        let saved_mode = self.mode;
        self.reset_mode(Mode::Search);
        self.set_mode(Mode::Block);
        self.set_mode(Mode::Simplify);
        self.stats.blockings += 1;

        crate::LOG!("block-{}", self.stats.blockings);

        debug_assert!(self.level == 0);
        debug_assert!(!self.watching());
        debug_assert!(!self.occurring());

        self.mark_satisfied_clauses_as_garbage();

        self.init_occs(); // Occurrence lists for all literals.
        self.init_noccs(); // Number of occurrences to avoid flushing garbage clauses.

        let mut blocker = Blocker::with_internal(self as *mut Internal);
        self.block_schedule(&mut blocker);

        let blocked_before = self.stats.blocked;
        let resolutions_before = self.stats.blocked_resolutions;
        let purelits_before = self.stats.blocked_pure_literals;
        let pured_before = self.stats.blocked_pure_clauses;

        while !self.terminated_asynchronously() && !blocker.is_empty() {
            let lit = blocker.front();
            blocker.pop_front();
            self.block_literal(&mut blocker, lit);
            self.block_reschedule(&mut blocker, lit);
        }

        blocker.erase();
        self.reset_noccs();
        self.reset_occs();

        let _resolutions = self.stats.blocked_resolutions - resolutions_before;
        let blocked = self.stats.blocked - blocked_before;

        crate::PHASE!(
            "block",
            self.stats.blockings,
            "blocked {} clauses in {} resolutions",
            blocked,
            _resolutions
        );

        let pured = self.stats.blocked_pure_clauses - pured_before;
        let purelits = self.stats.blocked_pure_literals - purelits_before;
        // Upstream 'block.cpp:823-826' passes a local 'ticks' that is
        // currently not counted anywhere, so pass a discarded local
        // here too (the canonical 'elim.rs' copy charges into it).
        if pured != 0 {
            let mut ticks: i64 = 0; // currently not counted here
            self.mark_redundant_clauses_with_eliminated_variables_as_garbage(&mut ticks);
        }

        if purelits != 0 {
            crate::PHASE!(
                "block",
                self.stats.blockings,
                "found {} pure literals in {} clauses",
                purelits,
                pured
            );
        } else {
            crate::PHASE!(
                "block",
                self.stats.blockings,
                "no pure literals found"
            );
        }

        self.report(
            'b',
            if self.opts.reportall == 0 && blocked == 0 {
                1
            } else {
                0
            },
        );

        self.mode = saved_mode;
        blocked != 0
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::internal::Vals;
    use crate::var::Var;

    /// Minimal 'Internal' setup sufficient for blocked clause elimination
    /// (no assignments, all variables active, no watches).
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
        internal.phases.saved = vec![0i8; nvars];
        internal.phases.best = vec![0i8; nvars];
        internal.phases.forced = vec![0i8; nvars];
        internal.phases.prev = vec![0i8; nvars];
        internal.phases.target = vec![0i8; nvars];
        internal.stats.vars_active = max_var as i64;
        internal.opts.quiet = 1;
        internal.opts.block = 1;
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

    fn drop_clauses(internal: &mut Internal) {
        for &c in internal.clauses.iter() {
            unsafe { crate::clause::Clause::free_alloc(c) };
        }
        internal.clauses.clear();
    }

    fn lits_of(c: *mut Clause) -> Vec<i32> {
        // SAFETY: 'c' is a live clause owned by the caller.
        unsafe { ClauseRef::from_raw(c) }.lits_iter().collect()
    }

    #[test]
    fn test_blocker_schedule_order() {
        let mut internal = new_internal(2);
        internal.init_noccs();
        // The 'more' functor fed to the heap makes 'front' the minimum
        // key (-lit occs, lit occs, vlit): -1:(1,5,3) 1:(5,1,2)
        // 2:(5,9,4) -2:(9,5,5), so this exact pop order is expected.
        *internal.noccs(-1) = 5;
        *internal.noccs(1) = 1;
        *internal.noccs(-2) = 5;
        *internal.noccs(2) = 9;
        let ptr = &mut internal as *mut Internal;
        let mut blocker = Blocker::with_internal(ptr);
        for lit in [1, -1, 2, -2] {
            blocker.push_back(lit);
        }
        assert!(blocker.contains(-1));
        assert_eq!(blocker.size(), 4);
        assert_eq!(blocker.pop_front(), -1);
        assert!(!blocker.contains(-1));
        blocker.update(2);
        assert_eq!(blocker.pop_front(), 1);
        assert_eq!(blocker.pop_front(), 2);
        assert_eq!(blocker.pop_front(), -2);
        assert!(blocker.is_empty());
    }

    #[test]
    fn test_is_blocked_clause_tautological() {
        let mut internal = new_internal(2);
        let c = add_clause(&mut internal, vec![1, 2]);
        let d1 = add_clause(&mut internal, vec![-1, -2]);
        internal.init_occs();
        internal.occs(-1).push(d1);
        assert!(internal.is_blocked_clause(c, 1));
        // Tautological literal '-2' was moved to the front of 'd1'.
        assert_eq!(lits_of(d1), vec![-2, -1]);
        // Occurrence order restored, marks cleared, resolutions counted.
        assert_eq!(internal.occs(-1).as_slice(), &[d1]);
        assert_eq!(internal.marked_lit(1), 0);
        assert_eq!(internal.marked_lit(2), 0);
        assert_eq!(internal.stats.blocked_resolutions, 1);
        drop_clauses(&mut internal);
    }

    #[test]
    fn test_is_blocked_clause_not_blocked() {
        let mut internal = new_internal(3);
        let c = add_clause(&mut internal, vec![1, 2]);
        let d_taut = add_clause(&mut internal, vec![-1, -2]);
        let d_witness = add_clause(&mut internal, vec![-1, 3]);
        internal.init_occs();
        internal.occs(-1).push(d_taut);
        internal.occs(-1).push(d_witness);
        assert!(!internal.is_blocked_clause(c, 1));
        // Witness literal order restored, witness moved to front of occs.
        assert_eq!(lits_of(d_witness), vec![-1, 3]);
        assert_eq!(internal.occs(-1).as_slice(), &[d_witness, d_taut]);
        // Earlier tautological clause keeps its moved-to-front literal.
        assert_eq!(lits_of(d_taut), vec![-2, -1]);
        assert_eq!(internal.marked_lit(1), 0);
        assert_eq!(internal.marked_lit(2), 0);
        assert_eq!(internal.stats.blocked_resolutions, 2);
        drop_clauses(&mut internal);
    }

    #[test]
    fn test_block_pure_literal() {
        let mut internal = new_internal(2);
        let c1 = add_clause(&mut internal, vec![1, 2]);
        let c2 = add_clause(&mut internal, vec![1, -2]);
        internal.init_occs();
        internal.init_noccs();
        internal.occs(1).push(c1);
        internal.occs(1).push(c2);
        *internal.noccs(1) = 2;
        assert_eq!(internal.noccs_of(-1), 0);
        let mut blocker = Blocker::new();
        internal.block_pure_literal(&mut blocker, 1);
        assert!(unsafe { ClauseRef::from_raw(c1) }.garbage());
        assert!(unsafe { ClauseRef::from_raw(c2) }.garbage());
        assert_eq!(blocker.reschedule.len(), 2);
        assert!(internal.flags(1).pure());
        assert!(!internal.active(1));
        assert!(internal.occs(1).is_empty());
        assert!(internal.occs(-1).is_empty());
        assert_eq!(internal.stats.blocked_pure_literals, 1);
        // Faithful C++ quirk: one increment per blocked clause plus one more.
        assert_eq!(internal.stats.blocked_pure_clauses, 3);
        drop_clauses(&mut internal);
    }

    #[test]
    fn test_block_literal_with_one_negative_occ() {
        let mut internal = new_internal(2);
        let c = add_clause(&mut internal, vec![1, 2]);
        let d = add_clause(&mut internal, vec![-1, -2]);
        let garbage = add_clause(&mut internal, vec![1, -2]);
        internal.mark_garbage(garbage);
        internal.init_occs();
        internal.init_noccs();
        internal.occs(1).push(garbage);
        internal.occs(1).push(c);
        internal.occs(-1).push(d);
        *internal.noccs(1) = 1;
        *internal.noccs(-1) = 1;
        let mut blocker = Blocker::new();
        internal.block_literal_with_one_negative_occ(&mut blocker, 1);
        assert!(unsafe { ClauseRef::from_raw(c) }.garbage());
        assert!(!unsafe { ClauseRef::from_raw(d) }.garbage());
        assert_eq!(internal.stats.blocked, 1);
        assert_eq!(blocker.reschedule, vec![c]);
        // Garbage and blocked clauses flushed from occs(1) (erased if empty).
        assert!(internal.occs(1).is_empty());
        assert_eq!(internal.occs(-1).as_slice(), &[d]);
        // Antecedent unmarked.
        assert_eq!(internal.marked_lit(-1), 0);
        assert_eq!(internal.marked_lit(-2), 0);
        drop_clauses(&mut internal);
    }

    #[test]
    fn test_block_candidates_and_impossible() {
        let mut internal = new_internal(4);
        let c1 = add_clause(&mut internal, vec![1, 2]);
        let c2 = add_clause(&mut internal, vec![1, 4]);
        let d1 = add_clause(&mut internal, vec![-1, -2]);
        let d2 = add_clause(&mut internal, vec![-1, -3]);
        internal.init_occs();
        internal.init_noccs();
        internal.occs(1).push(c1);
        internal.occs(1).push(c2);
        internal.occs(-1).push(d1);
        internal.occs(-1).push(d2);
        *internal.noccs(1) = 2;
        *internal.noccs(-1) = 2;

        let mut blocker = Blocker::new();
        assert_eq!(internal.block_candidates(&mut blocker, 1), 1);
        assert_eq!(blocker.candidates, vec![c1]);
        // mark2 marks cleared by unmarking the negative clauses.
        for lit in [1, -1, 2, -2, 3, -3] {
            assert!(!internal.marked2_lit(lit), "lit {}", lit);
        }
        assert_eq!(internal.occs(1).as_slice(), &[c1, c2]);

        // With both clauses as candidates, d2 (-1,-3) has no literal
        // negated in any candidate (1 is the blocking lit, 3 absent),
        // so blocking on 1 is impossible and candidates are cleared.
        blocker.candidates = vec![c1, c2];
        let impossible = internal.block_impossible(&mut blocker, 1);
        assert_eq!(impossible, d2);
        assert!(blocker.candidates.is_empty());
        for lit in [1, -1, 2, -2, 4, -4] {
            assert!(!internal.marked2_lit(lit), "lit {}", lit);
        }
        drop_clauses(&mut internal);
    }

    #[test]
    fn test_block_literal_with_at_least_two_negative_occs_and_reschedule() {
        let mut internal = new_internal(3);
        let c1 = add_clause(&mut internal, vec![1, 2]);
        let c2 = add_clause(&mut internal, vec![1, 3]);
        // Two identical negative antecedents, each complementing both
        // candidates on 1, so both candidates are blocked on 1 and the
        // 'block_impossible' shortcut does not trigger.
        let d1 = add_clause(&mut internal, vec![-1, -2, -3]);
        let d2 = add_clause(&mut internal, vec![-1, -2, -3]);
        internal.init_occs();
        internal.init_noccs();
        internal.occs(1).push(c1);
        internal.occs(1).push(c2);
        internal.occs(-1).push(d1);
        internal.occs(-1).push(d2);
        *internal.noccs(1) = 2;
        *internal.noccs(-1) = 2;
        *internal.noccs(2) = 1;
        *internal.noccs(3) = 1;
        *internal.noccs(-2) = 2;
        *internal.noccs(-3) = 2;

        let mut blocker = Blocker::new();
        internal.block_literal_with_at_least_two_negative_occs(&mut blocker, 1);
        assert!(unsafe { ClauseRef::from_raw(c1) }.garbage());
        assert!(unsafe { ClauseRef::from_raw(c2) }.garbage());
        assert!(!unsafe { ClauseRef::from_raw(d1) }.garbage());
        assert!(!unsafe { ClauseRef::from_raw(d2) }.garbage());
        assert_eq!(internal.stats.blocked, 2);
        assert!(blocker.candidates.is_empty());
        assert_eq!(blocker.reschedule, vec![c1, c2]);
        assert!(internal.occs(1).is_empty()); // flushed by the blocked clauses

        // Rescheduling decrements the occurrence counts of the blocked
        // clauses and schedules the negated literals of their other
        // literals (the positive ones are not in the schedule).
        internal.block_reschedule(&mut blocker, 1);
        assert!(blocker.reschedule.is_empty());
        assert_eq!(internal.noccs_of(1), 0);
        assert_eq!(internal.noccs_of(2), 0);
        assert_eq!(internal.noccs_of(3), 0);
        assert!(blocker.contains(-1));
        assert!(blocker.contains(-2));
        assert!(blocker.contains(-3));
        assert!(!blocker.contains(1));
        assert!(!blocker.contains(2));
        assert!(!blocker.contains(3));
        assert_eq!(blocker.size(), 3);
        drop_clauses(&mut internal);
    }

    #[test]
    fn test_block_full_pure_literals() {
        let mut internal = new_internal(2);
        let c1 = add_clause(&mut internal, vec![1, 2]);
        let c2 = add_clause(&mut internal, vec![1, -2]);
        let result = internal.block();
        // Pure blocking does not increment 'stats.blocked' in C++ either,
        // so 'block' returns false here despite removing both clauses.
        assert!(!result);
        assert!(unsafe { ClauseRef::from_raw(c1) }.garbage());
        assert!(unsafe { ClauseRef::from_raw(c2) }.garbage());
        assert!(internal.flags(1).pure());
        assert_eq!(internal.stats.blockings, 1);
        assert!(internal.stats.blocked_pure_literals >= 1);
        // Occurrence tables reset at the end of a round.
        assert!(!internal.occurring());
        assert!(internal.ntab.is_empty());
        assert!(!internal.watching());
        drop_clauses(&mut internal);
    }

    #[test]
    fn test_block_disabled_and_no_irredundant_clauses() {
        let mut internal = new_internal(1);
        internal.opts.block = 0;
        assert!(!internal.block());
        internal.opts.block = 1;
        assert!(!internal.block()); // no irredundant clauses yet
        assert_eq!(internal.stats.blockings, 0);
    }
}
