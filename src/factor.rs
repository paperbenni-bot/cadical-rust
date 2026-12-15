// Ported from legacy/src/factor.cpp and legacy/src/factor.hpp

use crate::clause::Clause;
use crate::flags::Flags;
use crate::heap::Heap;
use crate::internal::Internal;
use crate::queue::Link;
use crate::var::Var;

/// The 'FACTORS' fact bit ('getfact' etc. in legacy/src/internal.hpp).
///
/// The marks in the solver have six bits which are used for the three
/// different facts below.  The lower three bits belong to the positive
/// literal of a variable and the upper three bits to its negative literal.
pub const FACTORS: i32 = 1;

/// The 'QUOTIENT' fact bit.
pub const QUOTIENT: i32 = 2;

/// The 'NOUNTED' fact bit.
pub const NOUNTED: i32 = 4;

/// One 'quotient' of the factorization.
///
/// A quotient is the result of factoring on a single literal.  It keeps the
/// clauses which matched during the factorization as well as the information
/// which clause of the previous quotient matched which clause of this one.
#[derive(Clone)]
pub struct Quotient {
    /// The literal which was factored.
    pub factor: i32,
    /// The position of this quotient in the list of quotients.
    pub id: usize,
    /// The id of the blocked clause (only used for proofs).
    pub bid: i64,
    /// The previous quotient in the list of quotients.
    pub prev: *mut Quotient,
    /// The next quotient in the list of quotients.
    pub next: *mut Quotient,
    /// The clauses which matched this quotient.
    pub qlauses: Vec<*mut Clause>,
    /// For each clause in 'qlauses' the index of the matching clause in the
    /// previous quotient.
    pub matches: Vec<usize>,
    /// The number of clauses which have been matched so far.
    pub matched: usize,
}

impl Quotient {
    pub fn new(factor: i32) -> Self {
        Quotient {
            factor,
            id: 0,
            bid: 0,
            prev: std::ptr::null_mut(),
            next: std::ptr::null_mut(),
            qlauses: Vec::new(),
            matches: Vec::new(),
            matched: 0,
        }
    }
}

/// The schedule of the literals which are candidates for factorization.
///
/// This is the 'FactorSchedule' of legacy/src/factor.hpp, i.e. a heap of
/// literals (encoded as unsigned literals) which is ordered by the size of
/// their occurrence lists.  Literals with fewer occurrences are factored
/// first.
pub type FactorSchedule = Heap<Box<dyn Fn(u32, u32) -> bool>>;

/// The state of one factorization phase.
///
/// This is the 'Factoring' helper class of legacy/src/factor.hpp.
pub struct Factoring {
    /// The solver (only used to access the occurrence lists).
    pub internal: *mut Internal,
    /// The maximum number of ticks which may be spent in this phase.
    pub limit: i64,
    /// The schedule of literals which are candidates for factorization.
    pub schedule: FactorSchedule,
    /// The maximum variable index when the phase started.
    pub initial: i32,
    /// The minimum reduction which has to be achieved to factor at all.
    pub bound: i32,
    /// The number of clauses which matched each literal (indexed by 'vlit').
    pub count: Vec<u32>,
    /// The fresh extension variables which have been created.
    pub fresh: Vec<i32>,
    /// The literals which are counted in 'count'.
    pub counted: Vec<i32>,
    /// The literals which are temporarily marked as 'NOUNTED'.
    pub nounted: Vec<i32>,
    /// The clauses which have been swept (and thus have to be unswept again).
    pub flauses: Vec<*mut Clause>,
    /// The quotients of the current factorization.
    ///
    /// The quotients are owned by this vector (as boxed quotients, so that
    /// the pointers into them stay valid) and are kept in a doubly linked
    /// list, exactly as in the C++ code.
    pub quotients: Vec<Box<Quotient>>,
    /// The first quotient of the list of quotients.
    pub quotients_first: *mut Quotient,
    /// The last quotient of the list of quotients.
    pub quotients_last: *mut Quotient,
}

impl Factoring {
    pub fn new(internal: *mut Internal, limit: i64) -> Self {
        let (max_var, bound) =
            unsafe { ((*internal).max_var, (*internal).lim.elimbound as i32) };
        let max_lit = 2 * (max_var as usize + 1);
        // The 'factor_occs_size' comparator of legacy/src/factor.cpp orders
        // the literals by the size of their occurrence lists (literals with
        // fewer occurrences are factored first).
        let ptr = internal;
        let less: Box<dyn Fn(u32, u32) -> bool> =
            Box::new(move |a: u32, b: u32| -> bool { factor_occs_size (ptr, a, b) });
        let mut count: Vec<u32> = Vec::new ();
        crate::util::enlarge_zero (&mut count, max_lit);
        Factoring {
            internal,
            limit,
            schedule: Heap::new (less),
            initial: max_var,
            bound,
            count,
            fresh: Vec::new (),
            counted: Vec::new (),
            nounted: Vec::new (),
            flauses: Vec::new (),
            quotients: Vec::new (),
            quotients_first: std::ptr::null_mut(),
            quotients_last: std::ptr::null_mut(),
        }
    }

    /// The number of quotients which have been created so far.
    pub fn num_quotients(&self) -> usize {
        self.quotients.len ()
    }
}

/// The comparator of the factorization schedule ('factor_occs_size' in
/// legacy/src/factor.cpp).
///
/// The literals are encoded as unsigned literals (see 'vlit') and are
/// ordered by the size of their occurrence lists.  Literals with fewer
/// occurrences are factored first.
fn factor_occs_size(internal: *mut Internal, a: u32, b: u32) -> bool {
    let s = occs_size (internal, a);
    let t = occs_size (internal, b);
    if s > t {
        true
    } else if s < t {
        false
    } else {
        a > b
    }
}

/// The size of the occurrence list of an unsigned literal.
fn occs_size(internal: *mut Internal, u: u32) -> usize {
    unsafe {
        let lit = u2i (u);
        let idx = (lit < 0) as usize + 2 * (lit.unsigned_abs () as usize);
        (&(*internal).otab).get (idx).map_or (0, |occ| occ.len ())
    }
}

/// Convert an unsigned literal back into a signed literal ('u2i' in
/// legacy/src/internal.hpp).
fn u2i(u: u32) -> i32 {
    assert! (u > 1);
    let mut res = (u / 2) as i32;
    if u & 1 != 0 {
        res = -res;
    }
    res
}

impl Internal {
    /*------------------------------------------------------------------------*/

    // The 'marks' in the solver have six bits which are used for the three
    // different facts of the factorization phase.  The lower three bits
    // belong to the positive literal of a variable and the upper three bits
    // to its negative literal.

    /// Check whether a literal has a certain fact set ('getfact' in
    /// legacy/src/internal.hpp).
    pub fn getfact(&self, lit: i32, fact: i32) -> bool {
        assert! (fact == 1 || fact == 2 || fact == 4);
        let res = self.marks[self.vidx(lit) as usize] as u8;
        let res = if lit < 0 { res >> 3 } else { res & 7 };
        (res as i32) & fact != 0
    }

    /// Set a fact for a literal ('markfact' in legacy/src/internal.hpp).
    pub fn markfact(&mut self, lit: i32, fact: i32) {
        assert! (fact == 1 || fact == 2 || fact == 4);
        assert! (!self.getfact (lit, fact));
        let before = self.getfact (-lit, fact);
        let idx = self.vidx(lit) as usize;
        let mut res = self.marks[idx] as u8;
        if lit < 0 {
            res |= (fact as u8) << 3;
        } else {
            res |= fact as u8;
        }
        self.marks[idx] = res as i8;
        assert! (self.getfact (lit, fact));
        assert_eq! (self.getfact (-lit, fact), before);
    }

    /// Reset a fact of a literal ('unmarkfact' in legacy/src/internal.hpp).
    pub fn unmarkfact(&mut self, lit: i32, fact: i32) {
        assert! (fact == 1 || fact == 2 || fact == 4);
        assert! (self.getfact (lit, fact));
        let idx = self.vidx(lit) as usize;
        let mut res = self.marks[idx] as u8;
        if lit < 0 {
            res &= !((fact as u8) << 3);
        } else {
            res &= !(fact as u8);
        }
        self.marks[idx] = res as i8;
        assert! (!self.getfact (lit, fact));
    }

    /*------------------------------------------------------------------------*/

    // Add a clause during the factorization phase ('new_factor_clause' in
    // legacy/src/clause.cpp).
    //
    // Note that in contrast to 'new_clause' the new clause is not watched
    // but only added to the occurrence lists (the factorization phase runs
    // without watches).

    fn new_factor_clause(&mut self, witness: i32) -> *mut Clause {
        // TODO: 'external->check_learned_clause ()' is not ported yet.
        self.stats.factor_added_clauses += 1;
        self.stats.factor_added_literals += self.clause.len () as i64;
        let res = self.new_clause (false, 0);
        if self.proof != 0 {
            let proof = self.proof as *mut crate::proof::Proof;
            let chain = self.lrat_chain.clone ();
            unsafe {
                if witness != 0 {
                    let w = self.externalize (witness);
                    (*proof).add_derived_rat_clause_clause (res, w, &chain);
                } else {
                    (*proof).add_derived_clause_clause (res, &chain);
                }
            }
        }
        assert! (!self.watching ());
        assert! (self.occurring ());
        for lit in unsafe { (*res).literals.clone () } {
            self.occs (lit).push (res);
        }
        res
    }

    /*------------------------------------------------------------------------*/

    // Do full occurrence list as in elim.cpp but filter out useless clauses
    // ('factor_mode' in legacy/src/factor.cpp).

    pub fn factor_mode(&mut self) {
        self.reset_watches ();
        assert! (!self.watching ());
        self.init_occs ();

        let size_limit = self.opts.factorsize;

        let mut bincount: Vec<u32> = Vec::new ();
        let mut largecount: Vec<u32> = Vec::new ();
        let max_lit = 2 * (self.max_var as usize + 1);
        crate::util::enlarge_zero (&mut bincount, max_lit);
        if size_limit > 2 {
            crate::util::enlarge_zero (&mut largecount, max_lit);
        }

        let mut candidates: Vec<*mut Clause> = Vec::new ();
        self.stats.ticks_factor +=
            1 + self.cache_lines_of (self.clauses.len (), std::mem::size_of::<*mut Clause> ());

        // push binary clauses on the occurrence stack.
        let clauses = self.clauses.clone ();
        for &c in clauses.iter () {
            self.stats.ticks_factor += 1;
            if self.terminated_asynchronously () {
                return;
            }
            let (garbage, redundant, size) =
                unsafe { ((*c).garbage, (*c).redundant, (*c).size) };
            if garbage {
                continue;
            }
            if redundant && size > 2 {
                continue;
            }
            if size > size_limit {
                continue;
            }
            if size == 2 {
                let (lit, other) =
                    unsafe { ((&(*c).literals)[0], (&(*c).literals)[1]) };
                bincount[self.vlit (lit)] += 1;
                bincount[self.vlit (other)] += 1;
                self.occs (lit).push (c);
                self.occs (other).push (c);
                continue;
            }
            candidates.push (c);
            for lit in unsafe { (*c).literals.clone () } {
                largecount[self.vlit (lit)] += 1;
            }
        }
        if size_limit == 2 {
            return;
        }

        // iterate counts of larger clauses rounds often
        let rounds = self.opts.factorcandrounds as u32;
        let mut candidates_before = 0;
        for round in 1..=rounds {
            if self.terminated_asynchronously () {
                return;
            }
            crate::LOG!("factor round {}", round);
            if candidates.len () == candidates_before {
                break;
            }
            self.stats.ticks_factor += 1
                + self.cache_lines_of (candidates.len (), std::mem::size_of::<*mut Clause> ());
            candidates_before = candidates.len ();
            let mut newlargecount: Vec<u32> = Vec::new ();
            crate::util::enlarge_zero (&mut newlargecount, max_lit);
            let mut kept: Vec<*mut Clause> = Vec::with_capacity (candidates.len ());
            for &c in candidates.iter () {
                self.stats.ticks_factor += 1;
                let literals = unsafe { (*c).literals.clone () };
                let mut useless = false;
                for &lit in literals.iter () {
                    let idx = self.vlit (lit);
                    if bincount[idx] + largecount[idx] < 2 {
                        useless = true;
                        break;
                    }
                }
                if useless {
                    continue;
                }
                for &lit in literals.iter () {
                    newlargecount[self.vlit (lit)] += 1;
                }
                kept.push (c);
            }
            candidates = kept;
            largecount = newlargecount;
        }

        // finally push remaining clause on the occurrence stack
        for &c in candidates.iter () {
            if self.terminated_asynchronously () {
                return;
            }
            for lit in unsafe { (*c).literals.clone () } {
                self.occs (lit).push (c);
            }
        }
    }

    /*------------------------------------------------------------------------*/

    // go back to two watch scheme ('reset_factor_mode' in
    // legacy/src/factor.cpp).

    pub fn reset_factor_mode(&mut self) {
        self.reset_occs ();
        self.init_watches ();
        self.connect_watches (false);
    }

    /*------------------------------------------------------------------------*/

    // The score of a literal which is used to break ties when looking for
    // the next literal to factor on ('tied_next_factor_score' in
    // legacy/src/factor.cpp).

    pub fn tied_next_factor_score(&mut self, lit: i32) -> f64 {
        let res = self.occs (lit).len () as f64;
        crate::LOG!("watches score {} of {}", res, lit);
        res
    }

    /*------------------------------------------------------------------------*/

    // Create a new quotient for the given literal ('new_quotient' in
    // legacy/src/factor.cpp).

    fn new_quotient(&mut self, factoring: &mut Factoring, factor: i32) -> *mut Quotient {
        assert! (!self.getfact (factor, FACTORS));
        self.markfact (factor, FACTORS);
        let mut quotient = Box::new (Quotient::new (factor));
        let last = factoring.quotients_last;
        if !last.is_null () {
            assert! (!factoring.quotients_first.is_null ());
            assert! (unsafe { (*last).next }.is_null ());
            quotient.id = unsafe { (*last).id } + 1;
            quotient.prev = last;
            unsafe { (*last).next = &mut *quotient };
        } else {
            assert! (factoring.quotients_first.is_null ());
            quotient.id = 0;
            quotient.prev = std::ptr::null_mut ();
            factoring.quotients_first = &mut *quotient;
        }
        let res: *mut Quotient = &mut *quotient;
        factoring.quotients_last = res;
        crate::LOG!("new quotient[{}] with factor {}", quotient.id, factor);
        factoring.quotients.push (quotient);
        res
    }

    /*------------------------------------------------------------------------*/

    // Release all quotients and reset the 'FACTORS' fact of their literals
    // ('release_quotients' in legacy/src/factor.cpp).

    pub fn release_quotients(&mut self, factoring: &mut Factoring) {
        for quotient in factoring.quotients.drain (..) {
            let factor = quotient.factor;
            assert! (self.getfact (factor, FACTORS));
            self.unmarkfact (factor, FACTORS);
        }
        factoring.quotients_first = std::ptr::null_mut ();
        factoring.quotients_last = std::ptr::null_mut ();
    }

    /*------------------------------------------------------------------------*/

    // Start the factorization on the given literal ('first_factor' in
    // legacy/src/factor.cpp).

    pub fn first_factor(&mut self, factoring: &mut Factoring, factor: i32) -> usize {
        assert! (factoring.quotients_first.is_null ());
        let quotient = self.new_quotient (factoring, factor);
        let occs = self.occs (factor).clone ();
        let mut ticks = 0;
        for &c in occs.iter () {
            unsafe { (*quotient).qlauses.push (c) };
            ticks += 1;
        }
        let res = unsafe { (*quotient).qlauses.len () };
        crate::LOG!("quotient[0] factor {} size {}", factor, res);
        self.stats.ticks_factor += ticks;
        res
    }

    /*------------------------------------------------------------------------*/

    // Reset the 'NOUNTED' fact of the given literals ('clear_nounted' in
    // legacy/src/factor.cpp).

    pub fn clear_nounted(&mut self, nounted: &mut Vec<i32>) {
        for &lit in nounted.iter () {
            assert! (self.getfact (lit, NOUNTED));
            self.unmarkfact (lit, NOUNTED);
        }
        nounted.clear ();
    }

    /*------------------------------------------------------------------------*/

    // Reset the 'swept' flag of the given clauses ('clear_flauses' in
    // legacy/src/factor.cpp).

    pub fn clear_flauses(&mut self, flauses: &mut Vec<*mut Clause>) {
        for &c in flauses.iter () {
            assert! (unsafe { (*c).swept });
            unsafe { (*c).swept = false };
        }
        flauses.clear ();
    }

    /*------------------------------------------------------------------------*/

    // Find the quotient which reduces the number of clauses the most
    // ('best_quotient' in legacy/src/factor.cpp).

    pub fn best_quotient(
        &mut self,
        factoring: &mut Factoring,
        best_reduction: &mut usize,
    ) -> *mut Quotient {
        let mut factors = 1;
        let mut best_reduction_value = 0;
        let mut best: *mut Quotient = std::ptr::null_mut ();
        let mut q = factoring.quotients_first;
        while !q.is_null () {
            let quotients = unsafe { (*q).qlauses.len () };
            let before_factorization = quotients * factors;
            let after_factorization = quotients + factors;
            if before_factorization == after_factorization {
                crate::LOG!(
                    "quotient[{}] factors {} clauses into {} thus no change",
                    unsafe { (*q).id },
                    factors - 1,
                    before_factorization,
                    after_factorization
                );
            } else if before_factorization < after_factorization {
                crate::LOG!(
                    "quotient[{}] factors {} clauses into {} thus {} more",
                    unsafe { (*q).id },
                    factors - 1,
                    before_factorization,
                    after_factorization,
                    after_factorization - before_factorization
                );
            } else {
                let delta = before_factorization - after_factorization;
                crate::LOG!(
                    "quotient[{}] factors {} clauses into {} thus {} less",
                    unsafe { (*q).id },
                    factors - 1,
                    before_factorization,
                    after_factorization,
                    delta
                );
                if best.is_null () || best_reduction_value < delta {
                    best_reduction_value = delta;
                    best = q;
                }
            }
            factors += 1;
            q = unsafe { (*q).next };
        }
        if best.is_null () {
            crate::LOG!("no decreasing quotient found");
            return best;
        }
        crate::LOG!(
            "best decreasing quotient[{}] with reduction {}",
            unsafe { (*best).id },
            best_reduction_value
        );
        *best_reduction = best_reduction_value;
        best
    }

    /*------------------------------------------------------------------------*/

    // Find the next literal to factor on ('next_factor' in
    // legacy/src/factor.cpp).

    pub fn next_factor(&mut self, factoring: &mut Factoring, next_count_ptr: *mut u32) -> i32 {
        let last_quotient = factoring.quotients_last;
        assert! (!last_quotient.is_null ());
        let last_clauses = unsafe { (*last_quotient).qlauses.clone () };
        let initial = factoring.initial;
        assert! (factoring.counted.is_empty ());
        assert! (factoring.flauses.is_empty ());
        let mut ticks =
            1 + self.cache_lines_of (last_clauses.len (), std::mem::size_of::<*mut Clause> ());
        for &c in last_clauses.iter () {
            assert! (!unsafe { (*c).swept });
            let mut min_lit = 0;
            let mut factors = 0;
            let mut min_size = 0;
            ticks += 1;
            for other in unsafe { (*c).literals.clone () } {
                if self.getfact (other, FACTORS) {
                    factors += 1;
                    if factors > 1 {
                        break;
                    }
                } else {
                    assert! (!self.getfact (other, QUOTIENT));
                    self.markfact (other, QUOTIENT);
                    let other_size = self.occs (other).len ();
                    if min_lit == 0 || other_size < min_size {
                        min_lit = other;
                        min_size = other_size;
                    }
                }
            }
            assert! (factors > 0);
            if factors == 1 {
                assert! (min_lit != 0);
                let c_size = unsafe { (*c).size };
                assert! (factoring.nounted.is_empty ());
                let occs_min_lit = self.occs (min_lit).clone ();
                ticks += 1
                    + self.cache_lines_of (occs_min_lit.len (), std::mem::size_of::<*mut Clause> ());
                'next_min_watch: for &d in occs_min_lit.iter () {
                    if c == d {
                        continue;
                    }
                    ticks += 1;
                    if unsafe { (*d).swept } {
                        continue;
                    }
                    if unsafe { (*d).size } != c_size {
                        continue;
                    }
                    let mut next = 0;
                    for other in unsafe { (*d).literals.clone () } {
                        if self.getfact (other, QUOTIENT) {
                            continue;
                        }
                        if self.getfact (other, FACTORS) {
                            continue 'next_min_watch;
                        }
                        if self.getfact (other, NOUNTED) {
                            continue 'next_min_watch;
                        }
                        if next != 0 {
                            continue 'next_min_watch;
                        }
                        next = other;
                    }
                    assert! (next != 0);
                    if next.abs () > initial.abs () {
                        continue;
                    }
                    if !self.active (next) {
                        continue;
                    }
                    assert! (!self.getfact (next, FACTORS));
                    assert! (!self.getfact (next, NOUNTED));
                    self.markfact (next, NOUNTED);
                    factoring.nounted.push (next);
                    unsafe { (*d).swept = true };
                    factoring.flauses.push (d);
                    let idx = self.vlit (next);
                    if factoring.count[idx] == 0 {
                        factoring.counted.push (next);
                    }
                    factoring.count[idx] += 1;
                }
                let mut nounted = std::mem::take (&mut factoring.nounted);
                self.clear_nounted (&mut nounted);
                factoring.nounted = nounted;
            }
            for other in unsafe { (*c).literals.clone () } {
                if self.getfact (other, QUOTIENT) {
                    self.unmarkfact (other, QUOTIENT);
                }
            }
            self.stats.ticks_factor += ticks;
            ticks = 0;
            if self.stats.ticks_factor > factoring.limit {
                break;
            }
        }
        let mut flauses = std::mem::take (&mut factoring.flauses);
        self.clear_flauses (&mut flauses);
        factoring.flauses = flauses;
        let mut next_count = 0;
        let mut next = 0;
        if self.stats.ticks_factor <= factoring.limit {
            let mut ties = 0;
            for &lit in factoring.counted.iter () {
                let lit_count = factoring.count[self.vlit (lit)];
                if lit_count < next_count {
                    continue;
                }
                if lit_count == next_count {
                    assert! (lit_count > 0);
                    ties += 1;
                } else {
                    assert! (lit_count > next_count);
                    next_count = lit_count;
                    next = lit;
                    ties = 1;
                }
            }
            if next_count < 2 {
                crate::LOG!("next factor count {} smaller than 2", next_count);
                next = 0;
            } else if ties > 1 {
                crate::LOG!(
                    "found {} tied next factor candidate literals with count {}",
                    ties,
                    next_count
                );
                let mut next_score = -1.0;
                for &lit in factoring.counted.iter () {
                    let lit_count = factoring.count[self.vlit (lit)];
                    if lit_count != next_count {
                        continue;
                    }
                    let lit_score = self.tied_next_factor_score (lit);
                    assert! (lit_score >= 0.0);
                    crate::LOG!("score {} of next factor candidate {}", lit_score, lit);
                    if lit_score <= next_score {
                        continue;
                    }
                    next_score = lit_score;
                    next = lit;
                }
                assert! (next_score >= 0.0);
                assert! (next != 0);
                crate::LOG!("best score {} of next factor {}", next_score, next);
            } else {
                assert! (ties == 1);
                crate::LOG!("single next factor {} with count {}", next, next_count);
            }
        }
        for &lit in factoring.counted.iter () {
            factoring.count[self.vlit (lit)] = 0;
        }
        factoring.counted.clear ();
        assert! (next == 0 || next_count > 1);
        unsafe { *next_count_ptr = next_count };
        next
    }

    /*------------------------------------------------------------------------*/

    // Factor on the next literal ('factorize_next' in legacy/src/factor.cpp).

    pub fn factorize_next(
        &mut self,
        factoring: &mut Factoring,
        next: i32,
        expected_next_count: u32,
    ) {
        let last_quotient = factoring.quotients_last;
        let next_quotient = self.new_quotient (factoring, next);
        assert! (!last_quotient.is_null ());
        let last_clauses = unsafe { (*last_quotient).qlauses.clone () };
        assert! (factoring.flauses.is_empty ());
        let mut ticks =
            1 + self.cache_lines_of (last_clauses.len (), std::mem::size_of::<*mut Clause> ());
        let mut i = 0;
        for &c in last_clauses.iter () {
            assert! (!unsafe { (*c).swept });
            let mut min_lit = 0;
            let mut factors = 0;
            let mut min_size = 0;
            ticks += 1;
            for other in unsafe { (*c).literals.clone () } {
                if self.getfact (other, FACTORS) {
                    factors += 1;
                    if factors > 1 {
                        break;
                    }
                } else {
                    assert! (!self.getfact (other, QUOTIENT));
                    self.markfact (other, QUOTIENT);
                    let other_size = self.occs (other).len ();
                    if min_lit == 0 || other_size < min_size {
                        min_lit = other;
                        min_size = other_size;
                    }
                }
            }
            assert! (factors > 0);
            if factors == 1 {
                assert! (min_lit != 0);
                let c_size = unsafe { (*c).size };
                let occs_min_lit = self.occs (min_lit).clone ();
                ticks += 1
                    + self.cache_lines_of (occs_min_lit.len (), std::mem::size_of::<*mut Clause> ());
                'next_min_watch: for &d in occs_min_lit.iter () {
                    if c == d {
                        continue;
                    }
                    ticks += 1;
                    if unsafe { (*d).swept } {
                        continue;
                    }
                    if unsafe { (*d).size } != c_size {
                        continue;
                    }
                    for other in unsafe { (*d).literals.clone () } {
                        if self.getfact (other, QUOTIENT) {
                            continue;
                        }
                        if other != next {
                            continue 'next_min_watch;
                        }
                    }
                    crate::LOG!(c, "matched");
                    crate::LOG!(d, "keeping");
                    unsafe {
                        (*next_quotient).qlauses.push (d);
                        (*next_quotient).matches.push (i);
                    }
                    factoring.flauses.push (d);
                    unsafe { (*d).swept = true };
                    break;
                }
            }
            for other in unsafe { (*c).literals.clone () } {
                if self.getfact (other, QUOTIENT) {
                    self.unmarkfact (other, QUOTIENT);
                }
            }
            i += 1;
        }
        let mut flauses = std::mem::take (&mut factoring.flauses);
        self.clear_flauses (&mut flauses);
        factoring.flauses = flauses;
        self.stats.ticks_factor += ticks;
        assert! ((expected_next_count as usize)
            <= unsafe { (*next_quotient).qlauses.len () });
    }

    /*------------------------------------------------------------------------*/

    // We only need to enlarge factoring.count as everything else is
    // initialized in internal ('resize_factoring' in legacy/src/factor.cpp).

    pub fn resize_factoring(&mut self, factoring: &mut Factoring, lit: i32) {
        assert! (lit > 0);
        let new_lit_size = 2 * (lit as usize + 1);
        crate::util::enlarge_zero (&mut factoring.count, new_lit_size);
    }

    /*------------------------------------------------------------------------*/

    // Remove the clauses of the previous quotient which did not match
    // ('flush_unmatched_clauses' in legacy/src/factor.cpp).

    pub fn flush_unmatched_clauses(&mut self, q: *mut Quotient) {
        unsafe {
            let prev = (*q).prev;
            assert! (!prev.is_null ());
            // The two quotients are distinct, so we can borrow them at the
            // same time.
            let quotient: &mut Quotient = &mut *q;
            let prev_quotient: &mut Quotient = &mut *prev;
            let n = quotient.qlauses.len ();
            assert_eq! (n, quotient.matches.len ());
            let prev_is_first = prev_quotient.id == 0;
            let mut i = 0;
            while i < quotient.matches.len () {
                let j = quotient.matches[i];
                quotient.matches[i] = i;
                assert! (i <= j);
                if !prev_is_first {
                    let matches = prev_quotient.matches[j];
                    prev_quotient.matches[i] = matches;
                }
                let c = prev_quotient.qlauses[j];
                prev_quotient.qlauses[i] = c;
                i += 1;
            }
            crate::LOG!(
                "flushing {} clauses of quotient[{}]",
                prev_quotient.qlauses.len () - n,
                prev_quotient.id
            );
            if !prev_is_first {
                prev_quotient.matches.resize (n, 0);
            }
            prev_quotient.qlauses.resize (n, std::ptr::null_mut ());
        }
    }

    /*------------------------------------------------------------------------*/

    // Special case when we have two quotients with negated factors.
    // In this case, factoring does not make sense, and instead we
    // can resolve the clauses of the two quotients.
    // This subsumes all clauses in all quotients
    // ('add_self_subsuming_factor' in legacy/src/factor.cpp).

    pub fn add_self_subsuming_factor(&mut self, q: *mut Quotient, p: *mut Quotient) {
        let (factor, not_factor) = unsafe { ((*q).factor, (*p).factor) };
        assert_eq! (-factor, not_factor);
        crate::LOG!("adding self subsuming factor because blocked clause is a tautology");
        let qclauses = unsafe { (*q).qlauses.clone () };
        let pclauses = unsafe { (*p).qlauses.clone () };
        for &c in qclauses.iter () {
            for lit in unsafe { (*c).literals.clone () } {
                if lit == factor {
                    continue;
                }
                self.clause.push (lit);
            }
            if self.lrat {
                for &d in pclauses.iter () {
                    let mut matched = true;
                    for lit in unsafe { (*d).literals.clone () } {
                        if lit == not_factor {
                            continue;
                        }
                        if !self.clause.contains (&lit) {
                            matched = false;
                            break;
                        }
                    }
                    if matched {
                        self.lrat_chain.push (unsafe { (*d).id });
                        break;
                    }
                }
                self.lrat_chain.push (unsafe { (*c).id });
                assert_eq! (self.lrat_chain.len (), 2);
            }
            if self.clause.len () > 1 {
                self.new_factor_clause (0);
            } else {
                let unit = self.clause[0];
                let tmp = self.val (unit);
                if tmp == 0 {
                    self.assign_unit (unit);
                } else if tmp < 0 {
                    if self.lrat {
                        let id = self.unit_id (-unit);
                        self.lrat_chain.push (id);
                        self.lrat_chain.reverse ();
                    }
                    self.learn_empty_clause ();
                    self.clause.clear ();
                    self.lrat_chain.clear ();
                    break;
                }
            }
            self.clause.clear ();
            self.lrat_chain.clear ();
        }
    }

    /*------------------------------------------------------------------------*/

    // Check whether the factorization would be self subsuming
    // ('self_subsuming_factor' in legacy/src/factor.cpp).

    pub fn self_subsuming_factor(&mut self, q: *mut Quotient) -> bool {
        let mut x: *mut Quotient = std::ptr::null_mut ();
        let mut y: *mut Quotient = std::ptr::null_mut ();
        let mut found = false;
        let mut p = q;
        while !p.is_null () {
            let factor = unsafe { (*p).factor };
            if self.flags (factor).seen {
                assert! (self.analyzed.contains (&-factor));
                found = true;
                x = p;
                let mut r = q;
                while !r.is_null () {
                    if unsafe { (*r).factor } == -factor {
                        y = r;
                        break;
                    }
                    r = unsafe { (*r).prev };
                }
                break;
            }
            self.analyzed.push (factor);
            self.flags_mut (factor).seen = true;
            p = unsafe { (*p).prev };
        }
        assert! (!found || (!x.is_null () && !y.is_null ()));
        self.clear_analyzed_literals ();
        if found {
            self.add_self_subsuming_factor (x, y);
            return true;
        }
        false
    }

    /*------------------------------------------------------------------------*/

    // This is a pure binary clauses containing fresh and one other literal
    // it is added for all applicable quotients ('add_factored_divider' in
    // legacy/src/factor.cpp).

    pub fn add_factored_divider(&mut self, q: *mut Quotient, fresh: i32) {
        let factor = unsafe { (*q).factor };
        crate::LOG!("factored {} divider {}", factor, fresh);
        self.clause.push (fresh);
        self.clause.push (factor);
        self.new_factor_clause (fresh);
        self.clause.clear ();
        if self.lrat {
            self.mini_chain.push (-self.clause_id);
        }
    }

    /*------------------------------------------------------------------------*/

    // This clause is blocked on fresh, i.e., it contains all literals from
    // the binaries above, but negated. This is only added to the proof, to
    // make checking easier ('blocked_clause' in legacy/src/factor.cpp).

    pub fn blocked_clause(&mut self, q: *mut Quotient, not_fresh: i32) {
        if self.proof == 0 {
            return;
        }
        self.clause_id += 1;
        let new_id = self.clause_id;
        unsafe { (*q).bid = new_id };
        assert! (self.clause.is_empty ());
        self.clause.push (not_fresh);
        let mut p = q;
        while !p.is_null () {
            self.clause.push (-unsafe { (*p).factor });
            p = unsafe { (*p).prev };
        }
        assert! (!self.lrat || !self.mini_chain.is_empty ());
        let proof = self.proof as *mut crate::proof::Proof;
        let witness = self.externalize (not_fresh);
        let clause = self.clause.clone ();
        let chain = self.mini_chain.clone ();
        unsafe {
            (*proof).add_derived_rat_clause_literals (new_id, true, witness, &clause, &chain);
        }
        self.mini_chain.clear ();
        self.clause.clear ();
    }

    /*------------------------------------------------------------------------*/

    // This is the other side of the factored clauses. To derive these,
    // one can resolved the blocked clause on all matching clauses of
    // one type ('add_factored_quotient' in legacy/src/factor.cpp).

    pub fn add_factored_quotient(&mut self, q: *mut Quotient, not_fresh: i32) {
        crate::LOG!("adding factored quotient[{}] clauses", unsafe { (*q).id });
        let factor = unsafe { (*q).factor };
        assert! (self.lrat_chain.is_empty ());
        let qlauses = unsafe { (*q).qlauses.clone () };
        for (idx, &c) in qlauses.iter ().enumerate () {
            assert! (self.clause.is_empty ());
            for other in unsafe { (*c).literals.clone () } {
                if other == factor {
                    continue;
                }
                self.clause.push (other);
            }
            if self.lrat {
                assert! (self.proof != 0);
                let bid = unsafe { (*q).bid };
                assert! (bid != 0);
                let mut idxtoo = idx;
                let mut p = q;
                while !p.is_null () {
                    let quotient: &Quotient = unsafe { &*p };
                    let clause = match quotient.qlauses.get (idxtoo) {
                        Some (&clause) => clause,
                        None => break,
                    };
                    self.lrat_chain.push (unsafe { (*clause).id });
                    if !quotient.prev.is_null () {
                        idxtoo = match quotient.matches.get (idx) {
                            Some (&matchidx) => matchidx,
                            None => idxtoo,
                        };
                    }
                    p = quotient.prev;
                }
                self.lrat_chain.push (bid);
            }
            self.clause.push (not_fresh);
            self.new_factor_clause (0);
            self.clause.clear ();
            self.lrat_chain.clear ();
        }
        if self.proof != 0 {
            self.clause.push (not_fresh);
            let mut p = q;
            while !p.is_null () {
                self.clause.push (-unsafe { (*p).factor });
                p = unsafe { (*p).prev };
            }
            let bid = unsafe { (*q).bid };
            let proof = self.proof as *mut crate::proof::Proof;
            let clause = self.clause.clone ();
            unsafe {
                (*proof).delete_clause (bid, true, &clause);
            }
            self.clause.clear ();
        }
    }

    /*------------------------------------------------------------------------*/

    // Remove deleted clauses once factored ('eagerly_remove_from_occurences'
    // in legacy/src/factor.cpp).

    pub fn eagerly_remove_from_occurences(&mut self, c: *mut Clause) {
        for lit in unsafe { (*c).literals.clone () } {
            let occ = self.occs (lit);
            crate::occs::remove_occs (occ, c);
        }
    }

    /*------------------------------------------------------------------------*/

    // Delete the factored clauses ('delete_unfactored' in
    // legacy/src/factor.cpp).

    pub fn delete_unfactored(&mut self, q: *mut Quotient) {
        crate::LOG!("deleting unfactored quotient[{}] clauses", unsafe { (*q).id });
        let qclauses = unsafe { (*q).qlauses.clone () };
        for &c in qclauses.iter () {
            self.eagerly_remove_from_occurences (c);
            self.mark_garbage (c);
            self.stats.factor_removed_lits += unsafe { (*c).size } as i64;
            if unsafe { (*c).redundant } {
                self.stats.factor_removed_red += 1;
            } else {
                self.stats.factor_removed_irr += 1;
            }
        }
    }

    /*------------------------------------------------------------------------*/

    // Update the priority queue for scheduling ('update_factored' in
    // legacy/src/factor.cpp).

    pub fn update_factored(&mut self, factoring: &mut Factoring, q: *mut Quotient) {
        let factor = unsafe { (*q).factor };
        self.update_factor_candidate (factoring, factor);
        self.update_factor_candidate (factoring, -factor);
        let qclauses = unsafe { (*q).qlauses.clone () };
        for &c in qclauses.iter () {
            crate::LOG!(c, "deleting unfactored");
            for lit in unsafe { (*c).literals.clone () } {
                if lit != factor {
                    self.update_factor_candidate (factoring, lit);
                }
            }
        }
    }

    /*------------------------------------------------------------------------*/

    // Apply the factorization ('apply_factoring' in legacy/src/factor.cpp).

    pub fn apply_factoring(&mut self, factoring: &mut Factoring, q: *mut Quotient) -> bool {
        // flush the unmatched clauses of all quotients but the first one
        let mut p = q;
        while !unsafe { (*p).prev }.is_null () {
            self.flush_unmatched_clauses (p);
            p = unsafe { (*p).prev };
        }
        if self.self_subsuming_factor (q) {
            let mut p = q;
            while !p.is_null () {
                self.delete_unfactored (p);
                p = unsafe { (*p).prev };
            }
            let mut p = q;
            while !p.is_null () {
                self.update_factored (factoring, p);
                p = unsafe { (*p).prev };
            }
            return true;
        }
        let fresh = self.get_new_extension_variable ();
        if fresh == 0 {
            return false;
        }
        self.stats.factored += 1;
        factoring.fresh.push (fresh);
        let mut p = q;
        while !p.is_null () {
            self.add_factored_divider (p, fresh);
            p = unsafe { (*p).prev };
        }
        let not_fresh = -fresh;
        self.blocked_clause (q, not_fresh);
        self.add_factored_quotient (q, not_fresh);
        let mut p = q;
        while !p.is_null () {
            self.delete_unfactored (p);
            p = unsafe { (*p).prev };
        }
        let mut p = q;
        while !p.is_null () {
            self.update_factored (factoring, p);
            p = unsafe { (*p).prev };
        }
        assert! (fresh > 0);
        self.resize_factoring (factoring, fresh);
        true
    }

    /*------------------------------------------------------------------------*/

    // Update the schedule of the literals which are candidates for
    // factorization ('update_factor_candidate' in legacy/src/factor.cpp).

    pub fn update_factor_candidate(&mut self, factoring: &mut Factoring, lit: i32) {
        let size = self.occs (lit).len ();
        let idx = self.vlit (lit) as u32;
        if factoring.schedule.contains (idx) {
            factoring.schedule.update (idx);
        } else if size > 1 {
            factoring.schedule.push_back (idx);
        }
    }

    /*------------------------------------------------------------------------*/

    // Schedule all literals which are candidates for factorization
    // ('schedule_factorization' in legacy/src/factor.cpp).

    pub fn schedule_factorization(&mut self, factoring: &mut Factoring) {
        for idx in 1..=self.max_var {
            if !self.active (idx) {
                continue;
            }
            let factor = self.flags (idx).factor;
            if factor & 1 != 0 {
                self.update_factor_candidate (factoring, idx);
            }
            if factor & 2 != 0 {
                self.update_factor_candidate (factoring, -idx);
            }
        }
        let size_cands = factoring.schedule.size ();
        crate::VERBOSE!(
            2,
            "scheduled {} factorization candidate literals {:.0}%",
            size_cands,
            crate::util::percent (size_cands as f64, self.max_var as f64)
        );
    }

    /*------------------------------------------------------------------------*/

    // Move the fresh extension variables to the end of the queue and fix
    // their bump scores ('adjust_scores_and_phases_of_fresh_variables' in
    // legacy/src/factor.cpp).

    pub fn adjust_scores_and_phases_of_fresh_variables(&mut self, factoring: &mut Factoring) {
        // Upstream replaced 'factorunbump' by the 'factorbumpqueue'
        // option (2 = do nothing, 0 = bury at the bottom as below,
        // 1 = bury by definition score, not ported here since the
        // fresh definitions are not kept as clusters).
        if self.opts.factorbumpqueue == 2 {
            factoring.fresh.clear ();
            return;
        }
        if factoring.fresh.is_empty () {
            return;
        }
        for &lit in factoring.fresh.iter () {
            crate::LOG!("dequeuing {}", lit);
            self.queue.dequeue (&mut self.links, lit);
        }
        for &lit in factoring.fresh.iter () {
            crate::LOG!("dequeuing {}", lit);
            self.queue.bury (&mut self.links, lit);
        }
        // fix the scores with negative numbers
        let mut lit = self.queue.first;
        self.queue.bumped = 0;
        while lit != 0 {
            self.queue.bumped += 1;
            self.btab[lit as usize] = self.queue.bumped;
            lit = self.links[lit as usize].next;
        }
        self.stats.vars_bumped = self.queue.bumped;
        self.update_queue_unassigned (self.queue.last);
        factoring.fresh.clear ();
    }

    /*------------------------------------------------------------------------*/

    // Run the factorization phase ('run_factorization' in
    // legacy/src/factor.cpp).

    pub fn run_factorization(&mut self, limit: i64) -> bool {
        let mut factoring = Factoring::new (self as *mut Internal, limit);
        self.schedule_factorization (&mut factoring);
        let mut done = false;
        let mut factored = 0;
        crate::VERBOSE!(
            3,
            "factorization limit of {} ticks",
            limit - self.stats.ticks_factor
        );
        while !self.unsat && !done && !factoring.schedule.empty () {
            let ufirst = factoring.schedule.pop_front ();
            crate::LOG!("next factor candidate {}", ufirst);
            let first = u2i (ufirst);
            let first_idx = self.vidx (first);
            if !self.active (first_idx) {
                continue;
            }
            if self.occs (first).is_empty () {
                factoring.schedule.clear ();
                break;
            }
            if self.stats.ticks_factor > limit {
                crate::VERBOSE!(2, "factorization ticks limit hit");
                break;
            }
            if self.terminated_asynchronously () {
                break;
            }
            let bit = if first < 0 { 2u8 } else { 1u8 };
            if self.flags (first_idx).factor & bit == 0 {
                continue;
            }
            self.flags_mut (first_idx).factor &= !bit;
            let first_count = self.first_factor (&mut factoring, first);
            if first_count > 1 {
                loop {
                    let mut next_count = 0;
                    let next = self.next_factor (&mut factoring, &mut next_count);
                    if next == 0 {
                        break;
                    }
                    assert! (next_count > 1);
                    if next_count < 2 {
                        break;
                    }
                    self.factorize_next (&mut factoring, next, next_count);
                }
                let mut reduction = 0;
                let q = self.best_quotient (&mut factoring, &mut reduction);
                if !q.is_null () {
                    if (reduction as i32) > factoring.bound {
                        if self.apply_factoring (&mut factoring, q) {
                            factored += 1;
                        } else {
                            done = true;
                        }
                    }
                }
            }
            self.release_quotients (&mut factoring);
        }
        // since we cannot remove elements from the heap we check whether the
        // first element in the heap has occurrences
        let mut completed = factoring.schedule.empty ();
        if !completed {
            let idx = factoring.schedule.front ();
            completed = self.occs (u2i (idx)).is_empty ();
        }
        self.adjust_scores_and_phases_of_fresh_variables (&mut factoring);
        // the destructor of 'Factoring' releases the remaining quotients
        self.release_quotients (&mut factoring);
        debug_assert! (factoring.counted.is_empty ());
        debug_assert! (factoring.nounted.is_empty ());
        debug_assert! (factoring.flauses.is_empty ());
        self.report ('f', if factored == 0 { 1 } else { 0 });
        completed
    }

    /*------------------------------------------------------------------------*/

    // Initialize the data structures for a newly created internal variable
    // ('Internal::init_vars' in legacy/src/internal.cpp).
    //
    // Note that the Rust port does not have a full 'enlarge'/'init_vars'
    // yet, so we only grow the tables which are used by the
    // factorization phase.

    fn init_new_var(&mut self, idx: i32) {
        let old_max_var = self.max_var - 1;
        let new_max_var = self.max_var;
        let new_vsize = {
            let mut vsize = if self.vsize > 0 {
                2 * self.vsize
            } else {
                1 + new_max_var as usize
            };
            while vsize <= new_max_var as usize {
                vsize *= 2;
            }
            vsize
        };
        let nvars = new_max_var as usize + 1;

        // the 'vals' array is shifted by the maximum variable index and thus
        // has to be reallocated separately
        {
            let mut new_vals_box = vec![0i8; 2 * new_vsize].into_boxed_slice ();
            let new_vals =
                unsafe { (Box::into_raw (new_vals_box) as *mut i8).add (new_vsize) };
            if !self.vals.is_null () {
                for src in 1..=old_max_var {
                    unsafe {
                        *new_vals.offset (-(src as isize)) = *self.vals.offset (-(src as isize));
                        *new_vals.offset (src as isize) = *self.vals.offset (src as isize);
                    }
                }
                if self.vsize > 0 {
                    unsafe {
                        let base = self.vals.sub (self.vsize);
                        let _ = Box::from_raw (std::slice::from_raw_parts_mut (
                            base,
                            2 * self.vsize,
                        ));
                    }
                }
            }
            self.vals = new_vals;
            self.vsize = new_vsize;
        }

        if self.vtab.len () < nvars {
            self.vtab.resize (nvars, Var::default ());
        }
        if self.ftab.len () < nvars {
            self.ftab.resize (nvars, Flags::default ());
        }
        if self.links.len () < nvars {
            self.links.resize (nvars, Link::default ());
        }
        if self.btab.len () < nvars {
            self.btab.resize (nvars, 0);
        }
        if self.gtab.len () < nvars {
            self.gtab.resize (nvars, 0);
        }
        if self.stab.len () < nvars {
            self.stab.resize (nvars, 0.0);
        }
        if self.marks.len () < nvars {
            self.marks.resize (nvars, 0);
        }
        if self.parents.len () < nvars {
            self.parents.resize (nvars, 0);
        }
        if self.ptab.len () < 2 * nvars {
            self.ptab.resize (2 * nvars, -1);
        }
        if self.ntab.len () < 2 * nvars {
            self.ntab.resize (2 * nvars, 0);
        }
        if self.lrat || self.frat {
            if self.unit_clauses_idx.len () < 2 * nvars {
                self.unit_clauses_idx.resize (2 * nvars, 0);
            }
        }

        // initialize the queue and the scores for the new variable
        self.stats.vars_bumped += 1;
        self.btab[idx as usize] = self.stats.vars_bumped;
        self.queue.enqueue (&mut self.links, idx);
        self.update_queue_unassigned (self.queue.last);
        self.scores.push_back (idx as u32);

        self.stats.vars += 1;
        self.stats.vars_unused += 1;
        self.stats.vars_inactive += 1;

        // and mark it as active (as 'External::internalize' does)
        {
            let f = self.flags_mut (idx);
            if f.status == Flags::UNUSED {
                f.status = Flags::ACTIVE;
            }
        }
        self.stats.vars_inactive -= 1;
        self.stats.vars_unused -= 1;
        self.stats.vars_active += 1;
    }

    /*------------------------------------------------------------------------*/

    // Create a new extension variable ('get_new_extension_variable' in
    // legacy/src/factor.cpp).

    pub fn get_new_extension_variable(&mut self) -> i32 {
        let current_max_external = self.ext_max_var;
        let new_external = current_max_external + 1;
        self.ext_max_var = new_external;
        let new_internal = self.internalize (new_external);
        // one sideeffect of internalize is enlarging the internal datastructures
        // which can initialize the watches (wtab)
        self.init_new_var (new_internal);
        if self.watching () {
            self.reset_watches ();
        }
        // it does not enlarge otab, however, so we do this manually
        self.init_occs ();
        assert! (self.vlit (new_internal) != 0);
        new_internal
    }

    /*------------------------------------------------------------------------*/

    // The effort limit of the factorization phase.  This is the Rust
    // counterpart of the 'SET_EFFORT_LIMIT (limit, factor, stats.factorings)'
    // macro in legacy/src/limit.hpp.  It returns 'None' if the phase has
    // to be delayed.

    fn factor_effort_limit(&mut self) -> Option<i64> {
        let old_limit = self.stats.ticks_factor;
        let ticks = self.stats.ticks_search_unstable + self.stats.ticks_search_stable;
        let last = self.last.factor.ticks;
        let mut reference = ticks - last;
        if reference == 0 || self.stats.conflicts == 0 {
            reference = self.opts.preprocessinit as i64;
        }
        let effort = (self.opts.factoreffort as f64) * 1e-3;
        let delta = (effort * reference as f64) as i64;
        let thresh = (self.opts.factorthresh as i64) * (self.clauses.len () as i64);
        // the threshold is only checked once the phase has been run before
        if self.stats.factorings != 0 && delta < thresh {
            crate::VERBOSE!(
                2,
                "delaying factor with ticklimit {} and threshold {}",
                delta,
                thresh
            );
            return None;
        }
        self.last.factor.ticks = ticks;
        Some (old_limit + delta)
    }

    /*------------------------------------------------------------------------*/

    // The driver of the factorization phase ('factor' in
    // legacy/src/factor.cpp).

    pub fn factor(&mut self) -> bool {
        if self.unsat {
            return false;
        }
        if self.terminated_asynchronously () {
            return false;
        }
        if self.opts.factor == 0 {
            return false;
        }
        let v_active = self.stats.vars_active as i32;
        if v_active == 0 {
            return false;
        }
        let log_active = (v_active as f64).log10 () as usize;
        let eliminations = self.stats.eliminations as usize;
        let delay = self.opts.factordelay as usize;
        let delay_limit = eliminations + delay;
        if log_active > delay_limit {
            crate::VERBOSE!(
                3,
                "factorization delayed as {} = log10 ({}) > eliminations + delay = {} + {} = {}",
                log_active,
                v_active,
                eliminations,
                delay,
                delay_limit
            );
            return false;
        }
        // The following assertion fails if there are *only* user propagator
        // clauses (which are redundant).
        if self.last.factor.marked >= self.stats.mark_factor {
            crate::VERBOSE!(
                3,
                "factorization skipped as no literals have been marked to be added ({} < {})",
                self.last.factor.marked,
                self.stats.mark_factor
            );
            return false;
        }
        assert_eq! (self.level, 0);
        let mut limit = match self.factor_effort_limit () {
            Some (limit) => limit,
            None => return false,
        };
        if self.stats.factorings == 0 {
            limit += (self.opts.factoriniticks as f64 * 1e6) as i64;
        }
        self.mark_duplicated_binary_clauses_as_garbage ();
        // START_SIMPLIFIER (factor, FACTOR): profiling is not ported yet.
        self.stats.factorings += 1;

        let before_variables = self.stats.variables_extension + self.stats.variables_original;
        let before_ticks = self.stats.ticks_factor;
        let before_clauses = self.stats.clauses_now_irr;

        self.factor_mode ();
        let completed = self.run_factorization (limit);
        self.reset_factor_mode ();

        self.propagated = 0;
        if !self.unsat && !self.propagate () {
            self.learn_empty_clause ();
        }

        let after_variables = self.stats.variables_extension + self.stats.variables_original;
        let after_clauses = self.stats.clauses_now_irr;
        let after_ticks = self.stats.ticks_factor;
        let delta_variables = after_variables - before_variables;
        let delta_clauses = before_clauses - after_clauses;
        let delta_ticks = after_ticks - before_ticks;
        self.stats.ticks += delta_ticks;
        crate::VERBOSE!(2, "used {} million factorization ticks", delta_ticks as f64 * 1e-6);
        crate::PHASE!(
            "factorization",
            self.stats.factorings,
            "introduced {} extension variables {:.0}%",
            delta_variables,
            crate::util::percent (delta_variables as f64, before_variables as f64)
        );
        crate::PHASE!(
            "factorization",
            self.stats.factorings,
            "removed {} irredundant clauses {:.0}%",
            delta_clauses,
            crate::util::percent (delta_clauses as f64, before_clauses as f64)
        );

        if completed {
            self.last.factor.marked = self.stats.mark_factor;
        }
        // STOP_SIMPLIFIER (factor, FACTOR): profiling is not ported yet.
        true
    }
}
