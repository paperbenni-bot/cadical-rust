// Ported from legacy/src/ternary.cpp

use crate::clause::Clause;
use crate::internal::Internal;

/// State of one hyper ternary resolution phase.
///
/// The C++ implementation does not have an equivalent helper class.  There
/// the state of the phase is kept in the global 'clause' vector and in the
/// local variables of 'Internal::ternary', while the two counters 'steps'
/// and 'htrs' are passed around by reference.  This structure bundles the
/// counters which are shared between the individual procedures of a phase.
#[derive(Clone, Copy, Default)]
pub struct Ternary {
    /// Number of steps (approximating propagation steps) still available.
    pub steps: i64,
    /// Number of hyper ternary resolvents which may still be added.
    pub htrs: i64,
    /// Whether a binary resolvent (subsuming both antecedents) was derived.
    pub resolved_binary_clause: bool,
    /// Whether there are still variables which have to be tried again.
    pub completed: bool,
}

impl Ternary {
    pub fn new(steps: i64, htrs: i64) -> Self {
        Ternary {
            steps,
            htrs,
            resolved_binary_clause: false,
            completed: false,
        }
    }
}

impl Internal {
    /*------------------------------------------------------------------------*/

    // Check whether a binary clause consisting of the permutation of the
    // given literals already exists.

    pub fn ternary_find_binary_clause(&mut self, a: i32, b: i32) -> bool {
        assert!(self.occurring());
        assert!(self.active(a));
        assert!(self.active(b));
        let s = self.occs(a).len();
        let t = self.occs(b).len();
        let lit = if s < t { a } else { b };
        if self.opts.ternaryocclim < self.occs(lit).len() as i32 {
            return true;
        }
        for &c in self.occs(lit).clone().iter() {
            if unsafe { (*c).size } != 2 {
                continue;
            }
            let lits = unsafe { (*c).lits().to_vec() };
            if lits[0] == a && lits[1] == b {
                return true;
            }
            if lits[0] == b && lits[1] == a {
                return true;
            }
        }
        false
    }

    /*------------------------------------------------------------------------*/

    // Check whether a ternary clause consisting of the permutation of the
    // given literals already exists or is subsumed by an existing binary
    // clause.

    pub fn ternary_find_ternary_clause(&mut self, a: i32, b: i32, c: i32) -> bool {
        assert!(self.occurring());
        assert!(self.active(a));
        assert!(self.active(b));
        assert!(self.active(c));
        let r = self.occs(a).len();
        let s = self.occs(b).len();
        let t = self.occs(c).len();
        let lit = if r < s {
            if t < r {
                c
            } else {
                a
            }
        } else if t < s {
            c
        } else {
            b
        };
        if self.opts.ternaryocclim < self.occs(lit).len() as i32 {
            return true;
        }
        for &d in self.occs(lit).clone().iter() {
            let lits = unsafe { (*d).lits().to_vec() };
            if unsafe { (*d).size } == 2 {
                if lits[0] == a && lits[1] == b {
                    return true;
                }
                if lits[0] == b && lits[1] == a {
                    return true;
                }
                if lits[0] == a && lits[1] == c {
                    return true;
                }
                if lits[0] == c && lits[1] == a {
                    return true;
                }
                if lits[0] == b && lits[1] == c {
                    return true;
                }
                if lits[0] == c && lits[1] == b {
                    return true;
                }
            } else {
                assert!(unsafe { (*d).size } == 3);
                if lits[0] == a && lits[1] == b && lits[2] == c {
                    return true;
                }
                if lits[0] == a && lits[1] == c && lits[2] == b {
                    return true;
                }
                if lits[0] == b && lits[1] == a && lits[2] == c {
                    return true;
                }
                if lits[0] == b && lits[1] == c && lits[2] == a {
                    return true;
                }
                if lits[0] == c && lits[1] == a && lits[2] == b {
                    return true;
                }
                if lits[0] == c && lits[1] == b && lits[2] == a {
                    return true;
                }
            }
        }
        false
    }

    /*------------------------------------------------------------------------*/

    // Try to resolve the two ternary clauses on the given pivot (assumed to
    // occur positively in the first clause, negatively in the second).  If
    // the resolvent has four literals, is tautological, already exists or in
    // the case of a ternary resolvent is subsumed by an existing binary
    // clause then 'false' is returned.  The global 'clause' contains the
    // resolvent and needs to be cleared in any case.

    pub fn hyper_ternary_resolve(&mut self, c: *mut Clause, pivot: i32, d: *mut Clause) -> bool {
        crate::LOG!("hyper binary resolving on pivot {}", pivot);
        crate::LOG!(c, "1st antecedent");
        crate::LOG!(d, "2nd antecedent");
        self.stats.ternary_resolutions += 1;
        assert!(unsafe { (*c).size } == 3);
        assert!(unsafe { (*d).size } == 3);
        assert!(self.clause.is_empty());
        for lit in unsafe { (*c).lits().to_vec() } {
            if lit != pivot {
                self.clause.push(lit);
            }
        }
        for lit in unsafe { (*d).lits().to_vec() } {
            if lit == -pivot {
                continue;
            }
            let first = self.clause[0];
            if lit == first {
                continue;
            }
            if lit == -first {
                return false;
            }
            let second = self.clause[1];
            if lit == second {
                continue;
            }
            if lit == -second {
                return false;
            }
            self.clause.push(lit);
        }
        let size = self.clause.len();
        if size > 3 {
            return false;
        }
        if size == 2 {
            let (l0, l1) = (self.clause[0], self.clause[1]);
            if self.ternary_find_binary_clause(l0, l1) {
                return false;
            }
        }
        if size == 3 {
            let (l0, l1, l2) = (self.clause[0], self.clause[1], self.clause[2]);
            if self.ternary_find_ternary_clause(l0, l1, l2) {
                return false;
            }
        }
        true
    }

    /*------------------------------------------------------------------------*/

    // Add a hyper ternary resolved clause during 'ternary'.  This is the
    // Rust counterpart of 'Internal::new_hyper_ternary_resolved_clause' in
    // legacy/src/clause.cpp, which is kept here to avoid touching the
    // 'clause' module.

    fn new_ternary_resolved_clause(&mut self, red: bool) -> *mut Clause {
        let size = self.clause.len() as i32;
        let res = self.new_clause(red, size);
        if self.proof != 0 {
            let proof = self.proof as *mut crate::proof::Proof;
            let chain = self.lrat_chain.clone();
            unsafe { (*proof).add_derived_clause_clause(res, &chain) };
        }
        assert!(!self.watching());
        res
    }

    /*------------------------------------------------------------------------*/

    // Produce all ternary resolvents on literal 'pivot' and increment the
    // 'steps' counter by the number of clauses containing 'pivot' which are
    // used during this process.  The reason for choosing this metric to
    // measure the effort spent in 'ternary' is that it should be similar to
    // one propagation step during search.

    pub fn ternary_lit(&mut self, pivot: i32, steps: &mut i64, htrs: &mut i64) {
        let mut state = Ternary::new(*steps, *htrs);
        self.ternary_lit_state(pivot, &mut state);
        *steps = state.steps;
        *htrs = state.htrs;
    }

    fn ternary_lit_state(&mut self, pivot: i32, state: &mut Ternary) {
        crate::LOG!("starting hyper ternary resolutions on pivot {}", pivot);
        let pivot_occs = self.occs(pivot).len();
        state.steps -= 1 + self.cache_lines_of(pivot_occs, std::mem::size_of::<*mut Clause>());
        for &c in self.occs(pivot).clone().iter() {
            if state.steps < 0 {
                break;
            }
            if state.htrs < 0 {
                break;
            }
            if unsafe { (*c).garbage() } {
                continue;
            }
            if unsafe { (*c).size } != 3 {
                assert!(unsafe { (*c).size } == 2);
                continue;
            }
            state.steps -= 1;
            if state.steps < 0 {
                break;
            }
            let mut assigned = false;
            for lit in unsafe { (*c).lits().to_vec() } {
                if self.val(lit) != 0 {
                    assigned = true;
                    break;
                }
            }
            if assigned {
                continue;
            }
            let neg_occs = self.occs(-pivot).len();
            state.steps -= 1 + self.cache_lines_of(neg_occs, std::mem::size_of::<*mut Clause>());
            for &d in self.occs(-pivot).clone().iter() {
                if state.htrs < 0 {
                    break;
                }
                state.steps -= 1;
                if state.steps < 0 {
                    break;
                }
                if unsafe { (*d).garbage() } {
                    continue;
                }
                if unsafe { (*d).size } != 3 {
                    assert!(unsafe { (*d).size } == 2);
                    continue;
                }
                for lit in unsafe { (*d).lits().to_vec() } {
                    if self.val(lit) != 0 {
                        assigned = true;
                        break;
                    }
                }
                if assigned {
                    continue;
                }
                assert!(self.clause.is_empty());
                state.htrs -= 1;
                if self.hyper_ternary_resolve(c, pivot, d) {
                    let size = self.clause.len();
                    let red = size == 3
                        || (unsafe { (*c).redundant() } && unsafe { (*d).redundant() });
                    if self.lrat {
                        assert!(self.lrat_chain.is_empty());
                        self.lrat_chain.push(unsafe { (*c).id });
                        self.lrat_chain.push(unsafe { (*d).id });
                    }
                    let r = self.new_ternary_resolved_clause(red);
                    if red {
                        unsafe { (*r).set_hyper(true) };
                    }
                    self.lrat_chain.clear();
                    self.clause.clear();
                    crate::LOG!(r, "hyper ternary resolved");
                    self.stats.ternary_htrs += 1;
                    for lit in unsafe { (*r).lits().to_vec() } {
                        self.occs(lit).push(r);
                    }
                    if size == 2 {
                        crate::LOG!("hyper ternary resolvent subsumes both antecedents");
                        self.mark_garbage(c);
                        self.mark_garbage(d);
                        self.stats.ternary_htrs_binary += 1;
                        break;
                    } else {
                        assert!(unsafe { (*r).size } == 3);
                        self.stats.ternary_htrs_ternary += 1;
                    }
                } else {
                    crate::LOG!(
                        self.clause.as_slice(),
                        "ignoring size {} resolvent",
                        self.clause.len()
                    );
                    self.clause.clear();
                }
            }
        }
    }

    /*------------------------------------------------------------------------*/

    // Same as 'ternary_lit' but pick the phase of the variable based on the
    // number of positive and negative occurrence.

    pub fn ternary_idx(&mut self, idx: i32, steps: &mut i64, htrs: &mut i64) {
        let mut state = Ternary::new(*steps, *htrs);
        self.ternary_idx_state(idx, &mut state);
        *steps = state.steps;
        *htrs = state.htrs;
    }

    fn ternary_idx_state(&mut self, idx: i32, state: &mut Ternary) {
        assert!(0 < idx);
        assert!(idx <= self.max_var);
        state.steps -= 3;
        if !self.active(idx) {
            return;
        }
        if !self.flags(idx).ternary {
            return;
        }
        let pos = self.occs(idx).len() as i32;
        let neg = self.occs(-idx).len() as i32;
        if pos <= self.opts.ternaryocclim && neg <= self.opts.ternaryocclim {
            crate::LOG!(
                "index {} has {} positive and {} negative occurrences",
                idx,
                pos,
                neg
            );
            let pivot = if neg < pos { -idx } else { idx };
            self.ternary_lit_state(pivot, state);
        }
        self.flags_mut(idx).ternary = false;
    }

    /*------------------------------------------------------------------------*/

    // One round of ternary resolution over all variables.  As in 'block' and
    // 'elim' we maintain a persistent global flag 'ternary' for each variable,
    // which records, whether a ternary clause containing it was added.  Then we
    // can focus on those variables for which we have not tried ternary
    // resolution before and nothing changed for them since then.  This works
    // across multiple calls to 'ternary' as well as 'ternary_round' since this
    // 'ternary' variable flag is updated during adding (ternary) resolvents.
    // This function goes over each variable just once.

    pub fn ternary_round(&mut self, steps_limit: &mut i64, htrs_limit: &mut i64) -> bool {
        let mut state = Ternary::new(*steps_limit, *htrs_limit);
        self.ternary_round_state(&mut state);
        *steps_limit = state.steps;
        *htrs_limit = state.htrs;
        state.completed
    }

    fn ternary_round_state(&mut self, state: &mut Ternary) {
        assert!(!self.unsat);

        let mut bincon = 0i64;
        let mut terncon = 0i64;

        self.init_occs();

        state.steps -=
            1 + self.cache_lines_of(self.clauses.len(), std::mem::size_of::<*mut Clause>());
        for &c in self.clauses.clone().iter() {
            state.steps -= 1;
            if unsafe { (*c).garbage() } {
                continue;
            }
            if unsafe { (*c).size } > 3 {
                continue;
            }
            if self.terminated_asynchronously() {
                break;
            }
            let mut assigned = false;
            let mut marked = false;
            for lit in unsafe { (*c).lits().to_vec() } {
                if self.val(lit) != 0 {
                    assigned = true;
                    break;
                }
                if self.flags(lit).ternary {
                    marked = true;
                }
            }
            if assigned {
                continue;
            }
            if unsafe { (*c).size } == 2 {
                bincon += 1;
            } else {
                assert!(unsafe { (*c).size } == 3);
                if !marked {
                    continue;
                }
                terncon += 1;
            }

            for lit in unsafe { (*c).lits().to_vec() } {
                self.occs(lit).push(c);
            }
        }

        crate::PHASE!(
            "ternary",
            self.stats.ternary,
            "connected {} ternary {:.0}% and {} binary clauses {:.0}%",
            terncon,
            crate::util::percent(terncon as f64, self.clauses.len() as f64),
            bincon,
            crate::util::percent(bincon as f64, self.clauses.len() as f64)
        );
        let _ = (bincon, terncon);

        // Try ternary resolution on all variables once.
        //
        for idx in 1..=self.max_var {
            if self.terminated_asynchronously() {
                break;
            }
            if state.steps < 0 {
                break;
            }
            if state.htrs < 0 {
                break;
            }
            self.ternary_idx_state(idx, state);
        }

        // Gather some statistics for the verbose messages below and also
        // determine whether new variables have been marked and it would make
        // sense to run another round of ternary resolution over those variables.
        //
        let mut remain = 0;
        for idx in 1..=self.max_var {
            if !self.active(idx) {
                continue;
            }
            if !self.flags(idx).ternary {
                continue;
            }
            remain += 1;
        }
        if remain != 0 {
            crate::PHASE!(
                "ternary",
                self.stats.ternary,
                "{} variables remain {:.0}%",
                remain,
                crate::util::percent(remain as f64, self.max_var as f64)
            );
        } else {
            crate::PHASE!(
                "ternary",
                self.stats.ternary,
                "completed hyper ternary resolution"
            );
        }

        self.reset_occs();
        assert!(!self.unsat);

        // Are there variables that should be tried again?
        //
        state.completed = remain != 0;
    }

    /*------------------------------------------------------------------------*/

    // Compute the effort limit of the ternary phase.  This is the Rust
    // counterpart of the 'SET_EFFORT_LIMIT (limit, ternary, true)' macro
    // in legacy/src/limit.hpp.  It returns 'None' if the phase has to be
    // delayed, which corresponds to the 'return false' inside the macro.

    fn ternary_effort_limit(&mut self) -> Option<i64> {
        let old_limit = self.stats.ticks_ternary;
        let ticks = self.stats.ticks_search_unstable + self.stats.ticks_search_stable;
        let last = self.last.ternary.ticks;
        let mut reference = ticks - last;
        if reference == 0 || self.stats.conflicts == 0 {
            reference = self.opts.preprocessinit as i64;
        }
        let effort = (self.opts.ternaryeffort as f64) * 1e-3;
        let delta = (effort * reference as f64) as i64;
        let thresh = (self.opts.ternarythresh as i64) * (self.clauses.len() as i64);
        if delta < thresh {
            crate::VERBOSE!(
                2,
                "delaying ternary with ticklimit {} and threshold {}",
                delta,
                thresh
            );
            return None;
        }
        self.last.ternary.ticks = ticks;
        Some(old_limit + delta)
    }

    /*------------------------------------------------------------------------*/

    pub fn ternary(&mut self) -> bool {
        if self.opts.ternary == 0 {
            return false;
        }
        if self.unsat {
            return false;
        }
        if self.terminated_asynchronously() {
            return false;
        }

        // No new ternary clauses added since last time?
        //
        if self.last.ternary.marked == self.stats.mark_ternary {
            return false;
        }

        // SET_EFFORT_LIMIT (limit, ternary, true);
        //
        let limit = match self.ternary_effort_limit() {
            Some(limit) => limit,
            None => return false,
        };

        // START_SIMPLIFIER (ternary, TERNARY): time profiling is not
        // ported yet.
        self.stats.ternary += 1;

        assert_eq!(self.level, 0);

        assert!(!self.unsat);
        if self.watching() {
            self.reset_watches();
        }

        // The number of clauses derived through ternary resolution can grow
        // substantially, particularly for random formulas.  Thus we limit the
        // number of added clauses too (actually the number of 'htrs').
        //
        let mut htrs_limit = self.stats.clauses_now_red + self.stats.clauses_now_irr;
        htrs_limit *= self.opts.ternarymaxadd as i64;
        htrs_limit /= 100;

        // approximation of ternary ticks.
        // TODO: count with ternary.ticks directly.
        // Upstream (legacy/src/ternary.cpp:395-398): 'steps_limit =
        // limit - stats.ticks_ternary' (non-negative), then
        // 'stats.ticks_ternary = limit; stats.ticks += steps_limit;'.
        // (The inverted subtraction previously made steps_limit
        // negative, so ternary_round was never entered.)
        let mut steps_limit = limit - self.stats.ticks_ternary;
        debug_assert!(steps_limit >= 0);
        self.stats.ticks_ternary = limit;
        self.stats.ticks += steps_limit;

        // With 'stats.ternary' we actually count the number of calls to
        // 'ternary_round' and not the number of calls to 'ternary'. But before
        // the first round we want to show the limit on the number of steps and
        // thus we increase counter for the first round here and skip increasing
        // it in the loop below.
        //
        crate::PHASE!(
            "ternary",
            self.stats.ternary,
            "will run a maximum of {} rounds limited to {} steps and {} clauses",
            self.opts.ternaryrounds,
            steps_limit,
            htrs_limit
        );

        let mut resolved_binary_clause = false;
        let mut completed = false;

        let mut round = 0;
        while !self.terminated_asynchronously() && round < self.opts.ternaryrounds {
            if htrs_limit < 0 {
                break;
            }
            if steps_limit < 0 {
                break;
            }
            if round != 0 {
                self.stats.ternary += 1;
            }
            let old_htrs2 = self.stats.ternary_htrs_binary;
            let old_htrs3 = self.stats.ternary_htrs_ternary;
            completed = self.ternary_round(&mut steps_limit, &mut htrs_limit);
            let delta_htrs2 = self.stats.ternary_htrs_binary - old_htrs2;
            let delta_htrs3 = self.stats.ternary_htrs_ternary - old_htrs3;
            crate::PHASE!(
                "ternary",
                self.stats.ternary,
                "derived {} ternary and {} binary resolvents",
                delta_htrs3,
                delta_htrs2
            );
            let verbose = if self.opts.reportall == 0 && (delta_htrs2 + delta_htrs2) == 0 {
                1
            } else {
                0
            };
            self.report('3', verbose);
            if delta_htrs2 != 0 {
                resolved_binary_clause = true;
            }
            if delta_htrs3 == 0 {
                break;
            }
            round += 1;
        }

        debug_assert!(!self.occurring());
        assert!(!self.unsat);
        self.init_watches();
        self.connect_watches(false);
        if !self.propagate() {
            crate::LOG!("propagation after connecting watches results in inconsistency");
            self.learn_empty_clause();
        }

        if completed {
            self.last.ternary.marked = self.stats.mark_ternary;
        }

        // STOP_SIMPLIFIER (ternary, TERNARY): time profiling is not ported
        // yet.

        resolved_binary_clause
    }
}
