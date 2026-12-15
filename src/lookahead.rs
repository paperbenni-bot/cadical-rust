// Ported from legacy/src/lookahead.cpp
//
// Lookahead probing / cube generation.  This is a variant of the failed
// literal probing in 'probe.rs' ('probe.cpp'): there is no limit on the
// number of propagations (termination is only via 'terminating_asked')
// and only one round is run, returning the literal whose probing
// propagated the most (the "lookahead literal") instead of just learning
// failed literals.  'generate_cubes' repeatedly splits cubes with that
// literal (or, when termination is asked, with the cheap occurrence
// based 'lookahead_locc' heuristic).
//
// Deviations from the C++ version, following the other ported modules:
//  * 'MSG'/'PHASE'/'LOG' are no-ops in this port (see 'message.rs' /
//    'logging.rs'); the calls are kept for parity with the C++ source.
//  * 'terminating_asked' delegates to 'terminated_asynchronously'
//    ('internal.rs'): the connected external 'Terminator' callback of
//    the C++ version is not ported ('Internal::external' is an opaque
//    'usize'), and the delegated check additionally decrements / caches
//    the internal forced-termination counter 'lim.terminate.forced',
//    which the C++ 'terminating_asked' does not touch.
//  * 'active()' (no argument) is 'stats.active'; 'stats.vars_all_fixed'
//    is 'stats.all.fixed' and 'stats.failed_literals' is 'stats.failed',
//    as in 'probe.rs'.
//  * 'propfixed' accessors over 'ptab' are private copies in this file
//    ('lookahead_propfixed_of' / 'lookahead_set_propfixed'), named to
//    avoid colliding with the private copies in 'probe.rs'.
//  * Upstream bugs fixed (noted at the relevant places):
//    - 'most_occurring_literal' returns 'INT_MIN' on 'unsat' without
//      'reset_noccs()', leaking the 'noccs' table (the Rust
//      'init_noccs' asserts the table is empty); we reset before
//      returning.
//    - 'generate_cubes' assigns 'propagate()' (true = no conflict) to
//      'trivial_unsat' and then skips the cube, which inverts the intent;
//      we use '!propagate()'.
//    - 'non_tautological_cube' never checks the last cube element for
//      '0', so '[0]' slips through; we also reject a trailing '0'.
//  * 'lookahead_locc' skips a '0' entry of the occurrence list (the
//    '0' variable produced by 'lookahead_populate_locc'), since the
//    Rust 'active(0)' accessor asserts on a zero literal.
//  * In 'generate_cubes', 'restore_clauses' is only called when its
//    Rust precondition ('restoreall == 2' or a non-empty 'tainted'
//    table) holds, and a derived 'unsat' breaks out of the depth loop
//    so that the final 'status == 20' return is reachable (the C++
//    code only breaks the inner loop and then asserts '!unsat' on the
//    next depth iteration).

use crate::internal::{Internal, Mode};
use std::cmp::Ordering;

/// The 'literal_occ' struct of 'lookahead.cpp': a variable index together
/// with its occurrence count, ordered by decreasing count and, for equal
/// counts, by increasing variable index (the C++ 'operator<').
#[derive(Clone, Copy, Debug, Default)]
pub struct LiteralOcc {
    pub lit: i32,
    pub count: i64,
}

impl LiteralOcc {
    pub fn new(lit: i32) -> Self {
        LiteralOcc { lit, count: 0 }
    }

    /// The C++ prefix 'operator++'.
    pub fn inc(&mut self) {
        self.count += 1;
    }

    /// The C++ 'operator<': 'count' descending, then 'lit' ascending.
    pub fn less_than(&self, other: &LiteralOcc) -> bool {
        self.count > other.count || (self.count == other.count && self.lit < other.lit)
    }

    pub fn cmp_lookahead(&self, other: &LiteralOcc) -> Ordering {
        if self.less_than(other) {
            Ordering::Less
        } else if other.less_than(self) {
            Ordering::Greater
        } else {
            Ordering::Equal
        }
    }
}

/// The 'probe_negated_noccs_rank' functor of 'lookahead.cpp' (also used in
/// 'probe.cpp', see 'probe.rs'): rank a scheduled probe literal by the
/// (binary-clause) occurrence count of its negation.  As in C++ it holds
/// a raw 'Internal' pointer, which also allows the rank of the 'probes'
/// vector to be computed while that vector (a field of the same
/// 'Internal') is being sorted.
#[derive(Clone, Copy)]
pub struct ProbeNegatedNoccsRank {
    pub internal: *const Internal,
}

impl ProbeNegatedNoccsRank {
    pub fn new(internal: &Internal) -> Self {
        ProbeNegatedNoccsRank {
            internal: internal as *const Internal,
        }
    }

    /// ('operator()' in C++; the C++ 'Type' is 'size_t'.)
    pub fn rank(&self, a: i32) -> u64 {
        unsafe { (*self.internal).noccs_of(-a) as u64 }
    }
}

pub struct CubesWithStatus {
    pub status: i32,
    pub cubes: Vec<Vec<i32>>,
}

impl CubesWithStatus {
    pub fn new() -> Self {
        CubesWithStatus {
            status: 0,
            cubes: Vec::new(),
        }
    }
}

impl Internal {
    /*--------------------------------------------------------------------*/

    // Private copies of the 'propfixed' accessor over 'ptab' (inlined in
    // 'internal.hpp' in C++).  'probe.rs' provides its own private copies
    // ('propfixed_of' / 'set_propfixed'); these are named differently to
    // avoid colliding with them, but operate on the same 'ptab' table.
    // 'ptab' is grown on demand (as in 'probe.rs'), since it is otherwise
    // allocated by 'enlarge'.

    fn lookahead_ensure_ptab(&mut self) {
        let need = 2 * (std::cmp::max(self.max_var, 0) as usize + 1);
        if self.ptab.len() < need {
            self.ptab.resize(need, -1);
        }
    }

    fn lookahead_propfixed_of(&mut self, lit: i32) -> i32 {
        self.lookahead_ensure_ptab();
        let idx = self.vlit(lit);
        self.ptab[idx]
    }

    fn lookahead_set_propfixed(&mut self, lit: i32, value: i32) {
        self.lookahead_ensure_ptab();
        let idx = self.vlit(lit);
        self.ptab[idx] = value;
    }

    /*--------------------------------------------------------------------*/

    pub fn lookahead_populate_locc(&mut self) -> Vec<i32> {
        let mut loccs: Vec<LiteralOcc> = (0..=std::cmp::max(self.max_var, 0))
            .map(LiteralOcc::new)
            .collect();
        let clauses = self.clauses.clone();
        for &c in clauses.iter() {
            if unsafe { (*c).redundant } {
                continue;
            }
            let literals = unsafe { (*c).literals.clone() };
            for &lit in literals.iter() {
                assert!(lit != 0);
                if self.active(lit) {
                    loccs[lit.unsigned_abs() as usize].inc();
                }
            }
        }
        loccs.sort_by(|a, b| a.cmp_lookahead(b));

        let mut locc_map: Vec<i32> = Vec::with_capacity(std::cmp::max(self.max_var, 0) as usize);
        for locc in loccs.iter() {
            locc_map.push(locc.lit);
        }
        locc_map
    }

    pub fn lookahead_locc(&mut self, loccs: &Vec<i32>) -> i32 {
        for &lit in loccs.iter() {
            // The occurrence list contains the dummy variable '0' (see
            // 'lookahead_populate_locc'); 'active(0)' would assert in
            // Rust, whereas the C++ dummy flags entry is simply not
            // active, so skip it here (deviation noted in the header).
            if lit == 0 {
                continue;
            }
            if self.active(lit) && !self.assumed(lit) && !self.assumed(-lit) && self.val(lit) == 0 {
                return lit;
            }
        }
        0
    }

    // This calculates the literal that appears the most often reusing the
    // available datastructures and iterating over the clause set.  This is
    // too slow to be called iteratively.  A faster (but inexact) version
    // is 'lookahead_populate_locc' and 'lookahead_locc'.
    pub fn most_occurring_literal(&mut self) -> i32 {
        self.init_noccs();
        let clauses = self.clauses.clone();
        for &c in clauses.iter() {
            if unsafe { (*c).redundant } {
                continue;
            }
            let literals = unsafe { (*c).literals.clone() };
            for &lit in literals.iter() {
                if self.active(lit) {
                    *self.noccs(lit) += 1;
                }
            }
        }
        let mut max_noccs: u64 = 0;
        let mut res: i32 = 0;

        if self.unsat {
            // Deviation: the C++ version returns here without
            // 'reset_noccs()', leaking the 'noccs' table; the Rust
            // 'init_noccs' asserts the table is empty, so reset it.
            self.reset_noccs();
            return i32::MIN;
        }

        let _ = self.propagate();
        for idx in 1..=self.max_var {
            if !self.active(idx) || self.assumed(idx) || self.assumed(-idx) || self.val(idx) != 0 {
                continue;
            }
            for sign in [-1i32, 1i32] {
                let lit = sign * idx;
                if !self.active(lit) {
                    continue;
                }
                let tmp = self.noccs_of(lit) as u64;
                if tmp <= max_noccs {
                    continue;
                }
                max_noccs = tmp;
                res = lit;
            }
        }
        crate::MSG!("maximum occurrence {} of literal {}", max_noccs, res);
        self.reset_noccs();
        res
    }

    /*--------------------------------------------------------------------*/

    // We probe on literals first, which occur more often negated and thus
    // we sort the 'probes' stack in such a way that literals which occur
    // negated less frequently come first.  Probes are taken from the back
    // of the stack.

    // Follow the ideas in 'generate_probes' (see 'probe.rs') but flush
    // non-root probes and reorder the remaining probes.
    pub fn lookahead_flush_probes(&mut self) {
        assert!(!self.probes.is_empty());

        self.init_noccs();
        let clauses = self.clauses.clone();
        for &c in clauses.iter() {
            let mut a: i32 = 0;
            let mut b: i32 = 0;
            if !self.is_binary_clause(c, &mut a, &mut b) {
                continue;
            }
            *self.noccs(a) += 1;
            *self.noccs(b) += 1;
        }

        let eop = self.probes.len();
        let mut j = 0usize;
        for i in 0..eop {
            let mut lit = self.probes[i];
            if !self.active(lit) {
                continue;
            }
            let have_pos_bin_occs = self.noccs_of(lit) > 0;
            let have_neg_bin_occs = self.noccs_of(-lit) > 0;
            if have_pos_bin_occs == have_neg_bin_occs {
                continue;
            }
            if have_pos_bin_occs {
                lit = -lit;
            }
            debug_assert!(self.noccs_of(lit) == 0);
            debug_assert!(self.noccs_of(-lit) > 0);
            if self.lookahead_propfixed_of(lit) as i64 >= self.stats.all.fixed {
                continue;
            }
            crate::MSG!("keeping probe {} negated occs {}", lit, self.noccs_of(-lit));
            self.probes[j] = lit;
            j += 1;
        }
        let remain = j;
        let flushed = self.probes.len() - remain;
        self.probes.resize(remain, 0);

        let ranker = ProbeNegatedNoccsRank::new(self);
        crate::radix::rsort(&mut self.probes, |a| ranker.rank(*a));

        self.reset_noccs();
        crate::util::shrink_vector(&mut self.probes);

        crate::PHASE!(
            "probe-round",
            self.stats.probingrounds,
            "flushed {} literals {:.0}% remaining {}",
            flushed,
            crate::util::percent(flushed as f64, (remain + flushed) as f64),
            remain
        );
        let _ = flushed;
    }

    pub fn lookahead_generate_probes(&mut self) {
        assert!(self.probes.is_empty());

        // First determine all the literals which occur in binary clauses.
        // It is way faster to go over the clauses once, instead of walking
        // the watch lists for each literal.
        self.init_noccs();
        let clauses = self.clauses.clone();
        for &c in clauses.iter() {
            let mut a: i32 = 0;
            let mut b: i32 = 0;
            if !self.is_binary_clause(c, &mut a, &mut b) {
                continue;
            }
            *self.noccs(a) += 1;
            *self.noccs(b) += 1;
        }

        for idx in 1..=self.max_var {
            // Then focus on roots of the binary implication graph, which
            // are literals occurring negatively in a binary clause, but
            // not positively.  If neither 'idx' nor '-idx' is a root it
            // makes less sense to probe this variable.
            //
            // This argument requires that equivalent literal substitution
            // through 'decompose' is performed, because otherwise there
            // might be 'cyclic roots' which are not tried, i.e., -1 2 0,
            // 1 -2 0, 1 2 3 0, 1 2 -3 0.
            //
            // Note (as in the C++ version): unlike 'generate_probes' in
            // 'probe.rs', the check skipping variables whose two literals
            // both occur (or both do not occur) in binary clauses is
            // commented out there, so here both signs are scheduled
            // whenever they occur in a binary clause at all.
            let have_pos_bin_occs = self.noccs_of(idx) > 0;
            let have_neg_bin_occs = self.noccs_of(-idx) > 0;

            if have_pos_bin_occs {
                let probe = -idx;

                // See the discussion where 'propfixed' is used in
                // 'lookahead_next_probe'.
                if self.lookahead_propfixed_of(probe) as i64 >= self.stats.all.fixed {
                    continue;
                }

                crate::MSG!(
                    "scheduling probe {} negated occs {}",
                    probe,
                    self.noccs_of(-probe)
                );
                self.probes.push(probe);
            }

            if have_neg_bin_occs {
                let probe = idx;

                // See the discussion where 'propfixed' is used in
                // 'lookahead_next_probe'.
                if self.lookahead_propfixed_of(probe) as i64 >= self.stats.all.fixed {
                    continue;
                }

                crate::MSG!(
                    "scheduling probe {} negated occs {}",
                    probe,
                    self.noccs_of(-probe)
                );
                self.probes.push(probe);
            }
        }

        let ranker = ProbeNegatedNoccsRank::new(self);
        crate::radix::rsort(&mut self.probes, |a| ranker.rank(*a));

        self.reset_noccs();
        crate::util::shrink_vector(&mut self.probes);

        crate::PHASE!(
            "probe-round",
            self.stats.probingrounds,
            "scheduled {} literals {:.0}%",
            self.probes.len(),
            crate::util::percent(self.probes.len() as f64, 2.0 * self.max_var as f64)
        );
    }

    pub fn lookahead_next_probe(&mut self) -> i32 {
        let mut generated: i32 = 0;

        loop {
            if self.probes.is_empty() {
                if generated != 0 {
                    return 0;
                }
                generated += 1;
                self.lookahead_generate_probes();
            }

            while let Some(probe) = self.probes.pop() {
                // Eliminated or assigned.
                if !self.active(probe) || self.assumed(probe) || self.assumed(-probe) {
                    continue;
                }

                // There is now new unit since the last time we propagated
                // this probe, thus we propagated it before without
                // obtaining a conflict and nothing changed since then.
                // Thus there is no need to propagate it again.  This
                // observation was independently made by Partik Simons
                // et.al. in the context of implementing 'smodels' (see
                // for instance Alg. 4 in his JAIR article from 2002) and
                // it has also been contributed to the thesis work of
                // Yacine Boufkhad.
                if self.lookahead_propfixed_of(probe) as i64 >= self.stats.all.fixed {
                    continue;
                }

                return probe;
            }
        }
    }

    /*--------------------------------------------------------------------*/

    pub fn terminating_asked(&mut self) -> bool {
        // Deviation (see header): the C++ version checks a connected
        // external terminator callback and 'termination_forced' here;
        // the Rust port delegates to 'terminated_asynchronously', which
        // checks 'termination_forced' and the forced-termination limit
        // (the external terminator callback is not ported).
        if self.terminated_asynchronously() {
            crate::MSG!("termination forced");
            return true;
        }
        false
    }

    // We run probing on all literals with some differences:
    //
    // * no limit on the number of propagations. We rely on terminating to
    //   stop()
    // * we run only one round
    //
    // The run can be expensive, so we actually first run the cheaper
    // occurrence version and only then run lookahead.
    pub fn lookahead_probing(&mut self) -> i32 {
        if self.stats.active == 0 {
            return 0;
        }

        crate::MSG!(
            "lookahead-probe-round {} without propagations limit and {} assumptions",
            self.stats.probingrounds,
            self.assumptions.len()
        );

        self.termination_forced = false;

        let old_failed = self.stats.failed;
        let old_probed = self.stats.probed;
        let old_hbrs = self.stats.hbrs;

        if self.unsat {
            return i32::MIN;
        }
        if self.level != 0 {
            self.backtrack_without_updating_phases(0);
        }
        if !self.propagate() {
            crate::MSG!("empty clause before probing");
            self.learn_empty_clause();
            return i32::MIN;
        }

        if self.terminating_asked() {
            return self.most_occurring_literal();
        }

        self.decompose();

        if self.ternary() {
            // If we derived a binary clause
            self.decompose(); // then start another round of ELS.
        }

        // Remove duplicated binary clauses and perform in essence hyper
        // unary resolution, i.e., derive the unit '2' from '1 2' and
        // '-1 2'.
        self.mark_duplicated_binary_clauses_as_garbage();

        self.lim.conflicts = -1;

        if !self.probes.is_empty() {
            self.lookahead_flush_probes();
        }

        // We reset 'propfixed' since there was at least another conflict
        // thus a new learned clause, which might produce new
        // propagations (and hyper binary resolvents).  During
        // 'lookahead_generate_probes' we keep the old value.
        for idx in 1..=self.max_var {
            self.lookahead_set_propfixed(idx, -1);
            self.lookahead_set_propfixed(-idx, -1);
        }

        assert!(self.unsat || self.propagated == self.trail.len());
        self.propagated = self.trail.len();
        self.propagated2 = self.trail.len();

        let mut res = self.most_occurring_literal();
        let mut max_hbrs: i32 = -1;

        self.set_mode(Mode::Probe);

        crate::MSG!(
            "unsat = {}, terminating_asked () = {}",
            self.unsat as i32,
            self.terminating_asked() as i32
        );
        self.init_probehbr_lrat();
        loop {
            if self.unsat || self.terminating_asked() {
                break;
            }
            let probe = self.lookahead_next_probe();
            if probe == 0 {
                break;
            }
            self.stats.probed += 1;
            let hbrs: i32;

            self.probe_assign_decision(probe);
            if self.probe_propagate() {
                hbrs = self.trail.len() as i32;
                self.backtrack(0);
            } else {
                hbrs = 0;
                self.failed_literal(probe);
            }
            self.clean_probehbr_lrat();
            // The 'res != 0' guard only protects the (in the C++ version
            // unreachable, due to short-circuit evaluation) call
            // 'bumped(0)' when 'max_hbrs == hbrs' could hold for the
            // initial 'res == 0' returned by 'most_occurring_literal'.
            if max_hbrs < hbrs
                || (max_hbrs == hbrs && res != 0 && self.bumped(probe) > self.bumped(res))
            {
                res = probe;
                max_hbrs = hbrs;
            }
        }

        self.reset_mode(Mode::Probe);

        if self.unsat {
            crate::MSG!("lookahead probing derived empty clause");
            res = i32::MIN;
        } else if self.propagated < self.trail.len() {
            crate::MSG!(
                "probing produced {} units",
                self.trail.len() - self.propagated
            );
            if !self.propagate() {
                crate::MSG!("propagating units after probing results in empty clause");
                self.learn_empty_clause();
                res = i32::MIN;
            } else {
                self.sort_watches();
            }
        }

        let failed = self.stats.failed - old_failed;
        let probed = self.stats.probed - old_probed;
        let hbrs = self.stats.hbrs - old_hbrs;

        crate::MSG!(
            "lookahead-probe-round {} probed {} and found {} failed literals",
            self.stats.probingrounds,
            probed,
            failed
        );
        let _ = (failed, probed);

        if hbrs != 0 {
            crate::PHASE!(
                "lookahead-probe-round",
                self.stats.probingrounds,
                "found {} hyper binary resolvents",
                hbrs
            );
        }

        crate::MSG!("lookahead literal {} with {}", res, max_hbrs);

        res
    }

    /*--------------------------------------------------------------------*/

    pub fn generate_cubes(&mut self, depth: i32, min_depth: i32) -> CubesWithStatus {
        crate::MSG!("Generating cubes of depth {}", depth);

        // presimplify required due to assumptions
        if self.stats.active == 0 || depth == 0 {
            let mut cubes = CubesWithStatus::new();
            cubes.status = 0;
            cubes.cubes.push(Vec::new());
            return cubes;
        }

        self.backtrack_without_updating_phases(0);
        crate::MSG!("generate cubes with {} assumptions", self.assumptions.len());

        debug_assert!(self.ntab.is_empty());
        let current_assumptions: Vec<i32> = self.assumptions.clone();
        let mut cubes: Vec<Vec<i32>> = vec![current_assumptions.clone()];
        let loccs = self.lookahead_populate_locc();
        crate::LOG!("loccs populated");
        debug_assert!(self.ntab.is_empty());

        for i in 0..depth {
            crate::LOG!(
                "Probing at depth {}, currently {} have been generated",
                i,
                cubes.len()
            );
            let cubes2: Vec<Vec<i32>> = std::mem::take(&mut cubes);

            for cube in cubes2.iter() {
                debug_assert!(self.ntab.is_empty());
                debug_assert!(!self.unsat);
                self.reset_assumptions();
                for &lit in cube.iter() {
                    self.assume(lit);
                }
                // Deviation (see header): only call 'restore_clauses'
                // when its Rust precondition holds.
                if self.opts.restoreall == 2 || !self.tainted.is_empty() {
                    self.restore_clauses();
                }
                if self.unsat {
                    crate::LOG!("global unsat");
                    break;
                }
                // Deviation (see header): upstream assigns the result of
                // 'propagate()' (true = no conflict) directly to
                // 'trivial_unsat', inverting the skip below; we negate
                // it so that a conflicting cube is skipped, as intended.
                let trivial_unsat = !self.propagate();

                if self.unsat {
                    crate::LOG!("global unsat");
                    break;
                }
                if trivial_unsat {
                    crate::LOG!("current cube is unsat; skipping");
                    continue;
                }

                let res = if self.terminating_asked() {
                    self.lookahead_locc(&loccs)
                } else {
                    self.lookahead_probing()
                };
                if self.unsat {
                    crate::LOG!("global unsat");
                    break;
                }

                if res == 0 {
                    crate::LOG!("no lit to split {}", res);
                    cubes.push(cube.clone());
                    continue;
                }

                crate::LOG!("splitting on lit {}", res);
                let mut cube1: Vec<i32> = cube.clone();
                cube1.push(res);
                let mut cube2: Vec<i32> = cube.clone();
                cube2.push(-res);
                cubes.push(cube1);
                cubes.push(cube2);
            }

            // Deviation (see header): break out of the depth loop on
            // 'unsat' so the 'status == 20' return below is reachable.
            if self.unsat {
                break;
            }
            if self.terminating_asked() && i >= min_depth {
                break;
            }
        }

        // The C++ version asserts the result of a 'std::for_each' over
        // 'non_tautological_cube', which always evaluates to true (the
        // functor result is discarded); assert the intended property
        // for all generated cubes instead.
        debug_assert!(cubes.iter().all(|cube| non_tautological_cube(cube.clone())));
        self.reset_assumptions();

        for &lit in current_assumptions.iter() {
            self.assume(lit);
        }

        if self.unsat {
            crate::LOG!("Solved during preprocessing");
            let mut cubes = CubesWithStatus::new();
            cubes.status = 20;
            return cubes;
        }

        let mut rcubes = CubesWithStatus::new();
        rcubes.status = 0;
        rcubes.cubes = cubes;

        rcubes
    }
}

pub fn non_tautological_cube(mut cube: Vec<i32>) -> bool {
    cube.sort_by(|a, b| {
        if crate::clause::clause_lit_less_than(*a, *b) {
            Ordering::Less
        } else if crate::clause::clause_lit_less_than(*b, *a) {
            Ordering::Greater
        } else {
            Ordering::Equal
        }
    });

    let mut i = 0usize;
    let mut j = 1usize;
    while j < cube.len() {
        if cube[i] == cube[j] {
            return false;
        } else if cube[i] == cube[j].wrapping_neg() {
            return false;
        } else if cube[i] == 0 {
            return false;
        }
        i += 1;
        j += 1;
    }

    // Deviation (see header): the C++ loop never examines the last
    // element for '0', so a singleton '[0]' cube would slip through.
    if let Some(&last) = cube.last() {
        if last == 0 {
            return false;
        }
    }

    true
}

/*========================================================================*/

#[cfg(test)]
mod tests {
    use super::*;
    use crate::clause::Clause;
    use crate::flags::Flags;
    use crate::var::Var;

    /// Minimal 'Internal' setup sufficient for lookahead probing (all
    /// variables active, empty watches initially, as in 'probe.rs').
    fn new_internal(max_var: i32) -> Internal {
        let mut internal = Internal::default();
        let nvars = (max_var + 1) as usize;
        internal.max_var = max_var;
        let vals = vec![0i8; 2 * nvars].into_boxed_slice();
        internal.vals = unsafe { (Box::into_raw(vals) as *mut i8).offset(nvars as isize) };
        internal.marks = vec![0i8; nvars];
        internal.ftab = vec![Flags::default(); nvars];
        for f in internal.ftab.iter_mut() {
            f.status = Flags::ACTIVE;
        }
        internal.vtab = vec![Var::default(); nvars];
        internal.parents = vec![0i32; nvars];
        internal.ptab = vec![-1i32; 2 * nvars];
        internal.btab = vec![0i64; nvars];
        internal.phases.saved = vec![-1i8; nvars];
        internal.phases.forced = vec![0i8; nvars];
        internal.phases.target = vec![0i8; nvars];
        internal.phases.best = vec![0i8; nvars];
        internal.phases.prev = vec![0i8; nvars];
        internal.stats.active = max_var as i64;
        internal.init_watches();
        internal.opts.quiet = 1;
        internal
    }

    fn add_clause(internal: &mut Internal, redundant: bool, literals: Vec<i32>) -> *mut Clause {
        internal.clause_id += 1;
        let id = internal.clause_id;
        let c = Box::into_raw(Box::new(Clause::new(id, redundant, 0, literals)));
        let size = unsafe { (*c).size };
        internal.clauses.push(c);
        internal.stats.current.total += 1;
        internal.stats.added.total += 1;
        if redundant {
            internal.stats.current.redundant += 1;
            internal.stats.added.redundant += 1;
        } else {
            internal.stats.irrlits += size as i64;
            internal.stats.current.irredundant += 1;
            internal.stats.added.irredundant += 1;
        }
        internal.watch_clause(c);
        c
    }

    fn drop_clauses(internal: &Internal) {
        for &c in internal.clauses.iter() {
            unsafe { drop(Box::from_raw(c)) };
        }
    }

    fn set_assumed(internal: &mut Internal, lit: i32) {
        let bit = crate::util::bign(lit) as u8;
        internal.flags_mut(lit).assumed |= bit;
    }

    #[test]
    fn test_non_tautological_cube() {
        assert!(non_tautological_cube(vec![]));
        assert!(non_tautological_cube(vec![1, 2]));
        assert!(non_tautological_cube(vec![2, 1]));
        assert!(non_tautological_cube(vec![3, -1, 2]));
        assert!(!non_tautological_cube(vec![1, 1]));
        assert!(!non_tautological_cube(vec![1, -1]));
        assert!(!non_tautological_cube(vec![-2, 2]));
        assert!(!non_tautological_cube(vec![0, 1]));
        // Deviation from upstream (see header): a singleton '[0]' is
        // rejected here, whereas the C++ loop slips it through.
        assert!(!non_tautological_cube(vec![0]));
    }

    #[test]
    fn test_literal_occ_order() {
        let mut a = LiteralOcc::new(2);
        a.inc();
        a.inc();
        let mut b = LiteralOcc::new(1);
        b.inc();
        b.inc();
        let c = LiteralOcc::new(3);
        // Equal counts: smaller variable first.  Higher count first.
        assert!(b.less_than(&a));
        assert!(a.cmp_lookahead(&b) == Ordering::Greater);
        assert!(a.less_than(&c));
        a.inc();
        assert!(a.less_than(&b));
    }

    #[test]
    fn test_populate_locc_and_lookahead_locc() {
        let mut internal = new_internal(3);
        add_clause(&mut internal, false, vec![1, 2]);
        add_clause(&mut internal, false, vec![1, 3]);
        add_clause(&mut internal, false, vec![2, 3]);
        add_clause(&mut internal, false, vec![-2, 3]);
        // Redundant clauses do not contribute to the counts.
        add_clause(&mut internal, true, vec![-1, -2]);

        // Counts by variable: 1 -> 2, 2 -> 3, 3 -> 3, plus dummy 0 -> 0.
        // Sorted by decreasing count, then increasing variable.
        let loccs = internal.lookahead_populate_locc();
        assert_eq!(loccs, vec![2, 3, 1, 0]);
        assert_eq!(internal.lookahead_locc(&loccs), 2);

        // An assumed variable is skipped.
        set_assumed(&mut internal, 2);
        assert_eq!(internal.lookahead_locc(&loccs), 3);

        // An assigned variable is skipped as well; the trailing dummy
        // '0' entry must not be queried (and must not panic).
        internal.set_val(3, 1);
        assert_eq!(internal.lookahead_locc(&loccs), 1);
        internal.set_val(1, -1);
        assert_eq!(internal.lookahead_locc(&loccs), 0);

        drop_clauses(&internal);
    }

    #[test]
    fn test_most_occurring_literal() {
        let mut internal = new_internal(3);
        add_clause(&mut internal, false, vec![1, 2]);
        add_clause(&mut internal, false, vec![1, -2]);
        add_clause(&mut internal, false, vec![-1, 2]);
        // Signed counts: 1 -> 2, -1 -> 1, 2 -> 2, -2 -> 1, +-3 -> 0.
        // Variable 1 is considered first ('-1' then '1'), so the maximum
        // is first reached by literal '1' and not beaten by '2'.
        assert_eq!(internal.most_occurring_literal(), 1);
        assert!(internal.ntab.is_empty());

        // Assumed variables are skipped entirely.
        set_assumed(&mut internal, 1);
        assert_eq!(internal.most_occurring_literal(), 2);
        assert!(internal.ntab.is_empty());

        drop_clauses(&internal);
    }

    #[test]
    fn test_most_occurring_literal_unsat_and_empty() {
        let mut internal = new_internal(2);
        assert_eq!(internal.most_occurring_literal(), 0);
        assert!(internal.ntab.is_empty());

        internal.unsat = true;
        assert_eq!(internal.most_occurring_literal(), i32::MIN);
        // Deviation from upstream: the 'noccs' table is reset even on
        // the 'unsat' early return (see header).
        assert!(internal.ntab.is_empty());
    }

    #[test]
    fn test_terminating_asked() {
        let mut internal = new_internal(2);
        assert!(!internal.terminating_asked());
        internal.termination_forced = true;
        assert!(internal.terminating_asked());

        let mut internal = new_internal(2);
        internal.lim.terminate.forced = 1;
        assert!(internal.terminating_asked());
        assert!(internal.termination_forced);
    }

    #[test]
    fn test_lookahead_generate_and_next_probe() {
        let mut internal = new_internal(3);
        add_clause(&mut internal, false, vec![-1, 2]);
        add_clause(&mut internal, false, vec![-1, 3]);

        internal.lookahead_generate_probes();
        // Roots scheduled: 1 (negated occs 2), -2 (1), -3 (1), sorted by
        // increasing negated occurrences and taken from the back.
        assert_eq!(internal.probes.len(), 3);
        assert_eq!(internal.lookahead_next_probe(), 1);
        assert_eq!(internal.lookahead_next_probe(), -3);
        assert_eq!(internal.lookahead_next_probe(), -2);
        assert!(internal.probes.is_empty());
        assert!(internal.ntab.is_empty());

        drop_clauses(&internal);
    }

    #[test]
    fn test_lookahead_generate_probes_both_signs() {
        // Unlike 'probe::generate_probes', the lookahead version does
        // not skip variables occurring in both signs in binary clauses
        // ( upstream has that check commented out): both literals are
        // scheduled.  Here every literal of variables 1 and 2 occurs
        // exactly once in a binary clause.
        let mut internal = new_internal(2);
        add_clause(&mut internal, false, vec![-1, 2]);
        add_clause(&mut internal, false, vec![1, -2]);

        internal.lookahead_generate_probes();
        let mut probes = internal.probes.clone();
        probes.sort();
        assert_eq!(probes, vec![-2, -1, 1, 2]);

        drop_clauses(&internal);
    }

    #[test]
    fn test_lookahead_next_probe_skips_assumed() {
        let mut internal = new_internal(2);
        add_clause(&mut internal, false, vec![-1, 2]);

        internal.lookahead_generate_probes();
        // Scheduled probes are '1' and '-2', both with negated
        // occurrence count 1, so '-2' is taken first -- unless assumed.
        set_assumed(&mut internal, -2);
        assert!(internal.assumed(-2));
        assert_eq!(internal.lookahead_next_probe(), 1);

        drop_clauses(&internal);
    }

    #[test]
    fn test_lookahead_flush_probes() {
        let mut internal = new_internal(3);
        add_clause(&mut internal, false, vec![-1, 2]);
        add_clause(&mut internal, false, vec![-1, 3]);
        // Binary occurrence counts: -1 -> 2, 2 -> 1, 3 -> 1.

        internal.probes = vec![2, 1, 3];
        internal.lookahead_flush_probes();
        // '2' and '3' occur only positively in binary clauses, so they
        // are flipped to '-2' and '-3'; '1' is a root and kept.  The
        // remaining probes are sorted by increasing negated occurrences
        // ('-2' -> 1, '-3' -> 1, '1' -> 2), stably for the tie.
        assert_eq!(internal.probes, vec![-2, -3, 1]);

        drop_clauses(&internal);
    }

    #[test]
    fn test_lookahead_flush_probes_inactive_dropped() {
        let mut internal = new_internal(3);
        add_clause(&mut internal, false, vec![-1, 2]);
        add_clause(&mut internal, false, vec![-1, 3]);

        internal.flags_mut(3).status = Flags::FIXED;
        internal.probes = vec![2, 1, 3];
        internal.lookahead_flush_probes();
        assert_eq!(internal.probes, vec![-2, 1]);

        drop_clauses(&internal);
    }

    #[test]
    fn test_lookahead_probing_early_returns() {
        // No active variables.
        let mut internal = new_internal(2);
        internal.stats.active = 0;
        assert_eq!(internal.lookahead_probing(), 0);

        // Already 'unsat' (also clears a previously forced termination).
        let mut internal = new_internal(2);
        internal.unsat = true;
        internal.termination_forced = true;
        assert_eq!(internal.lookahead_probing(), i32::MIN);
        assert!(!internal.termination_forced);
    }

    #[test]
    fn test_lookahead_probing_finds_failed_literal() {
        let mut internal = new_internal(3);
        internal.opts.probehbr = 1;

        // 1 -> 2 -> 3 -> -1, so 1 is a failed literal.
        add_clause(&mut internal, false, vec![-1, 2]);
        add_clause(&mut internal, false, vec![-2, 3]);
        add_clause(&mut internal, false, vec![-1, -3]);

        let res = internal.lookahead_probing();
        assert_ne!(res, 0);
        assert!(!internal.unsat);
        assert!(internal.stats.probed >= 1);
        assert_eq!(internal.stats.failed, 1);
        // The failed literal was learned as a root-level unit.
        assert!(internal.val(1) < 0);
        assert!(internal.val(-1) > 0);
        assert_eq!(internal.level, 0);
        assert!(!internal.in_mode(Mode::Probe));
        assert!(internal.ntab.is_empty());

        drop_clauses(&internal);
    }

    #[test]
    fn test_generate_cubes_depth_zero_and_inactive() {
        let mut internal = new_internal(2);
        let cubes = internal.generate_cubes(0, 0);
        assert_eq!(cubes.status, 0);
        assert_eq!(cubes.cubes, vec![Vec::<i32>::new()]);

        let mut internal = new_internal(2);
        internal.stats.active = 0;
        let cubes = internal.generate_cubes(3, 0);
        assert_eq!(cubes.status, 0);
        assert_eq!(cubes.cubes, vec![Vec::<i32>::new()]);
    }

    #[test]
    fn test_generate_cubes_terminating_splits_on_locc() {
        let mut internal = new_internal(3);
        add_clause(&mut internal, false, vec![1, 2]);
        add_clause(&mut internal, false, vec![1, 3]);
        // Occurrence counts by variable: 1 -> 2, 2 -> 1, 3 -> 1.

        // With termination asked, 'generate_cubes' uses the cheap
        // occurrence heuristic instead of full lookahead probing and
        // stops after the first depth (min_depth == 0).
        internal.termination_forced = true;
        let cubes = internal.generate_cubes(2, 0);
        assert_eq!(cubes.status, 0);
        assert_eq!(cubes.cubes, vec![vec![1], vec![-1]]);
        assert!(internal.assumptions.is_empty());

        drop_clauses(&internal);
    }

    #[test]
    fn test_generate_cubes_with_assumptions() {
        let mut internal = new_internal(3);
        add_clause(&mut internal, false, vec![1, 2]);
        add_clause(&mut internal, false, vec![1, 3]);

        internal.assume(2);
        internal.termination_forced = true;
        let cubes = internal.generate_cubes(1, 0);
        assert_eq!(cubes.status, 0);
        // The initial cube is the assumption '2'; variable 2 is assumed
        // and thus skipped by 'lookahead_locc', so split on '1'.
        assert_eq!(cubes.cubes, vec![vec![2, 1], vec![2, -1]]);
        // The original assumptions are restored at the end.
        assert_eq!(internal.assumptions, vec![2]);
        assert!(internal.assumed(2));

        drop_clauses(&internal);
    }

    #[test]
    fn test_generate_cubes_unsat_status() {
        let mut internal = new_internal(2);
        // Unsatisfiable: all four combinations of variables 1 and 2 are
        // excluded.  Lookahead probing (or 'decompose', which runs
        // first) derives the empty clause.
        add_clause(&mut internal, false, vec![1, 2]);
        add_clause(&mut internal, false, vec![-1, 2]);
        add_clause(&mut internal, false, vec![1, -2]);
        add_clause(&mut internal, false, vec![-1, -2]);

        let cubes = internal.generate_cubes(1, 0);
        assert_eq!(cubes.status, 20);
        assert!(cubes.cubes.is_empty());
        assert!(internal.unsat);

        drop_clauses(&internal);
    }
}
