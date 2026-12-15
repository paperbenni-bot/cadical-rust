// Ported from legacy/src/vivify.cpp and legacy/src/vivify.hpp
//
// Deviations / private copies (helpers not yet in other modules):
//  * `vivify_make_irredundant` is a private copy of
//    `make_irredundant` (legacy/src/clause.cpp); `clause.rs` has no
//    such helper yet (see the TODO in `analyze.rs`).
//  * `vivify_strengthen_clause_and_remove_units` is a private copy of
//    `strengthen_clause_and_remove_units` (legacy/src/subsume.cpp);
//    `subsume.rs` only has `strengthen_clause`.
//  * `vivify_unwatch_clause` copies `unwatch_clause`
//    (legacy/src/internal.hpp); the copy in `instantiate.rs` is private
//    to that module.
//  * `vivify_mark2_*`/`vivify_marked2_lit`/`vivify_unmark_clause`
//    copy the signed/`mark2` marking helpers from
//    legacy/src/internal.hpp and clause.cpp; `block.rs` has private
//    `block_*` copies only.
//  * `vivify_recompute_glue` is used only by the demote branch; it is
//    the `recompute_glue` logic of `analyze.rs` without the
//    `val(lit) != 0` assertion (a vivify candidate may still contain
//    an unassigned literal there, whose stale level C++ uses in
//    release builds).  Other call sites use `recompute_glue`.
//  * The total `vivified`/`ticks`/`propagations` counters are
//    updated alongside the per-tier counters.
//  * `MODE_SCOPE_SIMPLIFY (VIVIFY)`/profiling are not macros here:
//    `vivify()` saves the mode bits it replaces and restores them
//    afterwards, like the C++ RAII mode contexts (see `backbone.rs`).
//  * `vivify_subsume_clause` is faithful to upstream: in the branch
//    where the subsuming clause is made irredundant it does *not*
//    mark the subsumed clause garbage (unlike `subsume_clause` in
//    `subsume.rs`).
//  * `vivify_analyze_redundant` is declared in legacy internal.hpp
//    but has no definition in vivify.cpp; it is omitted.

use crate::clause::Clause;
use crate::internal::{Internal, Mode};
use crate::level::Level;
use std::cmp::Ordering;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum VivifyMode {
    Tier1,
    Tier2,
    Tier3,
    Irredundant,
}

#[derive(Clone, Copy)]
pub struct VivifyRef {
    pub vivify: bool,
    pub size: usize,
    pub count: [u64; 2],
    pub clause: *mut Clause,
}

pub struct Vivifier {
    pub refs_schedule: Vec<VivifyRef>,
    pub schedules: Vec<Vec<*mut Clause>>,
    pub sorted: Vec<i32>,
    pub tier: VivifyMode,
    pub tag: char,
    pub tier1_limit: i32,
    pub tier2_limit: i32,
    pub ticks: i64,
    pub lrat_stack: Vec<(i32, *mut Clause, bool)>,
}

impl Vivifier {
    pub fn new(mode: VivifyMode) -> Self {
        Vivifier {
            refs_schedule: Vec::new(),
            schedules: vec![Vec::new(), Vec::new(), Vec::new(), Vec::new()],
            sorted: Vec::new(),
            tier: mode,
            tag: '\0',
            tier1_limit: 0,
            tier2_limit: 0,
            ticks: 0,
            lrat_stack: Vec::new(),
        }
    }

    pub fn erase(&mut self) {
        self.sorted.clear();
    }

    pub fn schedule_tier1(&mut self) -> &mut Vec<*mut Clause> {
        &mut self.schedules[0]
    }

    pub fn schedule_tier2(&mut self) -> &mut Vec<*mut Clause> {
        &mut self.schedules[1]
    }

    pub fn schedule_tier3(&mut self) -> &mut Vec<*mut Clause> {
        &mut self.schedules[2]
    }

    pub fn schedule_irred(&mut self) -> &mut Vec<*mut Clause> {
        &mut self.schedules[3]
    }
}

fn vivify_schedule_index(tier: VivifyMode) -> usize {
    match tier {
        VivifyMode::Tier1 => 0,
        VivifyMode::Tier2 => 1,
        VivifyMode::Tier3 => 2,
        VivifyMode::Irredundant => 3,
    }
}

/// Faithful reimplementation of libstdc++ `std::sort` (introsort,
/// `_S_threshold = 16`, depth limit `2 * lg(n)`, heapsort fallback via
/// `__partial_sort(first, last, last)` on depth exhaustion), as used by
/// upstream `MSORT` for ranges of at most `opts.radixsortlim` elements
/// (legacy/src/radix.hpp: `if (N <= LIMIT) sort(FIRST, LAST, LESS)`)
/// and directly by the `vivify_better_watch` sorts in
/// `vivify_strengthen`/`vivify_sort_watched` (legacy/src/vivify.cpp:501
/// and :544).
/// The unstable permutation of equal elements produced here is
/// observable in vivification: the order in which equal-rank candidate
/// clauses are popped from the schedule (and decision reuse between
/// consecutive candidates) depends on it, so a stable sort diverges;
/// likewise tied literals (equal val category and trail position) in a
/// strengthened clause get a different watch order under a stable sort.
fn vivify_cpp_std_sort<T, F>(data: &mut [T], less: &F)
where
    T: Clone,
    F: Fn(&T, &T) -> bool,
{
    fn comp<T: Clone, F: Fn(&T, &T) -> bool>(data: &[T], less: &F, a: isize, b: isize) -> bool {
        less(&data[a as usize], &data[b as usize])
    }
    fn swap<T>(data: &mut [T], a: isize, b: isize) {
        data.swap(a as usize, b as usize);
    }
    fn move_median_to_first<T: Clone, F: Fn(&T, &T) -> bool>(
        data: &mut [T],
        less: &F,
        result: isize,
        a: isize,
        b: isize,
        c: isize,
    ) {
        if comp(data, less, a, b) {
            if comp(data, less, b, c) {
                swap(data, result, b);
            } else if comp(data, less, a, c) {
                swap(data, result, c);
            } else {
                swap(data, result, a);
            }
        } else if comp(data, less, a, c) {
            swap(data, result, a);
        } else if comp(data, less, b, c) {
            swap(data, result, c);
        } else {
            swap(data, result, b);
        }
    }
    fn unguarded_partition<T: Clone, F: Fn(&T, &T) -> bool>(
        data: &mut [T],
        less: &F,
        mut first: isize,
        mut last: isize,
        pivot: isize,
    ) -> isize {
        loop {
            while comp(data, less, first, pivot) {
                first += 1;
            }
            last -= 1;
            while comp(data, less, pivot, last) {
                last -= 1;
            }
            if !(first < last) {
                return first;
            }
            swap(data, first, last);
            first += 1;
        }
    }
    fn unguarded_partition_pivot<T: Clone, F: Fn(&T, &T) -> bool>(
        data: &mut [T],
        less: &F,
        first: isize,
        last: isize,
    ) -> isize {
        let mid = first + (last - first) / 2;
        move_median_to_first(data, less, first, first + 1, mid, last - 1);
        unguarded_partition(data, less, first + 1, last, first)
    }
    fn unguarded_linear_insert<T: Clone, F: Fn(&T, &T) -> bool>(data: &mut [T], less: &F, mut last: isize) {
        let val = data[last as usize].clone();
        let mut next = last - 1;
        while next >= 0 && less(&val, &data[next as usize]) {
            data[last as usize] = data[next as usize].clone();
            last = next;
            next -= 1;
        }
        data[last as usize] = val;
    }
    fn insertion_sort<T: Clone, F: Fn(&T, &T) -> bool>(data: &mut [T], less: &F, first: isize, last: isize) {
        if first == last {
            return;
        }
        for i in first + 1..last {
            if comp(data, less, i, first) {
                let val = data[i as usize].clone();
                let mut j = i;
                while j > first {
                    data[j as usize] = data[(j - 1) as usize].clone();
                    j -= 1;
                }
                data[first as usize] = val;
            } else {
                unguarded_linear_insert(data, less, i);
            }
        }
    }
    fn unguarded_insertion_sort<T: Clone, F: Fn(&T, &T) -> bool>(
        data: &mut [T],
        less: &F,
        first: isize,
        last: isize,
    ) {
        for i in first..last {
            unguarded_linear_insert(data, less, i);
        }
    }
    fn final_insertion_sort<T: Clone, F: Fn(&T, &T) -> bool>(
        data: &mut [T],
        less: &F,
        first: isize,
        last: isize,
    ) {
        if last - first > 16 {
            insertion_sort(data, less, first, first + 16);
            unguarded_insertion_sort(data, less, first + 16, last);
        } else {
            insertion_sort(data, less, first, last);
        }
    }
    fn push_heap<T: Clone, F: Fn(&T, &T) -> bool>(
        data: &mut [T],
        less: &F,
        first: isize,
        mut hole_index: isize,
        top_index: isize,
        value: T,
    ) {
        let mut parent = (hole_index - 1) / 2;
        while hole_index > top_index && less(&data[(first + parent) as usize], &value) {
            data[(first + hole_index) as usize] = data[(first + parent) as usize].clone();
            hole_index = parent;
            parent = (hole_index - 1) / 2;
        }
        data[(first + hole_index) as usize] = value;
    }
    fn adjust_heap<T: Clone, F: Fn(&T, &T) -> bool>(
        data: &mut [T],
        less: &F,
        first: isize,
        mut hole_index: isize,
        len: isize,
        value: T,
    ) {
        let top_index = hole_index;
        let mut second_child = hole_index;
        while second_child < (len - 1) / 2 {
            second_child = 2 * (second_child + 1);
            if comp(data, less, first + second_child, first + second_child - 1) {
                second_child -= 1;
            }
            data[(first + hole_index) as usize] = data[(first + second_child) as usize].clone();
            hole_index = second_child;
        }
        if len % 2 == 0 && second_child == (len - 2) / 2 {
            second_child = 2 * (second_child + 1);
            data[(first + hole_index) as usize] =
                data[(first + second_child - 1) as usize].clone();
            hole_index = second_child - 1;
        }
        push_heap(data, less, first, hole_index, top_index, value);
    }
    fn pop_heap<T: Clone, F: Fn(&T, &T) -> bool>(data: &mut [T], less: &F, first: isize, last: isize, result: isize) {
        let value = data[result as usize].clone();
        data[result as usize] = data[first as usize].clone();
        adjust_heap(data, less, first, 0, last - first, value);
    }
    fn make_heap<T: Clone, F: Fn(&T, &T) -> bool>(data: &mut [T], less: &F, first: isize, last: isize) {
        if last - first < 2 {
            return;
        }
        let len = last - first;
        let mut parent = (len - 2) / 2;
        loop {
            let value = data[(first + parent) as usize].clone();
            adjust_heap(data, less, first, parent, len, value);
            if parent == 0 {
                return;
            }
            parent -= 1;
        }
    }
    fn sort_heap<T: Clone, F: Fn(&T, &T) -> bool>(data: &mut [T], less: &F, first: isize, mut last: isize) {
        while last - first > 1 {
            last -= 1;
            pop_heap(data, less, first, last, last);
        }
    }
    fn introsort_loop<T: Clone, F: Fn(&T, &T) -> bool>(
        data: &mut [T],
        less: &F,
        mut first: isize,
        mut last: isize,
        mut depth_limit: i64,
    ) {
        while last - first > 16 {
            if depth_limit == 0 {
                // `__partial_sort(first, last, last)`: heap-select with
                // an empty tail is just make-heap, then sort-heap.
                make_heap(data, less, first, last);
                sort_heap(data, less, first, last);
                return;
            }
            depth_limit -= 1;
            let cut = unguarded_partition_pivot(data, less, first, last);
            introsort_loop(data, less, cut, last, depth_limit);
            last = cut;
        }
    }

    let n = data.len() as isize;
    if n == 0 {
        return;
    }
    let depth = 2 * (63 - (n as u64).leading_zeros() as i64);
    introsort_loop(data, less, 0, n, depth);
    final_insertion_sort(data, less, 0, n);
}

/// Upstream `MSORT` for a vivify refs schedule: `std::sort` (unstable,
/// replicated above) up to `radixlim`, radix sort above it.
fn vivify_msort_refs<F, G>(radixlim: usize, refs: &mut [VivifyRef], rank: F, less: G)
where
    F: Fn(&VivifyRef) -> u64,
    G: Fn(&VivifyRef, &VivifyRef) -> bool,
{
    if refs.len() <= radixlim {
        vivify_cpp_std_sort(refs, &less);
    } else {
        crate::radix::msort(radixlim, refs, rank, less);
    }
}

fn set_vivifier_mode(vivifier: &mut Vivifier, tier: VivifyMode) {
    vivifier.tier = tier;
    vivifier.tag = match tier {
        VivifyMode::Tier1 => 'u',
        VivifyMode::Tier2 => 'v',
        VivifyMode::Tier3 => 'w',
        VivifyMode::Irredundant => 'x',
    };
}

/// Lexicographic comparison of two clauses ('vivify_flush_smaller').
fn vivify_flush_smaller_cmp(a: *mut Clause, b: *mut Clause) -> Ordering {
    let alits = unsafe { &(*a).lits()[..(*a).size as usize] };
    let blits = unsafe { &(*b).lits()[..(*b).size as usize] };
    for i in 0..std::cmp::min(alits.len(), blits.len()) {
        if alits[i] != blits[i] {
            return alits[i].cmp(&blits[i]);
        }
    }
    // One is a prefix of the other: the longer clause sorts first.
    blits.len().cmp(&alits.len())
}

/// Build a 'vivify_ref' for a clause ('create_ref' in C++).
fn vivify_create_ref(internal: &Internal, c: *mut Clause) -> VivifyRef {
    crate::LOG!(c, "creating vivify_refs of clause");
    let mut r = VivifyRef {
        vivify: unsafe { (*c).vivify() },
        size: unsafe { (*c).size } as usize,
        count: [0; 2],
        clause: c,
    };
    let lits = unsafe { (*c).lits() };
    let mut best_lits: [i32; 2] = [0, 0];
    for i in 0..std::cmp::min(2, lits.len()) {
        let mut best: i32 = 0;
        let mut best_count: u64 = 0;
        for &lit in lits {
            if best_lits[..i].contains(&lit) {
                continue;
            }
            let lit_count = internal.noccs_of(lit) as u64;
            assert!(lit_count != 0);
            if lit_count <= best_count {
                continue;
            }
            best_count = lit_count;
            best = lit;
        }
        assert!(best != 0);
        assert!(best_count != 0);
        assert!(best_count < u32::MAX as u64);
        r.count[i] = (best_count << 32) + internal.vlit(best) as u64;
        crate::LOG!("final count at position {} is {} - {}: {}", i, crate::LOGLIT!(best), best_count, r.count[i]);
        best_lits[i] = best;
    }
    r
}

impl Internal {
    /*--------------------------------------------------------------------*/
    // Private copies of helpers that are not (yet) available elsewhere
    // in the Rust port; see the header comment.

    /// ('marked2 (int)' in legacy/src/internal.hpp)
    fn vivify_marked2_lit(&self, lit: i32) -> bool {
        let res = self.marks[self.vidx(lit) as usize] as u8;
        (res as u32 & crate::util::bign(lit)) != 0
    }

    /// ('mark2 (int)' in legacy/src/internal.hpp)
    fn vivify_mark2_lit(&mut self, lit: i32) {
        let idx = self.vidx(lit) as usize;
        self.marks[idx] |= crate::util::bign(lit) as i8;
        assert!(self.vivify_marked2_lit(lit));
    }

    /// ('mark2 (Clause *)' in legacy/src/clause.cpp)
    fn vivify_mark2_clause(&mut self, c: *mut Clause) {
        for &lit in unsafe { (*c).lits() } {
            self.vivify_mark2_lit(lit);
        }
    }

    /// ('unmark (Clause *)' in legacy/src/clause.cpp): signed unmarking,
    /// which also clears the 'mark2' bits.
    fn vivify_unmark_clause(&mut self, c: *mut Clause) {
        for &lit in unsafe { (*c).lits() } {
            self.unmark_lit(lit);
        }
    }

    /// ('unwatch_clause' in legacy/src/internal.hpp)
    fn vivify_unwatch_clause(&mut self, c: *mut Clause) {
        let (l0, l1) = unsafe { ((*c).lits()[0], (*c).lits()[1]) };
        crate::watch::remove_watch(self.watches(l0), c);
        crate::watch::remove_watch(self.watches(l1), c);
    }

    /// ('make_irredundant' in legacy/src/clause.cpp)
    fn vivify_make_irredundant(&mut self, subsuming: *mut Clause) {
        assert!(unsafe { (*subsuming).redundant() });
        assert!(!unsafe { (*subsuming).garbage() });
        crate::LOG!("turning redundant subsuming clause into irredundant clause");
        unsafe { (*subsuming).set_redundant(false) };
        if self.proof != 0 {
            let id = unsafe { (*subsuming).id };
            let proof = self.proof as *mut crate::proof::Proof;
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

    /// ('strengthen_clause_and_remove_units' in legacy/src/subsume.cpp)
    fn vivify_strengthen_clause_and_remove_units(&mut self, c: *mut Clause, lit: i32) {
        let id = unsafe { (*c).id };
        if self.opts.check != 0 && self.is_external_forgettable(id) {
            self.mark_garbage_external_forgettable(id);
        }
        self.stats.strengthened += 1;
        assert!(unsafe { (*c).size } > 2);
        crate::LOG!(c, "removing {} and units in", lit);
        // `old_lits` is a borrowed slice: the scan only reads it and
        // `fixed()` does not mutate this clause; `kept` (assigned into
        // the clause below) and the proof `clause` copy are separate
        // Vecs built during the scan, so no owned snapshot is needed.
        let old_lits = unsafe { (*c).lits() };
        let mut clause: Vec<i32> = Vec::with_capacity(old_lits.len());
        let mut kept: Vec<i32> = Vec::with_capacity(old_lits.len());
        for &other in old_lits {
            clause.push(other);
            if other == lit {
                continue;
            }
            if self.fixed(other) != 0 {
                continue;
            }
            kept.push(other);
        }
        let new_size = kept.len() as i32;
        unsafe {
            // Copy the kept literals inline (the old 'Vec'
            // assignment left 'size' untouched; the
            // 'shrink_clause' below sets it to 'new_size').
            (*c).replace_lits(&kept);
        }
        self.shrink_clause(c, new_size);
        if self.proof != 0 {
            crate::LOG!("strengthening clause with chain");
            let proof = self.proof as *mut crate::proof::Proof;
            unsafe { (*proof).otfs_strengthen_clause(c, &clause, &self.lrat_chain) };
        }
        if !unsafe { (*c).redundant() } {
            self.mark_removed(lit);
        }
        crate::LOG!(c, "strengthened");
        if unsafe { (*c).size } == 2 {
            self.new_binary_since_dedup = true;
        }
        // TODO: external->check_shrunken_clause (c);
    }

    /// Glue recomputation for the demote branch (see header comment):
    /// like 'recompute_glue' in analyze.rs, but without requiring all
    /// literals to be assigned.
    fn vivify_recompute_glue(&mut self, c: *mut Clause) -> i32 {
        let mut res = 0;
        self.stats.clause_recompute_glue += 1;
        let stamp = self.stats.clause_recompute_glue;
        for &lit in unsafe { (*c).lits() } {
            let level = self.var(lit).level;
            if self.gtab[level as usize] == stamp {
                continue;
            }
            self.gtab[level as usize] = stamp;
            res += 1;
        }
        res
    }

    /*--------------------------------------------------------------------*/

    // Candidate clause 'subsumed' is subsumed by 'subsuming'.

    pub fn vivify_subsume_clause(&mut self, subsuming: *mut Clause, subsumed: *mut Clause) {
        assert!(subsumed != subsuming);
        self.stats.vivify_subsumed += 1;
        crate::LOG!(subsumed, "subsumed to be deleted");
        crate::LOG!(subsuming, "subsuming to be (un)deleted");
        if unsafe { (*subsumed).redundant() }
            && unsafe { (*subsuming).redundant() }
            && unsafe { (*subsumed).glue } < unsafe { (*subsuming).glue }
        {
            let glue = unsafe { (*subsumed).glue };
            self.promote_clause(subsuming, glue);
        }
        if unsafe { (*subsumed).redundant() } {
            self.stats.subsumed_redundant += 1;
            self.stats.vivify_subsumed_red += 1;
        } else {
            self.stats.subsumed_irredundant += 1;
            self.stats.vivify_subsumed_irr += 1;
        }
        if unsafe { (*subsuming).garbage() } {
            assert!(unsafe { (*subsuming).size } == 2);
            crate::LOG!(subsuming, "binary subsuming clause was already deleted, so undeleting");
            self.undelete_clause(subsuming);
        }
        if unsafe { (*subsumed).redundant() } || !unsafe { (*subsuming).redundant() } {
            self.mark_garbage(subsumed);
            return;
        }
        self.vivify_make_irredundant(subsuming);
    }

    // demoting a clause (opposite is promote from subsume.cpp)

    pub fn demote_clause(&mut self, c: *mut Clause) {
        self.stats.subsumed += 1;
        self.stats.vivify_demote += 1;
        crate::LOG!(c, "demoting");
        assert!(!unsafe { (*c).redundant() });
        self.mark_removed_clause(c, 0);
        unsafe { (*c).set_redundant(true) };
        assert!(self.stats.clauses_now_irr > 0);
        self.stats.clauses_now_irr -= 1;
        assert!(self.stats.clauses_irredundant > 0);
        self.stats.clauses_irredundant -= 1;
        self.stats.irredundant_literals -= unsafe { (*c).size } as i64;
        self.stats.clauses_now_red += 1;
        self.stats.clauses_redundant += 1;
        let size = unsafe { (*c).size };
        unsafe { (*c).glue = size - 1 };
        // ... and keep 'stats.clauses'.
    }

    pub fn undelete_clause(&mut self, c: *mut Clause) {
        unsafe {
            (*c).set_garbage(false);
            (*c).glue = 1;
        }
        self.stats.clauses_now_total += 1;
        let (redundant, size) = unsafe { ((*c).redundant(), (*c).size) };
        if redundant {
            self.stats.clauses_now_red += 1;
        } else {
            self.stats.clauses_now_irr += 1;
            self.stats.irredundant_literals += size as i64;
        }
        self.stats.garbage_literals -= size as i64;
        self.stats.garbage_clauses -= 1;
    }

    /*--------------------------------------------------------------------*/
    // For vivification we have a separate dedicated propagation routine,
    // which prefers to propagate binary clauses first.  It also uses its
    // own assignment procedure 'vivify_assign', which does not mess with
    // phase saving during search nor the conflict and other statistics
    // and further can be inlined separately here.  The propagation
    // routine needs to ignore (large) clauses which are currently
    // vivified.

    pub fn vivify_assign(&mut self, lit: i32, reason: *mut Clause) {
        self.require_mode(Mode::Vivify);
        let idx = self.vidx(lit);
        assert!(self.val(lit) == 0);
        assert!(!self.flags(idx).eliminated() || reason.is_null());
        let level = self.level;
        let trail_size = self.trail.len() as i32;
        {
            let v = self.var_mut(idx);
            v.level = level;
            v.trail = trail_size;
            v.reason = if level != 0 { reason as usize } else { 0 };
        }
        assert!((self.num_assigned as i64) < self.max_var as i64);
        self.num_assigned += 1;
        if level == 0 {
            self.learn_unit_clause(lit);
        }
        let tmp = crate::util::sign(lit) as i8;
        self.set_val(idx, tmp);
        debug_assert!(self.val(lit) > 0);
        debug_assert!(self.val(-lit) < 0);
        self.trail.push(lit);
        crate::LOG!(reason, "vivify assign {}", lit);
    }

    // Assume negated literals in candidate clause.

    pub fn vivify_assume(&mut self, lit: i32) {
        self.require_mode(Mode::Vivify);
        self.level += 1;
        let trail_size = self.trail.len() as i32;
        self.control.push(Level::new(lit, trail_size));
        crate::LOG!("vivify decide {}", lit);
        assert!(self.level > 0);
        assert!(self.propagated == self.trail.len());
        self.vivify_assign(lit, std::ptr::null_mut());
    }

    // calculate lrat_chain (for units at decision level 0)

    pub fn vivify_chain_for_units(&mut self, lit: i32, reason: *mut Clause) {
        if !self.lrat {
            return;
        }
        if self.level != 0 {
            return; // not decision level 0
        }
        assert!(self.lrat_chain.is_empty());
        for &reason_lit in unsafe { (*reason).lits() } {
            if lit == reason_lit {
                continue;
            }
            assert!(self.val(reason_lit) != 0);
            let signed_reason_lit = self.val(reason_lit) as i32 * reason_lit;
            let id = self.unit_id(signed_reason_lit);
            self.lrat_chain.push(id);
        }
        let id = unsafe { (*reason).id };
        self.lrat_chain.push(id);
    }

    // Dedicated routine similar to 'propagate' (see propagate.rs and
    // backbone_propagate in backbone.rs).  Please refer to that code for
    // more explanation on how propagation is implemented.

    pub fn vivify_propagate(&mut self, ticks: &mut i64) -> bool {
        self.require_mode(Mode::Vivify);
        assert!(!self.unsat);
        // START (propagate): time profiling is not ported yet.
        let before = self.propagated;
        self.propagated2 = self.propagated;
        loop {
            if self.propagated2 != self.trail.len() {
                let lit = -self.trail[self.propagated2];
                self.propagated2 += 1;
                crate::LOG!("vivify propagating {} over binary clauses", -lit);
                let widx = self.vlit(lit);
                *ticks += 1
                    + self.cache_lines_of(self.wtab[widx].len(), std::mem::size_of::<*const crate::watch::Watch>());
                let ws = std::mem::take(&mut self.wtab[widx]);
                for &w in ws.iter() {
                    if !w.binary() {
                        continue;
                    }
                    let b = self.val(w.blit);
                    if b > 0 {
                        continue;
                    }
                    if b < 0 {
                        self.conflict = w.clause; // but continue
                    } else {
                        *ticks += 1;
                        self.build_chain_for_units(w.blit, w.clause, false);
                        self.vivify_assign(w.blit, w.clause);
                        self.lrat_chain.clear();
                    }
                }
                self.wtab[widx] = ws;
            } else if self.conflict.is_null() && self.propagated != self.trail.len() {
                let lit = -self.trail[self.propagated];
                self.propagated += 1;
                crate::LOG!("vivify propagating {} over large clauses", -lit);
                let widx = self.vlit(lit);
                *ticks += 1 + self.cache_lines_of(self.wtab[widx].len(), std::mem::size_of::<crate::watch::Watch>());
                let mut ws = std::mem::take(&mut self.wtab[widx]);
                let eow = ws.len();
                let mut j: usize = 0;
                let mut i: usize = j;
                while i != eow {
                    let w = ws[i];
                    i += 1;
                    ws[j] = w;
                    j += 1;
                    if w.binary() {
                        continue;
                    }
                    if self.val(w.blit) > 0 {
                        continue;
                    }
                    *ticks += 1;
                    let clause = w.clause;
                    if unsafe { (*clause).garbage() } {
                        j -= 1;
                        continue;
                    }
                    let lits: *mut i32 = unsafe { (*clause).lits_mut().as_mut_ptr() };
                    let other = unsafe { *lits } ^ unsafe { *lits.add(1) } ^ lit;
                    let u = self.val(other);
                    if u > 0 {
                        ws[j - 1].blit = other;
                    } else {
                        let size = unsafe { (*clause).size } as usize;
                        let middle = unsafe { (*clause).pos } as usize;
                        let mut k = middle;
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
                            k = 2;
                            debug_assert!((unsafe { (*clause).pos } as usize) <= size);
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
                        unsafe { (*clause).pos = k as i32 };
                        debug_assert!(2 <= k);
                        debug_assert!(k <= size);
                        if v > 0 {
                            ws[j - 1].blit = r;
                        } else if v == 0 {
                            crate::LOG!(clause, "unwatch {} in", r);
                            unsafe {
                                *lits.add(0) = other;
                                *lits.add(1) = r;
                                *lits.add(k) = lit;
                            }
                            *ticks += 1;
                            self.watch_literal(r, lit, clause);
                            j -= 1;
                        } else if u == 0 {
                            if clause == self.ignore {
                                crate::LOG!("ignoring propagation due to clause to vivify");
                                continue;
                            }
                            *ticks += 1;
                            debug_assert!(v < 0);
                            self.vivify_chain_for_units(other, clause);
                            self.vivify_assign(other, clause);
                            self.lrat_chain.clear();
                        } else {
                            if clause == self.ignore {
                                crate::LOG!("ignoring conflict due to clause to vivify");
                                continue;
                            }
                            debug_assert!(u < 0);
                            debug_assert!(v < 0);
                            self.conflict = clause;
                            break;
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
                self.wtab[widx] = ws;
            } else {
                break;
            }
        }
        let delta = (self.propagated2 - before) as i64;
        self.stats.propagations_vivify += delta;
        self.stats.propagations += delta;
        if !self.conflict.is_null() {
            let _conflict = self.conflict;
            crate::LOG!(_conflict, "conflict");
        }
        self.conflict.is_null()
    }

    /*--------------------------------------------------------------------*/

    // Check whether a literal occurs less often ('vivify_more_noccs'):
    // larger occurrence count first, then positive literal first, then
    // smaller index first.

    fn vivify_more_noccs(&self, a: i32, b: i32) -> bool {
        let n = self.noccs_of(a);
        let m = self.noccs_of(b);
        if n > m {
            return true;
        }
        if n < m {
            return false;
        }
        if a == -b {
            return a > 0;
        }
        a.unsigned_abs() < b.unsigned_abs()
    }

    // Kissat-style bit-trick variant ('vivify_more_noccs_kissat'):
    // assumes 'noccs' fits in 32 bit.

    fn vivify_more_noccs_kissat(&self, a: i32, b: i32) -> bool {
        let s = self.noccs_of(a) as u32;
        let t = self.noccs_of(b) as u32;
        let vlit_diff = (self.vlit(a) as u32).wrapping_sub(self.vlit(b) as u32);
        let expr = (t.wrapping_sub(s)) | (vlit_diff & !(s.wrapping_sub(t)));
        (expr >> 31) != 0
    }

    fn vivify_cmp_more_noccs(&self, a: i32, b: i32) -> Ordering {
        if self.vivify_more_noccs(a, b) {
            Ordering::Less
        } else if self.vivify_more_noccs(b, a) {
            Ordering::Greater
        } else {
            Ordering::Equal
        }
    }

    fn vivify_cmp_more_noccs_kissat(&self, a: i32, b: i32) -> Ordering {
        if self.vivify_more_noccs_kissat(a, b) {
            Ordering::Less
        } else if self.vivify_more_noccs_kissat(b, a) {
            Ordering::Greater
        } else {
            Ordering::Equal
        }
    }

    /*--------------------------------------------------------------------*/

    pub fn flush_vivification_schedule(&mut self, schedule: &mut Vec<*mut Clause>, ticks: &mut i64) {
        *ticks += 1 + 3 * self.cache_lines_of(schedule.len(), std::mem::size_of::<*mut Clause>());
        // Upstream uses `stable_sort` here (legacy/src/vivify.cpp:384),
        // matching Rust's stable `sort_by` (identical clauses tie).
        schedule.sort_by(|&a, &b| vivify_flush_smaller_cmp(a, b));
        let mut prev: *mut Clause = std::ptr::null_mut();
        let mut subsumed: i64 = 0;
        let mut j: usize = 0;
        let mut i: usize = 0;
        while i < schedule.len() {
            *ticks += 1;
            let c = schedule[i];
            schedule[j] = c;
            j += 1;
            i += 1;
            if prev.is_null() || unsafe { (*c).size } < unsafe { (*prev).size } {
                prev = c;
                continue;
            }
            let prev_lits = unsafe { (*prev).lits() };
            let c_lits = unsafe { (*c).lits() };
            let mut k: usize = 0;
            while k < prev_lits.len() {
                if prev_lits[k] != c_lits[k] {
                    break;
                }
                k += 1;
            }
            if k == prev_lits.len() {
                crate::LOG!(c, "found subsumed");
                crate::LOG!(prev, "subsuming");
                assert!(!unsafe { (*c).garbage() });
                assert!(!unsafe { (*prev).garbage() });
                assert!(unsafe { (*c).redundant() } || !unsafe { (*prev).redundant() });
                self.mark_garbage(c);
                subsumed += 1;
                j -= 1;
            } else {
                prev = c;
            }
        }
        if subsumed != 0 {
            crate::PHASE!(
                "vivify",
                self.stats.vivifications,
                "flushed {} subsumed scheduled clauses",
                subsumed
            );
        }
        self.stats.vivify_subsumed += subsumed;
        self.stats.vivify_flushed += subsumed;
        if subsumed != 0 {
            schedule.truncate(j);
            crate::util::shrink_vector(schedule);
        } else {
            assert!(j == schedule.len());
        }
    }

    /*--------------------------------------------------------------------*/

    // Depending on whether we try to vivify redundant or irredundant
    // clauses, we schedule a clause to be vivified.

    pub fn consider_to_vivify_clause(&self, c: *mut Clause) -> bool {
        if unsafe { (*c).garbage() } {
            return false;
        }
        if self.opts.vivifyonce >= 1 && unsafe { (*c).redundant() } && unsafe { (*c).vivified() } {
            return false;
        }
        if self.opts.vivifyonce >= 2 && !unsafe { (*c).redundant() } && unsafe { (*c).vivified() } {
            return false;
        }
        if !unsafe { (*c).redundant() } {
            return true;
        }
        // likely_to_be_kept_clause is too aggressive at removing tier-3
        // clauses
        true
    }

    /*--------------------------------------------------------------------*/

    // In a strengthened clause the idea is to move non-false literals to
    // the front, followed by false literals.  Literals are further
    // sorted by reverse assignment order ('vivify_better_watch').

    fn vivify_better_watch(&self, a: i32, b: i32) -> bool {
        let av = self.val(a);
        let bv = self.val(b);
        if av >= 0 && bv < 0 {
            return true;
        }
        if av < 0 && bv >= 0 {
            return false;
        }
        self.var(a).trail > self.var(b).trail
    }

    // Common code to actually strengthen a candidate clause.  The
    // resulting strengthened clause is communicated through the global
    // 'clause'.

    pub fn vivify_strengthen(&mut self, c: *mut Clause, ticks: &mut i64) {
        assert!(!self.clause.is_empty());
        if self.clause.len() == 1 {
            self.backtrack_without_updating_phases(0);
            let unit = self.clause[0];
            crate::LOG!(c, "vivification shrunken to unit {}", unit);
            assert!(self.val(unit) == 0);
            self.assign_unit(unit);
            // lrat_chain.clear ();   done in search_assign
            self.stats.vivify_units += 1;
            let ok = self.vivify_propagate(ticks);
            if !ok {
                self.learn_empty_clause();
            }
        } else {
            let mut clause = std::mem::take(&mut self.clause);
            // Upstream `vivify_strengthen` uses unstable `std::sort`
            // with `vivify_better_watch` here (legacy/src/vivify.cpp:501).
            // Ties (equal trail positions, e.g. stale values of
            // unassigned variables in the same val category) are
            // permuted by libstdc++ introsort for >16 literals, so a
            // stable sort would produce a different watch order.
            vivify_cpp_std_sort(&mut clause, &|a: &i32, b: &i32| {
                self.vivify_better_watch(*a, *b)
            });
            self.clause = clause;

            let mut new_level = self.level;

            let lit0 = self.clause[0];
            let val0 = self.val(lit0);
            if val0 < 0 {
                let level0 = self.var(lit0).level;
                crate::LOG!("1st watch {} negative at level {}", lit0, level0);
                new_level = level0 - 1;
            }

            let lit1 = self.clause[1];
            let val1 = self.val(lit1);
            if val1 < 0 && !(val0 > 0 && self.var(lit0).level <= self.var(lit1).level) {
                let level1 = self.var(lit1).level;
                crate::LOG!("2nd watch {} negative at level {}", lit1, level1);
                new_level = level1 - 1;
            }

            assert!(new_level >= 0);
            if new_level < self.level {
                self.backtrack(new_level);
            }

            assert!(self.val(lit0) >= 0);
            assert!(self.val(lit1) >= 0
                || (self.val(lit0) > 0
                    && self.val(lit1) < 0
                    && self.var(lit0).level <= self.var(lit1).level));

            let d = self.new_clause_as(c);
            crate::LOG!(c, "before vivification");
            crate::LOG!(d, "after vivification");
            let _ = d;
        }
        self.clause.clear();
        self.mark_garbage(c);
        self.lrat_chain.clear();
        self.stats.vivify_strength += 1;
    }

    // When shortening clauses, we have to update the watched literals.
    // Actually we don't do it, and instead simply backtrack back enough.

    pub fn vivify_sort_watched(&mut self, c: *mut Clause) {
        // Upstream `vivify_sort_watched` uses unstable `std::sort`
        // with `vivify_better_watch` here (legacy/src/vivify.cpp:544);
        // see `vivify_strengthen` for why the stable sort diverges.
        let lits = unsafe { (*c).lits_mut() };
        vivify_cpp_std_sort(lits, &|a: &i32, b: &i32| {
            self.vivify_better_watch(*a, *b)
        });

        let mut new_level = self.level;

        let lit0 = unsafe { (*c).lits()[0] };
        let val0 = self.val(lit0);
        if val0 < 0 {
            let level0 = self.var(lit0).level;
            crate::LOG!("1st watch {} negative at level {}", lit0, level0);
            new_level = level0 - 1;
        }

        let lit1 = unsafe { (*c).lits()[1] };
        let val1 = self.val(lit1);
        if val1 < 0 && !(val0 > 0 && self.var(lit0).level <= self.var(lit1).level) {
            let level1 = self.var(lit1).level;
            crate::LOG!("2nd watch {} negative at level {}", lit1, level1);
            new_level = level1 - 1;
        }

        assert!(new_level >= 0);
        if new_level < self.level {
            self.backtrack_without_updating_phases(new_level);
        }

        assert!(self.val(lit0) >= 0);
        assert!(self.val(lit1) >= 0
            || (self.val(lit0) > 0
                && self.val(lit1) < 0
                && self.var(lit0).level <= self.var(lit1).level));
    }

    /*--------------------------------------------------------------------*/

    // Conflict analysis from 'start' which learns a decision only clause.

    pub fn vivify_analyze(
        &mut self,
        start: *mut Clause,
        subsumes: &mut bool,
        subsuming: &mut *mut Clause,
        candidate: *mut Clause,
        implied: i32,
        redundant: &mut bool,
    ) {
        let mut i: i32 = self.trail.len() as i32; // Start at end-of-trail.
        let mut reason: *mut Clause = start;
        assert!(!reason.is_null());
        assert!(!self.trail.is_empty());
        let mut uip: i32 = *self.trail.last().unwrap();
        let mut mark_implied: bool = implied != 0;

        while i >= 0 {
            if !reason.is_null() {
                *redundant = *redundant || unsafe { (*reason).redundant() };
                *subsumes = start != reason
                    && unsafe { (*reason).size } <= unsafe { (*start).size };
                crate::LOG!(reason, "resolving on {} with", uip);
                for &other in unsafe { (*reason).lits() } {
                    let v_level = self.var(other).level;
                    if !self.vivify_marked2_lit(other) && v_level != 0 {
                        crate::LOG!("not subsuming due to lit {}", other);
                        *subsumes = false;
                    }
                    if self.val(other) == 0 {
                        crate::LOG!("skipping unset lit {}", other);
                        continue;
                    }
                    if other == uip {
                        continue;
                    }
                    if v_level == 0 {
                        if self.flags(other).seen || !self.lrat || reason == start {
                            continue;
                        }
                        crate::LOG!("unit reason for {}", other);
                        let id = self.unit_id(-other);
                        crate::LOG!("adding unit reason {} for {}", id, crate::LOGLIT!(-other));
                        self.unit_chain.push(id);
                        self.flags_mut(other).seen = true;
                        self.analyzed.push(other);
                        continue;
                    }
                    if mark_implied && other != implied {
                        crate::LOG!("skipping non-implied literal {} on current level", other);
                        continue;
                    }
                    assert!(self.val(other) != 0);
                    if self.flags(other).seen {
                        continue;
                    }
                    crate::LOG!("pushing lit {}", other);
                    self.analyzed.push(other);
                    self.flags_mut(other).seen = true;
                }
                if reason != start && unsafe { (*reason).redundant() } {
                    let new_glue = self.recompute_glue(reason);
                    self.promote_clause(reason, new_glue);
                } else if reason != start && unsafe { (*reason).garbage() } {
                    self.undelete_clause(reason);
                }
                if *subsumes {
                    assert!(!reason.is_null());
                    crate::LOG!(reason, "clause found subsuming");
                    crate::LOG!(candidate, "clause found subsumed");
                    *subsuming = reason;
                    return;
                }
            } else {
                crate::LOG!("vivify analyzed decision {}", uip);
                self.clause.push(-uip);
            }
            mark_implied = false;

            uip = 0;
            while uip == 0 && i > 0 {
                i -= 1;
                let lit = self.trail[i as usize];
                if self.var(lit).level == 0 {
                    continue;
                }
                if self.flags(lit).seen {
                    uip = lit;
                }
            }
            if uip == 0 {
                break;
            }
            crate::LOG!("uip is {}", uip);
            let w_reason = self.var(uip).reason as *mut Clause;
            reason = w_reason;
            if self.lrat && !reason.is_null() {
                let id = unsafe { (*reason).id };
                self.lrat_chain.push(id);
            }
        }
        let _ = candidate;
    }

    /*--------------------------------------------------------------------*/
    // First decide which clause (candidate or conflict) to analyze and
    // how to do it. We also prepare the clause by removing units.

    pub fn vivify_deduce(
        &mut self,
        candidate: *mut Clause,
        conflict: *mut Clause,
        implied: i32,
        subsuming: &mut *mut Clause,
        redundant: &mut bool,
    ) {
        assert!(self.lrat_chain.is_empty());
        let mut subsumes: bool = false;
        let reason: *mut Clause;

        assert!(self.clause.is_empty());
        if implied != 0 {
            reason = candidate;
            self.vivify_mark2_clause(candidate);
            let not_implied = -implied;
            assert!(self.var(not_implied).level != 0);
            self.flags_mut(not_implied).seen = true;
            crate::LOG!("pushing implied lit {}", not_implied);
            self.analyzed.push(not_implied);
            self.clause.push(implied);
        } else {
            reason = if !conflict.is_null() { conflict } else { candidate };
            assert!(!reason.is_null());
            assert!(!unsafe { (*reason).garbage() } || unsafe { (*reason).size } == 2);
            self.vivify_mark2_clause(candidate);
            subsumes = candidate != reason;
            *redundant = unsafe { (*reason).redundant() };
            crate::LOG!(reason, "resolving with");
            if self.lrat {
                let id = unsafe { (*reason).id };
                self.lrat_chain.push(id);
            }
            for &lit in unsafe { (*reason).lits() } {
                let v_level = self.var(lit).level;
                assert!(self.val(lit) < 0);
                if v_level == 0 {
                    if !self.lrat {
                        continue;
                    }
                    crate::LOG!("adding unit {}", lit);
                    if !self.flags(lit).seen {
                        let id = self.unit_id(-lit);
                        crate::LOG!("adding unit reason {} for {}", id, crate::LOGLIT!(-lit));
                        self.unit_chain.push(id);
                    }
                    self.flags_mut(lit).seen = true;
                    self.analyzed.push(lit);
                    continue;
                }
                assert!(v_level != 0);
                if !self.vivify_marked2_lit(lit) {
                    crate::LOG!("lit {} is not marked", lit);
                    subsumes = false;
                }
                crate::LOG!("analyzing lit {}", lit);
                crate::LOG!("pushing lit {}", lit);
                self.analyzed.push(lit);
                self.flags_mut(lit).seen = true;
            }
            if reason != candidate && unsafe { (*reason).redundant() } {
                let new_glue = self.recompute_glue(reason);
                self.promote_clause(reason, new_glue);
            } else if reason != candidate && unsafe { (*reason).garbage() } {
                self.undelete_clause(reason);
            }
            if subsumes {
                assert!(candidate != reason);
                crate::LOG!(candidate, "vivify subsumed 0");
                crate::LOG!(reason, "vivify subsuming 0");
                *subsuming = reason;
                self.vivify_unmark_clause(candidate);
                if self.lrat {
                    self.lrat_chain.clear();
                }
                return;
            }
        }

        self.vivify_analyze(reason, &mut subsumes, subsuming, candidate, implied, redundant);
        self.vivify_unmark_clause(candidate);
        if subsumes {
            assert!(!subsuming.is_null());
            crate::LOG!(candidate, "vivify subsumed");
            crate::LOG!(*subsuming, "vivify subsuming");
            if self.lrat {
                self.lrat_chain.clear();
            }
        }
    }

    /*--------------------------------------------------------------------*/

    // checks whether the clause can be strengthen or not.

    pub fn vivify_shrinkable(&self, sorted: &[i32], conflict: *mut Clause) -> bool {
        crate::LOG!(conflict, "checking shrinkable");
        let mut count_implied: u32 = 0;
        for &lit in sorted {
            let value = self.val(lit);
            if value == 0 {
                crate::LOG!("vivification unassigned {}", lit);
                return true;
            }
            if value > 0 {
                crate::LOG!("vivification implied satisfied {}", lit);
                if !conflict.is_null() {
                    return true;
                }
                let old = count_implied;
                count_implied += 1;
                if old != 0 {
                    crate::LOG!("at least one implied literal with conflict thus shrinking");
                    return true;
                }
            } else {
                debug_assert!(value < 0);
                let v = self.var(lit);
                if v.level == 0 {
                    continue;
                }
                if !self.flags(lit).seen {
                    crate::LOG!("vivification non-analyzed {}", lit);
                    return true;
                }
                if v.reason != 0 {
                    crate::LOG!("vivification implied falsified {}", lit);
                    return true;
                }
            }
        }
        false
    }

    /*--------------------------------------------------------------------*/

    pub fn vivify_increment_stats(&mut self, vivifier: &Vivifier) {
        match vivifier.tier {
            VivifyMode::Tier1 => self.stats.vivify_strength_tier1 += 1,
            VivifyMode::Tier2 => self.stats.vivify_strength_tier2 += 1,
            VivifyMode::Tier3 => self.stats.vivify_strength_tier3 += 1,
            VivifyMode::Irredundant => self.stats.vivify_strength_irr += 1,
        }
    }

    /*--------------------------------------------------------------------*/

    // instantiate last literal (see the description of the hack track
    // 2023), fix the watches and backtrack two level back to make sure
    // the watches are correct.

    pub fn vivify_instantiate(
        &mut self,
        sorted: &[i32],
        c: *mut Clause,
        lrat_stack: &mut Vec<(i32, *mut Clause, bool)>,
        ticks: &mut i64,
        removed_units: bool,
    ) -> bool {
        crate::LOG!("now trying instantiation");
        self.conflict = std::ptr::null_mut();
        let lit = *sorted.last().unwrap();
        crate::LOG!("vivify instantiation");
        assert!(self.var(lit).reason == 0);
        assert!(self.var(lit).level != 0);
        assert!(self.val(lit) != 0);
        self.backtrack_without_updating_phases(self.level - 1);
        assert!(self.val(lit) == 0);
        self.stats.vivify_decisions += 1;
        self.vivify_assume(lit);
        let ok = self.vivify_propagate(ticks);
        if !ok {
            crate::LOG!(c, "instantiate success with literal {} in", lit);
            self.stats.vivify_instantiated += 1;
            // strengthen clause
            if self.lrat {
                self.clear_analyzed_literals();
                assert!(self.lrat_chain.is_empty());
                let conflict = self.conflict;
                self.vivify_build_lrat(0, c, lrat_stack);
                self.vivify_build_lrat(0, conflict, lrat_stack);
                self.clear_analyzed_literals();
            }
            let remove = lit;
            self.conflict = std::ptr::null_mut();
            self.vivify_unwatch_clause(c);
            self.backtrack_without_updating_phases(self.level - 2);
            if removed_units {
                self.vivify_strengthen_clause_and_remove_units(c, remove);
            } else {
                self.strengthen_clause(c, remove);
            }
            self.vivify_sort_watched(c);
            self.watch_clause(c);
            assert!(self.conflict.is_null());
            true
        } else {
            crate::LOG!("vivify instantiation failed");
            false
        }
    }

    /*--------------------------------------------------------------------*/

    // when we can strengthen clause c we have to build lrat.
    // uses f.seen so do not forget to clear flags afterwards.

    pub fn vivify_build_lrat(
        &mut self,
        lit: i32,
        reason: *mut Clause,
        stack: &mut Vec<(i32, *mut Clause, bool)>,
    ) {
        assert!(stack.is_empty());
        stack.push((lit, reason, false));
        while let Some((lit, reason, finished)) = stack.pop() {
            crate::LOG!("VIVIFY LRAT justifying {}", lit);
            if lit != 0 && self.flags(lit).seen {
                crate::LOG!("skipping already justified");
                continue;
            }
            if finished {
                let id = unsafe { (*reason).id };
                self.lrat_chain.push(id);
                if lit != 0 && !reason.is_null() {
                    self.flags_mut(lit).seen = true;
                    self.analyzed.push(lit);
                    assert!(self.flags(lit).seen);
                }
                continue;
            } else {
                stack.push((lit, reason, true));
            }
            for &other in unsafe { (*reason).lits() } {
                if other == lit {
                    continue;
                }
                let v_level = self.var(other).level;
                if self.flags(other).seen {
                    continue;
                }
                if v_level == 0 {
                    let id = self.unit_id(-other);
                    self.lrat_chain.push(id);
                    self.flags_mut(other).seen = true;
                    self.analyzed.push(other);
                    continue;
                }
                let v_reason = self.var(other).reason as *mut Clause;
                if v_reason != std::ptr::null_mut() {
                    crate::LOG!("VIVIFY LRAT pushing {}", other);
                    stack.push((other, v_reason, false));
                }
            }
        }
        stack.clear();
    }

    /*--------------------------------------------------------------------*/

    // Main function: try to vivify this candidate clause in the given mode.

    pub fn vivify_clause(&mut self, vivifier: &mut Vivifier, c: *mut Clause) -> bool {
        assert!(unsafe { (*c).size } > 2);
        assert!(self.analyzed.is_empty());
        assert!(self.ignore.is_null());

        unsafe {
            (*c).set_vivify(false);
            (*c).set_vivified(true);
        }
        assert!(!unsafe { (*c).garbage() });

        vivifier.ticks += 1;

        let mut sorted: Vec<i32> = std::mem::take(&mut vivifier.sorted);
        sorted.clear();
        let mut found_units = false;

        for &lit in unsafe { (*c).lits() } {
            let tmp = self.fixed(lit);
            if tmp > 0 {
                crate::LOG!(c, "satisfied by propagated unit {}", lit);
                self.mark_garbage(c);
                vivifier.sorted = sorted;
                return false;
            } else if tmp < 0 {
                found_units = true;
            } else if tmp == 0 {
                sorted.push(lit);
            }
        }

        assert!(sorted.len() > 1);
        if sorted.len() == 2 {
            crate::LOG!("skipping actual binary");
            vivifier.sorted = sorted;
            return false;
        }

        // Upstream uses unstable `std::sort` with
        // `vivify_more_noccs_kissat` here (legacy/src/vivify.cpp:932),
        // but that comparator is a total order on distinct literals
        // (larger noccs first, then smaller vlit), so the sorted
        // result is unique and this stable sort matches it exactly.
        sorted.sort_by(|&a, &b| self.vivify_cmp_more_noccs_kissat(a, b));
        debug_assert!(sorted.windows(2).all(|w| self.vivify_more_noccs(w[0], w[1]) || !self.vivify_more_noccs(w[1], w[0])));

        crate::LOG!(c, "vivification checking");
        self.stats.vivify_checks += 1;

        if self.level != 0 {
            let mut forced: i32 = 0;
            for &lit in unsafe { (*c).lits() } {
                let tmp = self.val(lit);
                if tmp < 0 {
                    continue;
                }
                if tmp > 0 && self.var(lit).reason == c as usize {
                    forced = lit;
                }
                break;
            }
            if forced != 0 {
                crate::LOG!("clause is reason forcing {}", forced);
                assert!(self.var(forced).level != 0);
                let forced_level = self.var(forced).level;
                self.backtrack_without_updating_phases(forced_level - 1);
            }

            if self.level != 0 {
                let mut l: i32 = 1;
                // Index loop over `sorted`: the body calls `backtrack`
                // but never mutates this local Vec.
                let sorted_len = sorted.len();
                for si in 0..sorted_len {
                    let lit = sorted[si];
                    assert!(self.fixed(lit) == 0);
                    let decision = self.control[l as usize].decision;
                    if -lit == decision {
                        crate::LOG!("reusing decision {} at decision level {}", decision, l);
                        self.stats.vivify_reused += 1;
                        l += 1;
                        if l > self.level {
                            break;
                        }
                    } else {
                        crate::LOG!(
                            "literal {} does not match decision {} at decision level {}",
                            lit,
                            decision,
                            l
                        );
                        self.backtrack_without_updating_phases(l - 1);
                        break;
                    }
                }
            }
            crate::LOG!("reused {} decision levels", self.level);
        }

        crate::LOG!(c, "vivification probing schedule");

        self.ignore = c;

        let mut subsume: i32 = 0;

        // Index loop over `sorted`: `vivify_assume`/`vivify_propagate`
        // never mutate this local Vec.
        let sorted_len = sorted.len();
        for si in 0..sorted_len {
            let lit = sorted[si];
            if subsume != 0 {
                break;
            }
            let tmp = self.val(lit);
            if tmp != 0 {
                assert!(self.var(lit).level != 0);
                if self.var(lit).reason == 0 {
                    crate::LOG!("skipping decision {}", lit);
                    continue;
                }
                if tmp < 0 {
                    crate::LOG!("literal {} is already false and can be removed", lit);
                    continue;
                }
                assert!(tmp > 0);
                crate::LOG!("subsumed since literal {} already true", lit);
                subsume = lit;
                break;
            }
            assert!(tmp == 0);
            self.stats.vivify_decisions += 1;
            self.vivify_assume(-lit);
            crate::LOG!("negated decision {} score {}", lit, self.noccs_of(lit));
            if !self.vivify_propagate(&mut vivifier.ticks) {
                break;
            }
        }

        if subsume != 0 {
            let mut better_subsume_trail = self.var(subsume).trail;
            for &lit in sorted.iter() {
                if self.val(lit) <= 0 {
                    continue;
                }
                let v_trail = self.var(lit).trail;
                if v_trail < better_subsume_trail {
                    crate::LOG!(
                        "improving subsume from {} at {} to {} at {}",
                        subsume,
                        better_subsume_trail,
                        lit,
                        v_trail
                    );
                    better_subsume_trail = v_trail;
                    subsume = lit;
                }
            }
        }

        let mut subsuming: *mut Clause = std::ptr::null_mut();
        let mut redundant = false;
        let level_after_assumptions = self.level;
        assert!(level_after_assumptions != 0);
        let conflict = self.conflict;
        self.vivify_deduce(c, conflict, subsume, &mut subsuming, &mut redundant);

        let res: bool;

        if self.lrat {
            let unit_chain = std::mem::take(&mut self.unit_chain);
            for id in unit_chain {
                self.lrat_chain.push(id);
            }
            self.lrat_chain.reverse();
        }

        if !subsuming.is_null() {
            assert!(c != subsuming);
            self.vivify_subsume_clause(subsuming, c);
            res = false;
        } else if self.vivify_shrinkable(&sorted, self.conflict) {
            self.vivify_increment_stats(vivifier);
            crate::LOG!("vivify succeeded, learning new clause");
            self.clear_analyzed_literals();
            crate::LOG!("learning clause");
            self.conflict = std::ptr::null_mut();
            self.vivify_strengthen(c, &mut vivifier.ticks);
            found_units = false;
            res = true;
        } else if subsume != 0 && unsafe { (*c).redundant() } {
            crate::LOG!(c, "vivification implied");
            self.mark_garbage(c);
            self.stats.vivify_implied += 1;
            res = true;
        } else if (!self.conflict.is_null() || subsume != 0)
            && !unsafe { (*c).redundant() }
            && !redundant
        {
            if self.opts.vivifydemote != 0 {
                crate::LOG!("demote clause from irredundant to redundant");
                self.demote_clause(c);
                let new_glue = self.vivify_recompute_glue(c);
                self.promote_clause(c, new_glue);
                res = false;
            } else {
                crate::LOG!(c, "vivify implied by irredundant clauses");
                self.mark_garbage(c);
                self.stats.vivify_implied += 1;
                res = true;
            }
        } else if subsume != 0 {
            crate::LOG!(c, "no vivification instantiation with implied literal {}", subsume);
            assert!(!unsafe { (*c).redundant() });
            assert!(redundant);
            res = false;
            self.stats.vivify_implied += 1;
        } else {
            assert!(self.level > 2);
            assert!(self.level as usize == sorted.len());
            crate::LOG!(c, "vivification failed on");
            self.lrat_chain.clear();
            assert!(subsume == 0);
            if subsume == 0 && self.opts.vivifyinst != 0 {
                res = self.vivify_instantiate(
                    &sorted,
                    c,
                    &mut vivifier.lrat_stack,
                    &mut vivifier.ticks,
                    found_units,
                );
                assert!(self.conflict.is_null());
            } else {
                crate::LOG!("cannot apply instantiation");
                res = false;
            }
        }

        if !self.conflict.is_null() && self.level == level_after_assumptions {
            crate::LOG!("forcing backtracking at least one level after conflict");
            self.backtrack_without_updating_phases(self.level - 1);
        }

        self.clause.clear();
        self.clear_analyzed_literals();
        self.lrat_chain.clear();
        self.conflict = std::ptr::null_mut();
        self.ignore = std::ptr::null_mut();

        if res {
            self.stats.vivified += 1;
            match vivifier.tier {
                VivifyMode::Irredundant => self.stats.vivified_irr += 1,
                VivifyMode::Tier1 => self.stats.vivified_tier1 += 1,
                VivifyMode::Tier2 => self.stats.vivified_tier2 += 1,
                VivifyMode::Tier3 => self.stats.vivified_tier3 += 1,
            }
        }

        vivifier.sorted = sorted;
        res
    }

    /*--------------------------------------------------------------------*/

    pub fn vivify_prioritize_leftovers(&mut self, tag: char, prioritized: usize, schedule: &mut Vec<*mut Clause>) {
        let _ = tag; // only used by the (no-op here) PHASE! macro
        if prioritized != 0 {
            crate::PHASE!(
                "vivify",
                self.stats.vivifications,
                "[phase {}] leftovers of {} clause",
                tag,
                prioritized
            );
        } else {
            crate::PHASE!(
                "vivify",
                self.stats.vivifications,
                "[phase {}] prioritizing all clause",
                tag
            );
            for &c in schedule.iter() {
                unsafe { (*c).set_vivify(true) };
            }
        }
        let max = self.opts.vivifyschedmax.max(0) as usize;
        if schedule.len() > max {
            if prioritized != 0 {
                let mut partitioned: Vec<*mut Clause> = Vec::with_capacity(schedule.len());
                for &c in schedule.iter() {
                    if unsafe { (*c).vivify() } {
                        partitioned.push(c);
                    }
                }
                for &c in schedule.iter() {
                    if !unsafe { (*c).vivify() } {
                        partitioned.push(c);
                    }
                }
                *schedule = partitioned;
            }
            schedule.resize(max, std::ptr::null_mut());
        }
        crate::util::shrink_vector(schedule);
    }

    pub fn vivify_initialize(&mut self, vivifier: &mut Vivifier, ticks: &mut i64) {
        let tier1 = vivifier.tier1_limit;
        let tier2 = vivifier.tier2_limit;

        self.init_noccs();

        // Disconnect all watches since we sort literals within clauses.
        assert!(self.watching());

        let mut prioritized_irred: usize = 0;
        let mut prioritized_tier1: usize = 0;
        let mut prioritized_tier2: usize = 0;
        let mut prioritized_tier3: usize = 0;
        // Snapshot-length index loop: the body pushes onto the
        // vivifier schedules and `noccs`, never onto `self.clauses`.
        let clauses_len = self.clauses.len();
        for ci in 0..clauses_len {
            let c = self.clauses[ci];
            *ticks += 1;
            if unsafe { (*c).size } == 2 {
                continue;
            }
            if !self.consider_to_vivify_clause(c) {
                continue;
            }
            let size = unsafe { (*c).size };
            let shift = 12 - size;
            let score: i64 = if shift < 1 { 1 } else { 1i64 << shift };
            for &lit in unsafe { (*c).lits() } {
                *self.noccs(lit) += score;
            }
            crate::LOG!(c, "putting clause in candidates");
            if !unsafe { (*c).redundant() } {
                vivifier.schedule_irred().push(c);
                if unsafe { (*c).vivify() } {
                    prioritized_irred += 1;
                }
            } else if unsafe { (*c).glue } <= tier1 {
                vivifier.schedule_tier1().push(c);
                if unsafe { (*c).vivify() } {
                    prioritized_tier1 += 1;
                }
            } else if unsafe { (*c).glue } <= tier2 {
                vivifier.schedule_tier2().push(c);
                if unsafe { (*c).vivify() } {
                    prioritized_tier2 += 1;
                }
            } else {
                vivifier.schedule_tier3().push(c);
                if unsafe { (*c).vivify() } {
                    prioritized_tier3 += 1;
                }
            }
            *ticks += 1;
        }

        {
            let sched = std::mem::take(&mut vivifier.schedules[3]);
            let mut sched = sched;
            self.vivify_prioritize_leftovers('x', prioritized_irred, &mut sched);
            vivifier.schedules[3] = sched;
        }
        {
            let sched = std::mem::take(&mut vivifier.schedules[0]);
            let mut sched = sched;
            self.vivify_prioritize_leftovers('u', prioritized_tier1, &mut sched);
            vivifier.schedules[0] = sched;
        }
        {
            let sched = std::mem::take(&mut vivifier.schedules[1]);
            let mut sched = sched;
            self.vivify_prioritize_leftovers('v', prioritized_tier2, &mut sched);
            vivifier.schedules[1] = sched;
        }
        {
            let sched = std::mem::take(&mut vivifier.schedules[2]);
            let mut sched = sched;
            self.vivify_prioritize_leftovers('w', prioritized_tier3, &mut sched);
            vivifier.schedules[2] = sched;
        }

        if self.opts.vivifyflush != 0 {
            self.clear_watches();
            for sched in vivifier.schedules.iter_mut() {
                *ticks += 1 + self.cache_lines_of(sched.len(), std::mem::size_of::<*mut Clause>());
                // Index loop: sorting mutates each clause's own
                // literals, never the schedule Vec being iterated.
                let sched_len = sched.len();
                for si in 0..sched_len {
                    let c = sched[si];
                    unsafe {
                        // Upstream uses unstable `std::sort` with
                        // `vivify_more_noccs` here (legacy/src/vivify.cpp:1444),
                        // but that comparator is a total order on distinct
                        // literals (larger noccs first, then positive before
                        // its negation, then smaller abs), so the stable
                        // sort gives the identical result.
                        (*c).lits_mut().sort_by(|&a, &b| self.vivify_cmp_more_noccs(a, b));
                    }
                }
                self.flush_vivification_schedule(sched, ticks);
            }
            self.connect_watches(false);
        }
        let _ = self.vivify_propagate(ticks);

        crate::PHASE!(
            "vivify",
            self.stats.vivifications,
            "[phase {}] leftovers out of {} clauses",
            'u',
            vivifier.schedules[0].len()
        );
    }

    /*--------------------------------------------------------------------*/

    pub fn vivify_round(&mut self, vivifier: &mut Vivifier, ticks_limit: i64) {
        if self.unsat {
            return;
        }
        if self.terminated_asynchronously() {
            return;
        }

        let sched_idx = vivify_schedule_index(vivifier.tier);
        let tag = vivifier.tag;

        crate::PHASE!(
            "vivify",
            self.stats.vivifications,
            "starting {} vivification round ticks limit {} with {} clauses",
            tag,
            ticks_limit,
            vivifier.schedules[sched_idx].len()
        );

        assert!(self.watching());

        let ticks = 1 + vivifier.schedules[sched_idx].len() as i64;

        if vivifier.tier != VivifyMode::Irredundant
            || self.stats.clauses_now_irr / 10 < self.stats.clauses_now_red
        {
            // Snapshot-length index loop: `vivify_create_ref` only
            // reads the clause and `noccs_of`, never this schedule.
            let schedule_len = vivifier.schedules[sched_idx].len();
            let mut refs: Vec<VivifyRef> = Vec::with_capacity(schedule_len);
            for si in 0..schedule_len {
                let c = vivifier.schedules[sched_idx][si];
                refs.push(vivify_create_ref(self, c));
            }
            let radixlim = self.opts.radixsortlim.max(0) as usize;
            vivify_msort_refs(
                radixlim,
                &mut refs,
                |r| !(r.size as u64),
                |a, b| !(a.size as u64) < !(b.size as u64),
            );
            for offset in (0..2usize).rev() {
                let off = offset;
                vivify_msort_refs(
                    radixlim,
                    &mut refs,
                    move |r| r.count[off],
                    move |a, b| a.count[off] < b.count[off],
                );
            }
            // force left-overs at the end (stable partition by '!vivify')
            let mut partitioned: Vec<VivifyRef> = Vec::with_capacity(refs.len());
            for &r in refs.iter() {
                if !r.vivify {
                    partitioned.push(r);
                }
            }
            for &r in refs.iter() {
                if r.vivify {
                    partitioned.push(r);
                }
            }
            vivifier.schedules[sched_idx] = partitioned.iter().map(|r| r.clause).collect();
            vivifier.refs_schedule.clear();
        } else {
            let sched = std::mem::take(&mut vivifier.schedules[sched_idx]);
            let mut partitioned: Vec<*mut Clause> = Vec::with_capacity(sched.len());
            for &c in sched.iter() {
                if !unsafe { (*c).vivify() } {
                    partitioned.push(c);
                }
            }
            for &c in sched.iter() {
                if unsafe { (*c).vivify() } {
                    partitioned.push(c);
                }
            }
            vivifier.schedules[sched_idx] = partitioned;
        }

        let mut checked = self.stats.vivify_checks;
        let mut subsumed = self.stats.vivify_subsumed;
        let mut strengthened = self.stats.vivify_strength;
        let mut units = self.stats.vivify_units;

        let scheduled = vivifier.schedules[sched_idx].len() as i64;
        self.stats.vivify_scheduled += scheduled;

        crate::PHASE!(
            "vivify",
            self.stats.vivifications,
            "scheduled {} clauses to be vivified {:.0}%",
            scheduled,
            crate::util::percent(scheduled as f64, self.stats.clauses_now_irr as f64)
        );

        let limit = ticks_limit - self.stats.ticks_vivify;
        assert!(limit >= 0);

        self.propagated2 = 0;
        self.propagated = 0;

        if !self.unsat && !self.propagate() {
            crate::LOG!("propagation after connecting watches in inconsistency");
            self.learn_empty_clause();
        }

        vivifier.ticks = ticks;
        let mut retry: i32 = 0;
        while !self.unsat
            && !self.terminated_asynchronously()
            && !vivifier.schedules[sched_idx].is_empty()
            && vivifier.ticks < limit
        {
            let c = vivifier.schedules[sched_idx].pop().unwrap();
            let res = self.vivify_clause(vivifier, c);
            if res
                && !unsafe { (*c).garbage() }
                && unsafe { (*c).size } > 2
                && retry < self.opts.vivifyretry
            {
                retry += 1;
                vivifier.schedules[sched_idx].push(c);
            } else {
                retry = 0;
            }
        }

        if self.level != 0 {
            self.backtrack_without_updating_phases(0);
        }

        if !self.unsat {
            let still_need = vivifier.schedules[sched_idx].len() as i64;
            if !vivifier.schedules[sched_idx].is_empty()
                && !unsafe { (*(*vivifier.schedules[sched_idx].last().unwrap())).vivify() }
            {
                let sched = std::mem::take(&mut vivifier.schedules[sched_idx]);
                for &c in sched.iter() {
                    unsafe { (*c).set_vivify(true) };
                }
                vivifier.schedules[sched_idx] = sched;
            }
            if still_need != 0 {
                crate::PHASE!(
                    "vivify",
                    self.stats.vivifications,
                    "still need to vivify {} clauses {:.02}% of {} scheduled",
                    still_need,
                    crate::util::percent(still_need as f64, scheduled as f64),
                    scheduled
                );
            } else {
                crate::PHASE!(
                    "vivify",
                    self.stats.vivifications,
                    "no previously not yet vivified clause left"
                );
            }
            crate::util::erase_vector(&mut vivifier.schedules[sched_idx]);
        }

        if !self.unsat {
            self.propagated2 = 0;
            self.propagated = 0;
            if !self.propagate() {
                crate::LOG!("propagating vivified units leads to conflict");
                self.learn_empty_clause();
            }
        }

        checked = self.stats.vivify_checks - checked;
        crate::PHASE!(
            "vivify",
            self.stats.vivifications,
            "checked {} clauses {:.02}% of {} scheduled using {} ticks",
            checked,
            crate::util::percent(checked as f64, scheduled as f64),
            scheduled,
            vivifier.ticks
        );

        subsumed = self.stats.vivify_subsumed - subsumed;
        strengthened = self.stats.vivify_strength - strengthened;
        units = self.stats.vivify_units - units;

        if units != 0 {
            crate::PHASE!(
                "vivify",
                self.stats.vivifications,
                "found {} units {:.02}% of {} checked",
                units,
                crate::util::percent(units as f64, checked as f64),
                checked
            );
        }
        if subsumed != 0 {
            crate::PHASE!(
                "vivify",
                self.stats.vivifications,
                "subsumed {} clauses {:.02}% of {} checked",
                subsumed,
                crate::util::percent(subsumed as f64, checked as f64),
                checked
            );
        }
        if strengthened != 0 {
            crate::PHASE!(
                "vivify",
                self.stats.vivifications,
                "strengthened {} clauses {:.02}% of {} checked",
                strengthened,
                crate::util::percent(strengthened as f64, checked as f64),
                checked
            );
        }

        self.stats.subsumed += subsumed;
        self.stats.strengthened += strengthened;
        self.stats.ticks_vivify += vivifier.ticks;
        self.stats.ticks += vivifier.ticks;

        let unsuccessful = (subsumed + strengthened + units) == 0;
        self.report(tag, if unsuccessful { 1 } else { 0 });
    }

    /*--------------------------------------------------------------------*/

    pub fn compute_tier_limits(&mut self, vivifier: &mut Vivifier) {
        if self.opts.vivifycalctier == 0 {
            vivifier.tier1_limit = 2;
            vivifier.tier2_limit = 6;
            return;
        }
        vivifier.tier1_limit = self.tier1[0];
        vivifier.tier2_limit = self.tier2[0];
    }

    /*--------------------------------------------------------------------*/

    // Compute the effort limit of the vivify phase.  This is the Rust
    // counterpart of the 'SET_EFFORT_LIMIT (totallimit, vivify, true)'
    // macro in legacy/src/limit.hpp.  It returns 'None' if the phase has
    // to be delayed, which corresponds to the 'return false' inside the
    // macro.
    fn vivify_effort_limit(&mut self) -> Option<i64> {
        let old_limit = self.stats.ticks_vivify;
        let ticks = self.stats.ticks_search_unstable + self.stats.ticks_search_stable;
        let last = self.last.vivify.ticks;
        let mut reference = ticks - last;
        if reference == 0 || self.stats.conflicts == 0 {
            reference = self.opts.preprocessinit as i64;
        }
        let effort = (self.opts.vivifyeffort as f64) * 1e-3;
        let mut delta = (effort * reference as f64) as i64;
        if delta == 0 {
            delta = 1;
        }
        let thresh = (self.opts.vivifythresh as i64) * (self.clauses.len() as i64);
        if delta < thresh {
            crate::VERBOSE!(
                2,
                "delaying vivify with ticklimit {} and threshold {}",
                delta,
                thresh
            );
            return None;
        }
        self.last.vivify.ticks = ticks;
        Some(old_limit + delta)
    }

    pub fn vivify(&mut self) -> bool {
        if self.unsat {
            return false;
        }
        if self.terminated_asynchronously() {
            return false;
        }
        if self.opts.vivify == 0 {
            return false;
        }
        if self.stats.clauses_now_irr == 0 {
            return false;
        }
        if self.level != 0 {
            self.backtrack(0);
        }
        assert!(self.opts.vivify != 0);
        assert!(self.level == 0);

        // SET_EFFORT_LIMIT (totallimit, vivify, true);
        let totallimit = match self.vivify_effort_limit() {
            Some(limit) => limit,
            None => return false,
        };

        self.private_steps = true;

        // MODE_SCOPE_SIMPLIFY (VIVIFY): pause Search, enter Vivify and
        // Simplify; restore saved bits afterwards.
        let saved_mode = self.mode;
        self.reset_mode(Mode::Search);
        self.set_mode(Mode::Vivify);
        self.set_mode(Mode::Simplify);
        // PROFILE_SCOPE_SIMPLIFY (vivify): profiling is not ported yet.
        self.stats.vivifications += 1;

        let mut tier1effort = if self.opts.vivifytier1 == 0 {
            0.0
        } else {
            self.opts.vivifytier1eff as f64
        };
        let mut tier2effort = if self.opts.vivifytier2 == 0 {
            0.0
        } else {
            self.opts.vivifytier2eff as f64
        };
        let mut tier3effort = if self.opts.vivifytier3 == 0 {
            0.0
        } else {
            self.opts.vivifytier3eff as f64
        };
        let mut irreffort = if self.delaying_vivify_irredundant.bumpreasons.delay()
            || self.opts.vivifyirred == 0
        {
            0.0
        } else {
            self.opts.vivifyirredeff as f64
        };
        let mut sumeffort = tier1effort + tier2effort + tier3effort + irreffort;
        if self.stats.clauses_now_red == 0 {
            tier1effort = 0.0;
            tier2effort = 0.0;
            tier3effort = 0.0;
        }
        if sumeffort == 0.0 {
            sumeffort = 1.0;
            irreffort = 1.0;
        }
        let total = totallimit - self.stats.ticks_vivify;

        crate::PHASE!(
            "vivify",
            self.stats.vivifications,
            "vivification limit of {} ticks",
            total
        );
        let mut vivifier = Vivifier::new(VivifyMode::Tier1);
        self.compute_tier_limits(&mut vivifier);

        if vivifier.tier1_limit == vivifier.tier2_limit {
            tier1effort += tier2effort;
            tier2effort = 0.0;
            crate::LOG!("vivification tier1 matches tier2 thus using tier2 budget for tier1");
        }
        let mut init_ticks: i64 = 0;
        self.vivify_initialize(&mut vivifier, &mut init_ticks);
        self.stats.ticks_vivify += init_ticks;
        self.stats.ticks += init_ticks;
        let mut limit = self.stats.ticks_vivify;
        let shared_effort = (init_ticks as f64 / 4.0) as i64;
        if self.opts.vivifytier1 != 0 {
            set_vivifier_mode(&mut vivifier, VivifyMode::Tier1);
            if limit < self.stats.ticks_vivify {
                limit = self.stats.ticks_vivify;
            }
            let effort = ((total as f64 * tier1effort) / sumeffort) as i64;
            limit += effort;
            if limit - shared_effort > self.stats.ticks_vivify {
                limit -= shared_effort;
                assert!(limit >= 0);
                self.vivify_round(&mut vivifier, limit);
            } else {
                crate::LOG!("building the schedule already used our entire ticks budget for tier1");
            }
        }

        if !self.unsat && tier2effort != 0.0 {
            crate::util::erase_vector(&mut vivifier.schedules[0]);
            if limit < self.stats.ticks_vivify {
                limit = self.stats.ticks_vivify;
            }
            let effort = ((total as f64 * tier2effort) / sumeffort) as i64;
            limit += effort;
            if limit - shared_effort > self.stats.ticks_vivify {
                limit -= shared_effort;
                assert!(limit >= 0);
                set_vivifier_mode(&mut vivifier, VivifyMode::Tier2);
                self.vivify_round(&mut vivifier, limit);
            } else {
                crate::LOG!("building the schedule already used our entire ticks budget for tier2");
            }
        }

        if !self.unsat && tier3effort != 0.0 {
            crate::util::erase_vector(&mut vivifier.schedules[1]);
            if limit < self.stats.ticks_vivify {
                limit = self.stats.ticks_vivify;
            }
            let effort = ((total as f64 * tier3effort) / sumeffort) as i64;
            limit += effort;
            if limit - shared_effort > self.stats.ticks_vivify {
                limit -= shared_effort;
                assert!(limit >= 0);
                set_vivifier_mode(&mut vivifier, VivifyMode::Tier3);
                self.vivify_round(&mut vivifier, limit);
            } else {
                crate::LOG!("building the schedule already used our entire ticks budget for tier3");
            }
        }

        if !self.unsat && irreffort != 0.0 {
            crate::util::erase_vector(&mut vivifier.schedules[2]);
            if limit < self.stats.ticks_vivify {
                limit = self.stats.ticks_vivify;
            }
            let effort = ((total as f64 * irreffort) / sumeffort) as i64;
            limit += effort;
            if limit - shared_effort > self.stats.ticks_vivify {
                limit -= shared_effort;
                assert!(limit >= 0);
                set_vivifier_mode(&mut vivifier, VivifyMode::Irredundant);
                let old = self.stats.vivify_strength_irr;
                let old_tried = self.stats.vivify_checks;
                self.vivify_round(&mut vivifier, limit);
                let vivify_tried = self.stats.vivify_checks - old_tried;
                let vivified = self.stats.vivify_strength_irr - old;
                let mut vivifyirredbumpdel: u32 = self.opts.vivifyirredbumpdel as u32;
                if vivifyirredbumpdel == 1
                    && crate::util::relative(vivified as f64, vivify_tried as f64) < 0.01
                {
                    vivifyirredbumpdel = 0;
                }
                if vivifyirredbumpdel != 0 {
                    self.delaying_vivify_irredundant.bumpreasons.bump_delay();
                } else {
                    self.delaying_vivify_irredundant.bumpreasons.reduce_delay();
                }
            } else {
                self.delaying_vivify_irredundant.bumpreasons.bump_delay();
                crate::LOG!("building the schedule already used our entire ticks budget for irredundant");
            }
        }

        self.reset_noccs();

        self.private_steps = false;
        assert!(self.ignore.is_null());

        self.mode = saved_mode;
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::flags::Flags;
    use crate::var::Var;

    fn new_internal(max_var: i32) -> Internal {
        let mut internal = Internal::default();
        let nvars = (max_var + 1) as usize;
        internal.max_var = max_var;
        internal.vsize = nvars;
        let vals = vec![0i8; 2 * nvars].into_boxed_slice();
        internal.vals = unsafe { (Box::into_raw(vals) as *mut i8).offset(nvars as isize) };
        internal.marks = vec![0i8; nvars];
        internal.ftab = vec![Flags::default(); nvars];
        internal.vtab = vec![Var::default(); nvars];
        internal.btab = vec![0; nvars];
        internal.stab = vec![0.0; nvars];
        internal.gtab = vec![0; nvars + 2];
        internal.phases.saved = vec![-1i8; nvars];
        internal.phases.forced = vec![0i8; nvars];
        internal.phases.target = vec![0i8; nvars];
        internal.phases.best = vec![0i8; nvars];
        internal.phases.prev = vec![0i8; nvars];
        for f in internal.ftab.iter_mut() {
            f.status = Flags::ACTIVE;
        }
        internal.stats.vars_active = max_var as i64;
        internal.init_watches();
        internal.opts.quiet = 1;
        internal.set_mode(Mode::Vivify);
        internal
    }

    fn add_clause(
        internal: &mut Internal,
        redundant: bool,
        glue: i32,
        literals: Vec<i32>,
    ) -> *mut Clause {
        internal.clause_id += 1;
        let id = internal.clause_id;
        let c = Clause::new_alloc(id, redundant, glue, &literals);
        let size = unsafe { (*c).size };
        internal.clauses.push(c);
        internal.stats.clauses_now_total += 1;
        internal.stats.clauses += 1;
        if redundant {
            internal.stats.clauses_now_red += 1;
            internal.stats.clauses_redundant += 1;
        } else {
            internal.stats.irredundant_literals += size as i64;
            internal.stats.clauses_now_irr += 1;
            internal.stats.clauses_irredundant += 1;
        }
        internal.watch_clause(c);
        c
    }

    fn drop_clauses(internal: &mut Internal) {
        let clauses = internal.clauses.clone();
        for c in clauses {
            unsafe { crate::clause::Clause::free_alloc(c) };
        }
        internal.clauses.clear();
    }

    fn literals_of(c: *mut Clause) -> Vec<i32> {
        unsafe { (*c).lits().to_vec() }
    }

    #[test]
    fn test_flush_vivification_schedule_removes_identical() {
        let mut internal = new_internal(3);
        let a = add_clause(&mut internal, false, 0, vec![1, 2, 3]);
        let b = add_clause(&mut internal, false, 0, vec![1, 2, 3]);
        let mut schedule = vec![a, b];
        let mut ticks: i64 = 0;
        internal.flush_vivification_schedule(&mut schedule, &mut ticks);
        assert_eq!(schedule.len(), 1);
        assert_eq!(schedule[0], a);
        assert!(!unsafe { (*a).garbage() });
        assert!(unsafe { (*b).garbage() });
        assert_eq!(internal.stats.vivify_subsumed, 1);
        assert_eq!(internal.stats.vivify_flushed, 1);
        assert!(ticks > 0);
        drop_clauses(&mut internal);
    }

    #[test]
    fn test_vivify_clause_strengthens_via_conflict() {
        // Candidate (1 2 3) with binaries (1 4) and (2 -4):
        // assuming -1 implies 4 and then 2, which leads to the
        // learned clause (2 1) replacing the candidate.
        let mut internal = new_internal(4);
        let c = add_clause(&mut internal, false, 0, vec![1, 2, 3]);
        add_clause(&mut internal, false, 0, vec![1, 4]);
        add_clause(&mut internal, false, 0, vec![2, -4]);
        internal.init_noccs();
        let mut vivifier = Vivifier::new(VivifyMode::Tier1);
        assert!(internal.vivify_clause(&mut vivifier, c));
        assert!(unsafe { (*c).garbage() });
        assert!(unsafe { (*c).vivified() });
        assert!(!unsafe { (*c).vivify() });
        assert_eq!(internal.stats.vivify_checks, 1);
        assert_eq!(internal.stats.vivify_strength, 1);
        assert_eq!(internal.stats.vivify_strength_tier1, 1);
        assert_eq!(internal.stats.vivified_tier1, 1);
        // The strengthened clause (2 1) has its first watch (2)
        // satisfied, so vivify_strengthen does not backtrack at all.
        assert_eq!(internal.level, 1);
        assert!(internal.ignore.is_null());
        assert!(internal.conflict.is_null());
        assert!(internal.analyzed.is_empty());
        // A new (strengthened) clause was learned.
        let last = *internal.clauses.last().unwrap();
        assert_ne!(last, c);
        assert_eq!(literals_of(last), vec![2, 1]);
        assert_eq!(unsafe { (*last).size }, 2);
        drop_clauses(&mut internal);
    }

    #[test]
    fn test_vivify_clause_subsumes_via_binary() {
        // Candidate (1 2 3) with binary (1 2): assuming -1 implies 2,
        // so the binary clause subsumes the candidate.
        let mut internal = new_internal(3);
        let c = add_clause(&mut internal, false, 0, vec![1, 2, 3]);
        let bin = add_clause(&mut internal, false, 0, vec![1, 2]);
        internal.init_noccs();
        let mut vivifier = Vivifier::new(VivifyMode::Irredundant);
        assert!(!internal.vivify_clause(&mut vivifier, c));
        assert!(unsafe { (*c).garbage() });
        assert!(!unsafe { (*bin).garbage() });
        assert_eq!(internal.stats.vivify_subsumed, 1);
        assert_eq!(internal.stats.vivify_subsumed_irr, 1);
        assert_eq!(internal.stats.subsumed_irredundant, 1);
        assert_eq!(internal.stats.vivify_strength, 0);
        // vivify_clause leaves the assumption levels in place for
        // reuse by the next candidate (vivify_round backtracks).
        assert_eq!(internal.level, 1);
        assert!(internal.ignore.is_null());
        assert!(internal.analyzed.is_empty());
        drop_clauses(&mut internal);
    }

    #[test]
    fn test_vivify_clause_skips_binary_candidate() {
        let mut internal = new_internal(3);
        let c = add_clause(&mut internal, false, 0, vec![1, 2, 3]);
        internal.init_noccs();
        // Fix literal 3 to false at root level: the remaining sorted
        // literals are [1, 2], so vivify_clause returns false without
        // strengthening (and without counting a check).
        internal.set_val(3, -1);
        internal.var_mut(3).level = 0;
        let mut vivifier = Vivifier::new(VivifyMode::Tier1);
        assert!(!internal.vivify_clause(&mut vivifier, c));
        assert!(!unsafe { (*c).garbage() });
        assert_eq!(internal.stats.vivify_checks, 0);
        drop_clauses(&mut internal);
    }

    #[test]
    fn test_vivify_end_to_end_strengthens_irredundant() {
        let mut internal = new_internal(4);
        let c = add_clause(&mut internal, false, 0, vec![1, 2, 3]);
        add_clause(&mut internal, false, 0, vec![1, 4]);
        add_clause(&mut internal, false, 0, vec![2, -4]);
        assert!(internal.vivify());
        assert!(unsafe { (*c).garbage() });
        assert_eq!(internal.stats.vivifications, 1);
        assert_eq!(internal.stats.vivify_checks, 1);
        assert_eq!(internal.stats.vivify_strength_irr, 1);
        assert_eq!(internal.stats.vivified_irr, 1);
        assert_eq!(internal.level, 0);
        assert!(!internal.unsat);
        assert!(internal.ignore.is_null());
        assert!(!internal.in_mode(Mode::Simplify));
        assert!(internal.ntab.is_empty());
        drop_clauses(&mut internal);
    }

    #[test]
    fn test_cpp_std_sort_matches_libstdcxx_vivify_refs() {
        // The 18 tier-3 candidate refs of the second vivification round
        // on `r4n250_s615` (8,957 conflicts), in schedule order:
        // (clause id, size, count[0], count[1]).  Upstream `MSORT`
        // sorts these with `std::sort` (18 <= radixsortlim=32), whose
        // unstable permutation of the two clauses tied on both counts
        // (11180 and 11187) puts 11180 last.  A stable sort instead
        // pops 11187 first, which changes decision reuse, the round's
        // tick consumption (13021 vs upstream 12838) and, downstream,
        // the whole search trajectory (91,026 vs upstream 28,010
        // conflicts).  The expected order below is the one produced
        // by libstdc++ `std::sort` on this exact input.
        #[derive(Clone)]
        struct Ref {
            cid: i64,
            size: u64,
            count: [u64; 2],
        }
        let data: [(i64, u64, u64, u64); 18] = [
            (11182, 46, 37688338022403, 36764920054225),
            (11176, 46, 37688338022403, 36764920054225),
            (11183, 43, 37688338022403, 36764920054225),
            (11172, 39, 37688338022403, 36726265348201),
            (11169, 41, 37688338022403, 36726265348201),
            (11163, 37, 37688338022403, 36726265348201),
            (11173, 43, 37688338022403, 36726265348201),
            (11154, 42, 37688338022403, 36399847833720),
            (11151, 32, 37688338022403, 36399847833720),
            (11153, 39, 37688338022403, 36399847833720),
            (11144, 37, 37688338022403, 36399847833720),
            (11149, 36, 37688338022403, 36399847833720),
            (11147, 37, 37688338022403, 36399847833720),
            (11135, 38, 37688338022403, 36399847833720),
            (11109, 31, 37688338022403, 36399847833720),
            (11187, 37, 39904541147158, 37688338022403),
            (11180, 44, 39904541147158, 37688338022403),
            (11158, 35, 36399847833720, 36223754174559),
        ];
        let mut refs: Vec<Ref> = data
            .iter()
            .map(|&(cid, size, c0, c1)| Ref {
                cid,
                size,
                count: [c0, c1],
            })
            .collect();
        vivify_cpp_std_sort(&mut refs, &|a: &Ref, b: &Ref| !(a.size) < !(b.size));
        for offset in (0..2usize).rev() {
            vivify_cpp_std_sort(&mut refs, &|a: &Ref, b: &Ref| a.count[offset] < b.count[offset]);
        }
        let order: Vec<i64> = refs.iter().map(|r| r.cid).collect();
        assert_eq!(
            order,
            vec![
                11158, 11135, 11182, 11183, 11176, 11173, 11169, 11163, 11172, 11154, 11153,
                11144, 11147, 11149, 11151, 11109, 11187, 11180
            ]
        );
        // Popped from the back: 11180 first, then 11187.
        assert_eq!(refs[refs.len() - 1].cid, 11180);
        assert_eq!(refs[refs.len() - 2].cid, 11187);
    }

    #[test]
    fn test_cpp_std_sort_sorts_various_patterns() {
        // Sortedness (by key) for deterministic pseudo-random inputs
        // with heavy key ties, plus degenerate patterns.  (Exact tie
        // order is pinned by the libstdc++ permutation test above.)
        let mut state: u64 = 0x853c_49e6_748f_ea9b;
        let mut next = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        for &n in &[0usize, 1, 2, 3, 15, 16, 17, 31, 32, 33, 64, 100, 257] {
            for trial in 0..6 {
                let modulus: u64 = [1, 2, 3, 7, 1000, u64::MAX][trial];
                let mut v: Vec<(u64, u64)> = (0..n as u64)
                    .map(|i| (next() % modulus.max(1), i))
                    .collect();
                vivify_cpp_std_sort(&mut v, &|a: &(u64, u64), b: &(u64, u64)| a.0 < b.0);
                assert!(
                    v.windows(2).all(|w| w[0].0 <= w[1].0),
                    "not sorted: n={n} trial={trial}"
                );
            }
        }
        // Reverse-sorted and all-equal inputs.
        let mut v: Vec<(u64, u64)> = (0..100u64).map(|i| (100 - i, i)).collect();
        vivify_cpp_std_sort(&mut v, &|a: &(u64, u64), b: &(u64, u64)| a.0 < b.0);
        assert!(v.windows(2).all(|w| w[0].0 <= w[1].0) && v[0].0 == 1 && v[99].0 == 100);
        let mut v: Vec<(u64, u64)> = (0..100u64).map(|i| (42, i)).collect();
        vivify_cpp_std_sort(&mut v, &|a: &(u64, u64), b: &(u64, u64)| a.0 < b.0);
        assert!(v.iter().all(|p| p.0 == 42) && v.len() == 100);
    }

    #[test]
    fn test_cpp_std_sort_matches_libstdcxx_better_watch() {
        // Pin the unstable tie permutation of libstdc++ `std::sort`
        // for the `vivify_better_watch` comparator shape used by
        // `vivify_strengthen`/`vivify_sort_watched` (cat 0 = val >= 0,
        // cat 1 = val < 0; within a category, larger trail first).
        // The expected orders below were produced by g++ 13.3
        // `std::sort` on these exact inputs.  A stable sort would
        // instead preserve input order within the tie groups (for
        // the all-equal case, the identity permutation), changing
        // the watch order of strengthened clauses with >16 literals.
        #[derive(Clone)]
        struct Elem {
            id: i64,
            cat: i64,
            trail: i64,
        }
        fn better(a: &Elem, b: &Elem) -> bool {
            if a.cat != b.cat {
                return a.cat < b.cat;
            }
            a.trail > b.trail
        }
        // Tie-heavy case, n = 20 (> 16, so introsort partitioning
        // permutes the tied elements).
        let input1: [(i64, i64, i64); 20] = [
            (0, 0, 2), (1, 0, 0), (2, 0, 13), (3, 0, 8), (4, 0, 3), (5, 0, 0),
            (6, 0, 8), (7, 0, 3), (8, 0, 5), (9, 0, 8), (10, 1, 0), (11, 0, 21),
            (12, 1, 8), (13, 0, 5), (14, 0, 2), (15, 0, 0), (16, 0, 2), (17, 0, 5),
            (18, 0, 5), (19, 0, 0),
        ];
        let mut v: Vec<Elem> = input1
            .iter()
            .map(|&(id, cat, trail)| Elem { id, cat, trail })
            .collect();
        vivify_cpp_std_sort(&mut v, &|a: &Elem, b: &Elem| better(a, b));
        let order: Vec<i64> = v.iter().map(|e| e.id).collect();
        assert_eq!(
            order,
            vec![11, 2, 3, 6, 9, 8, 18, 17, 13, 4, 7, 0, 14, 16, 1, 19, 15, 5, 12, 10]
        );
        // All-equal keys, n = 33: every element ties, so the result
        // is purely libstdc++ introsort's unstable permutation.
        let mut v: Vec<Elem> = (0..33)
            .map(|id| Elem {
                id,
                cat: 0,
                trail: 7,
            })
            .collect();
        vivify_cpp_std_sort(&mut v, &|a: &Elem, b: &Elem| better(a, b));
        let order: Vec<i64> = v.iter().map(|e| e.id).collect();
        assert_eq!(
            order,
            vec![
                25, 17, 18, 19, 20, 21, 22, 23, 24, 16, 26, 27, 28, 29, 30, 31, 32, 0, 15,
                14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1
            ]
        );
    }

    /*--------------------------------------------------------------------*/
    // Regression test for the ternary effort-limit fix in
    // `ternary.rs` (`steps_limit = limit - ticks_ternary`, as in
    // legacy/src/ternary.cpp:395-398).  With the inverted subtraction
    // `steps_limit` was negative and `ternary()` never entered a
    // round, so no ternary resolvents were ever derived; on
    // `rand3_n250_s9` upstream derives 55 ternary resolvents in its
    // first successful ternary round (6,020 conflicts), and without
    // them the Rust search trajectory diverged from that point on
    // (22,709 vs upstream 12,910 conflicts), taking the later vivify
    // rounds with it.  A direct unit test is used (rather than a
    // whole-instance conflict count) because upstream's dedup guard
    // is itself `#ifndef NDEBUG` (legacy/src/deduplicate.cpp:29-31),
    // so debug and release solver trajectories legitimately differ.

    #[test]
    fn test_ternary_derives_binary_resolvent() {
        let mut internal = new_internal(3);
        let c = add_clause(&mut internal, false, 0, vec![1, 2, 3]);
        let d = add_clause(&mut internal, false, 0, vec![1, 2, -3]);
        for idx in [1, 2, 3] {
            internal.flags_mut(idx).ternary = true;
        }
        internal.stats.mark_ternary = 1;
        internal.stats.ticks_search_unstable = 10_000_000;
        assert!(internal.ternary());
        assert_eq!(internal.stats.ternary_htrs, 1);
        assert_eq!(internal.stats.ternary_htrs_binary, 1);
        assert_eq!(internal.stats.ternary_htrs_ternary, 0);
        assert!(unsafe { (*c).garbage() });
        assert!(unsafe { (*d).garbage() });
        let resolvents: Vec<&Clause> = internal
            .clauses
            .iter()
            .filter(|&&p| !unsafe { (*p).garbage() } && unsafe { (*p).size } == 2)
            .map(|&p| unsafe { &*p })
            .collect();
        assert_eq!(resolvents.len(), 1);
        assert_eq!(resolvents[0].lits(), &[1, 2]);
        drop_clauses(&mut internal);
    }

    #[test]
    fn test_consider_to_vivify_clause_once() {
        let mut internal = new_internal(3);
        let c = add_clause(&mut internal, false, 0, vec![1, 2, 3]);
        assert!(internal.consider_to_vivify_clause(c));
        unsafe { (*c).set_vivified(true) };
        internal.opts.vivifyonce = 1;
        // vivifyonce=1 only skips redundant clauses.
        assert!(internal.consider_to_vivify_clause(c));
        internal.opts.vivifyonce = 2;
        assert!(!internal.consider_to_vivify_clause(c));
        unsafe { (*c).set_garbage(true) };
        assert!(!internal.consider_to_vivify_clause(c));
        drop_clauses(&mut internal);
    }
}
