// Ported from legacy/src/decompose.cpp and legacy/src/decompose.hpp

use crate::clause::{Clause, ClauseRef};
use crate::internal::Internal;

pub const TRAVERSED: u32 = u32::MAX;

/// The 'DFS' struct of legacy/src/decompose.hpp.
///
/// It keeps the depth first search index of a literal, the minimum reachable
/// depth first search index and (for LRAT proofs) the binary clause which
/// implied the literal.
#[derive(Clone, Copy)]
pub struct DFS {
    pub idx: u32,
    pub min: u32,
    pub parent: *mut Clause,
}

impl DFS {
    pub fn new() -> Self {
        DFS {
            idx: 0,
            min: 0,
            parent: std::ptr::null_mut(),
        }
    }
}

impl Default for DFS {
    fn default() -> Self {
        Self::new()
    }
}

// The 'DFS' array is passed around as a raw pointer (just as in the C++
// code) and thus the following small helpers are used to access its entries.

#[inline]
unsafe fn dfs_idx(dfs: *mut DFS, idx: usize) -> u32 {
    (*dfs.add(idx)).idx
}

#[inline]
unsafe fn dfs_min(dfs: *mut DFS, idx: usize) -> u32 {
    (*dfs.add(idx)).min
}

#[inline]
unsafe fn dfs_set_idx(dfs: *mut DFS, idx: usize, value: u32) {
    (*dfs.add(idx)).idx = value;
}

#[inline]
unsafe fn dfs_set_min(dfs: *mut DFS, idx: usize, value: u32) {
    (*dfs.add(idx)).min = value;
}

#[inline]
unsafe fn dfs_parent(dfs: *mut DFS, idx: usize) -> *mut Clause {
    (*dfs.add(idx)).parent
}

#[inline]
unsafe fn dfs_set_parent(dfs: *mut DFS, idx: usize, parent: *mut Clause) {
    (*dfs.add(idx)).parent = parent;
}

/// State of one 'decompose' round.
///
/// The C++ implementation does not have an equivalent helper class.  There
/// the state of a round is kept in local variables of
/// 'Internal::decompose_round' (the 'dfs' and 'reprs' arrays, the
/// 'dfs_chains' and the two working stacks), while the entries of the 'dfs'
/// array are stored in the 'DFS' struct of 'decompose.hpp'.  This structure
/// bundles the state which is shared between the individual procedures of a
/// round.
pub struct Decomposer {
    /// Depth first search information for all literals.
    pub dfs: Box<[DFS]>,
    /// The representative of a literal (zero if not yet computed).
    pub reprs: Vec<i32>,
    /// The chains of binary clauses used to justify the LRAT proofs.
    pub dfs_chains: Vec<Vec<*mut Clause>>,
    /// The depth first search working stack.
    pub work: Vec<i32>,
    /// The stack collecting the members of one strongly connected component.
    pub scc: Vec<i32>,
    /// The depth first search index counter.
    pub dfs_idx: u32,
    /// The number of substituted literals.
    pub substituted: i32,
    /// The number of non-trivial strongly connected components.
    pub non_trivial_sccs: i32,
}

impl Decomposer {
    pub fn new(max_var: i32) -> Self {
        let size = 2 * (1 + std::cmp::max(max_var, 0) as usize);
        Decomposer {
            dfs: vec![DFS::new(); size].into_boxed_slice(),
            reprs: vec![0; size],
            dfs_chains: vec![Vec::new(); size],
            work: Vec::new(),
            scc: Vec::new(),
            dfs_idx: 0,
            substituted: 0,
            non_trivial_sccs: 0,
        }
    }

    /// The raw pointer to the 'DFS' array (as used in the C++ code).
    pub fn dfs_ptr(&mut self) -> *mut DFS {
        self.dfs.as_mut_ptr()
    }
}

impl Internal {
    /*------------------------------------------------------------------------*/

    // During 'decompose' we ignore literals for which we already built LRAT
    // chains ('mark_decomposed' and friends in legacy/src/internal.hpp).

    pub fn mark_decomposed(&mut self, lit: i32) {
        let bit = crate::util::bign(lit) as u8;
        {
            let f = self.flags_mut(lit);
            debug_assert!((f.marked_signed & bit) == 0);
            f.marked_signed |= bit;
        }
        self.sign_marked.push(lit);
    }

    pub fn unmark_decomposed(&mut self, lit: i32) {
        let bit = crate::util::bign(lit) as u8;
        self.flags_mut(lit).marked_signed &= !bit;
    }

    pub fn marked_decomposed(&self, lit: i32) -> bool {
        let bit = crate::util::bign(lit) as u8;
        (self.flags(lit).marked_signed & bit) != 0
    }

    /*------------------------------------------------------------------------*/

    pub fn decompose_analyze_binary_chain(&mut self, dfs: *mut DFS, from: i32) {
        if !self.lrat {
            return;
        }
        crate::LOG!("binary chain starting at {}", from);
        let reason = unsafe { dfs_parent(dfs, self.vlit(from)) };
        if reason.is_null() {
            return;
        }
        // SAFETY: 'reason' is a live reason clause owned by the solver;
        // only its header and first two literals are read.
        let reason = unsafe { ClauseRef::from_raw(reason) };
        debug_assert!(reason.size() == 2);
        self.mini_chain.push(reason.id());
        let (l0, l1) = (reason.lit(0), reason.lit(1));
        let mut other = l0;
        other = if other == from { -l1 } else { -other };
        if self.flags(other).seen {
            return;
        }
        self.flags_mut(other).seen = true;
        self.analyzed.push(other);
        self.decompose_analyze_binary_chain(dfs, other);
    }

    /*------------------------------------------------------------------------*/

    pub fn decompose_analyze_binary_clauses(
        &mut self,
        dfs: *mut DFS,
        from: i32,
    ) -> Vec<*mut Clause> {
        let mut result: Vec<*mut Clause> = Vec::new();
        crate::LOG!("binary chain starting at {}", from);
        let mut from = from;
        let mut reason = unsafe { dfs_parent(dfs, self.vlit(from)) };
        while !reason.is_null() {
            result.push(reason);
            // SAFETY: 'reason' is a live reason clause owned by the
            // solver; only its header and first two literals are read.
            let reason_ref = unsafe { ClauseRef::from_raw(reason) };
            debug_assert!(reason_ref.size() == 2);
            let (l0, l1) = (reason_ref.lit(0), reason_ref.lit(1));
            let mut other = l0;
            other = if other == from { -l1 } else { -other };
            if self.flags(other).seen {
                break;
            }
            self.flags_mut(other).seen = true;
            self.analyzed.push(other);
            from = other;
            reason = unsafe { dfs_parent(dfs, self.vlit(from)) };
        }
        result
    }

    /*------------------------------------------------------------------------*/

    pub fn decompose_conflicting_scc_lrat(&mut self, dfs: *mut DFS, scc: &mut Vec<i32>) {
        if !self.lrat {
            return;
        }
        debug_assert!(self.lrat_chain.is_empty());
        debug_assert!(self.mini_chain.is_empty());
        // Index loops: the body pushes to `analyzed`/`lrat_chain`/
        // `mini_chain` on `self`, never to `scc` or (during the rev
        // loop) to `mini_chain` itself.
        let scc_len = scc.len();
        for si in 0..scc_len {
            let lit = scc[si];
            if self.flags(lit).seen {
                return;
            }
            self.flags_mut(lit).seen = true;
            self.analyzed.push(lit);
            self.decompose_analyze_binary_chain(dfs, lit);
            for mi in (0..self.mini_chain.len()).rev() {
                let p = self.mini_chain[mi];
                self.lrat_chain.push(p);
            }
            self.mini_chain.clear();
        }
        self.clear_analyzed_literals();
    }

    /*------------------------------------------------------------------------*/

    pub fn build_lrat_for_clause(&mut self, dfs_chains: &Vec<Vec<*mut Clause>>, invert: bool) {
        debug_assert!(self.lrat);
        crate::LOG!("building chain for not subsumed clause");
        debug_assert!(self.lrat_chain.is_empty());
        debug_assert!(self.sign_marked.is_empty());
        // build chain for each replaced literal
        // Index loop over `self.clause`: the body pushes only to
        // `sign_marked`/`lrat_chain`/`mini_chain`/`analyzed`.
        let clause_len = self.clause.len();
        for cli in 0..clause_len {
            let lit = self.clause[cli];
            let mut other = lit;
            if self.val(other) > 0 {
                if self.marked_decomposed(other) {
                    continue;
                }
                self.mark_decomposed(other);
                let id = self.unit_id(other);
                self.lrat_chain.push(id);
                continue;
            }
            debug_assert!(self.mini_chain.is_empty());
            // Capture the chain (index + length) *before* the loop:
            // `other` advances along the chain inside the body, so
            // re-deriving `vlit(other)` per iteration would switch
            // chains. The chain Vec itself is never mutated here.
            let chain_idx = self.vlit(other);
            let chain_len = dfs_chains[chain_idx].len();
            for chi in 0..chain_len {
                let p = dfs_chains[chain_idx][chi];
                if self.marked_decomposed(other) {
                    continue;
                }
                self.mark_decomposed(other);
                // SAFETY: 'p' is a live binary chain clause owned by the
                // solver; only its first two literals and id are read.
                let p_ref = unsafe { ClauseRef::from_raw(p) };
                let (l0, l1) = (p_ref.lit(0), p_ref.lit(1));
                let mut implied = l0;
                implied = if implied == other { -l1 } else { -implied };
                crate::LOG!("ADDED {} -> {} ({})", implied, other, p_ref.id());
                other = implied;
                self.mini_chain.push(p_ref.id());
                if self.val(implied) <= 0 {
                    continue;
                }
                if self.marked_decomposed(implied) {
                    break;
                }
                self.mark_decomposed(implied);
                let id = self.unit_id(implied);
                self.mini_chain.push(id);
                break;
            }
            if invert {
                for mi in (0..self.mini_chain.len()).rev() {
                    let p = self.mini_chain[mi];
                    self.lrat_chain.push(p);
                }
            } else {
                for mi in 0..self.mini_chain.len() {
                    let p = self.mini_chain[mi];
                    self.lrat_chain.push(p);
                }
            }
            self.mini_chain.clear();
        }
        self.clear_sign_marked_literals();
    }

    /*------------------------------------------------------------------------*/

    pub fn clear_sign_marked_literals(&mut self) {
        crate::LOG!("clearing {} marked literals", self.sign_marked.len());
        let marked_len = self.sign_marked.len();
        for mi in 0..marked_len {
            let lit = self.sign_marked[mi];
            // assert (marked_signed (lit));  violated on purpose in factor
            self.unmark_decomposed(lit);
        }
        self.sign_marked.clear();
    }

    /*------------------------------------------------------------------------*/

    // This performs one round of Tarjan's algorithm, e.g., equivalent literal
    // detection and substitution, on the whole formula.  We might want to
    // repeat it since its application might produce new binary clauses or
    // units. Such units might even result in an empty clause.

    pub fn decompose_round(&mut self) -> bool {
        if self.opts.decompose == 0 {
            return false;
        }
        if self.unsat {
            return false;
        }
        if self.terminated_asynchronously() {
            return false;
        }

        debug_assert_eq!(self.level, 0);

        // START_SIMPLIFIER (decompose, DECOMP): time profiling is not ported
        // yet.

        self.stats.decompositions += 1;

        let mut decomp = Decomposer::new(self.max_var);
        let dfs = decomp.dfs_ptr();

        let before = self.stats.vars_active;

        // The binary implication graph might have disconnected components and
        // thus we have in general to start several depth first searches.
        //
        for root_idx in 1..=self.max_var {
            if self.unsat {
                break;
            }
            if !self.active(root_idx) {
                continue;
            }
            for &root_sign in [-1i32, 1].iter() {
                if self.unsat {
                    break;
                }
                if self.terminated_asynchronously() {
                    // STOP_SIMPLIFIER (decompose, DECOMP);
                    return false;
                }
                let root = root_sign * root_idx;
                if unsafe { dfs_min(dfs, self.vlit(root)) } == TRAVERSED {
                    continue; // skip traversed
                }
                crate::LOG!("new dfs search starting at root {}", root);
                debug_assert!(decomp.work.is_empty());
                debug_assert!(decomp.scc.is_empty());
                decomp.work.push(root);
                'working_stack: while !self.unsat && !decomp.work.is_empty() {
                    let parent = *decomp.work.last().unwrap();
                    let parent_idx = self.vlit(parent);
                    if unsafe { dfs_min(dfs, parent_idx) } == TRAVERSED {
                        // skip traversed
                        debug_assert!(decomp.reprs[parent_idx] != 0);
                        decomp.work.pop();
                        continue;
                    }
                    debug_assert!(decomp.reprs[parent_idx] == 0);

                    // Go over all implied literals, thus need to iterate over all
                    // binary watched clauses with the negation of 'parent'.
                    // Both uses below are snapshot-length index loops
                    // over `watches(-parent)` (re-fetching each Watch):
                    // the post-fix scan only reads `dfs`/`active`, and
                    // the pre-fix scan pushes only to `decomp.work`;
                    // neither mutates the watch list.
                    //
                    // Two cases: Either the node has never been visited before, i.e.,
                    // it's depth first search index is zero, then perform the
                    // 'pre-fix' work before visiting it's children.  Otherwise all
                    // it's children and nodes reachable from those children have been
                    // visited and their minimum reachable depth first search index
                    // has been computed.  This second case is the 'post-fix' work.
                    //
                    if unsafe { dfs_idx(dfs, parent_idx) } != 0 {
                        // post-fix

                        decomp.work.pop(); // 'parent' done

                        // Get the minimum reachable depth first search index reachable
                        // from the children of 'parent'.
                        //
                        let mut new_min = unsafe { dfs_min(dfs, parent_idx) };

                        let ws_len = self.watches(-parent).len();
                        let ws_ptr = self.watches(-parent).as_ptr();
                        for wi in 0..ws_len {
                            let w = unsafe { *ws_ptr.add(wi) };
                            if !w.binary() {
                                continue;
                            }
                            let child = w.blit;
                            if !self.active(child) {
                                continue;
                            }
                            let child_min = unsafe { dfs_min(dfs, self.vlit(child)) };
                            if new_min > child_min {
                                new_min = child_min;
                            }
                        }

                        if unsafe { dfs_idx(dfs, parent_idx) } == new_min {
                            // entry to SCC

                            // All nodes on the 'scc' stack after and including 'parent'
                            // are in the same SCC.  Their representative is computed as
                            // the smallest literal (index-wise) in the SCC.  If the SCC
                            // contains both a literal and its negation, then the formula
                            // becomes unsatisfiable.
                            //
                            if self.lrat {
                                debug_assert!(self.analyzed.is_empty());
                                let mut other = 0;
                                let mut first = 0;
                                let mut conflicting = false;
                                let mut j = decomp.scc.len();
                                loop {
                                    debug_assert!(j > 0);
                                    j -= 1;
                                    other = decomp.scc[j];
                                    if first == 0 || self.vlit(other) < self.vlit(first) {
                                        first = other;
                                    }
                                    if other == -parent {
                                        conflicting = true; // conflicting scc
                                    }
                                    if !self.flags(other).seen {
                                        // also conflicting scc
                                        self.flags_mut(other).seen = true;
                                        self.analyzed.push(other);
                                    }
                                    if other == parent {
                                        break;
                                    }
                                }
                                debug_assert!(!conflicting || first > 0);
                                let mut to_justify: Vec<i32> = Vec::new();
                                if conflicting {
                                    crate::LOG!("conflicting scc simulating up at {}", parent);
                                    to_justify.push(-parent);
                                } else {
                                    to_justify.push(first);
                                }
                                while let Some(next) = to_justify.pop() {
                                    let next_ws_len = self.watches(-next).len();
                                    let next_ws_ptr = self.watches(-next).as_ptr();
                                    for wi in 0..next_ws_len {
                                        let w = unsafe { *next_ws_ptr.add(wi) };
                                        if !w.binary() {
                                            continue;
                                        }
                                        let child = w.blit;
                                        if !self.active(child) {
                                            continue;
                                        }
                                        if !self.flags(child).seen {
                                            continue;
                                        }
                                        let child_idx = self.vlit(child);
                                        if !unsafe { dfs_parent(dfs, child_idx) }.is_null() {
                                            continue;
                                        }
                                        unsafe { dfs_set_parent(dfs, child_idx, w.clause) };
                                        to_justify.push(child);
                                    }
                                }

                                self.clear_analyzed_literals();
                            }

                            let mut other = 0;
                            let mut repr = parent;
                            let mut size = 0;
                            debug_assert!(!decomp.scc.is_empty());
                            let mut j = decomp.scc.len();
                            loop {
                                debug_assert!(j > 0);
                                j -= 1;
                                other = decomp.scc[j];
                                if other == -parent {
                                    crate::LOG!("both {} and {} in one SCC", parent, -parent);
                                    if self.lrat {
                                        self.flags_mut(-parent).seen = true;
                                        self.analyzed.push(-parent);
                                        self.decompose_analyze_binary_chain(dfs, parent);
                                        for mi in 0..self.mini_chain.len() {
                                            let p = self.mini_chain[mi];
                                            self.lrat_chain.push(p);
                                        }
                                        self.mini_chain.clear();
                                    }
                                    self.assign_unit(parent);
                                    let ok = self.propagate();
                                    debug_assert!(!ok);
                                    self.learn_empty_clause();
                                    self.lrat_chain.clear();
                                } else {
                                    if other.abs() < repr.abs() {
                                        repr = other;
                                    }
                                    size += 1;
                                }
                                if self.unsat || other == parent {
                                    break;
                                }
                            }

                            if self.unsat {
                                break 'working_stack;
                            }

                            crate::LOG!("SCC of representative {} of size {}", repr, size);
                            loop {
                                debug_assert!(!decomp.scc.is_empty());
                                other = decomp.scc.pop().unwrap();
                                unsafe { dfs_set_min(dfs, self.vlit(other), TRAVERSED) };
                                // Upstream assigns the representative
                                // unconditionally here (no frozen special
                                // case); frozen literals are handled in
                                // the equivalence loop below, where real
                                // gate clauses are kept instead of proof
                                // weakenings ('decompose.cpp' lines
                                // 435-510 in legacy).
                                decomp.reprs[self.vlit(other)] = repr;
                                if other != repr {
                                    decomp.substituted += 1;
                                    crate::LOG!("literal {} in SCC of {}", other, repr);
                                    if self.lrat {
                                        debug_assert!(self.mini_chain.is_empty());
                                        self.flags_mut(repr).seen = true;
                                        self.analyzed.push(repr);
                                        // no need to reverse dfs_chain because this is
                                        // handled by build_lrat_for_clause.
                                        let chain =
                                            self.decompose_analyze_binary_clauses(dfs, other);
                                        decomp.dfs_chains[self.vlit(other)] = chain;
                                        self.clear_analyzed_literals();
                                    }
                                }
                                if other == parent {
                                    break;
                                }
                            }

                            if size > 1 {
                                decomp.non_trivial_sccs += 1;
                            }
                        } else {
                            // Current node 'parent' is in a non-trivial SCC but is not
                            // the entry point of the SCC in this depth first search, so
                            // keep it on the SCC stack until the entry point is reached.
                            //
                            unsafe { dfs_set_min(dfs, parent_idx, new_min) };
                        }
                    } else {
                        // pre-fix

                        decomp.dfs_idx += 1;
                        debug_assert!(decomp.dfs_idx < TRAVERSED);
                        unsafe {
                            dfs_set_idx(dfs, parent_idx, decomp.dfs_idx);
                            dfs_set_min(dfs, parent_idx, decomp.dfs_idx);
                        }
                        decomp.scc.push(parent);

                        crate::LOG!("pre-fix work dfs search {} index {}", parent, decomp.dfs_idx);

                        // Now traverse all the children in the binary implication
                        // graph but keep 'parent' on the stack for 'post-fix' work.
                        //
                        let ws_len = self.watches(-parent).len();
                        let ws_ptr = self.watches(-parent).as_ptr();
                        for wi in 0..ws_len {
                            let w = unsafe { *ws_ptr.add(wi) };
                            if !w.binary() {
                                continue;
                            }
                            let child = w.blit;
                            if !self.active(child) {
                                continue;
                            }
                            if unsafe { dfs_idx(dfs, self.vlit(child)) } != 0 {
                                continue;
                            }
                            decomp.work.push(child);
                        }
                    }
                }
            }
        }

        // Only keep the representatives 'repr' mapping.
        //
        crate::PHASE!(
            "decompose",
            self.stats.decompositions,
            "{} non-trivial sccs, {} substituted {:.2}%",
            decomp.non_trivial_sccs,
            decomp.substituted,
            crate::util::percent(decomp.substituted as f64, before as f64)
        );
        let _ = before;

        let mut new_unit = false;
        let mut new_binary_clause = false;

        // Finally, mark substituted literals as such and push the equivalences of
        // the substituted literals to their representative on the extension
        // stack to fix an assignment during 'extend'.
        // It is also necessary to do so for proper IDRUP/LIDRUP/Resolution proofs
        //
        // For frozen literals we do the replacement (to be able to strengthen and
        // subsume clauses), but keep the binary clauses. The replacement also
        // practically make sure that only the representative gets bumped in
        // various heuristics.  (Upstream comment in 'decompose_round'.)
        let size = 2 * (1 + std::cmp::max(self.max_var, 0) as usize);
        let mut decompose_ids: Vec<i64> = vec![0; size];
        let mut frozen_binary_reasons: Vec<*mut Clause> = Vec::new();

        for idx in 1..=self.max_var {
            if decomp.substituted == 0 {
                break;
            }
            if self.unsat {
                break;
            }
            if !self.active(idx) {
                continue;
            }
            let other = decomp.reprs[self.vlit(idx)];
            if other == idx {
                continue;
            }
            debug_assert!(!self.flags(other).eliminated());
            debug_assert!(!self.flags(other).substituted());
            let idx_frozen = self.frozen(idx);

            crate::LOG!("marking equivalence of {} and {}", idx, other);
            debug_assert!(self.clause.is_empty());
            debug_assert!(self.lrat_chain.is_empty());
            self.clause.push(other);
            self.clause.push(-idx);
            if self.lrat {
                self.build_lrat_for_clause(&decomp.dfs_chains, false);
                debug_assert!(!self.lrat_chain.is_empty());
            }

            let id1;
            if idx_frozen {
                // Upstream frozen branch: emit the derived clause
                // (with the id 'new_clause' is about to allocate) but
                // do not weaken it and do not push it on the extension
                // stack; instead keep a real, watched gate clause in
                // the clause database.
                if self.proof != 0 {
                    let proof = self.proof as *mut crate::proof::Proof;
                    unsafe {
                        (*proof).add_derived_clause_literals(
                            self.clause_id + 1,
                            false,
                            &self.clause,
                            &self.lrat_chain,
                        );
                    }
                }
                let c = self.new_clause(false, 1);
                self.watch_clause(c);
                crate::LOG!(c, "new clause for frozen literal {}", idx);
                unsafe { (*c).set_gate(true) };
                id1 = unsafe { ClauseRef::from_raw(c) }.id();
                debug_assert_eq!(id1, self.clause_id);
                frozen_binary_reasons.push(c);
            } else {
                self.clause_id += 1;
                id1 = self.clause_id;
                if self.proof != 0 {
                    let proof = self.proof as *mut crate::proof::Proof;
                    unsafe {
                        (*proof).add_derived_clause_literals(id1, false, &self.clause, &self.lrat_chain);
                        (*proof).weaken_minus(id1, &self.clause);
                    }
                }
                if self.external != 0 {
                    self.push_binary_clause_on_extension(id1, -idx, other);
                }
            }
            debug_assert!(id1 != 0);

            decompose_ids[self.vlit(-idx)] = id1;

            self.lrat_chain.clear();
            self.clause.clear();

            debug_assert!(self.clause.is_empty());
            debug_assert!(self.lrat_chain.is_empty());
            self.clause.push(idx);
            self.clause.push(-other);
            if self.lrat {
                self.build_lrat_for_clause(&decomp.dfs_chains, false);
                debug_assert!(!self.lrat_chain.is_empty());
            }
            let id2;
            if idx_frozen {
                // Upstream frozen branch (second direction): derived
                // proof line only (no weaken, no extension push), and
                // a real watched gate clause.
                if self.proof != 0 {
                    let proof = self.proof as *mut crate::proof::Proof;
                    unsafe {
                        (*proof).add_derived_clause_literals(
                            self.clause_id + 1,
                            false,
                            &self.clause,
                            &self.lrat_chain,
                        );
                    }
                }
                let c = self.new_clause(false, 1);
                self.watch_clause(c);
                crate::LOG!(c, "new clause for frozen literal {}", idx);
                id2 = unsafe { ClauseRef::from_raw(c) }.id();
                debug_assert_eq!(id2, self.clause_id);
                unsafe { (*c).set_gate(true) };
                frozen_binary_reasons.push(c);
            } else {
                self.clause_id += 1;
                id2 = self.clause_id;
                if self.proof != 0 {
                    let proof = self.proof as *mut crate::proof::Proof;
                    unsafe {
                        (*proof).add_derived_clause_literals(id2, false, &self.clause, &self.lrat_chain);
                        (*proof).weaken_minus(id2, &self.clause);
                    }
                }
                if self.external != 0 {
                    self.push_binary_clause_on_extension(id2, idx, -other);
                }
            }
            debug_assert!(id2 != 0);
            decompose_ids[self.vlit(idx)] = id2;
            // TODO: tracer->notify_equivalence (eidx, eother); the Rust port
            // does not have a common tracer base object yet.

            self.clause.clear();
            self.lrat_chain.clear();
        }

        let mut postponed_garbage: Vec<*mut Clause> = Vec::new();

        // Now go over all clauses and find clause which contain literals that
        // should be substituted by their representative.
        //
        let clauses_size = self.clauses.len();
        let mut garbage = 0usize;
        let mut replaced = 0usize;
        for i in 0..clauses_size {
            if decomp.substituted == 0 || self.unsat {
                break;
            }
            let c = self.clauses[i];
            // SAFETY: 'c' is a live clause owned by the solver; the reads
            // below only inspect its header and literals (all in-place
            // header/literal writes stay on the raw pointer).
            let c_ref = unsafe { ClauseRef::from_raw(c) };
            if c_ref.garbage() {
                continue;
            }
            let size = c_ref.size();
            let mut j = 0;
            while j < size {
                let lit = c_ref.lit(j as usize);
                if decomp.reprs[self.vlit(lit)] != lit {
                    break;
                }
                j += 1;
            }

            if j == size {
                continue;
            }

            replaced += 1;
            crate::LOG!(c, "first substituted literal {} in", decomp.substituted);

            // Now copy the result to 'clause'.  Substitute literals if they have a
            // different representative.  Skip duplicates and false literals.  If a
            // literal occurs in both phases or is assigned to true the clause is
            // satisfied and can be marked as garbage.
            //
            debug_assert!(self.clause.is_empty());
            debug_assert!(self.lrat_chain.is_empty());
            debug_assert!(self.analyzed.is_empty());
            let mut satisfied = false;
            // Gate clauses (in particular the frozen equivalence
            // clauses created above) are not rewritten; their
            // 'gate' flag is cleared again after this loop.
            if c_ref.gate() {
                continue;
            }

            for k in 0..size {
                if satisfied {
                    break;
                }
                let lit = c_ref.lit(k as usize);
                let mut tmp = self.val(lit);
                if tmp > 0 {
                    satisfied = true;
                } else if tmp < 0 {
                    if !self.lrat {
                        continue;
                    }
                    if self.flags(lit).seen {
                        continue;
                    }
                    self.flags_mut(lit).seen = true;
                    self.analyzed.push(lit);
                    let id = self.unit_id(-lit);
                    self.lrat_chain.push(id);
                    continue;
                } else {
                    let other = decomp.reprs[self.vlit(lit)];
                    tmp = self.val(other);
                    if tmp < 0 {
                        if !self.lrat {
                            continue;
                        }
                        if !self.flags(other).seen {
                            self.flags_mut(other).seen = true;
                            self.analyzed.push(other);
                            let id = self.unit_id(-other);
                            self.lrat_chain.push(id);
                        }
                        if other == lit {
                            continue;
                        }
                        let id = decompose_ids[self.vlit(-lit)];
                        debug_assert!(id != 0);
                        self.lrat_chain.push(id);
                        continue;
                    } else if tmp > 0 {
                        satisfied = true;
                    } else {
                        tmp = self.marked_lit(other);
                        if tmp < 0 {
                            satisfied = true;
                        } else if tmp == 0 {
                            self.mark_lit(other);
                            self.clause.push(other);
                        }
                        if other == lit {
                            continue;
                        }
                        if !self.lrat {
                            continue;
                        }
                        let id = decompose_ids[self.vlit(-lit)];
                        debug_assert!(id != 0);
                        self.lrat_chain.push(id);
                    }
                }
            }
            if self.lrat {
                self.lrat_chain.push(c_ref.id());
            }
            self.clear_analyzed_literals();
            if satisfied {
                crate::LOG!(c, "satisfied after substitution (postponed)");
                postponed_garbage.push(c);
                garbage += 1;
            } else if self.clause.is_empty() {
                crate::LOG!("learned empty clause during decompose");
                self.learn_empty_clause();
            } else if self.clause.len() == 1 {
                let unit = self.clause[0];
                crate::LOG!(c, "unit {} after substitution", unit);
                self.assign_unit(unit);
                self.mark_garbage(c);
                new_unit = true;
                garbage += 1;
            } else if c_ref.lit(0) != self.clause[0]
                || c_ref.lit(1) != self.clause[1]
            {
                crate::LOG!(c, "need new clause since at least one watched literal changed");
                if self.clause.len() == 2 {
                    new_binary_clause = true;
                }
                let d_clause_idx = self.clauses.len();
                let d = self.new_clause_as(c);
                debug_assert!(self.clauses[d_clause_idx] == d);
                self.clauses[d_clause_idx] = c;
                self.clauses[i] = d;
                self.mark_garbage(c);
                garbage += 1;
            } else {
                crate::LOG!(c, "simply shrinking clause since watches did not change");
                debug_assert!(c_ref.size() > 2);
                if !c_ref.redundant() {
                    self.mark_removed_clause(c, 0);
                }
                if self.proof != 0 {
                    self.clause_id += 1;
                    let id = self.clause_id;
                    let redundant = c_ref.redundant();
                    let proof = self.proof as *mut crate::proof::Proof;
                    unsafe {
                        (*proof).add_derived_clause_literals(id, redundant, &self.clause, &self.lrat_chain);
                        (*proof).delete_clause_ptr(c);
                    }
                    unsafe { (*c).id = id };
                }
                let mut l = 2usize;
                while l < self.clause.len() {
                    unsafe { (*c).lits_mut()[l] = self.clause[l] };
                    l += 1;
                }
                let flushed = c_ref.size() - l as i32;
                if flushed != 0 {
                    if l == 2 {
                        new_binary_clause = true;
                    }
                    crate::LOG!("flushed {} literals", flushed);
                    let _ = self.shrink_clause(c, l as i32);
                } else if self.likely_to_be_kept_clause(c) {
                    self.mark_added_clause(c);
                }
                // we have shrunken c->size to l so even though there is an assertion
                // for c->size > 2 at the beginning of this else block, the new size
                // can be 2 now.
                if c_ref.size() == 2 {
                    // cheaper to update only new binary clauses
                    debug_assert!(new_binary_clause);
                    let l0 = c_ref.lit(0);
                    let l1 = c_ref.lit(1);
                    crate::watch::update_watch_size(self.watches(l0), l1, c);
                    crate::watch::update_watch_size(self.watches(l1), l0, c);
                }
                crate::LOG!(c, "substituted");
            }
            while !self.clause.is_empty() {
                let lit = self.clause.pop().unwrap();
                debug_assert!(self.marked_lit(lit) > 0);
                self.unmark_lit(lit);
            }
            self.lrat_chain.clear();
        }

        if self.proof != 0 {
            for idx in 1..=self.max_var {
                if decomp.substituted == 0 {
                    break;
                }
                if !self.active(idx) {
                    continue;
                }
                // Frozen equivalence clauses are real gate clauses
                // and must not be deleted from the proof.
                if self.frozen(idx) {
                    continue;
                }
                let id1 = decompose_ids[self.vlit(-idx)];
                if id1 == 0 {
                    continue;
                }
                let other = decomp.reprs[self.vlit(idx)];
                debug_assert!(other != idx);
                debug_assert!(!self.flags(other).eliminated());
                debug_assert!(!self.flags(other).substituted());

                self.clause.push(other);
                self.clause.push(-idx);
                let proof = self.proof as *mut crate::proof::Proof;
                unsafe { (*proof).delete_clause(id1, false, &self.clause) };
                self.clause.clear();

                self.clause.push(idx);
                self.clause.push(-other);
                let id2 = decompose_ids[self.vlit(idx)];
                let proof = self.proof as *mut crate::proof::Proof;
                unsafe { (*proof).delete_clause(id2, false, &self.clause) };
                self.clause.clear();
            }
        }

        for &c in frozen_binary_reasons.iter() {
            unsafe { (*c).set_gate(false) };
        }

        if !self.unsat && !postponed_garbage.is_empty() {
            crate::LOG!(
                "now marking {} postponed garbage clauses",
                postponed_garbage.len()
            );
            let postponed_len = postponed_garbage.len();
            for pi in 0..postponed_len {
                let c = postponed_garbage[pi];
                self.mark_garbage(c);
            }
        }
        postponed_garbage.clear();

        crate::PHASE!(
            "decompose",
            self.stats.decompositions,
            "{} clauses replaced {:.2}% producing {} garbage clauses {:.2}%",
            replaced,
            crate::util::percent(replaced as f64, clauses_size as f64),
            garbage,
            crate::util::percent(garbage as f64, replaced as f64)
        );
        let _ = (garbage, replaced);

        // Propagate found units.
        //
        if !self.unsat && self.propagated < self.trail.len() && !self.propagate() {
            crate::LOG!("empty clause after propagating units from substitution");
            self.learn_empty_clause();
        }

        for idx in 1..=self.max_var {
            if decomp.substituted == 0 {
                break;
            }
            if self.unsat {
                break;
            }
            if !self.active(idx) {
                continue;
            }
            let other = decomp.reprs[self.vlit(idx)];
            if other == idx {
                continue;
            }
            debug_assert!(!self.flags(other).eliminated());
            debug_assert!(!self.flags(other).substituted());
            if !self.flags(other).fixed() && !self.frozen(idx) {
                self.mark_substituted(idx);
            }
        }

        if decomp.substituted != 0 {
            self.flush_all_occs_and_watches(); // particularly the 'blit's
        }

        let success =
            self.unsat || (decomp.substituted > 0 && (new_unit || new_binary_clause));
        let verbose = if self.opts.reportall == 0 && !success { 1 } else { 0 };
        self.report('d', verbose);
        if success {
            self.new_binary_since_dedup = true;
        }

        // STOP_SIMPLIFIER (decompose, DECOMP): time profiling is not ported
        // yet.

        success
    }

    /*------------------------------------------------------------------------*/

    pub fn decompose(&mut self) {
        for _round in 1..=self.opts.decomposerounds {
            if !self.decompose_round() {
                break;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::internal::Vals;
    use crate::flags::Flags;
    use crate::var::Var;

    /// Minimal 'Internal' setup which is sufficient for the 'decompose' rounds
    /// (no assignments, all variables active).
    fn new_internal(max_var: i32) -> Internal {
        let mut internal = Internal::default();
        let nvars = (max_var + 1) as usize;
        internal.max_var = max_var;
        internal.vals = Vals::new(nvars);
        internal.marks = vec![0i8; nvars];
        internal.ftab = vec![Flags::default(); nvars];
        internal.vtab = vec![Var::default(); nvars];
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
        internal.watch_clause(c);
        c
    }

    /// Add an original clause the same way as 'add_new_original_clause' in
    /// legacy/src/clause.cpp does (duplicated literals are removed and
    /// tautological clauses are skipped).
    fn add_original_clause(internal: &mut Internal, literals: Vec<i32>) {
        internal.clause.clear();
        let mut seen: Vec<i32> = Vec::new();
        let mut skip = false;
        for lit in literals {
            if seen.contains(&lit) {
                continue; // duplicated literal
            }
            if seen.contains(&-lit) {
                skip = true; // tautological clause
                break;
            }
            seen.push(lit);
            internal.clause.push(lit);
        }
        if skip || internal.clause.len() < 2 {
            internal.clause.clear();
            return;
        }
        let c = internal.new_clause(false, 0);
        internal.watch_clause(c);
        internal.clause.clear();
    }

    #[test]
    fn test_decompose_without_binary_clauses() {
        let mut internal = new_internal(2);
        add_clause(&mut internal, vec![1, 2, 3]);
        assert!(!internal.decompose_round());
        assert!(!internal.unsat);
        for idx in 1..=2 {
            assert!(internal.flags(idx).active());
        }
    }

    #[test]
    fn test_decompose_scc_substitution() {
        let mut internal = new_internal(4);
        // The literals 1, 2, 3 (and their negations) form two strongly
        // connected components in the binary implication graph.
        add_clause(&mut internal, vec![-1, 2]);
        add_clause(&mut internal, vec![-2, 3]);
        add_clause(&mut internal, vec![-3, 1]);
        // This clause contains a substituted literal and is thus rewritten.
        add_clause(&mut internal, vec![2, 4]);

        assert!(internal.decompose_round());
        assert!(!internal.unsat);

        // The variables 2 and 3 have been substituted by their representative 1.
        assert!(internal.flags(2).substituted());
        assert!(internal.flags(3).substituted());
        assert!(internal.flags(1).active());

        // The three clauses of the strongly connected component became
        // tautologies and have thus been marked garbage, while the last clause
        // has been replaced by the equivalent clause '1 4'.
        let mut num_clauses = 0;
        for &c in internal.clauses.clone().iter() {
            // SAFETY: 'c' is a live clause owned by the test solver.
            let c = unsafe { ClauseRef::from_raw(c) };
            if c.garbage() {
                continue;
            }
            num_clauses += 1;
            let literals: Vec<i32> = c.lits_iter().collect();
            assert_eq!(literals, vec![1, 4]);
        }
        assert_eq!(num_clauses, 1);
    }

    #[test]
    fn test_decompose_frozen_literal_gate_clauses() {
        // Upstream frozen-literal branch of 'decompose_round': with
        // variable 2 frozen, the replacement by the representative 1
        // still happens in ordinary clauses (so (2 4) becomes (1 4)
        // and 3 is substituted by 1), but the equivalences of the
        // frozen literal are kept as real watched gate clauses
        // instead of weakened proof-only clauses, and the frozen
        // variable is not marked substituted.
        let mut internal = new_internal(4);
        internal.lrat = true;
        let nvars = (4 + 1) as usize;
        internal.unit_clauses_idx = vec![0; 2 * nvars];
        add_clause(&mut internal, vec![-1, 2]);
        add_clause(&mut internal, vec![-2, 3]);
        add_clause(&mut internal, vec![-3, 1]);
        add_clause(&mut internal, vec![2, 4]);
        internal.freeze(2);
        assert!(internal.frozen(2));

        assert!(internal.decompose_round());
        assert!(!internal.unsat);

        // Frozen variable 2 stays active and is not substituted;
        // non-frozen variable 3 is substituted by representative 1.
        assert!(internal.flags(2).active());
        assert!(!internal.flags(2).substituted());
        assert!(internal.flags(3).substituted());
        assert!(internal.flags(1).active());

        let mut live: Vec<Vec<i32>> = Vec::new();
        for &c in internal.clauses.clone().iter() {
            // SAFETY: 'c' is a live clause owned by the test solver.
            let c = unsafe { ClauseRef::from_raw(c) };
            if c.garbage() {
                continue;
            }
            // The 'gate' flags of the frozen equivalence clauses
            // must have been cleared again at the end of the round.
            assert!(!c.gate());
            let mut literals: Vec<i32> = c.lits_iter().collect();
            literals.sort_unstable();
            live.push(literals);
        }
        live.sort();
        // (2 4) rewritten to (1 4); frozen equivalences (1 -2) and
        // (2 -1) kept as real clauses; the SCC clauses are garbage.
        assert_eq!(live, vec![vec![-2, 1], vec![-1, 2], vec![1, 4]]);
    }

    /// Differential testing harness.
    ///
    /// Reads all DIMACS files of the directory given in the environment
    /// variable 'DECOMPOSE_TEST_DIR', adds their clauses and runs the
    /// 'decompose' phase.  The output is identical to the one of the C++
    /// harness and can thus be compared directly.
    #[test]
    fn test_decompose_harness() {
        let dir = match std::env::var("DECOMPOSE_TEST_DIR") {
            Ok(path) => path,
            Err(_) => return,
        };
        let mut files: Vec<String> = Vec::new();
        for entry in std::fs::read_dir(&dir).unwrap() {
            let path = entry.unwrap().path();
            if path.extension().map(|e| e == "cnf").unwrap_or(false) {
                files.push(path.to_string_lossy().to_string());
            }
        }
        files.sort();
        for file in files.iter() {
            let name = std::path::Path::new(file)
                .file_name()
                .map(|n| n.to_string_lossy().to_string())
                .unwrap_or_else(|| file.clone ());
            println!("=== {}", name);
            let content = std::fs::read_to_string(file).unwrap();
            let mut max_var = 0;
            let mut clauses: Vec<Vec<i32>> = Vec::new();
            for line in content.lines() {
                if line.starts_with('p') || line.trim().is_empty() {
                    continue;
                }
                let mut c = Vec::new();
                for token in line.split_whitespace() {
                    let lit: i32 = token.parse().unwrap();
                    if lit == 0 {
                        break;
                    }
                    c.push(lit);
                    max_var = std::cmp::max(max_var, lit.abs());
                }
                if !c.is_empty() {
                    clauses.push(c);
                }
            }
            let mut internal = new_internal(max_var);
            for c in clauses {
                add_original_clause(&mut internal, c);
            }
            if std::env::var("DECOMPOSE_LRAT").is_ok() {
                internal.lrat = true;
                let nvars = (max_var + 1) as usize;
                internal.unit_clauses_idx = vec![0; 2 * nvars];
            }
            internal.decompose();
            println!("unsat {}", if internal.unsat { 1 } else { 0 });
            for &c in internal.clauses.clone().iter() {
                // SAFETY: 'c' is a live clause owned by the test solver.
                let c = unsafe { ClauseRef::from_raw(c) };
                if c.garbage() {
                    continue;
                }
                print!("c");
                for lit in c.lits_iter() {
                    print!(" {}", lit);
                }
                println!();
            }
            for idx in 1..=max_var {
                if internal.flags(idx).substituted() {
                    println!("s {}", idx);
                }
            }
        }
    }
}
