// Ported from legacy/src/congruence.cpp and legacy/src/congruence.hpp
//
// This implements the clausal congruence algorithm from Biere et al.
// [SAT 2024] as far as it is reachable from
// 'Internal::extract_gates' (called from 'inprobe' in 'probe.rs' and
// from 'preprocess_quickly' in 'internal.rs') with the default options.
//
// Scope of this port (see also the summary in the commit/PR description
// of this change):
//
//  * Faithfully ported: the gate types and helper structures of
//    'congruence.hpp' ('Gate', 'LitImplication', 'LitEquivalence',
//    'LitClausePair', 'CompactBinary', 'ClauseSize', 'Special_Gate'
//    flags), the top-level 'Internal::extract_gates' control flow,
//    'Closure::extract_binaries' (binary extraction and ternary
//    strengthening), AND gate extraction, XOR gate extraction,
//    'find_units', 'find_equivalences', and the non-LRAT
//    literal-merging machinery (union-find representatives, binary
//    equivalence clauses, scheduling, the 'congruent' counter).
//
//  * Eager in-place gate rewriting (ported from the Closure
//    rewriting/update functions): gates are rewritten in place
//    under the eager representatives one scheduled equivalence
//    at a time ('rewrite_gates'/'rewrite_*_gate'), simplified
//    under root-level assignments ('simplify_gates'/
//    'simplify_*_gate'), and updated after every mutation
//    ('update_and_gate'/'update_xor_gate': falsified/clashing
//    units, arity-one merges, duplicate-gate merges via the
//    hash table, re-indexing).  ITE gates convert to AND/XOR
//    gates during rewriting and simplification
//    ('rewrite_ite_gate' case table, 'rewrite_ite_gate_to_and'/
//    'rewrite_ite_gate_to_xor'/'rewrite_ite_gate_to_xor_or_and',
//    'simplify_ite_gate_to_and'), including the degenerated
//    cases (LHS in the rhs, LHS-false AND gates from conversions,
//    'rewriting_lhs' discarding XOR gates when an input merges
//    into the LHS).  Occurrence lists and the gate table are
//    reconciled after each in-place mutation.  The previously
//    used semantic evaluator ('evaluate_gate' and friends, which
//    kept gates in extracted form and evaluated them under the
//    lazy representatives) is retained below as a fallback API
//    but is no longer driven from the propagation loop; every
//    derivation remains a logical consequence of the clauses
//    defining the extracted gates.
//
//  * ITE extraction: ported from upstream — conditional
//    equivalences are searched ('find_conditional_equivalences',
//    'search_condeq'/'extract_condeq_pairs') and merged into ITE
//    gates ('merge_condeq'), finding all ITE gates for a literal.
//    (An earlier pairwise ternary scan is retained as
//    'extract_ite_gates_of_literal_scan', unused.)
//
//  * LRAT proof production (ported, adapted to simulation):
//    when LRAT (or FRAT) is enabled,
//    'Internal::extract_gates' runs and every learned unit/binary
//    equivalence is accompanied by a correct LRAT chain built and
//    *verified by simulation* from the extracted gates' defining
//    clauses, the union-find representative hop clauses
//    ('representant_id'/'eager_representative_id', including the
//    temporary compressed-hop clauses of
//    'find_representative_and_compress'), and root-level unit
//    clauses.  Multi-step derivations (duplicate XOR/ITE gate
//    merges, clashing merges, ITE units) go through intermediate
//    temporary clauses derived by binary resolution
//    ('prove_from_pool', a bounded saturation prover) or through
//    single regular resolution chains ('ResSim'); if a derivation
//    cannot be produced within the bounds the merge/unit is
//    skipped instead of being learned without a proof (sound,
//    only weaker).  The named eager merge/unit producers
//    ('produce_lrat_for_and_merge',
//    'produce_lrat_chain_for_xor_merge',
//    'add_xor_shrinking_proof_chain', the ITE merge/unit chain
//    producers, 'add_ite_turned_and_binary_clauses' and friends)
//    are implemented on top of this simulation: each proves
//    the exact target binaries/units upstream's chain derives,
//    every chain is re-verified by simulation
//    ('verify_stored_chain') before it is materialised, and
//    the eager merges consume them through
//    'merge_from_chains'/'really_merge_with_tmps' with
//    'merge_from_pool' as fallback.  This differs from
//    upstream's mechanism (which builds the chains from the
//    eagerly rewritten reason clauses, including their
//    tautology/degenerated special-case surgery, collapsed
//    here into generic pool proofs) but produces chains in
//    the same format: the stored chain is the reverse of the
//    resolution sequence (main clause last).
//
//  * Pure DRAT proof production: when a proof is traced without
//    LRAT/FRAT ('drat_mode': 'proof != 0 && !lrat && !frat'),
//    congruence runs with exactly the same simulation-verified
//    derivations (and the same 'ResSim'/'prove_from_pool'
//    bounds and skip-on-failure behavior) as in LRAT mode
//    ('sim_mode' below), and every clause the closure learns
//    is streamed to the DRAT tracer through 'Proof' in an
//    order a RAT checker can validate: temporary clauses
//    (saturation intermediates, compressed representative
//    hops, temporary equivalences) via
//    'Proof::add_derived_clause_literals' in
//    'new_tmp_clause_lits' when they are created, learned
//    binaries via 'add_binary_clause', learned units via
//    'Internal::assign_unit'/'learn_unit_clause' (from
//    'learn_congruence_unit' with its chain in
//    'Internal::lrat_chain'), and the empty clause via
//    'Internal::learn_empty_clause'.  Each such clause is a
//    (regular) resolution consequence of clauses already
//    emitted (original/database clauses, earlier emitted
//    binaries/units and not-yet-deleted temporary clauses),
//    hence RUP for a DRAT checker; a single regular
//    resolution chain is RUP w.r.t. the clauses it resolves
//    with, and saturation intermediates are emitted before
//    the clauses derived from them.  Temporary clauses are
//    deleted through 'Proof::delete_clause' in
//    'reset_closure' (at the end of the round, or at the
//    start of 'forward_subsume_matching_clauses', after
//    their last use here, as upstream 'reset_closure'
//    deletes 'extra_clauses' through the proof whenever
//    'lrat || proof').  Root-level unit antecedents need no
//    stored id in DRAT mode ('learn_unit_clause' only stores
//    unit ids for LRAT/FRAT): 'unit_clause_id' then returns
//    a synthetic negative id encoding the unit literal
//    (decoded by 'antecedent_lits'); it only ever appears in
//    internal chains, which DRAT tracers ignore, and the
//    unit clause itself was already emitted (as an original
//    clause or a derived unit) before use.  Stats in DRAT
//    mode therefore match LRAT mode (same derivations and
//    bounds), and may differ from upstream DRAT mode where
//    upstream's unbounded DRAT-only producers learn
//    a unit/binary that our bounded simulation cannot
//    derive; such merges/units are skipped in DRAT mode
//    exactly as in LRAT mode (sound weakening).
//    Remaining deviations (precisely): upstream's
//    reason-clause surgery in the rewrite/simplify functions
//    (filtering 'pos_lhs_ids' per rewrite, the ITE->AND clause
//    rearrangements in 'rewrite_ite_gate_to_and'/
//    'simplify_ite_gate_to_and', and the degenerated special
//    cases of the merge producers) is replaced by keeping the
//    original defining clauses as the simulation pool (plus
//    the LRAT 'force_rewrite' cleaning in
//    'eager_rewrite_and_gate' and the XOR-shrinking clause
//    replacement); upstream's 'check_and_add_to_proof_chain'/
//    'chain' intermediate-clause flow is ported as helpers and
//    used by 'add_ite_turned_and_binary_clauses' only; and the
//    debug-only 'check_*_implied' verifiers are implemented
//    with a bounded gate-local semantic check instead of the
//    (unported) external solution checker, without the proof
//    add/delete emission of 'check_ternary'.
//
//  * 'forward_subsume_matching_clauses' is ported faithfully
//    (with garbage guards where upstream relies on assertions).
//
//  * 'propagate_binary_clauses_in_and_gates' is gated by
//    'congruenceanddummy' (and 'congruenceand') as upstream.
//
//  * Gates are stored in an owned 'Vec<Gate>' and referenced by index
//    instead of heap pointers in a custom hash table; the table is
//    the open-addressing 'GateTable' below, keyed by a cheap
//    splitmix-style hash of (gate type, right-hand side) with the
//    rhs compared in place against 'gates[i].rhs' (mirroring the
//    C++ nonce hash of 'hash_lits'), so searches/inserts/removes
//    allocate no key.  Eager and lazy representatives
//    coincide without LRAT (as in the C++ code,
//    'find_eager_representative_and_compress' delegates to the lazy
//    representative when 'lrat' is off).

use crate::clause::Clause;
use crate::internal::Internal;
use std::collections::VecDeque;

/*------------------------------------------------------------------------*/

// Maximum arity to be able to use bits to keep information.  Supersedes
// the options ('LD_MAX_ARITY'/'MAX_ARITY' in 'congruence.hpp').
pub const LD_MAX_ARITY: i32 = 26;
pub const MAX_ARITY: i32 = (1 << LD_MAX_ARITY) - 1;

/*------------------------------------------------------------------------*/
// Tags to identify the kind of gates ('Gate_Type' in 'congruence.hpp').

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(i32)]
pub enum CongruenceGateType {
    AndGate = 0,
    XorGate = 1,
    IteGate = 2,
}

pub fn string_of_gate(t: CongruenceGateType) -> &'static str {
    match t {
        CongruenceGateType::AndGate => "And",
        CongruenceGateType::XorGate => "XOr",
        CongruenceGateType::IteGate => "ITE",
    }
}

/*------------------------------------------------------------------------*/

// Wrapper when looking for implications in ITE gates ('lit_implication'
// in 'congruence.hpp').  Without LRAT we would not need to remember
// the gate clause, but we keep it for fidelity (and for the ITE scan).

#[derive(Clone, Copy)]
pub struct LitImplication {
    pub first: i32,
    pub second: i32,
    pub clause: *mut Clause,
}

impl LitImplication {
    pub fn new_with_clause(f: i32, s: i32, c: *mut Clause) -> Self {
        LitImplication { first: f, second: s, clause: c }
    }
    pub fn new(f: i32, s: i32) -> Self {
        LitImplication { first: f, second: s, clause: std::ptr::null_mut() }
    }
    pub fn swap(&mut self) {
        std::mem::swap(&mut self.first, &mut self.second);
    }
}

impl Default for LitImplication {
    fn default() -> Self {
        LitImplication { first: 0, second: 0, clause: std::ptr::null_mut() }
    }
}

// Wrapper when looking for equivalences for ITE gates
// ('lit_equivalence' in 'congruence.hpp').

#[derive(Clone, Copy)]
pub struct LitEquivalence {
    pub first: i32,
    pub second: i32,
    pub first_clause: *mut Clause,
    pub second_clause: *mut Clause,
}

fn clause_contains_lit(c: *mut Clause, lit: i32) -> bool {
    !c.is_null() && unsafe { (*c).lits().contains(&lit) }
}

impl LitEquivalence {
    pub fn new_with_clauses(f: i32, fc: *mut Clause, s: i32, sc: *mut Clause) -> Self {
        LitEquivalence { first: f, second: s, first_clause: fc, second_clause: sc }
    }
    pub fn new(f: i32, s: i32) -> Self {
        LitEquivalence {
            first: f,
            second: s,
            first_clause: std::ptr::null_mut(),
            second_clause: std::ptr::null_mut(),
        }
    }
    pub fn check_invariant(&self) {
        debug_assert!(!self.second_clause.is_null());
        debug_assert!(!self.first_clause.is_null());
        debug_assert!(clause_contains_lit(self.first_clause, self.first));
        debug_assert!(clause_contains_lit(self.second_clause, self.second));
        debug_assert!(clause_contains_lit(self.first_clause, -self.second));
        debug_assert!(clause_contains_lit(self.second_clause, -self.first));
    }
    // Swaps the first and the second literal (and their corresponding
    // clauses), returning the swapped equivalence as in the C++ code.
    pub fn swap(&mut self) -> Self {
        std::mem::swap(&mut self.first, &mut self.second);
        std::mem::swap(&mut self.first_clause, &mut self.second_clause);
        *self
    }
    // Negates both literals, returning the negated equivalence.
    pub fn negate_both(&mut self) -> Self {
        self.first = -self.first;
        self.second = -self.second;
        std::mem::swap(&mut self.first_clause, &mut self.second_clause);
        *self
    }
}

impl Default for LitEquivalence {
    fn default() -> Self {
        LitEquivalence::new(0, 0)
    }
}

pub type LitImplications = Vec<LitImplication>;
pub type LitEquivalences = Vec<LitEquivalence>;

/*------------------------------------------------------------------------*/

// Main structure for LRAT proofs: a literal (or a number for XOR
// gates) and the corresponding clause ('LitClausePair').

#[derive(Clone, Copy)]
pub struct LitClausePair {
    pub current_lit: i32,
    pub clause: *mut Clause,
}

impl LitClausePair {
    pub fn new(lit: i32, cl: *mut Clause) -> Self {
        LitClausePair { current_lit: lit, clause: cl }
    }
}

impl Default for LitClausePair {
    fn default() -> Self {
        LitClausePair { current_lit: 0, clause: std::ptr::null_mut() }
    }
}

/*------------------------------------------------------------------------*/

// Used for XOR gate detection ('LitIdPair' in 'congruence.hpp').

#[derive(Clone, Copy)]
pub struct LitIdPair {
    pub lit: i32,
    pub id: i64,
}

impl LitIdPair {
    pub fn new(l: i32, i: i64) -> Self {
        LitIdPair { lit: l, id: i }
    }
}

impl Default for LitIdPair {
    fn default() -> Self {
        LitIdPair { lit: 0, id: 0 }
    }
}

/*------------------------------------------------------------------------*/

// Scheduling clauses by size ('ClauseSize' in 'congruence.hpp'; note
// that 'subsume.rs' contains its own copy used there).

#[derive(Clone, Copy)]
pub struct ClauseSize {
    pub size: usize,
    pub clause: *mut Clause,
}

impl ClauseSize {
    pub fn new_with_size(s: i32, c: *mut Clause) -> Self {
        ClauseSize { size: s as usize, clause: c }
    }
    pub fn from_clause(c: *mut Clause) -> Self {
        ClauseSize { size: unsafe { (*c).size } as usize, clause: c }
    }
}

/*------------------------------------------------------------------------*/

// Special-gate flags ('Special_Gate' in 'congruence.hpp').  The values
// are combined with bitwise-or; keep the same numeric values as in
// the C++ enumeration.

pub const SPECIAL_NORMAL: i8 = 0;
pub const SPECIAL_NO_PLUS_THEN: i8 = 1 << 0;
pub const SPECIAL_NO_NEG_THEN: i8 = 1 << 1;
pub const SPECIAL_NO_PLUS_ELSE: i8 = 1 << 2;
pub const SPECIAL_NO_NEG_ELSE: i8 = 1 << 3;
pub const SPECIAL_DEGENERATED_AND: i8 = 1 << 4;
pub const SPECIAL_DEGENERATED_AND_LHS_FALSE: i8 = 1 << 5;
pub const SPECIAL_NO_THEN: i8 = SPECIAL_NO_PLUS_THEN | SPECIAL_NO_NEG_THEN;
pub const SPECIAL_NO_ELSE: i8 = SPECIAL_NO_PLUS_ELSE | SPECIAL_NO_NEG_ELSE;
pub const SPECIAL_COND_LHS: i8 = SPECIAL_NO_NEG_THEN | SPECIAL_NO_PLUS_ELSE;
pub const SPECIAL_UCOND_LHS: i8 = SPECIAL_NO_PLUS_THEN | SPECIAL_NO_NEG_ELSE;

pub fn special_gate_str(f: i8) -> &'static str {
    match f {
        SPECIAL_NORMAL => "",
        SPECIAL_NO_PLUS_ELSE => "{no +e}",
        SPECIAL_NO_PLUS_THEN => "{no +t}",
        SPECIAL_NO_NEG_ELSE => "{no -e}",
        SPECIAL_NO_NEG_THEN => "{no -t}",
        SPECIAL_NO_ELSE => "{no e}",
        SPECIAL_NO_THEN => "{no t}",
        SPECIAL_COND_LHS => "{no -t +e}",
        SPECIAL_UCOND_LHS => "{no +t -e}",
        SPECIAL_DEGENERATED_AND => "{AND/bin}",
        SPECIAL_DEGENERATED_AND_LHS_FALSE => "{AND/bin;lhs=-1}",
        _ => "BROKEN GATE",
    }
}

pub fn ite_flags_no_then_clauses(flag: i8) -> bool {
    (flag & SPECIAL_NO_THEN) == SPECIAL_NO_THEN
}

pub fn ite_flags_no_else_clauses(flag: i8) -> bool {
    (flag & SPECIAL_NO_ELSE) == SPECIAL_NO_ELSE
}

pub fn ite_flags_neg_cond_lhs(flag: i8) -> bool {
    (flag & SPECIAL_UCOND_LHS) == SPECIAL_UCOND_LHS
}

pub fn ite_flags_cond_lhs(flag: i8) -> bool {
    (flag & SPECIAL_COND_LHS) == SPECIAL_COND_LHS
}

/*------------------------------------------------------------------------*/

// Optional LRAT reason ('my_dummy_optional' in 'congruence.hpp').

#[derive(Clone, Copy)]
pub struct MyDummyOptional {
    pub content: LitClausePair,
}

impl MyDummyOptional {
    pub fn is_present(&self) -> bool {
        self.content.current_lit != 0
    }
    pub fn reset(&mut self) {
        self.content = LitClausePair::default();
    }
}

impl Default for MyDummyOptional {
    fn default() -> Self {
        MyDummyOptional { content: LitClausePair::default() }
    }
}

impl From<LitClausePair> for MyDummyOptional {
    fn from(p: LitClausePair) -> Self {
        MyDummyOptional { content: p }
    }
}

/*------------------------------------------------------------------------*/

// The core structure of the algorithm: the gate ('Gate' in
// 'congruence.hpp').  It is composed of a left-hand side (`lhs`) and
// the right-hand side literals (`rhs`):
//
//  * AND gate: `lhs == rhs[0] & rhs[1] & ...`
//  * XOR gate: `lhs == rhs[0] ^ rhs[1] ^ ...` (rhs literals are
//    positive variables as extracted; see 'new_xor_gate')
//  * ITE gate: `lhs == rhs[0] ? rhs[1] : rhs[2]` (condition, then,
//    else), normalized by 'normalize_ite_lits_gate'.
//
// `neg_lhs_id` holds the long base clause for AND gates and
// `pos_lhs_ids` the remaining defining clauses.  In this port they
// are only populated for information/debugging (LRAT proof
// production from them is not ported, see the file header).

#[derive(Clone)]
pub struct Gate {
    pub lhs: i32,
    pub tag: CongruenceGateType,
    pub garbage: bool,
    pub indexed: bool,
    pub marked: bool,
    pub degenerated_gate: i8,
    pub rhs: Vec<i32>,
    pub pos_lhs_ids: Vec<LitClausePair>,
    pub neg_lhs_id: MyDummyOptional,
}

impl Gate {
    pub fn new(rhs: Vec<i32>) -> Self {
        Gate {
            lhs: 0,
            tag: CongruenceGateType::AndGate,
            garbage: false,
            indexed: false,
            marked: false,
            degenerated_gate: SPECIAL_NORMAL,
            rhs,
            pos_lhs_ids: Vec::new(),
            neg_lhs_id: MyDummyOptional::default(),
        }
    }
    pub fn arity(&self) -> usize {
        self.rhs.len()
    }
    pub fn contains(&self, lit: i32) -> bool {
        self.rhs.contains(&lit)
    }
    // Reduce the size of the rhs of the gate ('Gate::resize').
    pub fn resize(&mut self, n: usize) {
        debug_assert!(n <= self.rhs.len() || n <= 2);
        self.rhs.truncate(n);
    }
    pub fn set_rhs(&mut self, new_rhs: &[i32]) {
        debug_assert!(new_rhs.len() <= self.rhs.len());
        self.rhs.clear();
        self.rhs.extend_from_slice(new_rhs);
    }
    // Bytes occupied by a gate with 'size' rhs literals
    // ('Gate::bytes').  Only used for parity with the C++ layout;
    // the Rust port stores gates in a 'Vec'.
    pub fn bytes(size: usize) -> usize {
        debug_assert!(size > 1);
        let combined = std::mem::size_of::<Gate>() + size * std::mem::size_of::<i32>();
        crate::util::align(combined, 8)
    }
}

impl Default for Gate {
    fn default() -> Self {
        Gate::new(Vec::new())
    }
}

// Equality on gates ('Gate::operator=='): same type and same rhs
// (the lhs is deliberately not compared).
impl PartialEq for Gate {
    fn eq(&self, other: &Self) -> bool {
        self.tag == other.tag && self.rhs == other.rhs
    }
}
impl Eq for Gate {}

/*------------------------------------------------------------------------*/

// Useful for LRAT generation to update clauses in a controlled way
// ('Rewrite' in 'congruence.hpp').  Retained for the LRAT chain
// helpers below.

#[derive(Clone, Copy)]
pub struct Rewrite {
    pub src: i32,
    pub dst: i32,
    pub id1: i64,
    pub id2: i64,
}

impl Rewrite {
    pub fn new(src: i32, dst: i32, id1: i64, id2: i64) -> Self {
        Rewrite { src, dst, id1, id2 }
    }
}

impl Default for Rewrite {
    fn default() -> Self {
        Rewrite { src: 0, dst: 0, id1: 0, id2: 0 }
    }
}

/*------------------------------------------------------------------------*/

// Compact representation of a binary clause ('CompactBinary' in
// 'congruence.hpp').

#[derive(Clone, Copy)]
pub struct CompactBinary {
    pub clause: *mut Clause,
    pub id: i64,
    pub lit1: i32,
    pub lit2: i32,
}

impl CompactBinary {
    pub fn new(c: *mut Clause, i: i64, l1: i32, l2: i32) -> Self {
        CompactBinary { clause: c, id: i, lit1: l1, lit2: l2 }
    }
}

impl Default for CompactBinary {
    fn default() -> Self {
        CompactBinary { clause: std::ptr::null_mut(), id: 0, lit1: 0, lit2: 0 }
    }
}

/*------------------------------------------------------------------------*/

// Update the ITE special-gate flags from the literals of the gate
// ('update_ite_flags' in 'congruence.cpp', without the assertions;
// callers guard the degenerate cases the assertions excluded).
pub fn update_ite_flags(g: &mut Gate) {
    debug_assert!(g.tag == CongruenceGateType::IteGate);
    debug_assert_eq!(g.arity(), 3);
    let lhs = g.lhs;
    let cond = g.rhs[0];
    let then_lit = g.rhs[1];
    let else_lit = g.rhs[2];
    let mut f = g.degenerated_gate;
    if lhs == cond {
        f |= SPECIAL_NO_NEG_THEN;
        f |= SPECIAL_NO_PLUS_ELSE;
    }
    if lhs == -cond {
        f |= SPECIAL_NO_PLUS_THEN;
        f |= SPECIAL_NO_NEG_ELSE;
    }
    if lhs == then_lit {
        f |= SPECIAL_NO_PLUS_THEN;
        f |= SPECIAL_NO_NEG_THEN;
    }
    if lhs == else_lit {
        f |= SPECIAL_NO_PLUS_ELSE;
        f |= SPECIAL_NO_NEG_ELSE;
    }
    g.degenerated_gate = f;
}

/*------------------------------------------------------------------------*/

// Regular-resolution simulator (private LRAT helper of this port).
// Builds a resolution sequence starting from a main clause and
// resolving one clause at a time; each resolution must have
// exactly one complementary pivot, no pivot variable may be
// resolved twice, and no intermediate resolvent may be
// tautological.  'stored_chain' yields the LRAT chain format
// (reverse resolution order, main clause last).
pub struct ResSim {
    resolvent: Vec<i32>,
    resolved_vars: Vec<i32>,
    seq: Vec<i64>,
    valid: bool,
}

impl ResSim {
    pub fn start(id: i64, lits: &[i32]) -> Self {
        let mut resolvent: Vec<i32> = Vec::new();
        let mut valid = id != 0;
        for &l in lits.iter() {
            if resolvent.contains(&-l) {
                valid = false;
            }
            if !resolvent.contains(&l) {
                resolvent.push(l);
            }
        }
        ResSim {
            resolvent,
            resolved_vars: Vec::new(),
            seq: if valid { vec![id] } else { Vec::new() },
            valid,
        }
    }

    pub fn is_valid(&self) -> bool {
        self.valid
    }

    pub fn resolvent(&self) -> &[i32] {
        &self.resolvent
    }

    pub fn set_eq(&self, target: &[i32]) -> bool {
        if self.resolvent.len() != target.len() {
            return false;
        }
        self.resolvent.iter().all(|l| target.contains(l))
    }

    pub fn resolve(&mut self, id: i64, lits: &[i32]) -> bool {
        if !self.valid || id == 0 {
            return false;
        }
        // Exactly one complementary pivot literal.
        let mut pivot_lit = 0i32;
        let mut found = 0usize;
        for &l in self.resolvent.iter() {
            if lits.contains(&-l) {
                pivot_lit = l;
                found += 1;
            }
        }
        if found != 1 {
            return false;
        }
        let var = pivot_lit.abs();
        if self.resolved_vars.contains(&var) {
            return false;
        }
        let mut next: Vec<i32> = Vec::new();
        for &l in self.resolvent.iter().chain(lits.iter()) {
            if l.abs() == var || next.contains(&l) {
                continue;
            }
            next.push(l);
        }
        // Tautology check.
        for &l in next.iter() {
            if next.contains(&-l) {
                return false;
            }
        }
        self.resolvent = next;
        self.resolved_vars.push(var);
        self.seq.push(id);
        true
    }

    pub fn stored_chain(&self) -> Vec<i64> {
        self.seq.iter().rev().copied().collect()
    }
}

/*------------------------------------------------------------------------*/
// Custom hash structures (Rank 4 of the allocation audit): these
// replace the former SipHash 'HashMap'/'HashSet' uses with cheap
// open-addressing tables closer to the C++ code, which hashes gate
// literals with a nonce hash ('hash_lits' in 'congruence.cpp') and
// compares right-hand sides in place.  Hash values need not match
// the C++ ones, only the behavior (and the performance).

// Murmur3-style finalizer, used as the last mixing step of both
// hashes below so that correlated small literals spread over the
// power-of-two slot index.
fn fmix64(mut h: u64) -> u64 {
    h ^= h >> 33;
    h = h.wrapping_mul(0xff51_afd7_ed55_8ccd);
    h ^= h >> 33;
    h = h.wrapping_mul(0xc4ce_b9fe_1a85_ec53);
    h ^= h >> 33;
    h
}

// Hash of a gate key (tag, rhs slice), in the spirit of the C++
// 'hash_lits': a splitmix-style step per literal over the tag and
// the length.  Pure function of the slice; allocates nothing.
pub fn hash_gate_lits(tag: CongruenceGateType, rhs: &[i32]) -> u64 {
    let mut h = 0x9e37_79b9_7f4a_7c15u64
        ^ (tag as u32 as u64)
            .wrapping_add(1)
            .wrapping_mul(0xbf58_476d_1ce4_e5b9);
    h ^= (rhs.len() as u64).wrapping_mul(0x94d0_49bb_1331_11eb);
    for &lit in rhs {
        let mut z = (lit as i64 as u64)
            .wrapping_add(0x9e37_79b9_7f4a_7c15)
            .wrapping_add(h);
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        h = z ^ (z >> 31);
    }
    fmix64(h)
}

// Gate hash table ('GatesTable'/'table' in the C++ code): an
// open-addressing table with one slot per indexed gate (so several
// gates may share the same (tag, rhs) key, as upstream).  Each slot
// stores the gate index, the hash of its key at insertion time and
// a monotone sequence number.  Searches compare the candidate
// gate's own 'rhs' slice in place and pick the matching gate with
// the smallest sequence number, which exactly reproduces the
// insertion order of the former 'Vec<usize>' per key (including
// after removals and re-insertions of other gates).  Insertion and
// removal probe by the stored hash and the gate index only, so
// none of search/insert/remove clones a key.
pub struct GateTable {
    slots: Vec<GateTableSlot>,
    occupied: usize,
    used: usize, // occupied + tombstones
    next_seq: u64,
}

const GATE_SLOT_EMPTY: u8 = 0;
const GATE_SLOT_OCCUPIED: u8 = 1;
const GATE_SLOT_DELETED: u8 = 2;

#[derive(Clone, Copy)]
struct GateTableSlot {
    hash: u64,
    gate: usize,
    seq: u64,
    state: u8,
}

impl GateTableSlot {
    const EMPTY: GateTableSlot = GateTableSlot {
        hash: 0,
        gate: 0,
        seq: 0,
        state: GATE_SLOT_EMPTY,
    };
}

impl GateTable {
    pub fn new() -> Self {
        GateTable { slots: Vec::new(), occupied: 0, used: 0, next_seq: 0 }
    }

    pub fn clear(&mut self) {
        for slot in self.slots.iter_mut() {
            *slot = GateTableSlot::EMPTY;
        }
        self.occupied = 0;
        self.used = 0;
    }

    pub fn len(&self) -> usize {
        self.occupied
    }

    pub fn is_empty(&self) -> bool {
        self.occupied == 0
    }

    fn rehash(&mut self, new_cap: usize) {
        debug_assert!(new_cap.is_power_of_two() && new_cap > 0);
        let mut new_slots = vec![GateTableSlot::EMPTY; new_cap];
        let mask = (new_cap - 1) as u64;
        for slot in self.slots.iter() {
            if slot.state != GATE_SLOT_OCCUPIED {
                continue;
            }
            let mut idx = (slot.hash & mask) as usize;
            while new_slots[idx].state == GATE_SLOT_OCCUPIED {
                idx = (idx + 1) & (new_cap - 1);
            }
            new_slots[idx] = *slot;
        }
        self.slots = new_slots;
        self.used = self.occupied;
    }

    fn ensure_capacity_for_insert(&mut self) {
        if self.slots.is_empty() {
            self.rehash(64);
            return;
        }
        if (self.used + 1) * 10 > self.slots.len() * 7 {
            // Mostly tombstones: rebuild at the same size; else grow.
            let new_cap = if self.occupied * 2 < self.slots.len() {
                self.slots.len()
            } else {
                self.slots.len() * 2
            };
            self.rehash(new_cap);
        }
    }

    // Index 'gate_idx' under 'hash' (no-op if already present).
    pub fn insert_hash(&mut self, hash: u64, gate_idx: usize) {
        self.ensure_capacity_for_insert();
        let mask = (self.slots.len() - 1) as u64;
        let mut first_deleted: Option<usize> = None;
        let mut idx = (hash & mask) as usize;
        loop {
            let (state, gate) = {
                let slot = &self.slots[idx];
                (slot.state, slot.gate)
            };
            if state == GATE_SLOT_OCCUPIED && gate == gate_idx {
                return;
            }
            if state == GATE_SLOT_EMPTY {
                let (target, reuse) = match first_deleted {
                    Some(d) => (d, true),
                    None => (idx, false),
                };
                self.slots[target] = GateTableSlot {
                    hash,
                    gate: gate_idx,
                    seq: self.next_seq,
                    state: GATE_SLOT_OCCUPIED,
                };
                self.next_seq = self.next_seq.wrapping_add(1);
                self.occupied += 1;
                if !reuse {
                    self.used += 1;
                }
                return;
            }
            if state == GATE_SLOT_DELETED && first_deleted.is_none() {
                first_deleted = Some(idx);
            }
            idx = (idx + 1) & (self.slots.len() - 1);
        }
    }

    // Remove 'gate_idx' from the probe run starting at 'hash'.
    // Returns whether a slot was removed.
    pub fn remove_hash(&mut self, hash: u64, gate_idx: usize) -> bool {
        if self.slots.is_empty() {
            return false;
        }
        let mask = (self.slots.len() - 1) as u64;
        let mut idx = (hash & mask) as usize;
        loop {
            let (state, gate) = {
                let slot = &self.slots[idx];
                (slot.state, slot.gate)
            };
            if state == GATE_SLOT_EMPTY {
                return false;
            }
            if state == GATE_SLOT_OCCUPIED && gate == gate_idx {
                self.slots[idx].state = GATE_SLOT_DELETED;
                self.occupied -= 1;
                return true;
            }
            idx = (idx + 1) & (self.slots.len() - 1);
        }
    }

    // First gate (in insertion order) with the given key, skipping
    // the gate 'except' and garbage gates (the 'find_gate_lits'
    // filtering).  The rhs is compared in place against the
    // candidate gate's own slice.
    pub fn find_first(
        &self,
        gates: &[Gate],
        hash: u64,
        tag: CongruenceGateType,
        rhs: &[i32],
        except: Option<usize>,
    ) -> Option<usize> {
        if self.slots.is_empty() {
            return None;
        }
        let mask = (self.slots.len() - 1) as u64;
        let mut idx = (hash & mask) as usize;
        let mut best: Option<(u64, usize)> = None;
        loop {
            let slot = self.slots[idx];
            if slot.state == GATE_SLOT_EMPTY {
                break;
            }
            if slot.state == GATE_SLOT_OCCUPIED && slot.hash == hash {
                let gi = slot.gate;
                if Some(gi) != except && gi < gates.len() {
                    let g = &gates[gi];
                    if g.tag == tag && !g.garbage && g.rhs.as_slice() == rhs {
                        if best.map_or(true, |(best_seq, _)| slot.seq < best_seq) {
                            best = Some((slot.seq, gi));
                        }
                    }
                }
            }
            idx = (idx + 1) & (self.slots.len() - 1);
        }
        best.map(|(_, gi)| gi)
    }
}

impl Default for GateTable {
    fn default() -> Self {
        GateTable::new()
    }
}

// Pack a 'binary_key' pair (already ordered by 'vlit', see
// 'binary_key' below) into a single 'u64' set key.  Packing is a
// bijection on pairs, so set equality is exactly the former
// '(i32, i32)' pair equality, orientation included.
pub fn pack_binary_key(key: (i32, i32)) -> u64 {
    ((key.0 as u32 as u64) << 32) | (key.1 as u32 as u64)
}

// Set of binary-clause keys: a small open-addressing set of packed
// 'u64' keys.  Inserts during closure are one-by-one (each
// 'add_binary_clause' must be visible to the next duplicate check),
// so a sorted 'Vec' with O(n) insertion shifts is not viable at
// this number of binaries; this set gives the same semantics as
// the former 'HashSet<(i32, i32)>' without SipHash or per-key
// allocation.
pub struct BinarySet {
    slots: Vec<BinarySetSlot>,
    len: usize,
}

#[derive(Clone, Copy, Default)]
struct BinarySetSlot {
    key: u64,
    occupied: bool,
}

impl BinarySet {
    pub fn new() -> Self {
        BinarySet { slots: Vec::new(), len: 0 }
    }

    pub fn clear(&mut self) {
        for slot in self.slots.iter_mut() {
            *slot = BinarySetSlot::default();
        }
        self.len = 0;
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    fn hash_key(key: u64) -> u64 {
        fmix64(key.wrapping_add(0x9e37_79b9_7f4a_7c15))
    }

    fn grow(&mut self, new_cap: usize) {
        debug_assert!(new_cap.is_power_of_two() && new_cap > 0);
        let mut new_slots = vec![BinarySetSlot::default(); new_cap];
        let mask = (new_cap - 1) as u64;
        for slot in self.slots.iter() {
            if !slot.occupied {
                continue;
            }
            let mut idx = (Self::hash_key(slot.key) & mask) as usize;
            while new_slots[idx].occupied {
                idx = (idx + 1) & (new_cap - 1);
            }
            new_slots[idx] = *slot;
        }
        self.slots = new_slots;
    }

    pub fn contains(&self, key: u64) -> bool {
        if self.slots.is_empty() {
            return false;
        }
        let mask = (self.slots.len() - 1) as u64;
        let mut idx = (Self::hash_key(key) & mask) as usize;
        loop {
            let slot = self.slots[idx];
            if !slot.occupied {
                return false;
            }
            if slot.key == key {
                return true;
            }
            idx = (idx + 1) & (self.slots.len() - 1);
        }
    }

    // Returns true iff 'key' was newly inserted.
    pub fn insert(&mut self, key: u64) -> bool {
        if self.slots.is_empty() {
            self.grow(64);
        } else if (self.len + 1) * 10 > self.slots.len() * 7 {
            let new_cap = self.slots.len() * 2;
            self.grow(new_cap);
        }
        let mask = (self.slots.len() - 1) as u64;
        let mut idx = (Self::hash_key(key) & mask) as usize;
        loop {
            if !self.slots[idx].occupied {
                self.slots[idx] = BinarySetSlot { key, occupied: true };
                self.len += 1;
                return true;
            }
            if self.slots[idx].key == key {
                return false;
            }
            idx = (idx + 1) & (self.slots.len() - 1);
        }
    }
}

impl Default for BinarySet {
    fn default() -> Self {
        BinarySet::new()
    }
}

/*------------------------------------------------------------------------*/

// The congruence closure state ('Closure' in 'congruence.hpp').
// Gates are referenced by their index in `gates`; `table` maps
// (gate type, rhs) to that index and `gatetab` (the 'goccs' of the
// C++ code) maps a literal (by 'vlit') to the gates containing it.
pub struct Closure {
    pub internal: *mut Internal,
    pub dummy_search_gate: Gate,
    pub dummy_search_gate_capacity: usize,
    pub extra_clauses: Vec<*mut Clause>,
    pub binaries: Vec<CompactBinary>,
    pub offsetsize: Vec<(usize, usize)>,
    pub full_watching: bool,
    pub nonces: [u64; 16],
    pub marks: Vec<i8>,
    pub mu1_ids: Vec<LitClausePair>,
    pub mu2_ids: Vec<LitClausePair>,
    pub mu4_ids: Vec<LitClausePair>,
    pub lits: Vec<i32>,
    pub rhs: Vec<i32>,
    pub unsimplified: Vec<i32>,
    pub chain: Vec<i32>,
    pub clause: Vec<i32>,
    pub glargecounts: Vec<u64>,
    pub gnew_largecounts: Vec<u64>,
    pub gates: Vec<Gate>,
    // Gate hash table ('table' in the C++ code): maps (gate type,
    // rhs) to all gates indexed under that key.  Upstream's table
    // can hold several gates with the same rhs (in particular the
    // gate currently being rewritten eagerly in place, excluded
    // via 'except' in searches); 'GateTable' stores one slot per
    // gate and reproduces the former per-key insertion order.
    pub table: GateTable,
    pub gatetab: Vec<Vec<usize>>,
    pub garbage: Vec<usize>,
    pub condbin: [LitImplications; 2],
    pub condeq: [LitEquivalences; 2],
    pub schedule: VecDeque<i32>,
    pub scheduled: Vec<bool>,
    pub lrat_chain: Vec<i64>,
    pub lrat_chain_and_gate: Vec<LitClausePair>,
    pub representant: Vec<i32>,
    pub eager_representant: Vec<i32>,
    // LRAT ids of the representative clauses.  Only allocated in
    // LRAT mode in the C++ code (and here).
    pub representant_id: Vec<i64>,
    pub eager_representative_id: Vec<i64>,
    // Private LRAT helpers (this port, not in upstream): the gate
    // currently being evaluated under representatives (set by
    // 'evaluate_gate'/'propagate_binary_clauses_in_and_gates' in
    // LRAT mode so that 'learn_unit_if_new'/'merge_literals' can
    // build their chains from that gate's defining clauses), and
    // an opt-in recording of emitted (target clause, stored chain,
    // antecedent clauses) triples used by the unit tests to verify
    // the chains by re-simulating the resolutions.
    pub lrat_ctx_gate: Option<usize>,
    pub record_lrat: bool,
    pub lrat_log: Vec<(Vec<i32>, Vec<i64>, Vec<(i64, Vec<i32>)>)>,
    pub lazy_propagated_idx: Vec<i8>,
    pub units: usize,
    // Set of binary clauses (normalized by 'vlit' order) present in
    // the clause database, used to avoid learning duplicate binary
    // clauses in 'add_binary_clause'.  (Rust addition; the C++
    // code instead relies on the 'binaries'/'offsetsize' compact
    // list during 'extract_binaries' and on duplicate clauses being
    // removed later by 'mark_duplicated_binary_clauses_as_garbage'.
    // Keys are 'binary_key' pairs packed into 'u64's (see
    // 'pack_binary_key'); 'BinarySet' is the open-addressing set
    // chosen over a sorted 'Vec' because inserts are one-by-one.)
    pub binary_set: BinarySet,
}

pub fn binary_key(internal: &Internal, a: i32, b: i32) -> (i32, i32) {
    if internal.vlit(a) < internal.vlit(b) { (a, b) } else { (b, a) }
}

impl Closure {
    pub fn new(internal: *mut Internal) -> Self {
        Closure {
            internal,
            dummy_search_gate: Gate::default(),
            dummy_search_gate_capacity: 0,
            extra_clauses: Vec::new(),
            binaries: Vec::new(),
            offsetsize: Vec::new(),
            full_watching: false,
            nonces: [0; 16],
            marks: Vec::new(),
            mu1_ids: Vec::new(),
            mu2_ids: Vec::new(),
            mu4_ids: Vec::new(),
            lits: Vec::new(),
            rhs: Vec::new(),
            unsimplified: Vec::new(),
            chain: Vec::new(),
            clause: Vec::new(),
            glargecounts: Vec::new(),
            gnew_largecounts: Vec::new(),
            gates: Vec::new(),
            table: GateTable::new(),
            gatetab: Vec::new(),
            garbage: Vec::new(),
            condbin: [Vec::new(), Vec::new()],
            condeq: [Vec::new(), Vec::new()],
            schedule: VecDeque::new(),
            scheduled: Vec::new(),
            lrat_chain: Vec::new(),
            lrat_chain_and_gate: Vec::new(),
            representant: Vec::new(),
            eager_representant: Vec::new(),
            representant_id: Vec::new(),
            eager_representative_id: Vec::new(),
            lrat_ctx_gate: None,
            record_lrat: false,
            lrat_log: Vec::new(),
            lazy_propagated_idx: Vec::new(),
            units: 0,
            binary_set: BinarySet::new(),
        }
    }

    fn vlit(&self, lit: i32) -> usize {
        unsafe { (*self.internal).vlit(lit) }
    }

    /*--------------------------------------------------------------------*/
    // LRAT helpers (this port; see the file header for the design).
    // Chains are built by simulating regular resolutions and stored
    // in reverse resolution order (main clause last), matching the
    // convention used by 'analyze.rs'/'decompose.rs'.

    pub fn lrat_mode(&self) -> bool {
        let internal_ptr = self.internal;
        unsafe { (*internal_ptr).lrat || (*internal_ptr).frat }
    }

    // Pure DRAT proof mode (this port): a proof is traced
    // ('proof != 0') without LRAT/FRAT antecedent ids.  This is
    // the mode upstream 'congruence.cpp' also runs in, adding
    // temporary clauses to the proof and deleting them through
    // 'proof->add_derived_clause'/'proof->delete_clause'
    // (e.g. in 'new_tmp_clause', 'check_and_add_to_proof_chain'
    // and 'reset_closure').
    pub fn drat_mode(&self) -> bool {
        let internal_ptr = self.internal;
        unsafe {
            (*internal_ptr).proof != 0 && !(*internal_ptr).lrat && !(*internal_ptr).frat
        }
    }

    // Simulation-verified derivation mode: LRAT/FRAT (chains
    // checked by id) or pure DRAT (the same resolution
    // derivations emitted as RUP additions to the DRAT
    // checker; see the file header).  All derivation sites
    // that are gated on 'lrat_mode' for proof production use
    // this predicate instead, with the same bounds and the
    // same skip-on-failure behavior in both cases.  A few
    // LRAT-only bookkeeping sites (eager representatives,
    // mu2/mu4 reasons, 'push_lrat_unit') deliberately keep
    // testing 'lrat_mode'/'lrat' directly, as upstream.
    pub fn sim_mode(&self) -> bool {
        self.lrat_mode() || self.drat_mode()
    }

    // Synthetic DRAT unit-clause id encoding a root-level unit
    // literal (negative, hence disjoint from all real clause
    // ids, which are positive).  Only used in 'drat_mode',
    // where 'learn_unit_clause' does not store real unit ids.
    pub fn drat_unit_id(lit: i32) -> i64 {
        let var = lit.unsigned_abs() as i64;
        -(2 * var + if lit < 0 { 1 } else { 0 })
    }

    pub fn drat_unit_lit(id: i64) -> Option<i32> {
        if id >= 0 {
            return None;
        }
        let code = -id;
        let var = (code / 2) as i32;
        if var <= 0 {
            return None;
        }
        Some(if code % 2 == 1 { -var } else { var })
    }

    pub fn representative_id_val(&self, lit: i32) -> i64 {
        let idx = self.vlit(lit);
        if idx < self.representant_id.len() {
            self.representant_id[idx]
        } else {
            0
        }
    }

    pub fn eager_representative_id_val(&self, lit: i32) -> i64 {
        let idx = self.vlit(lit);
        if idx < self.eager_representative_id.len() {
            self.eager_representative_id[idx]
        } else {
            0
        }
    }

    // Literals of the clause with the given id (temporary clauses
    // first, then the clause database), or of the root-level unit
    // clause with that id.
    pub fn antecedent_lits(&self, id: i64) -> Vec<i32> {
        if id == 0 {
            return Vec::new();
        }
        // Synthetic DRAT unit ids (see 'drat_unit_id').
        if id < 0 {
            return match Self::drat_unit_lit(id) {
                Some(lit) => vec![lit],
                None => Vec::new(),
            };
        }
        for &c in self.extra_clauses.iter() {
            if !c.is_null() && unsafe { (*c).id } == id {
                return unsafe { (*c).lits().to_vec() };
            }
        }
        let internal_ptr = self.internal;
        let internal = unsafe { &*internal_ptr };
        for &c in internal.clauses.iter() {
            if unsafe { (*c).id } == id {
                return unsafe { (*c).lits().to_vec() };
            }
        }
        // Root-level unit clause?
        for (uidx, &uid) in internal.unit_clauses_idx.iter().enumerate() {
            if uid == id && uidx >= 2 {
                let var = (uidx / 2) as i32;
                return vec![if uidx % 2 == 1 { -var } else { var }];
            }
        }
        Vec::new()
    }

    pub fn record_lrat(&mut self, target: &[i32], chain: &[i64]) {
        if !self.record_lrat {
            return;
        }
        let antecedents = chain
            .iter()
            .map(|&id| (id, self.antecedent_lits(id)))
            .collect();
        self.lrat_log.push((target.to_vec(), chain.to_vec(), antecedents));
    }

    // Id of the root-level unit clause for a true literal (0 if
    // there is none, e.g. in tests that assign without tracking).
    // In pure DRAT mode 'learn_unit_clause' does not store real
    // unit ids (it only does so for LRAT/FRAT), so a synthetic
    // negative id encoding 'lit' is returned instead (see
    // 'drat_unit_id'); the unit clause itself is already in
    // the DRAT checker's clause set, and DRAT tracers ignore
    // the chain ids such derivations carry.
    pub fn unit_clause_id(&self, lit: i32) -> i64 {
        if !self.sim_mode() {
            return 0;
        }
        let internal_ptr = self.internal;
        let internal = unsafe { &*internal_ptr };
        if internal.val(lit) <= 0 {
            return 0;
        }
        let idx = internal.vlit(lit);
        let stored = if idx < internal.unit_clauses_idx.len() {
            internal.unit_clauses_idx[idx]
        } else {
            0
        };
        if stored != 0 || self.lrat_mode() {
            stored
        } else {
            Self::drat_unit_id(lit)
        }
    }

    // Representative hop clauses on the path from 'lit' to its
    // root: clause '(-cur, next)' with id 'representative_id(cur)'
    // for each step.  Returns None if some hop has no id.
    pub fn rep_hops(&self, lit: i32) -> Option<Vec<(i64, Vec<i32>)>> {
        let mut res = Vec::new();
        let mut cur = lit;
        // Bound the walk by the number of variables.
        let max_var = unsafe { (*self.internal).max_var };
        for _ in 0..(max_var + 2) {
            let nxt = self.representative_val(cur);
            if nxt == cur {
                return Some(res);
            }
            let id = self.representative_id_val(cur);
            if id == 0 {
                return None;
            }
            res.push((id, vec![-cur, nxt]));
            cur = nxt;
        }
        None
    }

    // Resolve the representative hops for 'lit' into 'sim' (in
    // path order), rewriting 'lit' to its representative.
    pub fn sim_rewrite_lit(&self, sim: &mut ResSim, lit: i32) -> bool {
        match self.rep_hops(lit) {
            Some(hops) => {
                for (id, lits) in hops.iter() {
                    if !sim.resolve(*id, lits) {
                        return false;
                    }
                }
                true
            }
            None => false,
        }
    }

    // Allocate a temporary clause owned by this closure (not added
    // to the clause database, not watched, no stats), derived by
    // the stored LRAT 'chain' (reverse resolution order).
    pub fn new_tmp_clause_lits(&mut self, lits: &[i32], chain: &[i64]) -> *mut Clause {
        let internal_ptr = self.internal;
        let internal = unsafe { &mut *internal_ptr };
        internal.clause_id += 1;
        let id = internal.clause_id;
        let c = Clause::new_alloc(id, false, lits.len() as i32, lits);
        self.extra_clauses.push(c);
        if internal.proof != 0 {
            let proof = internal.proof as *mut crate::proof::Proof;
            unsafe { (*proof).add_derived_clause_literals(id, false, lits, chain) };
        }
        self.record_lrat(lits, chain);
        c
    }

    // Defining clauses (id, literals) of a gate.  Deduplication is
    // a linear scan of the pool itself: a pool holds one clause per
    // defining clause of a single gate (arity + 1 entries, small in
    // practice), so this avoids allocating a hash set per call.
    pub fn gate_pool(&self, gate_idx: usize) -> Vec<(i64, Vec<i32>)> {
        let mut pool: Vec<(i64, Vec<i32>)> = Vec::new();
        let g = &self.gates[gate_idx];
        if g.neg_lhs_id.is_present() && !g.neg_lhs_id.content.clause.is_null() {
            let c = g.neg_lhs_id.content.clause;
            let id = unsafe { (*c).id };
            if id != 0 && !pool.iter().any(|&(pid, _)| pid == id) {
                pool.push((id, unsafe { (*c).lits().to_vec() }));
            }
        }
        for p in g.pos_lhs_ids.iter() {
            if p.clause.is_null() {
                continue;
            }
            let id = unsafe { (*p.clause).id };
            if id != 0 && !pool.iter().any(|&(pid, _)| pid == id) {
                pool.push((id, unsafe { (*p.clause).lits().to_vec() }));
            }
        }
        pool
    }

    // Extend a pool with representative hop clauses for the given
    // literals (and their negations) and with unit clauses for
    // the variables occurring in the pool or the given literals.
    pub fn augment_pool(
        &self,
        pool: &mut Vec<(i64, Vec<i32>)>,
        lits: &[i32],
    ) {
        // Linear deduplication instead of per-call hash sets: pools
        // and their variable sets are gate-local (see 'gate_pool'),
        // hence small.  'vars' keeps first-seen order (the former
        // 'HashSet' iteration order for the unit loop was arbitrary
        // anyway); membership against the pool itself includes the
        // hops/units appended below, exactly as the former
        // 'seen_ids' set did.
        let mut vars: Vec<i32> = Vec::new();
        for &lit in lits.iter() {
            let v = lit.abs();
            if !vars.contains(&v) {
                vars.push(v);
            }
        }
        for (_, clits) in pool.iter() {
            for &lit in clits.iter() {
                let v = lit.abs();
                if !vars.contains(&v) {
                    vars.push(v);
                }
            }
        }
        for &lit in lits.iter() {
            for l in [lit, -lit] {
                if let Some(hops) = self.rep_hops(l) {
                    for (id, hop_lits) in hops {
                        if !pool.iter().any(|&(pid, _)| pid == id) {
                            pool.push((id, hop_lits));
                        }
                    }
                }
            }
        }
        for v in vars {
            for l in [v, -v] {
                let id = self.unit_clause_id(l);
                if id != 0 && !pool.iter().any(|&(pid, _)| pid == id) {
                    pool.push((id, vec![l]));
                }
            }
        }
    }

    // Bounded saturation prover: derive 'target' (as a set of
    // literals) by binary resolutions from 'pool', materialising
    // every intermediate resolvent as a temporary clause in the
    // proof.  On success returns the stored LRAT chain (reverse
    // resolution order) deriving the target directly from pool
    // clauses and intermediates.  Returns None when the target is
    // not derived within the bounds (callers then skip the
    // derivation in LRAT mode).
    pub fn prove_from_pool(
        &mut self,
        pool: &[(i64, Vec<i32>)],
        target: &[i32],
        max_size: usize,
    ) -> Option<Vec<i64>> {
        fn norm(lits: &[i32]) -> Vec<i32> {
            let mut v: Vec<i32> = Vec::new();
            for &l in lits.iter() {
                if !v.contains(&l) {
                    v.push(l);
                }
            }
            v.sort_by_key(|&l| (l.abs(), l < 0));
            v
        }
        let target_set = norm(target);
        let mut known: Vec<(i64, Vec<i32>)> = Vec::new();
        for (id, lits) in pool.iter() {
            if *id == 0 {
                continue;
            }
            let s = norm(lits);
            if s == target_set {
                return Some(vec![*id]);
            }
            if !known.iter().any(|(_, k)| *k == s) {
                known.push((*id, s));
            }
        }
        let mut derived = 0usize;
        let mut processed = 0usize;
        while processed < known.len() {
            let (id_a, clause_a) = known[processed].clone();
            let mut j = processed + 1;
            while j < known.len() {
                let (id_b, clause_b) = known[j].clone();
                j += 1;
                // Find complementary pivots between the clauses.
                let mut pivot: Option<i32> = None;
                let mut tautological = false;
                for &l in clause_a.iter() {
                    if clause_b.contains(&-l) {
                        if pivot.is_some() {
                            tautological = true;
                            break;
                        }
                        pivot = Some(l.abs());
                    }
                }
                if tautological {
                    continue;
                }
                let pv = match pivot {
                    Some(v) => v,
                    None => continue,
                };
                let mut resolvent: Vec<i32> = Vec::new();
                for &l in clause_a.iter().chain(clause_b.iter()) {
                    if l.abs() == pv || resolvent.contains(&l) {
                        continue;
                    }
                    resolvent.push(l);
                }
                resolvent.sort_by_key(|&l| (l.abs(), l < 0));
                if resolvent.len() > max_size {
                    continue;
                }
                if resolvent == target_set {
                    // Verify the final resolution by simulation.
                    let mut sim = ResSim::start(id_a, &clause_a);
                    if sim.resolve(id_b, &clause_b) && sim.set_eq(&target_set) {
                        return Some(sim.stored_chain());
                    }
                    continue;
                }
                if known.iter().any(|(_, k)| *k == resolvent) {
                    continue;
                }
                derived += 1;
                if derived > 4096 {
                    return None;
                }
                let chain = vec![id_b, id_a];
                let c = self.new_tmp_clause_lits(&resolvent, &chain);
                if c.is_null() {
                    return None;
                }
                let tmp_id = unsafe { (*c).id };
                known.push((tmp_id, resolvent));
            }
            processed += 1;
        }
        None
    }

    // Try to prove the unit 'target' from 'pool': first a cheap
    // single-clause derivation (one pool clause, representative
    // rewriting, unit resolutions), then the saturation prover.
    pub fn prove_unit_from_pool(
        &mut self,
        pool: &[(i64, Vec<i32>)],
        target: i32,
    ) -> Option<Vec<i64>> {
        // Single-clause attempts.
        for (id, lits) in pool.iter() {
            let mut sim = ResSim::start(*id, lits);
            let mut ok = sim.is_valid();
            if ok {
                for &lit in lits.iter() {
                    let v = unsafe { (*self.internal).val(lit) };
                    if v < 0 {
                        let uid = self.unit_clause_id(-lit);
                        if uid == 0 || !sim.resolve(uid, &[-lit]) {
                            ok = false;
                            break;
                        }
                    } else if !self.sim_rewrite_lit(&mut sim, lit) {
                        ok = false;
                        break;
                    }
                }
            }
            if ok {
                // Remove falsified literals appearing after rewriting.
                let current = sim.resolvent().to_vec();
                for lit in current.iter() {
                    if unsafe { (*self.internal).val(*lit) } < 0 {
                        let uid = self.unit_clause_id(-*lit);
                        if uid == 0 || !sim.resolve(uid, &[-*lit]) {
                            ok = false;
                            break;
                        }
                    }
                }
            }
            if ok && sim.set_eq(&[target]) {
                return Some(sim.stored_chain());
            }
        }
        let max_size = pool
            .iter()
            .map(|(_, lits)| lits.len())
            .max()
            .unwrap_or(2)
            .max(2);
        self.prove_from_pool(pool, &[target], max_size)
    }

    // Prove a unit forced by a binary clause seen as a dummy AND
    // gate (private LRAT helper for
    // 'propagate_binary_clauses_in_and_gates').
    pub fn prove_dummy_and_unit(
        &mut self,
        c: *mut Clause,
        gate_idx: usize,
        unit: i32,
    ) -> Option<Vec<i64>> {
        let mut pool = self.gate_pool(gate_idx);
        pool.push((unsafe { (*c).id }, unsafe { (*c).lits().to_vec() }));
        self.augment_pool(&mut pool, &[unit]);
        self.prove_unit_from_pool(&pool, unit)
    }

    /*--------------------------------------------------------------------*/
    // Helpers for the eager-rewriting merge/unit producers below.
    // Upstream builds its LRAT chains from the eagerly rewritten
    // reason clauses of the gates involved; here the same chains
    // are produced by regular-resolution simulation from the
    // gates' defining clauses (plus representative hops and root
    // units), and every chain is re-verified by simulation before
    // it is materialised or handed to 'learn_congruence_unit', so
    // no invalid proof can be emitted even where a producer's
    // chain does not have the exact shape upstream would build.

    // Verify a stored chain (reverse resolution order) derives
    // exactly 'target' from the antecedent clauses identified by
    // its ids (temporary clauses, database clauses, root units).
    pub fn verify_stored_chain(&self, target: &[i32], chain: &[i64]) -> bool {
        if chain.is_empty() || chain.iter().any(|&id| id == 0) {
            return false;
        }
        let mut rev = chain.iter().rev();
        let first_id = *rev.next().unwrap();
        let first_lits = self.antecedent_lits(first_id);
        if first_lits.is_empty() {
            return false;
        }
        let mut sim = ResSim::start(first_id, &first_lits);
        if !sim.is_valid() {
            return false;
        }
        for &id in rev {
            let lits = self.antecedent_lits(id);
            if lits.is_empty() || !sim.resolve(id, &lits) {
                return false;
            }
        }
        sim.set_eq(target)
    }

    // Like 'augment_pool', but additionally adds representative
    // hop clauses for every literal occurring in the pool itself
    // (sound: hop clauses are derived equivalence clauses; they
    // let the saturation prover use eager/lazy rewrites of rhs
    // literals that only appear inside the defining clauses).
    pub fn augment_pool_all(&self, pool: &mut Vec<(i64, Vec<i32>)>, lits: &[i32]) {
        self.augment_pool(pool, lits);
        let pool_lits: Vec<i32> = pool
            .iter()
            .flat_map(|(_, clause_lits)| clause_lits.iter().copied())
            .collect();
        self.augment_pool(pool, &pool_lits);
    }

    // Prove the binary clause '(a b)' from 'pool' (augmented with
    // representative hops and unit clauses); on success returns
    // the verified stored chain deriving it.
    pub fn prove_binary_from_pool(
        &mut self,
        pool: &[(i64, Vec<i32>)],
        a: i32,
        b: i32,
        extra: &[i32],
    ) -> Option<Vec<i64>> {
        if a == 0 || b == 0 || a == b || a == -b {
            return None;
        }
        let mut augmented: Vec<(i64, Vec<i32>)> = pool.to_vec();
        let mut ex: Vec<i32> = extra.to_vec();
        ex.push(a);
        ex.push(b);
        self.augment_pool_all(&mut augmented, &ex);
        let max_size = augmented
            .iter()
            .map(|(_, clause_lits)| clause_lits.len())
            .max()
            .unwrap_or(2)
            .max(2);
        let chain = self.prove_from_pool(&augmented, &[a, b], max_size)?;
        if self.verify_stored_chain(&[a, b], &chain) {
            Some(chain)
        } else {
            None
        }
    }

    // Prove 'unit' from 'pool' and learn it through
    // 'learn_congruence_unit' (simulation-verified in proof
    // modes; a plain learned unit otherwise).  Returns whether
    // the unit ended up assigned (or a conflict was derived).
    pub fn prove_and_learn_unit_from_pool(
        &mut self,
        pool: &[(i64, Vec<i32>)],
        unit: i32,
        extra: &[i32],
    ) -> bool {
        let internal_ptr = self.internal;
        if unsafe { (*internal_ptr).val(unit) } > 0 {
            return true;
        }
        if !self.sim_mode() {
            self.lrat_chain.clear();
            return self.learn_congruence_unit(unit);
        }
        let mut augmented: Vec<(i64, Vec<i32>)> = pool.to_vec();
        let mut ex: Vec<i32> = extra.to_vec();
        ex.push(unit);
        self.augment_pool_all(&mut augmented, &ex);
        match self.prove_unit_from_pool(&augmented, unit) {
            Some(chain) if self.verify_stored_chain(&[unit], &chain) => {
                self.lrat_chain = chain;
                self.learn_congruence_unit(unit);
                (unsafe { (*internal_ptr).val(unit) }) > 0 || unsafe { (*internal_ptr).unsat }
            }
            _ => {
                self.lrat_chain.clear();
                false
            }
        }
    }

    // Learn 'unit' from the defining clauses of one gate
    // ('eager_learn_unit_from_pool' with 'gate_pool(gate_idx)').
    pub fn eager_learn_unit_from_gate(
        &mut self,
        gate_idx: usize,
        unit: i32,
        extra: &[i32],
    ) -> bool {
        let pool = self.gate_pool(gate_idx);
        self.prove_and_learn_unit_from_pool(&pool, unit, extra)
    }

    // Materialise the binary clause 'target' derived by the
    // verified stored 'chain' as a temporary clause, or reuse
    // the single antecedent clause if it already is 'target'.
    pub fn materialize_tmp_binary(
        &mut self,
        target: &[i32],
        chain: &[i64],
    ) -> Option<(i64, Vec<i32>)> {
        if !self.verify_stored_chain(target, chain) {
            return None;
        }
        if chain.len() == 1 {
            let lits = self.antecedent_lits(chain[0]);
            if lits.len() == target.len() && lits.iter().all(|lit| target.contains(lit)) {
                return Some((chain[0], target.to_vec()));
            }
        }
        let c = self.new_tmp_clause_lits(target, chain);
        if c.is_null() {
            return None;
        }
        Some((unsafe { (*c).id }, target.to_vec()))
    }

    // Merge 'lit' and 'other' from two verified chains, in the
    // shape of upstream's 'really_merge_literals' with its two
    // temporary equivalence clauses: 'chain_lit' proves
    // '(other -lit)' and 'chain_ulit' proves '(-other lit)'.
    // This is the eager path for the merge producers below; the
    // representative binaries themselves are then derived by
    // 'really_merge_with_tmps' (simulation), exactly as in
    // 'merge_from_pool'.
    pub fn merge_from_chains(
        &mut self,
        lit: i32,
        other: i32,
        chain_lit: &[i64],
        chain_ulit: &[i64],
    ) -> bool {
        if lit == other || lit == 0 || other == 0 {
            return false;
        }
        let tmp_b = match self.materialize_tmp_binary(&[other, -lit], chain_lit) {
            Some(tmp) => tmp,
            None => return false,
        };
        let tmp_a = match self.materialize_tmp_binary(&[-other, lit], chain_ulit) {
            Some(tmp) => tmp,
            None => return false,
        };
        self.really_merge_with_tmps(lit, other, tmp_a, tmp_b)
    }

    /*--------------------------------------------------------------------*/
    // Marking structure ('Closure::marked' and friends)

    pub fn marked(&mut self, lit: i32) -> &mut i8 {
        let idx = self.vlit(lit);
        &mut self.marks[idx]
    }

    pub fn marked_val(&self, lit: i32) -> i8 {
        let idx = self.vlit(lit);
        if idx < self.marks.len() { self.marks[idx] } else { 0 }
    }

    pub fn unmark_all(&mut self) {
        let internal_ptr = self.internal;
        let internal = unsafe { &mut *internal_ptr };
        let analyzed = internal.analyzed.clone();
        for lit in analyzed {
            debug_assert!(self.marked_val(lit) != 0);
            *self.marked(lit) = 0;
        }
        internal.analyzed.clear();
    }

    pub fn set_mu1_reason(&mut self, lit: i32, c: *mut Clause) {
        debug_assert!(self.marked_val(lit) & 1 != 0);
        let idx = self.vlit(lit);
        if idx < self.mu1_ids.len() {
            self.mu1_ids[idx] = LitClausePair::new(lit, c);
        }
    }

    pub fn set_mu2_reason(&mut self, lit: i32, c: *mut Clause) {
        debug_assert!(self.marked_val(lit) & 2 != 0);
        if !unsafe { (*self.internal).lrat } {
            return;
        }
        let idx = self.vlit(lit);
        if idx < self.mu2_ids.len() {
            self.mu2_ids[idx] = LitClausePair::new(lit, c);
        }
    }

    pub fn set_mu4_reason(&mut self, lit: i32, c: *mut Clause) {
        debug_assert!(self.marked_val(lit) & 4 != 0);
        if !unsafe { (*self.internal).lrat } {
            return;
        }
        let idx = self.vlit(lit);
        if idx < self.mu4_ids.len() {
            self.mu4_ids[idx] = LitClausePair::new(lit, c);
        }
    }

    pub fn marked_mu1(&self, lit: i32) -> LitClausePair {
        let idx = self.vlit(lit);
        if idx < self.mu1_ids.len() { self.mu1_ids[idx] } else { LitClausePair::default() }
    }

    pub fn marked_mu2(&self, lit: i32) -> LitClausePair {
        let idx = self.vlit(lit);
        if idx < self.mu2_ids.len() { self.mu2_ids[idx] } else { LitClausePair::default() }
    }

    pub fn marked_mu4(&self, lit: i32) -> LitClausePair {
        let idx = self.vlit(lit);
        if idx < self.mu4_ids.len() { self.mu4_ids[idx] } else { LitClausePair::default() }
    }

    /*--------------------------------------------------------------------*/
    // Sorting literals by variable ('vlit' order)

    pub fn sort_literals_by_var(&self, lits: &mut [i32]) {
        let internal_ptr = self.internal;
        let internal = unsafe { &*internal_ptr };
        lits.sort_by_key(|&a| internal.vlit(a));
    }

    pub fn sort_literals_by_var_gate(&mut self, idx: usize) {
        let internal_ptr = self.internal;
        let internal = unsafe { &*internal_ptr };
        self.gates[idx].rhs.sort_by_key(|&a| internal.vlit(a));
    }

    pub fn sort_lits_by_var(internal_ptr: *mut Internal, lits: &mut [i32]) {
        let internal = unsafe { &*internal_ptr };
        lits.sort_by_key(|&a| internal.vlit(a));
    }

    /*--------------------------------------------------------------------*/
    // Union-find representatives (lazy and eager)

    pub fn representative(&mut self, lit: i32) -> &mut i32 {
        let idx = self.vlit(lit);
        &mut self.representant[idx]
    }

    pub fn representative_val(&self, lit: i32) -> i32 {
        let idx = self.vlit(lit);
        self.representant[idx]
    }

    pub fn eager_representative(&mut self, lit: i32) -> &mut i32 {
        let idx = self.vlit(lit);
        &mut self.eager_representant[idx]
    }

    pub fn eager_representative_val(&self, lit: i32) -> i32 {
        let idx = self.vlit(lit);
        self.eager_representant[idx]
    }

    pub fn representative_id(&mut self, lit: i32) -> &mut i64 {
        let idx = self.vlit(lit);
        &mut self.representant_id[idx]
    }

    pub fn eager_representative_id_ref(&mut self, lit: i32) -> &mut i64 {
        let idx = self.vlit(lit);
        &mut self.eager_representative_id[idx]
    }

    pub fn lazy_propagated(&mut self, lit: i32) -> &mut i8 {
        let internal_ptr = self.internal;
        let idx = unsafe { (*internal_ptr).vidx(lit) } as usize;
        &mut self.lazy_propagated_idx[idx]
    }

    pub fn find_representative(&mut self, lit: i32) -> i32 {
        let mut res = lit;
        let mut nxt = lit;
        loop {
            res = nxt;
            nxt = self.representative_val(nxt);
            if nxt == res {
                break;
            }
        }
        res
    }

    pub fn find_representative_and_compress_no_proofs(&mut self, lit: i32) -> i32 {
        let res = self.find_representative(lit);
        *self.representative(lit) = res;
        *self.representative(-lit) = -res;
        res
    }

    pub fn find_representative_already_compressed(&self, lit: i32) -> i32 {
        let res = self.representative_val(lit);
        debug_assert_eq!(self.representative_val(res), res);
        res
    }

    // 'find_representative_and_compress' of the C++ code: in LRAT
    // mode a path of length > 2 is compressed with a new temporary
    // clause '(-lit, res)' derived from the hop clauses along the
    // path, and its id becomes 'representative_id(lit)' (and the
    // eager id when 'update_eager').
    pub fn find_representative_and_compress(&mut self, lit: i32, update_eager: bool) -> i32 {
        let mut res = lit;
        let mut nxt = lit;
        let mut path_length = 0usize;
        loop {
            res = nxt;
            nxt = self.representative_val(nxt);
            path_length += 1;
            if nxt == res {
                break;
            }
        }
        if path_length > 2 {
            if update_eager {
                *self.eager_representative(lit) = res;
            }
            if self.sim_mode() {
                debug_assert!(self.lrat_chain.is_empty());
                self.produce_representative_lrat(lit);
                if let Some(equiv) = self.add_tmp_binary_clause(-lit, res) {
                    let eid = unsafe { (*equiv).id };
                    let idx = self.vlit(lit);
                    if idx < self.representant_id.len() {
                        self.representant_id[idx] = eid;
                    }
                    if update_eager {
                        let idx2 = self.vlit(lit);
                        if idx2 < self.eager_representative_id.len() {
                            self.eager_representative_id[idx2] = eid;
                        }
                    }
                }
                self.lrat_chain.clear();
            }
        } else if path_length == 2 {
            if update_eager {
                *self.eager_representative(lit) = res;
                if self.sim_mode() {
                    let idx = self.vlit(lit);
                    if idx < self.eager_representative_id.len() {
                        self.eager_representative_id[idx] = self.representative_id_val(lit);
                    }
                    debug_assert!(self.eager_representative_id_val(lit) != 0);
                }
            }
        }
        if lit != res {
            *self.representative(lit) = res;
        }
        res
    }

    pub fn find_eager_representative(&mut self, lit: i32) -> i32 {
        if !unsafe { (*self.internal).lrat } {
            return self.find_representative(lit);
        }
        let mut res = lit;
        let mut nxt = lit;
        loop {
            res = nxt;
            nxt = self.eager_representative_val(nxt);
            if nxt == res {
                break;
            }
        }
        res
    }

    pub fn find_eager_representative_and_compress(&mut self, lit: i32) -> i32 {
        if !self.lrat_mode() {
            // Without LRAT (including pure DRAT mode) the C++
            // code delegates to the lazy representative; the
            // semantic evaluator only relies on lazy ids.
            return self.find_representative(lit);
        }
        // LRAT version of the C++ code: compress paths of length
        // > 2 in the eager union-find with a temporary clause,
        // saving/restoring the caller's 'lrat_chain'.  (Deviation:
        // if some eager hop has no id yet, no temporary clause is
        // created; the semantic evaluator only relies on the lazy
        // representative ids.)
        let mut res = lit;
        let mut nxt = lit;
        let mut path_length = 0usize;
        loop {
            res = nxt;
            nxt = self.eager_representative_val(nxt);
            path_length += 1;
            if nxt == res {
                break;
            }
        }
        if path_length > 2 {
            let saved = std::mem::take(&mut self.lrat_chain);
            self.produce_eager_representative_lrat(lit);
            let hops_ok = !self.lrat_chain.is_empty()
                && self.lrat_chain.iter().all(|&id| id != 0);
            *self.eager_representative(lit) = res;
            if hops_ok {
                if let Some(equiv) = self.add_tmp_binary_clause(-lit, res) {
                    unsafe {
                        (*equiv).set_hyper(true);
                    }
                    let eid = unsafe { (*equiv).id };
                    let idx = self.vlit(lit);
                    if idx < self.eager_representative_id.len() {
                        self.eager_representative_id[idx] = eid;
                    }
                }
            }
            self.lrat_chain.clear();
            self.lrat_chain = saved;
        }
        res
    }

    pub fn find_representative_and_compress_both(&mut self, lit: i32) {
        self.find_representative_and_compress(lit, false);
        self.find_representative_and_compress(-lit, false);
    }

    pub fn import_lazy_and_find_eager_representative_and_compress_both(&mut self, lit: i32) {
        self.find_representative_and_compress(lit, true);
        self.find_eager_representative_and_compress(lit);
        self.find_representative_and_compress(-lit, true);
        self.find_eager_representative_and_compress(-lit);
    }

    // Map a literal to its representative: proof-producing
    // compression in LRAT mode, the original no-proofs compression
    // otherwise (private helper of this port).
    pub fn map_rep(&mut self, lit: i32) -> i32 {
        if self.sim_mode() {
            self.find_representative_and_compress(lit, false)
        } else {
            self.find_representative_and_compress_no_proofs(lit)
        }
    }

    /*--------------------------------------------------------------------*/
    // Occurrence counts for large clauses and gate occurrences

    pub fn largecount(&mut self, lit: i32) -> &mut u64 {
        let idx = self.vlit(lit);
        &mut self.glargecounts[idx]
    }

    pub fn largecount_val(&self, lit: i32) -> u64 {
        let idx = self.vlit(lit);
        if idx < self.glargecounts.len() { self.glargecounts[idx] } else { 0 }
    }

    pub fn new_largecounts_ref(&mut self, lit: i32) -> &mut u64 {
        let idx = self.vlit(lit);
        &mut self.gnew_largecounts[idx]
    }

    pub fn goccs(&mut self, lit: i32) -> &mut Vec<usize> {
        let idx = self.vlit(lit);
        &mut self.gatetab[idx]
    }

    pub fn connect_goccs(&mut self, gate_idx: usize, lit: i32) {
        self.goccs(lit).push(gate_idx);
    }

    pub fn gate_contains(&self, gate_idx: usize, lit: i32) -> bool {
        self.gates[gate_idx].contains(lit)
    }

    pub fn mark_garbage_gate(&mut self, gate_idx: usize) {
        debug_assert!(!self.gates[gate_idx].garbage);
        if !self.gates[gate_idx].garbage {
            // Garbage gates are removed from the hash table (they
            // are unreachable for 'find_gate_lits' searches then,
            // as upstream's garbage-aware table lookup also skips
            // them); the gate object stays in 'gates'/'garbage'.
            self.remove_gate(gate_idx);
            self.gates[gate_idx].garbage = true;
            self.garbage.push(gate_idx);
        }
    }

    pub fn remove_gate(&mut self, gate_idx: usize) -> bool {
        if !self.gates[gate_idx].indexed {
            return false;
        }
        // Probe by the gate's current key hash and its index only;
        // no key clone (the slot found is this gate's own slot, and
        // a gate whose rhs changed while indexed is not found,
        // exactly as with the former cloned-key lookup).
        let hash = {
            let g = &self.gates[gate_idx];
            hash_gate_lits(g.tag, &g.rhs)
        };
        self.table.remove_hash(hash, gate_idx);
        self.gates[gate_idx].indexed = false;
        true
    }

    pub fn index_gate(&mut self, gate_idx: usize) {
        debug_assert!(!self.gates[gate_idx].indexed);
        debug_assert!(self.gates[gate_idx].arity() > 1);
        let hash = {
            let g = &self.gates[gate_idx];
            hash_gate_lits(g.tag, &g.rhs)
        };
        self.table.insert_hash(hash, gate_idx);
        self.gates[gate_idx].indexed = true;
    }

    // Search for a gate with the given rhs and type
    // ('find_gate_lits').  The table can hold several gates with
    // the same rhs; the gate passed as 'except' (the one currently
    // being rewritten) and garbage gates are skipped.
    pub fn find_gate_lits(
        &mut self,
        rhs_lits: &[i32],
        tag: CongruenceGateType,
        except: Option<usize>,
    ) -> Option<usize> {
        self.dummy_search_gate.rhs.clear();
        self.dummy_search_gate.rhs.extend_from_slice(rhs_lits);
        self.dummy_search_gate.tag = tag;
        self.dummy_search_gate_capacity = rhs_lits.len();
        debug_assert_eq!(self.dummy_search_gate.lhs, 0);
        // Zero-allocation search: hash the slice in place and let
        // the table compare candidate rhs slices in place,
        // returning the first (insertion order) gate that is
        // neither 'except' nor garbage.
        let hash = hash_gate_lits(tag, rhs_lits);
        let table = &self.table;
        let gates = &self.gates;
        table.find_first(gates, hash, tag, rhs_lits, except)
    }

    // Reconcile the gate occurrence lists ('gatetab') of a gate
    // after its rhs was rewritten in place: remove the gate from
    // the lists of literals no longer in the rhs and add it to the
    // lists of literals newly in the rhs (once each).  This is
    // the occurrence-list maintenance upstream performs in
    // 'rewrite_gates' (push to 'dst' list, clear 'src' list) and
    // in the ITE conversion branches ('connect_goccs' for the new
    // rhs literals), collapsed into one place for the in-place
    // eager rewriting below.
    pub fn reconcile_goccs(&mut self, gate_idx: usize, old_rhs: &[i32], new_rhs: &[i32]) {
        for lit in old_rhs.iter() {
            if !new_rhs.contains(lit) {
                let v = self.vlit(*lit);
                if v < self.gatetab.len() {
                    self.gatetab[v].retain(|&idx| idx != gate_idx);
                }
            }
        }
        for lit in new_rhs.iter() {
            if !old_rhs.contains(lit) {
                let v = self.vlit(*lit);
                if v >= self.gatetab.len() {
                    self.gatetab.resize(v + 1, Vec::new());
                }
                if !self.gatetab[v].contains(&gate_idx) {
                    self.gatetab[v].push(gate_idx);
                }
            }
        }
    }

    pub fn find_and_lits(&mut self, rhs_lits: &[i32], except: Option<usize>) -> Option<usize> {
        self.find_gate_lits(rhs_lits, CongruenceGateType::AndGate, except)
    }

    pub fn find_xor_lits(&mut self, rhs_lits: &[i32], except: Option<usize>) -> Option<usize> {
        self.find_gate_lits(rhs_lits, CongruenceGateType::XorGate, except)
    }

    pub fn find_xor_gate(&mut self, gate_idx: usize, except: Option<usize>) -> Option<usize> {
        // As 'find_gate_lits' over this gate's rhs (including the
        // dummy search gate state), but without cloning the rhs:
        // fill the dummy by index and search the gate slice in place.
        self.dummy_search_gate.rhs.clear();
        let n = self.gates[gate_idx].rhs.len();
        for i in 0..n {
            let lit = self.gates[gate_idx].rhs[i];
            self.dummy_search_gate.rhs.push(lit);
        }
        self.dummy_search_gate.tag = CongruenceGateType::XorGate;
        self.dummy_search_gate_capacity = n;
        debug_assert_eq!(self.dummy_search_gate.lhs, 0);
        let hash =
            hash_gate_lits(CongruenceGateType::XorGate, &self.gates[gate_idx].rhs);
        let table = &self.table;
        let gates = &self.gates;
        table.find_first(
            gates,
            hash,
            CongruenceGateType::XorGate,
            &gates[gate_idx].rhs,
            except,
        )
    }

    /*--------------------------------------------------------------------*/

    pub fn schedule_literal(&mut self, lit: i32) {
        let idx = lit.unsigned_abs() as usize;
        if idx >= self.scheduled.len() {
            self.scheduled.resize(idx + 1, false);
        }
        if self.scheduled[idx] {
            return;
        }
        self.scheduled[idx] = true;
        self.schedule.push_back(lit);
        debug_assert_ne!(lit, self.find_representative(lit));
    }
}

impl Closure {
    /*--------------------------------------------------------------------*/
    // Initialization ('init_closure')

    pub fn init_closure(&mut self) {
        // Representative-id tables are needed by the
        // simulation-verified derivations in LRAT mode (as
        // upstream) and equally in pure DRAT mode (the ids
        // are internal bookkeeping there; the corresponding
        // temporary/binary clauses are emitted to the DRAT
        // checker).  FRAT-only mode keeps the previous
        // allocation behavior.
        let drat_alloc = self.drat_mode();
        let internal_ptr = self.internal;
        let internal = unsafe { &mut *internal_ptr };
        let max_var = internal.max_var;
        debug_assert!(max_var >= 0);
        let need = 2 * max_var as usize + 3;
        self.representant.resize(need, 0);
        self.eager_representant.resize(need, 0);
        if internal.lrat || drat_alloc {
            self.eager_representative_id.resize(need, 0);
            self.representant_id.resize(need, 0);
            self.lazy_propagated_idx.resize(max_var as usize + 1, 0);
            let trail = internal.trail.clone();
            for lit in trail {
                let idx = internal.vidx(lit) as usize;
                self.lazy_propagated_idx[idx] = 1;
            }
        }
        self.marks.resize(need, 0);
        self.mu1_ids.resize(need, LitClausePair::default());
        // The C++ code only allocates 'mu2_ids'/'mu4_ids' in LRAT
        // mode (their setters return early otherwise); allocate them
        // here as well for uniform indexing (they stay unused
        // without LRAT because the setters above guard on 'lrat').
        self.mu2_ids.resize(need, LitClausePair::default());
        self.mu4_ids.resize(need, LitClausePair::default());
        self.scheduled.resize(max_var as usize + 1, false);
        self.gatetab.resize(need, Vec::new());
        for v in 1..=max_var {
            *self.representative(v) = v;
            *self.representative(-v) = -v;
            *self.eager_representative(v) = v;
            *self.eager_representative(-v) = -v;
        }
        self.units = internal.propagated;
        // Deterministic pseudo-random nonces seeded by the round
        // counter, as in the C++ code (the hash table there is keyed
        // by these nonces; here they are kept for parity only).
        let mut state =
            (internal.stats.congruence_rounds as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
        for n in self.nonces.iter_mut() {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            *n = state | 1;
        }
        // Binary clause set for duplicate avoidance in
        // 'add_binary_clause'.  Built by a single pass over the
        // clause database reading each binary's first two literals
        // through its slice (no clause-database or literal clones);
        // keys are 'binary_key' pairs packed into 'u64's.
        self.binary_set.clear();
        for &c in internal.clauses.iter() {
            if unsafe { (*c).garbage() } || unsafe { (*c).size } != 2 {
                continue;
            }
            let lits: &[i32] = unsafe { (*c).lits() };
            if lits.len() >= 2 {
                let key = pack_binary_key(binary_key(internal, lits[0], lits[1]));
                self.binary_set.insert(key);
            }
        }
        // Occurrence lists and counters.  The Rust 'init_occs' /
        // 'init_noccs' only allocate (and 'init_noccs' asserts the
        // table is empty), so clear any stale contents left over
        // from a previous technique instead of asserting.
        let need_occ = 2 * std::cmp::max(internal.vsize, max_var as usize + 1);
        if !internal.occurring() {
            internal.init_occs();
        } else {
            if internal.otab.len() < need_occ {
                internal.otab.resize(need_occ, Vec::new());
            }
            internal.clear_occs();
        }
        if internal.ntab.is_empty() {
            internal.init_noccs();
        } else {
            if internal.ntab.len() < need_occ {
                internal.ntab.resize(need_occ, 0);
            }
            internal.clear_noccs();
        }
        crate::LOG!("congruence closure initialized");
    }

    /*--------------------------------------------------------------------*/
    // Binary extraction and ternary strengthening ('extract_binaries')

    fn binary_rank(&self, b: &CompactBinary) -> u64 {
        let internal_ptr = self.internal;
        let internal = unsafe { &*internal_ptr };
        ((internal.vlit(b.lit1) as u64) << 32) | internal.vlit(b.lit2) as u64
    }

    pub fn find_binary(&self, lit: i32, other: i32) -> bool {
        let internal_ptr = self.internal;
        let internal = unsafe { &*internal_ptr };
        let (lit, other) = if internal.vlit(lit) > internal.vlit(other) {
            (other, lit)
        } else {
            (lit, other)
        };
        let idx = internal.vlit(lit);
        if idx >= self.offsetsize.len() {
            return false;
        }
        let (offset, end) = self.offsetsize[idx];
        if offset >= end || end > self.binaries.len() {
            return false;
        }
        let slice = &self.binaries[offset..end];
        let pos = slice.partition_point(|b| internal.vlit(b.lit2) < internal.vlit(other));
        pos < slice.len() && slice[pos].lit1 == lit && slice[pos].lit2 == other
    }

    pub fn extract_binaries(&mut self) {
        let internal_ptr = self.internal;
        let internal = unsafe { &mut *internal_ptr };
        if internal.opts.congruencebinaries == 0 {
            return;
        }
        if internal.terminated_asynchronously() {
            return;
        }
        let max_var = internal.max_var as usize;
        self.offsetsize = vec![(0usize, 0usize); 2 * max_var + 3];
        self.binaries.clear();
        let clauses_snapshot = internal.clauses.clone();
        for &c in clauses_snapshot.iter() {
            if internal.terminated_asynchronously() {
                return;
            }
            let (garbage, size, redundant) =
                unsafe { ((*c).garbage(), (*c).size, (*c).redundant()) };
            if garbage {
                continue;
            }
            if redundant && size != 2 {
                continue;
            }
            // The C++ code asserts 'size == 2' here; unit/empty
            // clauses are not stored as clauses, but guard anyway.
            if size != 2 {
                continue;
            }
            let lits = unsafe { (*c).lits().to_vec() };
            let (lit, other) = (lits[0], lits[1]);
            let (a, b) = if internal.vlit(lit) < internal.vlit(other) {
                (lit, other)
            } else {
                (other, lit)
            };
            let id = unsafe { (*c).id };
            self.binaries.push(CompactBinary::new(c, id, a, b));
        }
        if internal.terminated_asynchronously() {
            return;
        }
        self.binaries.sort_by_key(|b| ((internal.vlit(b.lit1) as u64) << 32) | internal.vlit(b.lit2) as u64);
        {
            let n = self.binaries.len();
            let mut i = 0usize;
            while i < n {
                let lit = self.binaries[i].lit1;
                let mut j = i;
                while j < n && self.binaries[j].lit1 == lit {
                    j += 1;
                }
                let idx = internal.vlit(lit);
                self.offsetsize[idx] = (i, j);
                i = j;
            }
        }
        let mut extracted = 0usize;
        let mut already_present = 0usize;
        let mut duplicated = 0usize;
        // Strengthen ternary clauses: from '(a b c)' and a binary
        // '(-a b)' (say) the resolvent '(b c)' is implied.
        let size_snapshot = internal.clauses.len();
        for i in 0..size_snapshot {
            if internal.terminated_asynchronously() {
                return;
            }
            let d = internal.clauses[i];
            let (garbage, redundant, size) =
                unsafe { ((*d).garbage(), (*d).redundant(), (*d).size) };
            if garbage || redundant || size != 3 {
                continue;
            }
            let lits = unsafe { (*d).lits().to_vec() };
            if lits.len() < 3 {
                continue;
            }
            let (a, b, c) = (lits[0], lits[1], lits[2]);
            if internal.val(a) != 0 || internal.val(b) != 0 || internal.val(c) != 0 {
                continue;
            }
            crate::LOG!(d, "strengthening");
            let (l, k): (i32, i32);
            if self.find_binary(-a, b) || self.find_binary(-a, c) {
                l = b;
                k = c;
            } else if self.find_binary(-b, a) || self.find_binary(-b, c) {
                l = a;
                k = c;
            } else if self.find_binary(-c, a) || self.find_binary(-c, b) {
                l = a;
                k = b;
            } else {
                continue;
            }
            if !self.find_binary(l, k) {
                if self.sim_mode() {
                    // Resolve the ternary clause with the binary
                    // clause that triggered the strengthening.
                    let mut done = false;
                    for (x, y) in [(a, b), (a, c), (b, a), (b, c), (c, a), (c, b)] {
                        if let Some(bid) = self.real_binary_id(-x, y) {
                            let blits = self.antecedent_lits(bid);
                            let mut sim = ResSim::start(
                                unsafe { (*d).id },
                                &unsafe { (*d).lits().to_vec() },
                            );
                            if sim.resolve(bid, &blits) && sim.set_eq(&[l, k]) {
                                let internal_ptr = self.internal;
                                unsafe {
                                    (*internal_ptr).lrat_chain = sim.stored_chain();
                                }
                                self.add_binary_clause(l, k);
                                extracted += 1;
                                done = true;
                                break;
                            }
                        }
                    }
                    let _ = done;
                } else {
                    self.add_binary_clause(l, k);
                    extracted += 1;
                }
            } else {
                already_present += 1;
            }
        }
        // 'erase_vector(offsetsize)' in the C++ code.
        self.offsetsize = Vec::new();
        if internal.terminated_asynchronously() {
            return;
        }
        // Remove duplicate binary clauses (the later copy is
        // subsumed by the earlier one).
        self.binaries.sort_by_key(|b| ((internal.vlit(b.lit1) as u64) << 32) | internal.vlit(b.lit2) as u64);
        {
            let n = self.binaries.len();
            let mut i = 0usize; // index of last kept element
            for j in 1..n {
                if self.binaries[i].lit1 == self.binaries[j].lit1
                    && self.binaries[i].lit2 == self.binaries[j].lit2
                {
                    let subsuming = self.binaries[i].clause;
                    let subsumed = self.binaries[j].clause;
                    self.subsume_clause(subsuming, subsumed);
                    duplicated += 1;
                } else {
                    i += 1;
                    let tmp = self.binaries[j];
                    self.binaries[i] = tmp;
                }
            }
            if n == 0 {
                self.binaries.truncate(0);
            } else {
                self.binaries.truncate(i + 1);
            }
        }
        self.binaries.clear();
        crate::LOG!(
            "congruence extracted {} binaries ({} already present, {} duplicates)",
            extracted,
            already_present,
            duplicated
        );
        let _ = (extracted, already_present, duplicated);
    }

    /*--------------------------------------------------------------------*/
    // Clause handling

    // Learn the binary clause '(a b)' irredundantly and watch it if
    // full watching is active ('add_binary_clause').  Returns the
    // new clause, or 'None' if the clause already exists (the C++
    // code learns a duplicate in that case; duplicates are removed
    // by later deduplication there).
    pub fn add_binary_clause(&mut self, a: i32, b: i32) -> Option<*mut Clause> {
        if a == -b || a == 0 || b == 0 {
            return None;
        }
        let internal_ptr = self.internal;
        let internal = unsafe { &mut *internal_ptr };
        if internal.unsat {
            return None;
        }
        let key = pack_binary_key(binary_key(internal, a, b));
        if self.binary_set.contains(key) {
            if self.sim_mode() {
                internal.lrat_chain.clear();
            }
            return None;
        }
        debug_assert!(internal.clause.is_empty());
        // In simulation-verified derivation mode (LRAT/FRAT,
        // and pure DRAT) the caller must have placed the
        // derivation chain in 'internal.lrat_chain' (as
        // upstream); take it so it cannot leak into a later
        // clause.  In pure DRAT mode a binary without a
        // verified derivation chain is not emitted/learned
        // at all (the documented sound-skip); the LRAT/FRAT
        // path keeps its previous assertion exactly.
        let lrat_chain_local: Vec<i64> = if self.sim_mode() {
            std::mem::take(&mut internal.lrat_chain)
        } else {
            Vec::new()
        };
        if self.lrat_mode() {
            debug_assert!(!lrat_chain_local.is_empty());
        }
        if self.drat_mode() && lrat_chain_local.is_empty() {
            return None;
        }
        internal.clause.push(a);
        internal.clause.push(b);
        crate::LOG!("learning binary clause {} {}", a, b);
        let res = internal.new_clause(false, 2);
        if internal.proof != 0 {
            let proof = internal.proof as *mut crate::proof::Proof;
            let chain = if self.sim_mode() {
                lrat_chain_local.clone()
            } else {
                internal.lrat_chain.clone()
            };
            unsafe { (*proof).add_derived_clause_clause(res, &chain) };
        }
        if self.sim_mode() {
            self.record_lrat(&[a, b], &lrat_chain_local);
        }
        internal.clause.clear();
        self.binary_set.insert(key);
        let (lo, hi) = if internal.vlit(a) < internal.vlit(b) { (a, b) } else { (b, a) };
        let id = unsafe { (*res).id };
        self.binaries.push(CompactBinary::new(res, id, lo, hi));
        if self.full_watching {
            internal.watch_clause(res);
        }
        Some(res)
    }

    // Learn the binary clause '(a b)' unless it is already satisfied
    // or reduces to a unit ('maybe_add_binary_clause', non-LRAT).
    pub fn maybe_add_binary_clause(&mut self, a: i32, b: i32) -> Option<*mut Clause> {
        let internal_ptr = self.internal;
        let internal = unsafe { &mut *internal_ptr };
        if internal.unsat {
            return None;
        }
        if a == -b || a == 0 || b == 0 {
            return None;
        }
        let va = internal.val(a);
        let vb = internal.val(b);
        if va > 0 || vb > 0 {
            return None;
        }
        let unit = if a == b {
            a
        } else if va < 0 && vb == 0 {
            b
        } else if va == 0 && vb < 0 {
            a
        } else {
            0
        };
        if unit != 0 {
            crate::LOG!("clause reduced to unit {}", unit);
            let _ = internal;
            self.learn_congruence_unit(unit);
            return None;
        }
        debug_assert_eq!(va, 0);
        debug_assert_eq!(vb, 0);
        self.add_binary_clause(a, b)
    }

    // Promote a clause from redundant to irredundant
    // ('Closure::promote_clause', non-LRAT part).
    pub fn promote_clause(&mut self, c: *mut Clause) {
        if c.is_null() || !unsafe { (*c).redundant() } {
            return;
        }
        let internal_ptr = self.internal;
        let internal = unsafe { &mut *internal_ptr };
        unsafe {
            (*c).set_redundant(false);
        }
        if internal.proof != 0 {
            let proof = internal.proof as *mut crate::proof::Proof;
            let id = unsafe { (*c).id };
            unsafe { (*proof).strengthen(id) };
        }
        internal.stats.clauses_now_irr += 1;
        debug_assert!(internal.stats.clauses_now_red > 0);
        internal.stats.clauses_now_red -= 1;
        internal.stats.irredundant_literals += unsafe { (*c).size } as i64;
    }

    // 'subsumed' is subsumed by 'subsuming'
    // ('Closure::subsume_clause').  We need this copy because
    // 'congruence' is too early to reuse the version from 'subsume'.
    pub fn subsume_clause(&mut self, subsuming: *mut Clause, subsumed: *mut Clause) {
        debug_assert!(unsafe { (*subsuming).size } <= unsafe { (*subsumed).size });
        let internal_ptr = self.internal;
        let internal = unsafe { &mut *internal_ptr };
        internal.stats.subsumed += 1;
        crate::LOG!(subsumed, "subsumed");
        if unsafe { (*subsumed).redundant() } || !unsafe { (*subsuming).redundant() } {
            internal.mark_garbage(subsumed);
            return;
        }
        // Turn the redundant subsuming clause irredundant instead.
        let _ = internal;
        self.promote_clause(subsuming);
        let internal_ptr = self.internal;
        let internal = unsafe { &mut *internal_ptr };
        internal.mark_garbage(subsumed);
    }
}

impl Closure {
    /*--------------------------------------------------------------------*/
    // AND gate extraction

    pub fn init_and_gate_extraction(&mut self) {
        crate::LOG!("[gate-extraction]");
        let internal_ptr = self.internal;
        let internal = unsafe { &mut *internal_ptr };
        let need = 2 * internal.max_var as usize + 3;
        if self.marks.len() < need {
            self.marks.resize(need, 0);
        }
        let clauses = internal.clauses.clone();
        for &c in clauses.iter() {
            let (garbage, redundant, size) =
                unsafe { ((*c).garbage(), (*c).redundant(), (*c).size) };
            if garbage {
                continue;
            }
            if redundant && size != 2 {
                continue;
            }
            if size != 2 {
                continue;
            }
            let lits = unsafe { (*c).lits().to_vec() };
            if lits.len() < 2 {
                continue;
            }
            *internal.noccs(lits[0]) += 1;
            *internal.noccs(lits[1]) += 1;
            internal.watch_clause(c);
        }
    }

    pub fn reset_and_gate_extraction(&mut self) {
        let internal_ptr = self.internal;
        let internal = unsafe { &mut *internal_ptr };
        internal.clear_noccs();
        internal.clear_watches();
    }

    // Create (or merge with an existing) AND gate over the current
    // 'self.lits' with left-hand side 'lhs' ('new_and_gate',
    // non-LRAT part).  The collecting of binary side clauses into
    // 'lrat_chain_and_gate' is kept (in the C++ code it only happens
    // in LRAT mode / for the LRAT reasons).
    pub fn new_and_gate(&mut self, base_clause: *mut Clause, lhs: i32) -> Option<usize> {
        self.rhs.clear();
        let lits = self.lits.clone();
        for lit in lits.iter() {
            if lhs != *lit {
                debug_assert!(lhs != -*lit);
                self.rhs.push(-*lit);
            }
        }
        debug_assert_eq!(self.rhs.len() + 1, lits.len());
        let rhs_vec = self.rhs.clone();
        Self::sort_lits_by_var(self.internal, &mut self.rhs);
        let rhs_sorted = self.rhs.clone();
        let _ = rhs_vec;
        if let Some(h) = self.find_and_lits(&rhs_sorted, None) {
            let h_lhs = self.gates[h].lhs;
            // Eager producer path (upstream 'new_and_gate'):
            // materialise the gate being created temporarily so
            // 'produce_lrat_for_and_merge' can prove the merge
            // chains from both gates' clauses; fall back to the
            // pooled saturation merge if a chain cannot be
            // verified.
            let merged = {
                let mut temp_gate = Gate::new(rhs_sorted.clone());
                temp_gate.lhs = lhs;
                temp_gate.tag = CongruenceGateType::AndGate;
                temp_gate.neg_lhs_id =
                    LitClausePair::new(lhs, base_clause).into();
                temp_gate.pos_lhs_ids = self.lrat_chain_and_gate.clone();
                self.gates.push(temp_gate);
                let temp_idx = self.gates.len() - 1;
                let mut extra_lit: Vec<i64> = Vec::new();
                let mut extra_ulit: Vec<i64> = Vec::new();
                if self.sim_mode() {
                    self.produce_lrat_for_and_merge(
                        temp_idx,
                        h,
                        &mut extra_lit,
                        &mut extra_ulit,
                        true,
                    );
                }
                let merged = self.merge_from_chains(lhs, h_lhs, &extra_lit, &extra_ulit);
                debug_assert_eq!(self.gates.len() - 1, temp_idx);
                self.gates.pop();
                if merged {
                    merged
                } else if self.sim_mode() {
                    let mut pool = self.gate_pool(h);
                    if !base_clause.is_null() {
                        pool.push((
                            unsafe { (*base_clause).id },
                            unsafe { (*base_clause).lits().to_vec() },
                        ));
                    }
                    for p in self.lrat_chain_and_gate.iter() {
                        if !p.clause.is_null() {
                            pool.push((unsafe { (*p.clause).id }, unsafe { (*p.clause).lits().to_vec() }));
                        }
                    }
                    self.merge_from_pool(lhs, h_lhs, &pool)
                } else {
                    self.merge_literals(lhs, h_lhs)
                }
            };
            if merged {
                crate::LOG!("found merged literals");
                let internal_ptr = self.internal;
                unsafe { (*internal_ptr).stats.congruence_ands += 1 };
            }
            self.lrat_chain_and_gate.clear();
            let internal_ptr = self.internal;
            unsafe { (*internal_ptr).stats.congruence_gates_and += 1 };
            return None;
        }
        let mut g = Gate::new(rhs_sorted.clone());
        g.lhs = lhs;
        g.tag = CongruenceGateType::AndGate;
        g.neg_lhs_id = LitClausePair::new(lhs, base_clause).into();
        g.pos_lhs_ids = std::mem::take(&mut self.lrat_chain_and_gate);
        self.gates.push(g);
        let idx = self.gates.len() - 1;
        self.index_gate(idx);
        {
            let internal_ptr = self.internal;
            let internal = unsafe { &mut *internal_ptr };
            internal.stats.congruence_gates += 1;
        }
        crate::LOG!("creating new AND gate in congruence");
        for lit in rhs_sorted.iter() {
            self.connect_goccs(idx, *lit);
        }
        let internal_ptr = self.internal;
        unsafe { (*internal_ptr).stats.congruence_gates_and += 1 };
        Some(idx)
    }

    // Try to find an AND gate with LHS 'lhs' over the current
    // 'self.lits' base clause ('find_first_and_gate'): all other
    // literals of the base clause must occur in binary clauses with
    // '-lhs'.  The C++ code additionally maintains the mu2 marks and
    // the 'analyzed' candidate list for the incremental filtering
    // in 'find_remaining_and_gate'; that filtering is ported below.
    pub fn find_first_and_gate(&mut self, base_clause: *mut Clause, lhs: i32) -> Option<usize> {
        let internal_ptr = self.internal;
        let internal = unsafe { &mut *internal_ptr };
        debug_assert!(internal.analyzed.is_empty());
        let not_lhs = -lhs;
        let mut matched = 0usize;
        let arity = self.lits.len() - 1;
        let ws = internal.watches(not_lhs).clone();
        for w in ws.iter() {
            if !w.binary() {
                continue;
            }
            if unsafe { (*w.clause).garbage() } {
                continue;
            }
            let other = w.blit;
            if self.marked_val(other) != 0 {
                crate::LOG!(w.clause, "marking {} mu2", other);
                matched += 1;
                debug_assert!(self.marked_val(other) & 2 == 0);
                *self.marked(other) |= 2;
                internal.analyzed.push(other);
                self.set_mu2_reason(other, w.clause);
                self.lrat_chain_and_gate.push(LitClausePair::new(other, w.clause));
            }
        }
        crate::LOG!("found {} initial LHS candidates", internal.analyzed.len());
        if matched < arity {
            self.lrat_chain_and_gate.clear();
            return None;
        }
        let res = self.new_and_gate(base_clause, lhs);
        self.lrat_chain_and_gate.clear();
        res
    }

    // Find a remaining AND gate ('find_remaining_and_gate'): the
    // candidates in 'analyzed' (rhs literals matched by the first
    // LHS candidate) are filtered to those also matched by this LHS
    // (mu4 marks), and a gate is created if all inputs are matched.
    pub fn find_remaining_and_gate(&mut self, base_clause: *mut Clause, lhs: i32) -> Option<usize> {
        let internal_ptr = self.internal;
        let internal = unsafe { &mut *internal_ptr };
        let not_lhs = -lhs;
        if self.marked_val(not_lhs) < 2 {
            crate::LOG!("skipping no-candidate LHS {}", lhs);
            return None;
        }
        let arity = self.lits.len() - 1;
        debug_assert!(arity > 1);
        let mut matched = 0usize;
        let ws = internal.watches(not_lhs).clone();
        for w in ws.iter() {
            if !w.binary() {
                continue;
            }
            if unsafe { (*w.clause).garbage() } {
                continue;
            }
            let other = w.blit;
            let mark = self.marked_val(other);
            if mark == 0 {
                continue;
            }
            matched += 1;
            if mark & 2 == 0 {
                self.lrat_chain_and_gate.push(LitClausePair::new(other, w.clause));
                continue;
            }
            crate::LOG!(w.clause, "marking {} mu4", other);
            debug_assert!(mark & 4 == 0);
            *self.marked(other) |= 4;
            self.lrat_chain_and_gate.push(LitClausePair::new(other, w.clause));
            self.set_mu4_reason(other, w.clause);
        }
        {
            let analyzed_snapshot = internal.analyzed.clone();
            debug_assert!(!analyzed_snapshot.is_empty());
            debug_assert_eq!(self.marked_val(not_lhs), 3);
            let mut q = 0usize;
            for lit in analyzed_snapshot.iter() {
                let lit = *lit;
                let mark = self.marked_val(lit);
                if lit == not_lhs {
                    *self.marked(lit) = 1;
                    continue;
                }
                debug_assert!(mark & 3 == 3);
                if mark & 4 != 0 {
                    *self.marked(lit) = 3;
                    internal.analyzed[q] = lit;
                    q += 1;
                    crate::LOG!("keeping LHS candidate {}", -lit);
                } else {
                    crate::LOG!("dropping LHS candidate {}", -lit);
                    *self.marked(lit) = 1;
                }
            }
            // C++: 'assert (q != end (analyzed))' (the negated LHS
            // itself is never kept, so 'q' never reaches the end).
            debug_assert!(q < analyzed_snapshot.len());
            debug_assert_eq!(self.marked_val(not_lhs), 1);
            internal.analyzed.truncate(q);
            crate::LOG!("after filtering {} LHS candidate remain", internal.analyzed.len());
        }
        if matched < arity {
            self.lrat_chain_and_gate.clear();
            return None;
        }
        let res = self.new_and_gate(base_clause, lhs);
        self.lrat_chain_and_gate.clear();
        res
    }

    pub fn extract_and_gates_with_base_clause(&mut self, c: *mut Clause) {
        let internal_ptr = self.internal;
        let internal = unsafe { &mut *internal_ptr };
        debug_assert!(!unsafe { (*c).garbage() });
        debug_assert!(self.lrat_chain.is_empty());
        crate::LOG!(c, "extracting and gates with clause");
        let arity_limit =
            std::cmp::min(internal.opts.congruenceandarity, MAX_ARITY) as usize;
        let size_limit = arity_limit + 1;
        let mut max_negbincount = 0usize;
        self.lits.clear();
        let mut size = 0usize;
        for &lit in unsafe { (*c).lits() } {
            let v = internal.val(lit);
            if v < 0 {
                continue;
            }
            if v > 0 {
                debug_assert_eq!(internal.level, 0);
                crate::LOG!(c, "found satisfied clause");
                internal.mark_garbage(c);
                self.lrat_chain.clear();
                return;
            }
            size += 1;
            if size > size_limit {
                crate::LOG!(c, "clause is actually too large, thus skipping");
                self.lrat_chain.clear();
                return;
            }
            let count = internal.noccs_of(-lit) as usize;
            if count == 0 {
                crate::LOG!(c, "{} negated does not occur in any binary clause", lit);
                self.lrat_chain.clear();
                return;
            }
            if count > max_negbincount {
                max_negbincount = count;
            }
            self.lits.push(lit);
        }
        if size < 3 {
            crate::LOG!(c, "is actually too small, thus skipping");
            self.lrat_chain.clear();
            return;
        }
        let arity = size - 1;
        if max_negbincount < arity {
            crate::LOG!(c, "all literals have less than {} negated occurrences", arity);
            self.lrat_chain.clear();
            return;
        }
        internal.analyzed.clear();
        // Mark the negated base literals with mu1 (the C++ code also
        // partitions 'lits' into candidates with fewer than 'arity'
        // negated occurrences first and sorts that prefix; here we
        // simply sort all candidates by their negated occurrence
        // count, which tries the same candidates in the same
        // cheapest-first order without the partition step).
        let clause_size = self.lits.len();
        for i in 0..clause_size {
            let lit = self.lits[i];
            *self.marked(-lit) = 1;
            self.set_mu1_reason(-lit, c);
        }
        {
            let internal_ptr2 = self.internal;
            let internal2 = unsafe { &*internal_ptr2 };
            self.lits.sort_by_key(|&a| {
                ((internal2.noccs_of(-a) as u64) << 32) | internal2.vlit(a) as u64
            });
        }
        crate::LOG!(c, "trying as base arity {} AND gate", arity);
        let mut first = true;
        let mut extracted = 0usize;
        let lits_snapshot = self.lits.clone();
        for lhs in lits_snapshot.iter() {
            let lhs = *lhs;
            if unsafe { (*self.internal).unsat } {
                break;
            }
            if unsafe { (*c).garbage() } {
                break;
            }
            if unsafe { (*self.internal).terminated_asynchronously() } {
                break;
            }
            if first {
                first = false;
                debug_assert!(unsafe { (*self.internal).analyzed.is_empty() });
                if self.find_first_and_gate(c, lhs).is_some() {
                    extracted += 1;
                }
            } else if unsafe { (*self.internal).analyzed.is_empty() } {
                crate::LOG!("early abort AND gate search");
                break;
            } else if self.find_remaining_and_gate(c, lhs).is_some() {
                extracted += 1;
            }
        }
        self.unmark_all();
        let lits_snapshot = self.lits.clone();
        for lit in lits_snapshot.iter() {
            *self.marked(-*lit) = 0;
        }
        self.lrat_chain_and_gate.clear();
        if extracted > 0 {
            crate::LOG!(c, "extracted {} with arity {} AND base", extracted, arity);
        }
        let _ = extracted;
    }

    pub fn extract_and_gates(&mut self) {
        let internal_ptr = self.internal;
        let internal = unsafe { &mut *internal_ptr };
        debug_assert!(!self.full_watching);
        if internal.opts.congruenceand == 0 {
            return;
        }
        if internal.terminated_asynchronously() {
            return;
        }
        crate::LOG!("extracting AND gates");
        let _gates_before = internal.stats.congruence_gates_and;
        self.init_and_gate_extraction();
        let size_snapshot = unsafe { (*self.internal).clauses.len() };
        for i in 0..size_snapshot {
            if unsafe { (*self.internal).terminated_asynchronously() } {
                break;
            }
            debug_assert!(self.lrat_chain.is_empty());
            let c = unsafe { (&(*self.internal).clauses)[i] };
            let (garbage, size, hyper, redundant) =
                unsafe { ((*c).garbage(), (*c).size, (*c).hyper(), (*c).redundant()) };
            if garbage {
                continue;
            }
            if size == 2 {
                continue;
            }
            if hyper {
                continue;
            }
            if redundant {
                continue;
            }
            self.extract_and_gates_with_base_clause(c);
            debug_assert!(self.lrat_chain.is_empty());
        }
        crate::LOG!(
            "found {} AND gates",
            unsafe { (*self.internal).stats.congruence_gates_and } - _gates_before
        );
        self.reset_and_gate_extraction();
    }
}

/*------------------------------------------------------------------------*/
// XOR gate helpers ('parity_lits' and 'inc_lits' in 'congruence.cpp')

pub fn parity_lits(lits: &[i32]) -> bool {
    let mut res = false;
    for lit in lits.iter() {
        res ^= *lit < 0;
    }
    res
}

// Increment a vector of literals whose signs are seen as a binary
// number (least significant bit first).
pub fn inc_lits(lits: &mut [i32]) {
    let mut carry = true;
    for lit in lits.iter_mut() {
        if !carry {
            break;
        }
        carry = *lit < 0;
        *lit = -*lit;
    }
}

impl Closure {
    /*--------------------------------------------------------------------*/
    // XOR gate extraction

    pub fn number_from_xor_reason_reversed(&self, rhs_lits: &[i32]) -> u32 {
        let mut n: u32 = 0;
        debug_assert!(rhs_lits.len() <= 32);
        for lit in rhs_lits.iter().rev() {
            n *= 2;
            n += if *lit > 0 { 0 } else { 1 };
        }
        n
    }

    pub fn number_from_xor_reason(&self, rhs_lits: &[i32], _lhs: i32, _except: i32, mut flip: bool) -> u32 {
        let mut n: u32 = 0;
        debug_assert!(rhs_lits.len() <= 32);
        for lit in rhs_lits.iter() {
            n *= 2;
            n += ((!(*lit > 0)) ^ flip) as u32;
            flip = false;
        }
        n
    }

    pub fn init_xor_gate_extraction(&mut self, candidates: &mut Vec<*mut Clause>) {
        let internal_ptr = self.internal;
        let internal = unsafe { &mut *internal_ptr };
        let arity_limit = internal.opts.congruencexorarity as u32;
        debug_assert!(arity_limit < 32);
        let size_limit = arity_limit + 1;
        let max_var = internal.max_var as usize;
        let need = 2 * max_var + 3;
        // Resize in place (capacity retained across rounds), as in
        // upstream ('glargecounts.resize (2*vsize, 0)'); the clause
        // list and literal slices are scanned in place below instead
        // of cloned/copied per round.
        self.glargecounts.clear();
        self.glargecounts.resize(need, 0);
        let nclauses = internal.clauses.len();
        for idx in 0..nclauses {
            let c = internal.clauses[idx];
            crate::LOG!(c, "considering clause for XOR");
            let (redundant, garbage, size) =
                unsafe { ((*c).redundant(), (*c).garbage(), (*c).size) };
            if redundant || garbage || size < 3 {
                continue;
            }
            let mut size_unassigned = 0u32;
            let mut skip = false;
            for &lit in unsafe { (*c).lits() } {
                let v = internal.val(lit);
                if v < 0 {
                    continue;
                }
                if v > 0 {
                    crate::LOG!(c, "satisfied by {}", lit);
                    internal.mark_garbage(c);
                    skip = true;
                    break;
                }
                if size_unassigned == size_limit {
                    skip = true;
                    break;
                }
                size_unassigned += 1;
            }
            if skip || size_unassigned < 3 {
                continue;
            }
            for &lit in unsafe { (*c).lits() } {
                if internal.val(lit) == 0 {
                    *self.largecount(lit) += 1;
                }
            }
            crate::LOG!(c, "considering clause for XOR as candidate");
            candidates.push(c);
        }
        crate::LOG!("considering {} XOR candidates", candidates.len());
        let rounds = if internal.opts.congruencexorcounts < 0 {
            0
        } else {
            internal.opts.congruencexorcounts as u32
        };
        for _round in 0..rounds {
            let mut removed = 0usize;
            self.gnew_largecounts.clear();
            self.gnew_largecounts.resize(need, 0);
            let cand_len = candidates.len();
            let mut j = 0usize;
            for i in 0..cand_len {
                let c = candidates[i];
                let mut size_unassigned = 0u32;
                for &lit in unsafe { (*c).lits() } {
                    if internal.val(lit) == 0 {
                        size_unassigned += 1;
                    }
                }
                debug_assert!(size_unassigned >= 3);
                debug_assert!(size_unassigned <= size_limit);
                let arity = size_unassigned - 1;
                let needed_clauses = 1u64 << (arity - 1);
                let mut enough = true;
                for &lit in unsafe { (*c).lits() } {
                    if self.largecount_val(lit) < needed_clauses {
                        enough = false;
                        break;
                    }
                }
                if !enough {
                    removed += 1;
                    continue;
                }
                for &lit in unsafe { (*c).lits() } {
                    if internal.val(lit) == 0 {
                        *self.new_largecounts_ref(lit) += 1;
                    }
                }
                candidates[j] = c;
                j += 1;
            }
            candidates.truncate(j);
            self.glargecounts = std::mem::take(&mut self.gnew_largecounts);
            if removed == 0 {
                break;
            }
        }
        for i in 0..candidates.len() {
            let c = candidates[i];
            if internal.terminated_asynchronously() {
                return;
            }
            for &lit in unsafe { (*c).lits() } {
                internal.occs(lit).push(c);
            }
        }
        crate::LOG!("connected {} large clauses for XOR", candidates.len());
    }

    pub fn reset_xor_gate_extraction(&mut self) {
        let internal_ptr = self.internal;
        let internal = unsafe { &mut *internal_ptr };
        internal.clear_occs();
        self.glargecounts.clear();
    }

    pub fn find_large_xor_side_clause(&mut self) -> Option<*mut Clause> {
        let internal_ptr = self.internal;
        let internal = unsafe { &mut *internal_ptr };
        let lits = self.lits.clone();
        let size_lits = lits.len();
        debug_assert!(size_lits >= 3);
        let mut least_occurring_literal = 0i32;
        let mut count_least = u64::MAX;
        for lit in lits.iter() {
            debug_assert_eq!(internal.val(*lit), 0);
            *self.marked(*lit) = 1;
            let count = self.largecount_val(*lit);
            if count >= count_least {
                continue;
            }
            count_least = count;
            least_occurring_literal = *lit;
        }
        let mut res: Option<*mut Clause> = None;
        debug_assert_ne!(least_occurring_literal, 0);
        crate::LOG!("searching XOR side clause watched by {}", least_occurring_literal);
        let occs = internal.occs(least_occurring_literal).clone();
        for &c in occs.iter() {
            if unsafe { (*c).garbage() } {
                continue;
            }
            if (unsafe { (*c).size } as usize) < size_lits {
                continue;
            }
            let clits = unsafe { (*c).lits().to_vec() };
            let mut found = 0usize;
            let mut bad = false;
            for other in clits.iter() {
                let other = *other;
                let value = internal.val(other);
                if value < 0 {
                    continue;
                }
                if value > 0 {
                    crate::LOG!(c, "found satisfied {} in side clause", other);
                    internal.mark_garbage(c);
                    bad = true;
                    break;
                }
                if self.marked_val(other) != 0 {
                    found += 1;
                } else {
                    found = 0;
                    bad = true;
                    break;
                }
            }
            if !bad && found == size_lits && !unsafe { (*c).garbage() } {
                res = Some(c);
                break;
            }
        }
        for lit in lits.iter() {
            *self.marked(*lit) = 0;
        }
        res
    }

    // Create (or merge with an existing) XOR gate with left-hand
    // side 'lhs' over 'self.lits' minus the lhs variable
    // ('new_xor_gate', non-LRAT part).
    pub fn new_xor_gate(&mut self, glauses: &[LitClausePair], lhs: i32) -> Option<usize> {
        self.rhs.clear();
        let lits = self.lits.clone();
        for lit in lits.iter() {
            if *lit != lhs && -*lit != lhs {
                debug_assert!(*lit > 0);
                self.rhs.push(*lit);
            }
        }
        debug_assert_eq!(self.rhs.len() + 1, lits.len());
        let rhs_snapshot = self.rhs.clone();
        Self::sort_lits_by_var(self.internal, &mut self.rhs);
        let rhs_sorted = self.rhs.clone();
        let _ = rhs_snapshot;
        if let Some(h) = self.find_xor_lits(&rhs_sorted, None) {
            let h_lhs = self.gates[h].lhs;
            // Eager producer path (upstream 'new_xor_gate'):
            // prove the XOR merge chains first, then merge;
            // fall back to the pooled saturation merge.
            let mut imp: Vec<i64> = Vec::new();
            let mut back: Vec<i64> = Vec::new();
            if self.sim_mode() {
                self.produce_lrat_chain_for_xor_merge(h, h_lhs, glauses, lhs, &mut imp, &mut back);
            }
            let merged = self.merge_from_chains(h_lhs, lhs, &imp, &back);
            let merged = if merged {
                merged
            } else if self.sim_mode() {
                let mut pool = self.gate_pool(h);
                for p in glauses.iter() {
                    if !p.clause.is_null() {
                        pool.push((unsafe { (*p.clause).id }, unsafe { (*p.clause).lits().to_vec() }));
                    }
                }
                self.merge_from_pool(h_lhs, lhs, &pool)
            } else {
                self.merge_literals(h_lhs, lhs)
            };
            if merged {
                let internal_ptr = self.internal;
                unsafe { (*internal_ptr).stats.congruence_xors += 1 };
            }
            self.delete_proof_chain();
            let internal_ptr = self.internal;
            unsafe { (*internal_ptr).stats.congruence_gates_xor += 1 };
            return Some(h);
        }
        let mut g = Gate::new(rhs_sorted.clone());
        g.lhs = lhs;
        g.tag = CongruenceGateType::XorGate;
        g.pos_lhs_ids = glauses.to_vec();
        self.gates.push(g);
        let idx = self.gates.len() - 1;
        self.index_gate(idx);
        {
            let internal_ptr = self.internal;
            unsafe { (*internal_ptr).stats.congruence_gates += 1 };
        }
        crate::LOG!("creating new XOR gate in congruence");
        for lit in rhs_sorted.iter() {
            self.connect_goccs(idx, *lit);
        }
        let internal_ptr = self.internal;
        unsafe { (*internal_ptr).stats.congruence_gates_xor += 1 };
        Some(idx)
    }

    pub fn extract_xor_gates_with_base_clause(&mut self, c: *mut Clause) {
        let internal_ptr = self.internal;
        let internal = unsafe { &mut *internal_ptr };
        crate::LOG!(c, "checking clause");
        self.lits.clear();
        let arity_limit = internal.opts.congruencexorarity as u32;
        let size_limit = arity_limit + 1;
        let mut negated = 0u32;
        let mut size = 0u32;
        let clits = unsafe { (*c).lits().to_vec() };
        for lit in clits.iter() {
            let lit = *lit;
            let v = internal.val(lit);
            if v < 0 {
                continue;
            }
            if v > 0 {
                internal.mark_garbage(c);
                return;
            }
            if size == size_limit {
                crate::LOG!(c, "size limit reached");
                return;
            }
            if lit < 0 {
                negated += 1;
                if negated > 1 {
                    crate::LOG!(c, "more than one negated literal in XOR base");
                    return;
                }
            }
            self.lits.push(lit);
            size += 1;
        }
        debug_assert_eq!(size as usize, self.lits.len());
        if size < 3 {
            crate::LOG!(c, "short XOR base clause");
            return;
        }
        // The C++ code expects the (at most one) negated literal to
        // be the largest by 'vlit' and checks this during its scan
        // of the clause (whose literals it implicitly assumes to be
        // in 'vlit' order).  Sort first and then apply the same
        // check, which is slightly more general.
        Self::sort_lits_by_var(self.internal, &mut self.lits);
        if negated == 1 {
            let last = *self.lits.last().unwrap();
            if last > 0 {
                crate::LOG!(c, "negated literal not largest in XOR base");
                return;
            }
        }
        crate::LOG!("double checking if possible");
        let arity = size - 1;
        let needed_clauses = 1u64 << (arity - 1);
        let lits_snapshot = self.lits.clone();
        for lit in lits_snapshot.iter() {
            for s in [*lit, -*lit] {
                if self.largecount_val(s) < needed_clauses {
                    crate::LOG!(c, "literal {} only occurs too rarely in large clauses", s);
                    return;
                }
            }
        }
        crate::LOG!("checking for XOR side clauses");
        let end = 1u32 << arity;
        let negated_flag = negated == 1;
        debug_assert_eq!(parity_lits(&self.lits), negated_flag);
        let mut glauses: Vec<LitClausePair> = Vec::new();
        glauses.push(LitClausePair::new(0, c));
        for i in 0..end {
            while i != 0 && parity_lits(&self.lits) != negated_flag {
                inc_lits(&mut self.lits);
            }
            if i != 0 {
                let d = match self.find_large_xor_side_clause() {
                    Some(d) => d,
                    None => return,
                };
                debug_assert!(!unsafe { (*d).redundant() });
                glauses.push(LitClausePair::new(i as i32, d));
            } else {
                debug_assert!(!unsafe { (*c).redundant() });
            }
            inc_lits(&mut self.lits);
        }
        while parity_lits(&self.lits) != negated_flag {
            inc_lits(&mut self.lits);
        }
        crate::LOG!("found all needed matching XOR clauses");
        if negated_flag {
            // Flip the (single) negated rhs literal to positive.
            for lit in self.lits.iter_mut() {
                if *lit < 0 {
                    *lit = -*lit;
                    break;
                }
            }
        }
        crate::LOG!("normalized negations");
        let mut extracted = 0usize;
        let lits_snapshot = self.lits.clone();
        for lit in lits_snapshot.iter() {
            let lhs = if negated_flag { *lit } else { -*lit };
            if self.new_xor_gate(&glauses, lhs).is_some() {
                extracted += 1;
            }
            if unsafe { (*self.internal).unsat } {
                break;
            }
        }
        if extracted == 0 {
            crate::LOG!("no arity {} XOR gate extracted", arity);
        }
        let _ = extracted;
    }

    pub fn extract_xor_gates(&mut self) {
        let internal_ptr = self.internal;
        let internal = unsafe { &mut *internal_ptr };
        debug_assert!(!self.full_watching);
        if internal.opts.congruencexor == 0 {
            return;
        }
        if internal.terminated_asynchronously() {
            return;
        }
        crate::LOG!("starting extracting XOR");
        let _gates_before = internal.stats.congruence_gates_xor;
        let mut candidates: Vec<*mut Clause> = Vec::new();
        self.init_xor_gate_extraction(&mut candidates);
        for &c in candidates.iter() {
            if unsafe { (*self.internal).unsat } {
                break;
            }
            if unsafe { (*self.internal).terminated_asynchronously() } {
                self.reset_xor_gate_extraction();
                return;
            }
            if unsafe { (*c).garbage() } {
                continue;
            }
            self.extract_xor_gates_with_base_clause(c);
        }
        crate::LOG!(
            "found {} XOR gates",
            unsafe { (*self.internal).stats.congruence_gates_xor } - _gates_before
        );
        self.reset_xor_gate_extraction();
    }
}

impl Closure {
    /*--------------------------------------------------------------------*/
    // ITE gate extraction
    //
    // The C++ code finds ITE gates through conditional equivalences
    // ('copy_conditional_equivalences', 'search_condeq',
    // 'extract_condeq_pairs', 'merge_condeq' below).  An earlier
    // pairwise ternary scan ('extract_ite_gates_of_literal_scan',
    // retained unused) found only one ITE gate per literal.

    // Normalize the sign and order of the literals in an ITE gate
    // ('normalize_ite_lits_gate', without the LRAT reason swaps).
    // Afterwards 'rhs[0]' (the condition) is positive and 'rhs[1]'
    // (the then branch) is negative; the second case negates both
    // branches and reports that the LHS has to be negated as well.
    pub fn normalize_ite_lits_gate(g: &mut Gate) -> bool {
        debug_assert_eq!(g.arity(), 3);
        if g.rhs[0] < 0 {
            g.rhs[0] = -g.rhs[0];
            g.rhs.swap(1, 2);
            let flag = g.degenerated_gate;
            let plus_then = flag & SPECIAL_NO_PLUS_THEN;
            let neg_then = flag & SPECIAL_NO_NEG_THEN;
            let plus_else = flag & SPECIAL_NO_PLUS_ELSE;
            let neg_else = flag & SPECIAL_NO_NEG_ELSE;
            g.degenerated_gate = (if plus_then != 0 { SPECIAL_NO_PLUS_ELSE } else { SPECIAL_NORMAL })
                | (if neg_then != 0 { SPECIAL_NO_NEG_ELSE } else { SPECIAL_NORMAL })
                | (if plus_else != 0 { SPECIAL_NO_PLUS_THEN } else { SPECIAL_NORMAL })
                | (if neg_else != 0 { SPECIAL_NO_NEG_THEN } else { SPECIAL_NORMAL });
        }
        if g.rhs[1] > 0 {
            return false;
        }
        g.rhs[1] = -g.rhs[1];
        g.rhs[2] = -g.rhs[2];
        let flag = g.degenerated_gate;
        let plus_then = flag & SPECIAL_NO_PLUS_THEN;
        let neg_then = flag & SPECIAL_NO_NEG_THEN;
        let plus_else = flag & SPECIAL_NO_PLUS_ELSE;
        let neg_else = flag & SPECIAL_NO_NEG_ELSE;
        g.degenerated_gate = (if plus_then != 0 { SPECIAL_NO_NEG_THEN } else { SPECIAL_NORMAL })
            | (if neg_then != 0 { SPECIAL_NO_PLUS_THEN } else { SPECIAL_NORMAL })
            | (if plus_else != 0 { SPECIAL_NO_NEG_ELSE } else { SPECIAL_NORMAL })
            | (if neg_else != 0 { SPECIAL_NO_PLUS_ELSE } else { SPECIAL_NORMAL });
        true
    }

    // Find an existing ITE gate for 'g' after normalization
    // ('find_ite_gate').  Returns the existing gate index (if any)
    // and whether the LHS of 'g' was negated by normalization.
    pub fn find_ite_gate(&mut self, g: &mut Gate) -> (Option<usize>, bool) {
        let negate_lhs = Self::normalize_ite_lits_gate(g);
        crate::LOG!("post normalize ITE gate");
        let rhs = g.rhs.clone();
        (self.find_gate_lits(&rhs, CongruenceGateType::IteGate, None), negate_lhs)
    }

    // Get the three unassigned literals of a clause, provided the
    // clause has no satisfied literal and becomes ternary after
    // removing falsified literals ('get_ternary_clause' in
    // 'gates.rs', additionally rejecting satisfied clauses as the
    // C++ ITE extraction does by dropping them in its init phase).
    pub fn get_ternary_clause_cong(&mut self, d: *mut Clause) -> Option<(i32, i32, i32)> {
        let internal_ptr = self.internal;
        let internal = unsafe { &*internal_ptr };
        if unsafe { (*d).garbage() } || unsafe { (*d).size } < 3 {
            return None;
        }
        let lits = unsafe { (*d).lits().to_vec() };
        let mut found = 0;
        let (mut a, mut b, mut c) = (0i32, 0i32, 0i32);
        for lit in lits.iter() {
            let v = internal.val(*lit);
            if v > 0 {
                return None;
            }
            if v < 0 {
                continue;
            }
            found += 1;
            if found == 1 {
                a = *lit;
            } else if found == 2 {
                b = *lit;
            } else if found == 3 {
                c = *lit;
            } else {
                return None;
            }
        }
        if found == 3 { Some((a, b, c)) } else { None }
    }

    pub fn match_ternary_clause_cong(&mut self, d: *mut Clause, a: i32, b: i32, c: i32) -> bool {
        let internal_ptr = self.internal;
        let internal = unsafe { &*internal_ptr };
        if unsafe { (*d).garbage() } {
            return false;
        }
        let lits = unsafe { (*d).lits().to_vec() };
        let mut found = 0;
        for lit in lits.iter() {
            let v = internal.val(*lit);
            if v > 0 {
                return false;
            }
            if v < 0 {
                continue;
            }
            if a != *lit && b != *lit && c != *lit {
                return false;
            }
            found += 1;
        }
        found == 3
    }

    pub fn find_ternary_clause_cong(&mut self, a0: i32, b0: i32, c0: i32) -> Option<*mut Clause> {
        let internal_ptr = self.internal;
        let internal = unsafe { &mut *internal_ptr };
        let (mut a, mut b, mut c) = (a0, b0, c0);
        if internal.occs(b).len() > internal.occs(c).len() {
            std::mem::swap(&mut b, &mut c);
        }
        if internal.occs(a).len() > internal.occs(b).len() {
            std::mem::swap(&mut a, &mut b);
        }
        let os = internal.occs(a).clone();
        for &d in os.iter() {
            if self.match_ternary_clause_cong(d, a, b, c) {
                return Some(d);
            }
        }
        None
    }

    // Create (or merge with an existing) ITE gate
    // 'lhs = cond ? then_lit : else_lit' ('new_ite_gate',
    // non-LRAT part).
    pub fn new_ite_gate(
        &mut self,
        lhs_in: i32,
        cond: i32,
        then_lit: i32,
        else_lit: i32,
        clauses: Vec<LitClausePair>,
    ) -> Option<usize> {
        debug_assert!(self.chain.is_empty());
        if else_lit == -then_lit {
            // Ternary XOR gate: handled by XOR extraction.
            crate::LOG!("skipping ternary XOR ITE gate");
            return None;
        }
        if else_lit == then_lit {
            crate::LOG!("found trivial ITE gate");
            // Upstream builds the merge reasons here
            // ('produce_lrat_for_ite_merge_same_then_else_lrat',
            // also rewriting the reason clauses); the merge
            // itself is then proved by simulation from the
            // rewritten clauses (see the producer's comment).
            let mut clauses = clauses;
            let mut reasons_imp: Vec<i64> = Vec::new();
            let mut reasons_back: Vec<i64> = Vec::new();
            if self.sim_mode() {
                self.produce_lrat_for_ite_merge_same_then_else_lrat(
                    &mut clauses,
                    &mut reasons_imp,
                    &mut reasons_back,
                );
            }
            let merged = if self.sim_mode() {
                let pool: Vec<(i64, Vec<i32>)> = clauses
                    .iter()
                    .filter(|p| !p.clause.is_null())
                    .map(|p| (unsafe { (*p.clause).id }, unsafe { (*p.clause).lits().to_vec() }))
                    .collect();
                self.merge_from_pool(lhs_in, then_lit, &pool)
            } else {
                self.merge_literals(lhs_in, then_lit)
            };
            if merged {
                let internal_ptr = self.internal;
                unsafe { (*internal_ptr).stats.congruence_trite += 1 };
            }
            return None;
        }
        let mut g = Gate::new(vec![cond, then_lit, else_lit]);
        g.lhs = lhs_in;
        g.tag = CongruenceGateType::IteGate;
        g.pos_lhs_ids = clauses;
        let (h, negate_lhs) = self.find_ite_gate(&mut g);
        let lhs = if negate_lhs { -lhs_in } else { lhs_in };
        g.lhs = lhs;
        // The C++ code asserts these exclusions in
        // 'update_ite_flags'; skip such gates here instead.
        if lhs == -g.rhs[1]
            || lhs == -g.rhs[2]
            || g.rhs[0] == g.rhs[1]
            || g.rhs[0] == g.rhs[2]
            || g.rhs[0] == -g.rhs[1]
            || g.rhs[0] == -g.rhs[2]
        {
            return None;
        }
        self.check_ite_gate_implied_gate(&g.rhs.clone(), lhs);
        if let Some(h_idx) = h {
            let h_lhs = self.gates[h_idx].lhs;
            // Eager producer path (upstream 'new_ite_gate'):
            // matching proof chain from both gates, then merge;
            // fall back to the pooled saturation merge.
            self.gates.push(g.clone());
            let temp_idx = self.gates.len() - 1;
            let mut reasons1: Vec<i64> = Vec::new();
            let mut reasons2: Vec<i64> = Vec::new();
            if self.sim_mode() {
                self.add_ite_matching_proof_chain(
                    temp_idx,
                    h_idx,
                    lhs,
                    h_lhs,
                    &mut reasons1,
                    &mut reasons2,
                );
            }
            let merged = self.merge_from_chains(lhs, h_lhs, &reasons1, &reasons2);
            debug_assert_eq!(self.gates.len() - 1, temp_idx);
            self.gates.pop();
            let merged = if merged {
                merged
            } else if self.sim_mode() {
                let mut pool = self.gate_pool(h_idx);
                for p in g.pos_lhs_ids.iter() {
                    if !p.clause.is_null() {
                        pool.push((unsafe { (*p.clause).id }, unsafe { (*p.clause).lits().to_vec() }));
                    }
                }
                self.merge_from_pool(h_lhs, lhs, &pool)
            } else {
                self.merge_literals(h_lhs, lhs)
            };
            if merged {
                let internal_ptr = self.internal;
                unsafe { (*internal_ptr).stats.congruence_ites += 1 };
                crate::LOG!("found merged ITE literals");
            }
            let internal_ptr = self.internal;
            unsafe { (*internal_ptr).stats.congruence_gates_ite += 1 };
            return Some(h_idx);
        }
        update_ite_flags(&mut g);
        let rhs_saved = g.rhs.clone();
        self.gates.push(g);
        let idx = self.gates.len() - 1;
        self.index_gate(idx);
        {
            let internal_ptr = self.internal;
            unsafe { (*internal_ptr).stats.congruence_gates += 1 };
        }
        crate::LOG!("creating new ITE gate in congruence");
        for lit in rhs_saved.iter() {
            self.connect_goccs(idx, *lit);
        }
        let internal_ptr = self.internal;
        unsafe { (*internal_ptr).stats.congruence_gates_ite += 1 };
        Some(idx)
    }

    fn check_ite_gate_implied_gate(&mut self, rhs: &[i32], lhs: i32) {
        // Debug-only verification in the C++ code
        // ('check_ite_gate_implied'); see 'check_ite_implied'.
        if rhs.len() == 3 {
            self.check_ite_implied(lhs, rhs[0], rhs[1], rhs[2]);
        }
    }

    pub fn init_ite_gate_extraction(&mut self, candidates: &mut Vec<ClauseSize>) {
        let internal_ptr = self.internal;
        let internal = unsafe { &mut *internal_ptr };
        let max_var = internal.max_var as usize;
        let need = 2 * max_var + 3;
        // As in 'init_xor_gate_extraction': resize in place and scan
        // the clause list/literals in place (upstream iterates
        // 'internal->clauses' and '*c' directly).
        self.glargecounts.clear();
        self.glargecounts.resize(need, 0);
        let mut ternary: Vec<*mut Clause> = Vec::new();
        let nclauses = internal.clauses.len();
        for idx in 0..nclauses {
            let c = internal.clauses[idx];
            let (garbage, redundant, size) =
                unsafe { ((*c).garbage(), (*c).redundant(), (*c).size) };
            if garbage || redundant || size < 3 {
                continue;
            }
            let mut size_unassigned = 0u32;
            let mut skip = false;
            for &lit in unsafe { (*c).lits() } {
                let v = internal.val(lit);
                if v < 0 {
                    continue;
                }
                if v > 0 {
                    crate::LOG!(c, "deleting as satisfied due to {}", lit);
                    internal.mark_garbage(c);
                    skip = true;
                    break;
                }
                if size_unassigned == 3 {
                    skip = true;
                    break;
                }
                size_unassigned += 1;
            }
            if skip || size_unassigned < 3 {
                continue;
            }
            debug_assert_eq!(size_unassigned, 3);
            ternary.push(c);
            crate::LOG!(c, "counting original ITE gate base");
            for &lit in unsafe { (*c).lits() } {
                if internal.val(lit) == 0 {
                    *self.largecount(lit) += 1;
                }
            }
        }
        crate::LOG!("counted {} ternary ITE candidates", ternary.len());
        for &c in ternary.iter() {
            debug_assert!(!unsafe { (*c).garbage() });
            debug_assert!(!unsafe { (*c).redundant() });
            if internal.terminated_asynchronously() {
                break;
            }
            let mut positive = 0u32;
            let mut negative = 0u32;
            let mut twice = 0u32;
            let mut skip = false;
            for &lit in unsafe { (*c).lits() } {
                if internal.val(lit) != 0 {
                    continue;
                }
                let count_not_lit = self.largecount_val(-lit);
                if count_not_lit == 0 {
                    skip = true;
                    break;
                }
                let count_lit = self.largecount_val(lit);
                debug_assert!(count_lit > 0);
                if count_lit > 1 && count_not_lit > 1 {
                    twice += 1;
                }
                if lit < 0 {
                    negative += 1;
                } else {
                    positive += 1;
                }
            }
            if skip || twice < 2 {
                continue;
            }
            debug_assert_ne!(unsafe { (*c).size }, 2);
            for &lit in unsafe { (*c).lits() } {
                internal.occs(lit).push(c);
            }
            if positive > 0 && negative > 0 {
                candidates.push(ClauseSize::from_clause(c));
            }
        }
        crate::LOG!("connected {} ITE candidates", candidates.len());
    }

    pub fn reset_ite_gate_extraction(&mut self) {
        self.condbin[0].clear();
        self.condbin[1].clear();
        self.condeq[0].clear();
        self.condeq[1].clear();
        self.glargecounts.clear();
        let internal_ptr = self.internal;
        let internal = unsafe { &mut *internal_ptr };
        internal.clear_occs();
    }

    // Pairwise scan for an ITE gate with LHS 'pivot' over the
    // ternary clauses connected in 'init_ite_gate_extraction'.
    // Retained as a helper; the driver below
    // ('extract_ite_gates_of_literal') uses the ported
    // conditional-equivalence search instead.
    pub fn extract_ite_gates_of_literal_scan(&mut self, pivot: i32) {
        crate::LOG!("search for ITE for literal {}", pivot);
        {
            let internal_ptr = self.internal;
            let internal = unsafe { &*internal_ptr };
            if internal.val(pivot) != 0 {
                return;
            }
        }
        let os = {
            let internal_ptr = self.internal;
            let internal = unsafe { &mut *internal_ptr };
            internal.occs(pivot).clone()
        };
        for i in 0..os.len() {
            let di = os[i];
            let (ai, bi, ci) = match self.get_ternary_clause_cong(di) {
                Some(t) => t,
                None => continue,
            };
            let (mut ai, mut bi, mut ci) = (ai, bi, ci);
            if bi == pivot {
                std::mem::swap(&mut ai, &mut bi);
            }
            if ci == pivot {
                std::mem::swap(&mut ai, &mut ci);
            }
            if ai != pivot {
                continue;
            }
            for j in (i + 1)..os.len() {
                let dj = os[j];
                let (aj, bj, cj) = match self.get_ternary_clause_cong(dj) {
                    Some(t) => t,
                    None => continue,
                };
                let (mut aj, mut bj, mut cj) = (aj, bj, cj);
                if bj == pivot {
                    std::mem::swap(&mut aj, &mut bj);
                }
                if cj == pivot {
                    std::mem::swap(&mut aj, &mut cj);
                }
                if aj != pivot {
                    continue;
                }
                if bi.abs() == cj.abs() {
                    std::mem::swap(&mut bj, &mut cj);
                }
                if ci.abs() == cj.abs() {
                    continue;
                }
                if bi != -bj {
                    continue;
                }
                let d1 = match self.find_ternary_clause_cong(-pivot, bi, -ci) {
                    Some(d) => d,
                    None => continue,
                };
                let d2 = match self.find_ternary_clause_cong(-pivot, bj, -cj) {
                    Some(d) => d,
                    None => continue,
                };
                crate::LOG!(di, "1st if-then-else");
                crate::LOG!(dj, "2nd if-then-else");
                crate::LOG!(d1, "3rd if-then-else");
                crate::LOG!(d2, "4th if-then-else");
                crate::LOG!("found ITE gate {} == ({} ? {} : {})", pivot, -bi, -ci, -cj);
                let clauses = vec![
                    LitClausePair::new(0, di),
                    LitClausePair::new(0, dj),
                    LitClausePair::new(0, d1),
                    LitClausePair::new(0, d2),
                ];
                self.new_ite_gate(pivot, -bi, -ci, -cj, clauses);
                return;
            }
        }
    }

    // 'extract_ite_gates_of_literal' of the C++ code: conditional
    // equivalences for 'lit' and '-lit', merged into ITE gates.
    pub fn extract_ite_gates_of_literal(&mut self, lit: i32) {
        crate::LOG!("search for ITE for literal {}", lit);
        // Take the scratch arrays out (borrowck: the search takes
        // '&mut self' plus the arrays).
        let mut condbin0 = std::mem::take(&mut self.condbin[0]);
        let mut condeq0 = std::mem::take(&mut self.condeq[0]);
        let mut condbin1 = std::mem::take(&mut self.condbin[1]);
        let mut condeq1 = std::mem::take(&mut self.condeq[1]);
        self.find_conditional_equivalences(lit, &mut condbin0, &mut condeq0);
        if !condeq0.is_empty() {
            self.find_conditional_equivalences(-lit, &mut condbin1, &mut condeq1);
            if !condeq1.is_empty() {
                if lit < 0 {
                    self.merge_condeq(-lit, &condeq0, &condeq1);
                } else {
                    self.merge_condeq(lit, &condeq1, &condeq0);
                }
            }
        }
        condbin0.clear();
        condbin1.clear();
        condeq0.clear();
        condeq1.clear();
        self.condbin[0] = condbin0;
        self.condbin[1] = condbin1;
        self.condeq[0] = condeq0;
        self.condeq[1] = condeq1;
    }

    pub fn extract_ite_gates_of_variable(&mut self, idx: i32) {
        let lit = idx;
        let not_lit = -idx;
        let (size_lit, size_not) = {
            let internal_ptr = self.internal;
            let internal = unsafe { &mut *internal_ptr };
            (internal.occs(lit).len(), internal.occs(not_lit).len())
        };
        if size_lit <= size_not {
            if size_lit > 1 {
                self.extract_ite_gates_of_literal(lit);
            }
        } else if size_not > 1 {
            self.extract_ite_gates_of_literal(not_lit);
        }
    }

    pub fn extract_ite_gates(&mut self) {
        let internal_ptr = self.internal;
        let internal = unsafe { &mut *internal_ptr };
        debug_assert!(!self.full_watching);
        if internal.opts.congruenceite == 0 {
            return;
        }
        if internal.terminated_asynchronously() {
            return;
        }
        crate::LOG!("starting extracting ITEs");
        let _gates_before = internal.stats.congruence_gates_ite;
        let mut candidates: Vec<ClauseSize> = Vec::new();
        self.init_ite_gate_extraction(&mut candidates);
        let max_var = unsafe { (*self.internal).max_var };
        for idx in 1..=max_var {
            if unsafe { (*self.internal).active(idx) } {
                self.extract_ite_gates_of_variable(idx);
                if unsafe { (*self.internal).unsat }
                    || unsafe { (*self.internal).terminated_asynchronously() }
                {
                    break;
                }
            }
        }
        crate::LOG!(
            "found {} ITE clauses",
            unsafe { (*self.internal).stats.congruence_gates_ite } - _gates_before
        );
        self.reset_ite_gate_extraction();
    }

    /*--------------------------------------------------------------------*/
    // Conditional-equivalence helpers retained from the C++ code.
    // 'copy_conditional_equivalences' is ported faithfully; the
    // search/merge drivers are ported at the end of this file and
    // used by 'extract_ite_gates_of_literal' below.

    pub fn copy_conditional_equivalences(&mut self, lit: i32, condbin: &mut LitImplications) {
        debug_assert!(condbin.is_empty());
        let internal_ptr = self.internal;
        let internal = unsafe { &mut *internal_ptr };
        for oidx in 0..internal.occs(lit).len() {
            let c = internal.occs(lit)[oidx];
            debug_assert_ne!(unsafe { (*c).size }, 2);
            let (mut first, mut second) = (0i32, 0i32);
            let mut valid = true;
            for &other in unsafe { (*c).lits() } {
                if internal.val(other) != 0 {
                    continue;
                }
                if other == lit {
                    continue;
                }
                if first == 0 {
                    first = other;
                } else if second == 0 {
                    second = other;
                } else {
                    // More than two other unassigned literals:
                    // not a ternary clause (the C++ code asserts
                    // this cannot happen for connected clauses).
                    valid = false;
                    break;
                }
            }
            if !valid || first == 0 || second == 0 {
                continue;
            }
            let mut p = LitImplication::new_with_clause(first, second, c);
            if internal.vlit(first) > internal.vlit(second) {
                p.swap();
            }
            crate::LOG!(c, "literal {} condition binary clause {} {}", lit, first, second);
            condbin.push(p);
        }
    }

    pub fn find_lit_implication_second_literal(&self, lit: i32, imps: &[LitImplication]) -> Option<usize> {
        let internal_ptr = self.internal;
        let internal = unsafe { &*internal_ptr };
        let pos = imps.partition_point(|p| internal.vlit(p.second) < internal.vlit(lit));
        if pos < imps.len() && imps[pos].second == lit {
            Some(pos)
        } else {
            None
        }
    }
}

pub fn less_litpair(p: &LitEquivalence, q: &LitEquivalence) -> bool {
    if p.first != q.first {
        p.first < q.first
    } else {
        p.second < q.second
    }
}

impl Closure {
    /*--------------------------------------------------------------------*/
    // Units and literal merging

    pub fn fully_propagate(&mut self) -> bool {
        let internal_ptr = self.internal;
        let internal = unsafe { &mut *internal_ptr };
        if internal.unsat {
            return false;
        }
        crate::LOG!("fully propagating");
        debug_assert!(internal.watching());
        debug_assert!(self.full_watching);
        if internal.propagate() {
            return true;
        }
        internal.learn_empty_clause();
        self.lrat_chain.clear();
        false
    }

    // Learn a root-level unit derived by congruence
    // ('learn_congruence_unit', non-LRAT part).  During the
    // extraction phases ('full_watching' is false) propagation is
    // deferred until watches are reconnected in
    // 'reset_extraction': the C++ code propagates there as well,
    // but only binary watches are connected during AND extraction
    // and none during XOR/ITE extraction, so propagating then
    // could advance the trail past unprocessed clauses.  Deferring
    // is sound and only delays the propagation to the reconnect
    // point (where 'propagate' runs anyway).
    pub fn learn_congruence_unit(&mut self, lit: i32) -> bool {
        let internal_ptr = self.internal;
        let internal = unsafe { &mut *internal_ptr };
        if internal.unsat {
            return false;
        }
        let v = internal.val(lit);
        if v > 0 {
            crate::LOG!("already set lit {}", lit);
            self.lrat_chain.clear();
            return true;
        }
        crate::LOG!("adding unit {}", lit);
        internal.stats.congruence_units += 1;
        if v < 0 {
            if self.drat_mode() && self.lrat_chain.is_empty() {
                // Defensive (unreachable on the derivation
                // paths, which always set a chain first): never
                // emit an empty DRAT clause without a verified
                // derivation of 'lit' (sound skip, as below).
                internal.stats.congruence_units -= 1;
                self.lrat_chain.clear();
                return false;
            }
            if self.sim_mode() {
                // Upstream: empty-clause chain is the unit clause
                // for '-lit' followed by the chain deriving 'lit'.
                let uid = self.unit_clause_id(-lit);
                if uid != 0 {
                    let mut chain = vec![uid];
                    chain.extend_from_slice(&self.lrat_chain);
                    internal.lrat_chain = chain;
                }
                self.lrat_chain.clear();
            }
            internal.learn_empty_clause();
            return false;
        }
        if self.sim_mode() {
            if self.lrat_chain.is_empty() {
                // No derivation available: do not learn the unit
                // without a proof (sound skip; undo the count).
                internal.stats.congruence_units -= 1;
                return false;
            }
            debug_assert!(internal.lrat_chain.is_empty());
            std::mem::swap(&mut self.lrat_chain, &mut internal.lrat_chain);
            let chain_snapshot = internal.lrat_chain.clone();
            self.record_lrat(&[lit], &chain_snapshot);
            internal.assign_unit(lit);
            debug_assert!(self.lrat_chain.is_empty());
            debug_assert!(internal.lrat_chain.is_empty());
        } else {
            debug_assert!(internal.lrat_chain.is_empty());
            internal.assign_unit(lit);
            debug_assert!(self.lrat_chain.is_empty());
        }
        if !self.full_watching {
            // Defer: make sure the new trail literal is (re)processed
            // by the next full propagation.
            let trail_len = internal.trail.len();
            if trail_len > 0 && internal.propagated > trail_len - 1 {
                internal.propagated = trail_len - 1;
            }
            return true;
        }
        self.fully_propagate()
    }

    // Learn the unit if it is not already assigned; returns whether
    // the assignment state changed (a new unit or a conflict).
    fn learn_unit_if_new(&mut self, lit: i32) -> bool {
        let internal_ptr = self.internal;
        let v = unsafe { (*internal_ptr).val(lit) };
        if v > 0 {
            return false;
        }
        if self.sim_mode() {
            // Build (and simulate) the derivation from the gate
            // currently being evaluated; skip if none is found.
            let gate_idx = match self.lrat_ctx_gate {
                Some(g) => g,
                None => return false,
            };
            let mut pool = self.gate_pool(gate_idx);
            self.augment_pool(&mut pool, &[lit]);
            match self.prove_unit_from_pool(&pool, lit) {
                Some(chain) => {
                    self.lrat_chain = chain;
                    self.learn_congruence_unit(lit);
                    true
                }
                None => false,
            }
        } else {
            self.learn_congruence_unit(lit);
            true
        }
    }

    // Id of an existing non-garbage binary clause (a, b) in the
    // clause database, if any (private LRAT helper).
    pub fn real_binary_id(&self, a: i32, b: i32) -> Option<i64> {
        let internal_ptr = self.internal;
        let internal = unsafe { &*internal_ptr };
        for &c in internal.clauses.iter() {
            if unsafe { (*c).garbage() } || unsafe { (*c).size } != 2 {
                continue;
            }
            let lits = unsafe { (*c).lits().to_vec() };
            if lits.len() >= 2 && lits[0] != lits[1]
                && ((lits[0] == a && lits[1] == b) || (lits[0] == b && lits[1] == a))
            {
                return Some(unsafe { (*c).id });
            }
        }
        None
    }

    // Derive 'target' from a single clause by representative
    // rewriting and unit resolutions (private LRAT helper).
    pub fn sim_derive(&self, start_id: i64, start_lits: &[i32], target: &[i32]) -> Option<Vec<i64>> {
        let mut sim = ResSim::start(start_id, start_lits);
        if !sim.is_valid() {
            return None;
        }
        for &lit in start_lits.iter() {
            let v = unsafe { (*self.internal).val(lit) };
            if v < 0 {
                let uid = self.unit_clause_id(-lit);
                if uid == 0 || !sim.resolve(uid, &[-lit]) {
                    return None;
                }
            } else if !self.sim_rewrite_lit(&mut sim, lit) {
                return None;
            }
        }
        let current = sim.resolvent().to_vec();
        for lit in current.iter() {
            if unsafe { (*self.internal).val(*lit) } < 0 {
                let uid = self.unit_clause_id(-*lit);
                if uid == 0 || !sim.resolve(uid, &[-*lit]) {
                    return None;
                }
            }
        }
        if sim.set_eq(target) {
            Some(sim.stored_chain())
        } else {
            None
        }
    }

    // LRAT merge core: 'tmp_a' is '(-other, lit)' and 'tmp_b' is
    // '(other, -lit)' (as sets of literals, with proof ids).  This
    // is the analogue of upstream's 'really_merge_literals' with
    // its two temporary equivalence clauses, but the equivalence
    // of the representatives is derived by simulation/saturation
    // instead of 'produce_lrat_chain_for_rewriting'.  Returns true
    // iff a new representative equivalence was established.
    pub fn really_merge_with_tmps(
        &mut self,
        lit: i32,
        other: i32,
        tmp_a: (i64, Vec<i32>),
        tmp_b: (i64, Vec<i32>),
    ) -> bool {
        let repr_lit = self.find_representative_and_compress(lit, false);
        let repr_other = self.find_representative_and_compress(other, false);
        self.find_representative_and_compress(-lit, false);
        self.find_representative_and_compress(-other, false);
        if repr_lit == repr_other {
            return false;
        }
        let internal_ptr = self.internal;
        let (val_lit, val_other) = {
            let internal = unsafe { &*internal_ptr };
            (internal.val(lit), internal.val(other))
        };
        if val_lit != 0 && val_lit == val_other {
            return false;
        }
        let mut pool: Vec<(i64, Vec<i32>)> = vec![tmp_a.clone(), tmp_b.clone()];
        self.augment_pool(&mut pool, &[lit, other]);
        // Clashing cases: derive the empty clause.
        if lit == -other
            || repr_lit == -repr_other
            || (val_lit != 0 && val_other != 0)
        {
            if let Some(chain) = self.prove_from_pool(&pool, &[], 4) {
                self.record_lrat(&[], &chain);
                let internal = unsafe { &mut *internal_ptr };
                internal.lrat_chain = chain;
                internal.learn_empty_clause();
            }
            return false;
        }
        // One side assigned: derive the forced unit.
        if val_lit != 0 || val_other != 0 {
            let unit = if val_lit != 0 {
                if val_lit < 0 { -other } else { other }
            } else if val_other < 0 {
                -lit
            } else {
                lit
            };
            if let Some(chain) = self.prove_unit_from_pool(&pool, unit) {
                self.lrat_chain = chain;
                self.learn_congruence_unit(unit);
            }
            return false;
        }
        // Both unassigned: derive the equivalence of the
        // representatives.
        let (smaller_repr, larger_repr) = if repr_lit.abs() > repr_other.abs() {
            (repr_other, repr_lit)
        } else {
            (repr_lit, repr_other)
        };
        let r1 = vec![-larger_repr, smaller_repr];
        let r2 = vec![larger_repr, -smaller_repr];
        let chain1 = self
            .sim_derive(tmp_a.0, &tmp_a.1, &r1)
            .or_else(|| self.sim_derive(tmp_b.0, &tmp_b.1, &r1))
            .or_else(|| self.prove_from_pool(&pool, &r1, 4));
        let chain2 = self
            .sim_derive(tmp_b.0, &tmp_b.1, &r2)
            .or_else(|| self.sim_derive(tmp_a.0, &tmp_a.1, &r2))
            .or_else(|| self.prove_from_pool(&pool, &r2, 4));
        let (chain1, chain2) = match (chain1, chain2) {
            (Some(c1), Some(c2)) => (c1, c2),
            _ => return false,
        };
        let id1 = match self.real_binary_id(r1[0], r1[1]) {
            Some(id) => id,
            None => {
                let internal = unsafe { &mut *internal_ptr };
                internal.lrat_chain = chain1;
                match self.add_binary_clause(r1[0], r1[1]) {
                    Some(c) => unsafe { (*c).id },
                    None => match self.real_binary_id(r1[0], r1[1]) {
                        Some(id) => id,
                        None => return false,
                    },
                }
            }
        };
        let id2 = match self.real_binary_id(r2[0], r2[1]) {
            Some(id) => id,
            None => {
                let internal = unsafe { &mut *internal_ptr };
                internal.lrat_chain = chain2;
                match self.add_binary_clause(r2[0], r2[1]) {
                    Some(c) => unsafe { (*c).id },
                    None => match self.real_binary_id(r2[0], r2[1]) {
                        Some(id) => id,
                        None => return false,
                    },
                }
            }
        };
        {
            let idx = self.vlit(larger_repr);
            if idx < self.representant_id.len() {
                self.representant_id[idx] = id1;
            }
            let idx = self.vlit(-larger_repr);
            if idx < self.representant_id.len() {
                self.representant_id[idx] = id2;
            }
        }
        *self.representative(larger_repr) = smaller_repr;
        *self.representative(-larger_repr) = -smaller_repr;
        self.schedule_literal(larger_repr);
        unsafe {
            (*internal_ptr).stats.congruent += 1;
        }
        crate::LOG!("merge {} -> {} (lrat)", larger_repr, smaller_repr);
        true
    }

    // Prove the two equivalence binaries for 'lit == other' from
    // 'pool_in' (plus representative hops and units) by saturation,
    // materialise them as temporary clauses, and merge the
    // representatives (private LRAT helper).
    pub fn merge_from_pool(
        &mut self,
        lit: i32,
        other: i32,
        pool_in: &[(i64, Vec<i32>)],
    ) -> bool {
        let repr_lit = self.find_representative_and_compress(lit, false);
        let repr_other = self.find_representative_and_compress(other, false);
        self.find_representative_and_compress(-lit, false);
        self.find_representative_and_compress(-other, false);
        if repr_lit == repr_other {
            return false;
        }
        let mut pool: Vec<(i64, Vec<i32>)> = pool_in.to_vec();
        self.augment_pool(&mut pool, &[lit, other]);
        let max_size = pool
            .iter()
            .map(|(_, lits)| lits.len())
            .max()
            .unwrap_or(2)
            .max(2);
        let target_a = vec![-other, lit];
        let target_b = vec![other, -lit];
        let chain_a = match self.prove_from_pool(&pool, &target_a, max_size) {
            Some(c) => c,
            None => return false,
        };
        let chain_b = match self.prove_from_pool(&pool, &target_b, max_size) {
            Some(c) => c,
            None => return false,
        };
        // Materialise (or reuse) the temporary equivalence clauses.
        let tmp_a: (i64, Vec<i32>) = if chain_a.len() == 1 {
            let lits = self.antecedent_lits(chain_a[0]);
            let mut s = lits.clone();
            s.sort_by_key(|&l| (l.abs(), l < 0));
            let mut t = target_a.clone();
            t.sort_by_key(|&l| (l.abs(), l < 0));
            if s == t {
                (chain_a[0], target_a.clone())
            } else {
                let c = self.new_tmp_clause_lits(&target_a, &chain_a);
                (unsafe { (*c).id }, target_a.clone())
            }
        } else {
            let c = self.new_tmp_clause_lits(&target_a, &chain_a);
            (unsafe { (*c).id }, target_a.clone())
        };
        let tmp_b: (i64, Vec<i32>) = if chain_b.len() == 1 {
            let lits = self.antecedent_lits(chain_b[0]);
            let mut s = lits.clone();
            s.sort_by_key(|&l| (l.abs(), l < 0));
            let mut t = target_b.clone();
            t.sort_by_key(|&l| (l.abs(), l < 0));
            if s == t {
                (chain_b[0], target_b.clone())
            } else {
                let c = self.new_tmp_clause_lits(&target_b, &chain_b);
                (unsafe { (*c).id }, target_b.clone())
            }
        } else {
            let c = self.new_tmp_clause_lits(&target_b, &chain_b);
            (unsafe { (*c).id }, target_b.clone())
        };
        self.really_merge_with_tmps(lit, other, tmp_a, tmp_b)
    }

    // LRAT version of 'merge_literals_from_clauses' (private
    // helper): derive the representative equivalence binaries
    // from the two given binary equivalence clauses.
    pub fn merge_from_clauses_lrat(
        &mut self,
        lit: i32,
        other: i32,
        c1: *mut Clause,
        c2: *mut Clause,
        repr_lit: i32,
        repr_other: i32,
    ) -> bool {
        let internal_ptr = self.internal;
        let (val_lit, val_other) = {
            let internal = unsafe { &*internal_ptr };
            (internal.val(lit), internal.val(other))
        };
        let mut pool: Vec<(i64, Vec<i32>)> = vec![
            (unsafe { (*c1).id }, unsafe { (*c1).lits().to_vec() }),
            (unsafe { (*c2).id }, unsafe { (*c2).lits().to_vec() }),
        ];
        self.augment_pool(&mut pool, &[lit, other]);
        if repr_lit == -repr_other || (val_lit != 0 && val_other != 0 && val_lit == -val_other) {
            if let Some(chain) = self.prove_from_pool(&pool, &[], 4) {
                self.record_lrat(&[], &chain);
                let internal = unsafe { &mut *internal_ptr };
                internal.lrat_chain = chain;
                internal.learn_empty_clause();
            }
            return false;
        }
        if val_lit != 0 || val_other != 0 {
            if val_lit != 0 && val_lit == val_other {
                return false;
            }
            let unit = if val_lit != 0 {
                if val_lit < 0 { -other } else { other }
            } else if val_other < 0 {
                -lit
            } else {
                lit
            };
            if let Some(chain) = self.prove_unit_from_pool(&pool, unit) {
                self.lrat_chain = chain;
                self.learn_congruence_unit(unit);
            }
            return false;
        }
        self.promote_clause(c1);
        self.promote_clause(c2);
        let (smaller_repr, larger_repr) = if repr_lit.abs() > repr_other.abs() {
            (repr_other, repr_lit)
        } else {
            (repr_lit, repr_other)
        };
        // Resulting binaries and their representative ids (by
        // containment: 'representative_id(larger)' is the clause
        // '(-larger, smaller)').
        let (id_a, id_b) = if lit == repr_lit && other == repr_other {
            (unsafe { (*c1).id }, unsafe { (*c2).id })
        } else {
            let target_a = vec![repr_lit, -repr_other];
            let target_b = vec![-repr_lit, repr_other];
            let chain_a = self
                .sim_derive(unsafe { (*c1).id }, &unsafe { (*c1).lits().to_vec() }, &target_a)
                .or_else(|| self.sim_derive(unsafe { (*c2).id }, &unsafe { (*c2).lits().to_vec() }, &target_a))
                .or_else(|| self.prove_from_pool(&pool, &target_a, 4));
            let chain_b = self
                .sim_derive(unsafe { (*c2).id }, &unsafe { (*c2).lits().to_vec() }, &target_b)
                .or_else(|| self.sim_derive(unsafe { (*c1).id }, &unsafe { (*c1).lits().to_vec() }, &target_b))
                .or_else(|| self.prove_from_pool(&pool, &target_b, 4));
            let (chain_a, chain_b) = match (chain_a, chain_b) {
                (Some(a), Some(b)) => (a, b),
                _ => return false,
            };
            let ida = match self.real_binary_id(target_a[0], target_a[1]) {
                Some(id) => id,
                None => {
                    let internal = unsafe { &mut *internal_ptr };
                    internal.lrat_chain = chain_a;
                    match self.add_binary_clause(target_a[0], target_a[1]) {
                        Some(c) => unsafe { (*c).id },
                        None => match self.real_binary_id(target_a[0], target_a[1]) {
                            Some(id) => id,
                            None => return false,
                        },
                    }
                }
            };
            let idb = match self.real_binary_id(target_b[0], target_b[1]) {
                Some(id) => id,
                None => {
                    let internal = unsafe { &mut *internal_ptr };
                    internal.lrat_chain = chain_b;
                    match self.add_binary_clause(target_b[0], target_b[1]) {
                        Some(c) => unsafe { (*c).id },
                        None => match self.real_binary_id(target_b[0], target_b[1]) {
                            Some(id) => id,
                            None => return false,
                        },
                    }
                }
            };
            (ida, idb)
        };
        // 'id_a' is '(repr_lit, -repr_other)', 'id_b' is
        // '(-repr_lit, repr_other)' (or c1/c2 in the unchanged
        // case, with the same shapes).  Assign by containment.
        let (rep_id_larger, rep_id_neg_larger) = if repr_lit == larger_repr {
            // id_b contains '-larger' (= -repr_lit), id_a contains
            // 'larger'... 'representative_id(larger)' needs the
            // clause with '-larger': that is id_b.
            (id_b, id_a)
        } else {
            (id_a, id_b)
        };
        {
            let idx = self.vlit(larger_repr);
            if idx < self.representant_id.len() {
                self.representant_id[idx] = rep_id_larger;
            }
            let idx = self.vlit(-larger_repr);
            if idx < self.representant_id.len() {
                self.representant_id[idx] = rep_id_neg_larger;
            }
        }
        *self.representative(larger_repr) = smaller_repr;
        *self.representative(-larger_repr) = -smaller_repr;
        self.schedule_literal(larger_repr);
        unsafe {
            (*internal_ptr).stats.congruent += 1;
        }
        true
    }

    // Non-LRAT core of 'really_merge_literals': merge the
    // equivalences 'lit == other' given their representatives.
    // Returns true iff a new representative equivalence was
    // established (and scheduled for gate rewriting/evaluation).
    pub fn really_merge_literals(
        &mut self,
        lit: i32,
        other: i32,
        repr_lit: i32,
        repr_other: i32,
    ) -> bool {
        let internal_ptr = self.internal;
        let internal = unsafe { &mut *internal_ptr };
        let val_lit = internal.val(lit);
        let val_other = internal.val(other);
        if val_lit != 0 && val_lit == val_other {
            crate::LOG!("not merging lits {} and {} assigned to same value", lit, other);
            self.lrat_chain.clear();
            return false;
        }
        debug_assert_ne!(repr_lit, repr_other);
        let (smaller_repr, larger_repr) = if lit.abs() >= 0 && repr_lit.abs() > repr_other.abs() {
            (repr_other, repr_lit)
        } else {
            (repr_lit, repr_other)
        };
        debug_assert_eq!(self.find_representative(smaller_repr), smaller_repr);
        debug_assert_eq!(self.find_representative(larger_repr), larger_repr);
        if lit == -other {
            crate::LOG!("merging clashing {} and {}", lit, other);
            internal.learn_empty_clause();
            self.delete_proof_chain();
            return false;
        }
        if repr_lit == -repr_other {
            crate::LOG!("merging clashing representatives {} and {}", repr_lit, repr_other);
            internal.learn_empty_clause();
            return false;
        }
        if val_lit != 0 {
            debug_assert_ne!(val_lit, val_other);
            if val_other != 0 && val_lit == -val_other {
                crate::LOG!("merging lits {} and {} assigned inconsistently", lit, other);
                internal.learn_empty_clause();
                return false;
            }
            debug_assert_eq!(val_other, 0);
            let unit = if val_lit < 0 { -other } else { other };
            let _ = internal;
            self.learn_congruence_unit(unit);
            self.lrat_chain.clear();
            return false;
        }
        if val_other != 0 {
            debug_assert_eq!(val_lit, 0);
            let unit = if val_other < 0 { -lit } else { lit };
            let _ = internal;
            self.learn_congruence_unit(unit);
            self.lrat_chain.clear();
            return false;
        }
        // Both unassigned: learn the equivalence of the
        // representatives (two binary clauses) and merge them.
        let _ = internal;
        let _ = self.maybe_add_binary_clause(-larger_repr, smaller_repr);
        let _ = self.maybe_add_binary_clause(larger_repr, -smaller_repr);
        self.lrat_chain.clear();
        *self.representative(larger_repr) = smaller_repr;
        *self.representative(-larger_repr) = -smaller_repr;
        self.schedule_literal(larger_repr);
        let internal_ptr = self.internal;
        unsafe { (*internal_ptr).stats.congruent += 1 };
        crate::LOG!("merge {} -> {}", larger_repr, smaller_repr);
        true
    }

    // Merge two literals known to be equivalent, without gates
    // ('merge_literals(int, int, ...)', non-LRAT part).
    pub fn merge_literals(&mut self, lit: i32, other: i32) -> bool {
        let internal_ptr = self.internal;
        debug_assert!(!unsafe { (*internal_ptr).unsat });
        crate::LOG!("merging literals {} and {}", lit, other);
        if self.sim_mode() {
            // Derive the equivalence from the gate currently being
            // evaluated (set by 'evaluate_gate'); without such a
            // gate there is no proof available here.
            return match self.lrat_ctx_gate {
                Some(g) => {
                    let pool = self.gate_pool(g);
                    self.merge_from_pool(lit, other, &pool)
                }
                None => false,
            };
        }
        let repr_lit = self.find_representative_and_compress(lit, false);
        let repr_other = self.find_representative_and_compress(other, false);
        self.find_representative_and_compress(-lit, false);
        self.find_representative_and_compress(-other, false);
        crate::LOG!("merging literals {} [={}] and {} [={}]", lit, repr_lit, other, repr_other);
        if repr_lit == repr_other {
            crate::LOG!("already merged {} and {}", lit, other);
            return false;
        }
        self.really_merge_literals(lit, other, repr_lit, repr_other)
    }

    // Merge the LHS literals of two gates ('merge_literals(Gate *,
    // Gate *, ...)', non-LRAT part).  The special case for
    // degenerated AND gates with a false LHS (created by the
    // ITE-to-AND conversion during eager rewriting) is ported:
    // instead of merging, the non-false LHS is learned as a unit
    // (upstream uses the extra LRAT reasons for this; here the
    // unit is proved from the two gates' defining clauses by
    // simulation, see 'prove_and_learn_unit_from_pool').
    pub fn merge_literals_gates(
        &mut self,
        g_idx: usize,
        h_idx: usize,
        lit: i32,
        other: i32,
    ) -> bool {
        debug_assert!(self.gates[g_idx].lhs == lit || self.gates[g_idx].lhs == -lit);
        debug_assert!(g_idx == h_idx || self.gates[h_idx].lhs == other || self.gates[h_idx].lhs == -other);
        if self.gates[g_idx].degenerated_gate == SPECIAL_DEGENERATED_AND_LHS_FALSE
            || self.gates[h_idx].degenerated_gate == SPECIAL_DEGENERATED_AND_LHS_FALSE
        {
            crate::LOG!("merging special AND case with both side < 0");
            let internal_ptr = self.internal;
            let lhs_g = self.gates[g_idx].lhs;
            let lhs_h = self.gates[h_idx].lhs;
            debug_assert!(
                unsafe { (*internal_ptr).val(lhs_g) } != unsafe { (*internal_ptr).val(lhs_h) }
                    || unsafe { (*internal_ptr).val(lhs_g) } < 0
                    || unsafe { (*internal_ptr).val(lhs_h) } < 0
            );
            let unass = if unsafe { (*internal_ptr).val(lhs_g) } < 0 { lhs_h } else { lhs_g };
            if self.sim_mode() {
                let mut pool = self.gate_pool(g_idx);
                pool.extend(self.gate_pool(h_idx));
                self.prove_and_learn_unit_from_pool(&pool, -unass, &[lhs_g, lhs_h]);
            } else {
                self.lrat_chain.clear();
                self.learn_congruence_unit(-unass);
            }
            return false;
        }
        if self.sim_mode() {
            let mut pool = self.gate_pool(g_idx);
            let pool_h = self.gate_pool(h_idx);
            pool.extend(pool_h);
            return self.merge_from_pool(lit, other, &pool);
        }
        // The C++ code first checks 'val(lit) == val(other)' and
        // representative equality; both are handled in
        // 'merge_literals'/'really_merge_literals'.
        let repr_lit = self.find_representative_and_compress(lit, false);
        let repr_other = self.find_representative_and_compress(other, false);
        if repr_lit == repr_other {
            self.lrat_chain.clear();
            return false;
        }
        self.merge_literals(lit, other)
    }

    // Merge two literals from the two binary clauses '(lit -other)'
    // and '(-lit other)' ('merge_literals_from_clauses', non-LRAT
    // part).
    pub fn merge_literals_from_clauses(
        &mut self,
        lit: i32,
        other: i32,
        c1: *mut Clause,
        c2: *mut Clause,
    ) -> bool {
        let internal_ptr = self.internal;
        debug_assert!(!unsafe { (*internal_ptr).unsat });
        let repr_lit = self.find_representative(lit);
        let repr_other = self.find_representative(other);
        self.find_representative_and_compress_both(lit);
        self.find_representative_and_compress_both(other);
        crate::LOG!("merging literals {} [={}] and {} [={}]", lit, repr_lit, other, repr_other);
        if repr_lit == repr_other {
            crate::LOG!("already merged {} and {}", lit, other);
            return false;
        }
        if self.sim_mode() {
            return self.merge_from_clauses_lrat(lit, other, c1, c2, repr_lit, repr_other);
        }
        if unsafe { (*internal_ptr).val(lit) } != 0 || unsafe { (*internal_ptr).val(other) } != 0 {
            // The C++ code asserts both literals are unassigned
            // here; use the general merge in that case instead.
            return self.merge_literals(lit, other);
        }
        let (smaller_repr, larger_repr) = if repr_lit.abs() > repr_other.abs() {
            (repr_other, repr_lit)
        } else {
            (repr_lit, repr_other)
        };
        debug_assert_eq!(self.find_representative(smaller_repr), smaller_repr);
        debug_assert_eq!(self.find_representative(larger_repr), larger_repr);
        if repr_lit == -repr_other {
            crate::LOG!("merging clashing {} [={}] and {} [={}]", lit, repr_lit, other, repr_other);
            if unsafe { (*internal_ptr).val(repr_lit) } == 0 {
                unsafe { (*internal_ptr).assign_unit(repr_lit) };
            }
            let internal_ptr2 = self.internal;
            unsafe { (*internal_ptr2).learn_empty_clause() };
            return false;
        }
        crate::LOG!("merging {} [={}] and {} [={}]", lit, repr_lit, other, repr_other);
        self.promote_clause(c1);
        self.promote_clause(c2);
        let learn_clause = lit != repr_lit || other != repr_other;
        if learn_clause {
            let _ = self.add_binary_clause(repr_lit, -repr_other);
            let _ = self.add_binary_clause(-repr_lit, repr_other);
        }
        *self.representative(larger_repr) = smaller_repr;
        *self.representative(-larger_repr) = -smaller_repr;
        self.schedule_literal(larger_repr);
        let internal_ptr = self.internal;
        unsafe { (*internal_ptr).stats.congruent += 1 };
        true
    }

    /*--------------------------------------------------------------------*/
    // Finding units and equivalences from binary clauses

    pub fn find_units(&mut self) {
        let internal_ptr = self.internal;
        let internal = unsafe { &mut *internal_ptr };
        if internal.terminated_asynchronously() {
            return;
        }
        let mut units_found = 0usize;
        let max_var = internal.max_var;
        for idx in 1..=max_var {
            // RESTART in the C++ code: after learning a unit for
            // this variable, restart scanning it.
            loop {
                let internal_ptr = self.internal;
                let internal = unsafe { &mut *internal_ptr };
                if internal.unsat {
                    return;
                }
                if !internal.active(idx) {
                    break;
                }
                let mut restart = false;
                for sign in [-1i32, 1i32] {
                    let lit = idx * sign;
                    let ws = internal.watches(lit).clone();
                    let mut learned = false;
                    for w in ws.iter() {
                        if !w.binary() {
                            break;
                        }
                        if unsafe { (*w.clause).garbage() } {
                            continue;
                        }
                        let other = w.blit;
                        if self.marked_val(-other) != 0 {
                            crate::LOG!(w.clause, "binary clauses give unit {}", lit);
                            if self.sim_mode() {
                                // Resolve the two binary clauses
                                // '(lit other)' and '(lit -other)'.
                                let c_other = self.marked_mu1(-other).clause;
                                let chain =
                                    if c_other.is_null() || w.clause.is_null() {
                                        None
                                    } else {
                                        let mut sim = ResSim::start(
                                            unsafe { (*c_other).id },
                                            &unsafe { (*c_other).lits().to_vec() },
                                        );
                                        if sim.resolve(
                                            unsafe { (*w.clause).id },
                                            &unsafe { (*w.clause).lits().to_vec() },
                                        ) && sim.set_eq(&[lit])
                                        {
                                            Some(sim.stored_chain())
                                        } else {
                                            None
                                        }
                                    };
                                match chain {
                                    Some(chain) => {
                                        units_found += 1;
                                        self.lrat_chain = chain;
                                        self.learn_congruence_unit(lit);
                                        let failed =
                                            unsafe { (*self.internal).unsat };
                                        self.unmark_all();
                                        if failed {
                                            return;
                                        }
                                        learned = true;
                                        restart = true;
                                        break;
                                    }
                                    None => continue,
                                }
                            }
                            units_found += 1;
                            self.learn_congruence_unit(lit);
                            let failed = unsafe { (*self.internal).unsat };
                            self.unmark_all();
                            if failed {
                                return;
                            }
                            learned = true;
                            restart = true;
                            break;
                        }
                        if self.marked_val(other) != 0 {
                            continue;
                        }
                        *self.marked(other) = 1;
                        self.set_mu1_reason(other, w.clause);
                        internal.analyzed.push(other);
                    }
                    self.unmark_all();
                    if learned {
                        break;
                    }
                }
                if !restart {
                    break;
                }
            }
        }
        crate::LOG!("found {} units in congruence", units_found);
        let _ = units_found;
    }

    pub fn find_equivalences(&mut self) {
        debug_assert!(!unsafe { (*self.internal).unsat });
        let internal_ptr = self.internal;
        let internal = unsafe { &mut *internal_ptr };
        if internal.terminated_asynchronously() {
            return;
        }
        let max_var = internal.max_var;
        for idx in 1..=max_var {
            loop {
                let internal_ptr = self.internal;
                let internal = unsafe { &mut *internal_ptr };
                if internal.unsat {
                    return;
                }
                if !internal.active(idx) {
                    break;
                }
                let lit = idx;
                debug_assert!(internal.analyzed.is_empty());
                let ws = internal.watches(lit).clone();
                for w in ws.iter() {
                    if !w.binary() {
                        break;
                    }
                    if unsafe { (*w.clause).garbage() } {
                        continue;
                    }
                    let other = w.blit;
                    debug_assert_eq!(w.size, 2);
                    if internal.vlit(lit) > internal.vlit(other) {
                        continue;
                    }
                    if self.marked_val(other) != 0 {
                        continue;
                    }
                    internal.analyzed.push(other);
                    *self.marked(other) = 1;
                    self.set_mu1_reason(other, w.clause);
                }
                if internal.analyzed.is_empty() {
                    // Next variable (the C++ 'continue' targets the
                    // outer variable loop, not this restart loop).
                    break;
                }
                let mut merged_restart = false;
                let ws2 = internal.watches(-lit).clone();
                for w in ws2.iter() {
                    if !w.binary() {
                        break;
                    }
                    if unsafe { (*w.clause).garbage() } {
                        continue;
                    }
                    let other = w.blit;
                    if internal.vlit(-lit) > internal.vlit(other) {
                        continue;
                    }
                    debug_assert_ne!(-lit, other);
                    if self.marked_val(-other) != 0 {
                        let lit_repr = self.find_representative(lit);
                        let other_repr = self.find_representative(other);
                        if lit_repr != other_repr {
                            crate::LOG!(w.clause, "merging equivalence {} = {}", lit, other);
                            let c1 = self.marked_mu1(-other).clause;
                            let c2 = w.clause;
                            self.promote_clause(c1);
                            self.promote_clause(c2);
                            self.merge_literals_from_clauses(lit, other, c1, c2);
                            self.unmark_all();
                            if unsafe { (*self.internal).unsat } {
                                return;
                            }
                            merged_restart = true;
                            break;
                        }
                    }
                }
                self.unmark_all();
                if !merged_restart {
                    break;
                }
                // else: RESTART this variable (goto in the C++ code)
            }
        }
        debug_assert!(unsafe { (*self.internal).analyzed.is_empty() });
        self.mu1_ids.clear();
        self.mu1_ids.shrink_to_fit();
        crate::LOG!("found {} equivalences in congruence", self.schedule.len());
    }
}

impl Closure {
    /*--------------------------------------------------------------------*/
    // Gate evaluation: the semantic evaluator retained as a
    // fallback API (see the file header).  The propagation loop
    // no longer drives it: 'propagate_unit'/'propagate_equivalence'
    // below use the eager in-place rewriting/simplification
    // ('eager_simplify_gate'/'eager_rewrite_*_gate' in the
    // gate-rewriting section).  Here gates keep their extracted
    // form and are evaluated under the lazy representatives;
    // derivations are exactly the semantic consequences of the
    // gate definitions under the current root-level assignments.

    pub fn skip_and_gate(&mut self, gate_idx: usize) -> bool {
        if self.gates[gate_idx].garbage {
            return true;
        }
        let lhs = self.gates[gate_idx].lhs;
        let internal_ptr = self.internal;
        if unsafe { (*internal_ptr).val(lhs) } > 0 {
            self.mark_garbage_gate(gate_idx);
            return true;
        }
        debug_assert!(self.gates[gate_idx].arity() > 1);
        false
    }

    pub fn skip_xor_gate(&mut self, gate_idx: usize) -> bool {
        if self.gates[gate_idx].garbage {
            return true;
        }
        debug_assert!(self.gates[gate_idx].arity() > 1);
        false
    }

    // Normalized AND right-hand side for grouping/dummy checks:
    // true literals removed, duplicates removed, sorted by 'vlit'.
    // 'None' if a literal is falsified, the rhs clashes, contains
    // the negated LHS, or becomes empty.
    fn normalized_and_lits(&mut self, lhs: i32, rhs_lits: &[i32]) -> Option<Vec<i32>> {
        let internal_ptr = self.internal;
        let internal = unsafe { &*internal_ptr };
        let mut kept: Vec<i32> = Vec::new();
        for lit in rhs_lits.iter() {
            let v = internal.val(*lit);
            if v < 0 {
                return None;
            }
            if v > 0 {
                continue;
            }
            if kept.contains(&-*lit) {
                return None;
            }
            if !kept.contains(lit) {
                kept.push(*lit);
            }
        }
        if kept.contains(&-lhs) || kept.is_empty() {
            return None;
        }
        self.sort_literals_by_var(&mut kept);
        Some(kept)
    }

    // Normalize an XOR gate to '(effective_lhs, positive vars)'
    // with 'effective_lhs == xor(vars)': negative rhs literals flip
    // the effective LHS, true rhs variables flip it and drop out,
    // falsified ones drop out, and duplicate variables cancel.
    fn normalize_xor_lits(&mut self, lhs: i32, rhs_lits: &[i32]) -> (i32, Vec<i32>) {
        let internal_ptr = self.internal;
        let internal = unsafe { &*internal_ptr };
        let mut eff = lhs;
        let mut vars: Vec<i32> = Vec::new();
        for lit in rhs_lits.iter() {
            if *lit < 0 {
                eff = -eff;
            }
            let v = lit.abs();
            match internal.val(v) {
                0 => vars.push(v),
                1 => {
                    eff = -eff;
                }
                _ => {}
            }
            // val() returns 1/-1/0 as i8; the match above on i32
            // conversion is handled by the wildcard for falsified.
            let _ = v;
        }
        vars.sort_unstable();
        let mut kept: Vec<i32> = Vec::new();
        let mut i = 0usize;
        while i < vars.len() {
            let mut j = i;
            while j < vars.len() && vars[j] == vars[i] {
                j += 1;
            }
            if (j - i) % 2 == 1 {
                kept.push(vars[i]);
            }
            i = j;
        }
        (eff, kept)
    }

    fn evaluate_and_gate(&mut self, lhs: i32, rhs_lits: &[i32]) -> bool {
        let internal_ptr = self.internal;
        let internal = unsafe { &*internal_ptr };
        // A falsified input forces the LHS to false.
        for lit in rhs_lits.iter() {
            if internal.val(*lit) < 0 {
                return self.learn_unit_if_new(-lhs);
            }
        }
        let mut kept: Vec<i32> = Vec::new();
        for lit in rhs_lits.iter() {
            let v = internal.val(*lit);
            if v > 0 {
                continue;
            }
            if kept.contains(&-*lit) {
                // Clashing inputs: the AND is false.
                return self.learn_unit_if_new(-lhs);
            }
            if !kept.contains(lit) {
                kept.push(*lit);
            }
        }
        if kept.contains(&-lhs) {
            // Degenerated gate 'lhs = -lhs & ...': the C++ code
            // tracks this with special-gate flags; skip here.
            return false;
        }
        if kept.is_empty() {
            return self.learn_unit_if_new(lhs);
        }
        if kept.len() == 1 {
            let internal_ptr = self.internal;
            unsafe { (*internal_ptr).stats.congruence_unary_and += 1 };
            return self.merge_literals(lhs, kept[0]);
        }
        false
    }

    fn evaluate_xor_gate(&mut self, lhs: i32, rhs_lits: &[i32]) -> bool {
        let (eff, vars) = self.normalize_xor_lits(lhs, rhs_lits);
        if vars.contains(&eff.abs()) {
            if vars.len() == 1 && eff < 0 {
                // '-x = x' is unsatisfiable.
                if self.sim_mode() {
                    let gate_idx = match self.lrat_ctx_gate {
                        Some(g) => g,
                        None => return false,
                    };
                    let mut pool = self.gate_pool(gate_idx);
                    self.augment_pool(&mut pool, &[eff]);
                    return match self.prove_from_pool(&pool, &[], 6) {
                        Some(chain) => {
                            self.record_lrat(&[], &chain);
                            let internal_ptr = self.internal;
                            let internal = unsafe { &mut *internal_ptr };
                            internal.lrat_chain = chain;
                            if !internal.unsat {
                                internal.learn_empty_clause();
                            }
                            true
                        }
                        None => false,
                    };
                }
                let internal_ptr = self.internal;
                let internal = unsafe { &mut *internal_ptr };
                if !internal.unsat {
                    internal.learn_empty_clause();
                }
                return true;
            }
            // The LHS variable also occurs on the rhs: the C++
            // code handles this through gate rewriting; skip here
            // (incomplete, sound).
            return false;
        }
        if vars.is_empty() {
            return self.learn_unit_if_new(-eff);
        }
        if vars.len() == 1 {
            let internal_ptr = self.internal;
            unsafe { (*internal_ptr).stats.congruence_unary += 1 };
            return self.merge_literals(eff, vars[0]);
        }
        false
    }

    fn evaluate_ite_gate(&mut self, lhs: i32, rhs_lits: &[i32]) -> bool {
        debug_assert_eq!(rhs_lits.len(), 3);
        let (cond, then_lit, else_lit) = (rhs_lits[0], rhs_lits[1], rhs_lits[2]);
        if then_lit == else_lit {
            let internal_ptr = self.internal;
            unsafe { (*internal_ptr).stats.congruence_unary_ite += 1 };
            return self.merge_literals(lhs, then_lit);
        }
        if then_lit == -else_lit {
            // 'lhs = cond ? t : -t' is the XOR gate '-lhs = cond ^ t'.
            return self.evaluate_xor_gate(-lhs, &[cond, then_lit]);
        }
        let internal_ptr = self.internal;
        let internal = unsafe { &*internal_ptr };
        let vc = internal.val(cond);
        if vc > 0 {
            return self.merge_literals(lhs, then_lit);
        }
        if vc < 0 {
            return self.merge_literals(lhs, else_lit);
        }
        let vt = internal.val(then_lit);
        let ve = internal.val(else_lit);
        if vt != 0 && ve != 0 {
            if vt > 0 && ve > 0 {
                return self.learn_unit_if_new(lhs);
            }
            if vt < 0 && ve < 0 {
                return self.learn_unit_if_new(-lhs);
            }
            if vt > 0 {
                // then=true, else=false: 'lhs = cond'
                return self.merge_literals(lhs, cond);
            }
            // then=false, else=true: 'lhs = -cond'
            return self.merge_literals(lhs, -cond);
        }
        false
    }

    // Evaluate one gate under the current representatives and
    // assignments.  Returns true if a unit was learned or literals
    // were merged (detected via the 'units'/'congruent' counters so
    // that merges which only learn a unit also count).
    pub fn evaluate_gate(&mut self, gate_idx: usize) -> bool {
        if self.gates[gate_idx].garbage {
            return false;
        }
        let (lhs, tag, rhs_stored) = {
            let g = &self.gates[gate_idx];
            (g.lhs, g.tag, g.rhs.clone())
        };
        let mapped_lhs = self.map_rep(lhs);
        let mut mapped_rhs: Vec<i32> = Vec::with_capacity(rhs_stored.len());
        for lit in rhs_stored.iter() {
            mapped_rhs.push(self.map_rep(*lit));
        }
        let counters_before = {
            let internal_ptr = self.internal;
            let internal = unsafe { &*internal_ptr };
            internal.stats.congruence_units + internal.stats.congruent
        };
        let saved_ctx = self.lrat_ctx_gate;
        if self.sim_mode() {
            self.lrat_ctx_gate = Some(gate_idx);
        }
        let changed_by_kind = match tag {
            CongruenceGateType::AndGate => {
                if self.skip_and_gate(gate_idx) {
                    false
                } else {
                    self.evaluate_and_gate(mapped_lhs, &mapped_rhs)
                }
            }
            CongruenceGateType::XorGate => {
                if self.skip_xor_gate(gate_idx) {
                    false
                } else {
                    self.evaluate_xor_gate(mapped_lhs, &mapped_rhs)
                }
            }
            CongruenceGateType::IteGate => self.evaluate_ite_gate(mapped_lhs, &mapped_rhs),
        };
        self.lrat_ctx_gate = saved_ctx;
        let counters_after = {
            let internal_ptr = self.internal;
            let internal = unsafe { &*internal_ptr };
            internal.stats.congruence_units + internal.stats.congruent
        };
        if mapped_rhs != rhs_stored || mapped_lhs != lhs {
            let internal_ptr = self.internal;
            let internal = unsafe { &mut *internal_ptr };
            internal.stats.congruence_simplified += 1;
            match tag {
                CongruenceGateType::AndGate => {
                    internal.stats.congruence_rw_ands += 1;
                    internal.stats.congruence_simp_ands += 1;
                }
                CongruenceGateType::XorGate => {
                    internal.stats.congruence_rw_xors += 1;
                    internal.stats.congruence_simp_xors += 1;
                }
                CongruenceGateType::IteGate => {
                    internal.stats.congruence_rw_ites += 1;
                    internal.stats.congruence_simp_ites += 1;
                }
            }
        }
        changed_by_kind || counters_after != counters_before
    }

    // 'simplify_gate' in the C++ code: dispatch by gate type to
    // the eager in-place simplification ('eager_simplify_gate'
    // and friends, in the gate-rewriting section below).  The
    // semantic evaluator ('evaluate_gate') is retained above as
    // a fallback API and is no longer used here.
    pub fn simplify_gate(&mut self, gate_idx: usize) -> bool {
        self.eager_simplify_gate(gate_idx)
    }

    pub fn simplify_and_gate(&mut self, gate_idx: usize) {
        self.eager_simplify_and_gate(gate_idx);
    }

    pub fn simplify_xor_gate(&mut self, gate_idx: usize) {
        self.eager_simplify_xor_gate(gate_idx);
    }

    pub fn simplify_ite_gate(&mut self, gate_idx: usize) {
        self.eager_simplify_ite_gate(gate_idx);
    }

    // Merge gates whose normalized right-hand sides coincide
    // ('update_and_gate'/'update_xor_gate' duplicate detection in
    // the C++ code, applied here after representative mapping).
    pub fn merge_duplicate_gates(&mut self) -> bool {
        let mut changed = false;
        // Sort-based grouping instead of a fresh hash map with a
        // cloned rhs per round: build one entry per eligible gate
        // (tag, normalized key rhs, normalized key lhs, gate index;
        // the stored rhs is read by index, never cloned), sort by
        // (tag, key rhs lexicographic, gate index), then merge
        // each subsequent gate of a group against the group's
        // first gate, as the former 'seen' map did.  Keys are
        // snapshotted in this build pass; garbage and unsat are
        // re-checked in the merge pass (a gate may have become
        // garbage through an earlier merge of this call).
        let mut entries: Vec<(i32, Vec<i32>, i32, usize)> = Vec::new();
        let ngates = self.gates.len();
        for gate_idx in 0..ngates {
            if unsafe { (*self.internal).unsat } {
                break;
            }
            if self.gates[gate_idx].garbage {
                continue;
            }
            let (lhs, tag) = {
                let g = &self.gates[gate_idx];
                (g.lhs, g.tag)
            };
            let mapped_lhs = self.map_rep(lhs);
            let rhs_len = self.gates[gate_idx].rhs.len();
            let mut mapped_rhs: Vec<i32> = Vec::with_capacity(rhs_len);
            for i in 0..rhs_len {
                let lit = self.gates[gate_idx].rhs[i];
                mapped_rhs.push(self.map_rep(lit));
            }
            let (key_lhs, key_rhs): (i32, Vec<i32>) = match tag {
                CongruenceGateType::AndGate => {
                    match self.normalized_and_lits(mapped_lhs, &mapped_rhs) {
                        Some(kept) => (mapped_lhs, kept),
                        None => continue,
                    }
                }
                CongruenceGateType::XorGate => {
                    let (eff, vars) = self.normalize_xor_lits(mapped_lhs, &mapped_rhs);
                    if vars.is_empty() || vars.contains(&eff.abs()) {
                        continue;
                    }
                    (eff, vars)
                }
                CongruenceGateType::IteGate => {
                    if mapped_rhs.len() != 3 {
                        continue;
                    }
                    (mapped_lhs, mapped_rhs)
                }
            };
            entries.push((tag as i32, key_rhs, key_lhs, gate_idx));
        }
        entries.sort_by(|a, b| {
            a.0.cmp(&b.0)
                .then_with(|| a.1.cmp(&b.1))
                .then_with(|| a.3.cmp(&b.3))
        });
        let mut i = 0usize;
        while i < entries.len() {
            let mut j = i + 1;
            while j < entries.len() && entries[j].0 == entries[i].0 && entries[j].1 == entries[i].1
            {
                j += 1;
            }
            let (existing_lhs, existing_idx) = (entries[i].2, entries[i].3);
            for k in (i + 1)..j {
                if unsafe { (*self.internal).unsat } {
                    break;
                }
                let (key_lhs, gate_idx) = (entries[k].2, entries[k].3);
                if self.gates[gate_idx].garbage {
                    continue;
                }
                if existing_lhs != key_lhs {
                    let merged = if self.sim_mode() {
                        let mut pool = self.gate_pool(gate_idx);
                        let pool_h = self.gate_pool(existing_idx);
                        pool.extend(pool_h);
                        self.merge_from_pool(key_lhs, existing_lhs, &pool)
                    } else {
                        self.merge_literals(key_lhs, existing_lhs)
                    };
                    if merged {
                        changed = true;
                    }
                }
            }
            if unsafe { (*self.internal).unsat } {
                break;
            }
            i = j;
        }
        changed
    }

    // One evaluation pass over all gates plus duplicate merging.
    pub fn evaluate_gates_once(&mut self) -> bool {
        let mut changed = false;
        let ngates = self.gates.len();
        for gate_idx in 0..ngates {
            if unsafe { (*self.internal).unsat } {
                break;
            }
            if self.evaluate_gate(gate_idx) {
                changed = true;
            }
        }
        if !unsafe { (*self.internal).unsat } && self.merge_duplicate_gates() {
            changed = true;
        }
        changed
    }

    /*--------------------------------------------------------------------*/
    // Propagation of units and equivalences

    pub fn propagate_unit(&mut self, lit: i32) -> bool {
        crate::LOG!("propagation of congruence unit {}", lit);
        if unsafe { (*self.internal).lrat } {
            let idx = lit.unsigned_abs() as usize;
            if idx < self.lazy_propagated_idx.len() {
                self.lazy_propagated_idx[idx] = 1;
            }
        }
        // 'simplify_gates(lit) && simplify_gates(-lit)' with the
        // eager in-place simplification ('eager_simplify_gate').
        self.simplify_gates_eager(lit) && self.simplify_gates_eager(-lit)
    }

    pub fn propagate_units(&mut self) -> bool {
        loop {
            let internal_ptr = self.internal;
            let internal = unsafe { &mut *internal_ptr };
            if self.units >= internal.trail.len() {
                return true;
            }
            let lit = internal.trail[self.units];
            self.units += 1;
            crate::LOG!("propagating {} over gates", lit);
            let _ = internal;
            if !self.propagate_unit(lit) {
                return false;
            }
        }
    }

    // Propagate one scheduled equivalence ('propagate_equivalence'
    // in the C++ code): import it from the lazy to the eager
    // representatives and rewrite all gates containing 'lit' or
    // '-lit' in place ('rewrite_gates' with the eager rewrite).
    pub fn propagate_equivalence(&mut self, lit: i32) -> bool {
        if unsafe { (*self.internal).val(lit) } != 0 {
            return true;
        }
        crate::LOG!("propagating literal {}", lit);
        self.import_lazy_and_find_eager_representative_and_compress_both(lit);
        let repr = self.find_eager_representative_and_compress(lit);
        let id1 = self.find_eager_representative_lrat(lit);
        let id2 = self.find_eager_representative_lrat(-lit);
        debug_assert!(self.lrat_chain.is_empty());
        self.rewrite_gates(repr, lit, id1, id2) && self.rewrite_gates(-repr, -lit, id2, id1)
    }

    // A binary clause 'a v b' can be seen as the gate
    // 'false = -a & -b' ('propagate_binary_clauses_in_and_gates').
    // With eager in-place rewriting the gate is found in the hash
    // table under the eagerly rewritten rhs literals, as upstream;
    // the unit is proved from the gate's and the binary clause's
    // defining clauses by simulation in proof modes (upstream
    // rewrites both clauses and pushes their ids on the chain).
    pub fn propagate_binary_clauses_in_and_gates(&mut self) -> bool {
        {
            let internal_ptr = self.internal;
            let internal = unsafe { &*internal_ptr };
            if internal.opts.congruenceanddummy == 0 || internal.opts.congruenceand == 0 {
                return false;
            }
        }
        debug_assert!(unsafe { (*self.internal).opts.congruenceanddummy != 0 });
        let mut found_new_unit = false;
        let clauses = {
            let internal_ptr = self.internal;
            unsafe { (*internal_ptr).clauses.clone() }
        };
        for &c in clauses.iter() {
            if unsafe { (*self.internal).unsat } {
                break;
            }
            let (garbage, size) = unsafe { ((*c).garbage(), (*c).size) };
            if garbage || size != 2 {
                continue;
            }
            let lits = unsafe { (*c).lits().to_vec() };
            if lits.len() < 2 {
                continue;
            }
            let mut rhs_pair = [
                self.find_eager_representative(-lits[0]),
                self.find_eager_representative(-lits[1]),
            ];
            // Clause is satisfied after eager rewriting: skip.
            let satisfied = {
                let internal_ptr = self.internal;
                let internal = unsafe { &*internal_ptr };
                internal.val(-rhs_pair[0]) > 0 || internal.val(-rhs_pair[1]) > 0
            };
            if satisfied {
                continue;
            }
            if rhs_pair[0] == -rhs_pair[1] {
                continue; // tautological after rewriting
            }
            self.sort_literals_by_var(&mut rhs_pair);
            let h = match self.find_and_lits(&rhs_pair, None) {
                Some(h) => h,
                None => continue,
            };
            let h_lhs = self.gates[h].lhs;
            if unsafe { (*self.internal).val(h_lhs) } < 0 {
                continue;
            }
            crate::LOG!(c, "binary clause as dummy AND gate forces {}", -h_lhs);
            let learned = if self.sim_mode() {
                let mut pool = self.gate_pool(h);
                pool.push((unsafe { (*c).id }, unsafe { (*c).lits().to_vec() }));
                self.prove_and_learn_unit_from_pool(
                    &pool,
                    -h_lhs,
                    &[h_lhs, rhs_pair[0], rhs_pair[1]],
                )
            } else {
                self.lrat_chain.clear();
                self.learn_congruence_unit(-h_lhs)
            };
            if learned || unsafe { (*self.internal).unsat } {
                let internal_ptr = self.internal;
                unsafe { (*internal_ptr).stats.congruence_dummy_ands += 1 };
                found_new_unit = true;
            }
        }
        found_new_unit
    }

    // Fixpoint propagation of the scheduled equivalences and the
    // units appearing during rewriting
    // ('propagate_units_and_equivalences' in the C++ code): units
    // are propagated by eager simplification, scheduled
    // equivalences are imported into the eager representatives
    // and rewritten over the gates one by one, and binary clauses
    // seen as dummy AND gates are propagated in between.  (The
    // semantic evaluator's full sweep over all gates is retained
    // below as 'evaluate_gates_once' for completeness but is no
    // longer driven from here: upstream reaches the same fixpoint
    // by rewriting/simplifying exactly the gates containing a
    // propagated literal.)
    pub fn propagate_units_and_equivalences(&mut self) -> usize {
        if unsafe { (*self.internal).terminated_asynchronously() } {
            return 0;
        }
        crate::LOG!("propagating {} units/equivalences in congruence", self.schedule.len());
        let mut propagated = 0usize;
        loop {
            while self.propagate_units() && !self.schedule.is_empty() {
                if unsafe { (*self.internal).terminated_asynchronously() } {
                    return 0;
                }
                debug_assert!(!unsafe { (*self.internal).unsat });
                debug_assert!(self.lrat_chain.is_empty());
                propagated += 1;
                let lit = self.schedule.pop_front().unwrap();
                let idx = lit.unsigned_abs() as usize;
                if idx < self.scheduled.len() {
                    self.scheduled[idx] = false;
                }
                if !self.propagate_equivalence(lit) {
                    break;
                }
            }
            if unsafe { (*self.internal).unsat } {
                break;
            }
            let found_new_unit = self.propagate_binary_clauses_in_and_gates();
            if !found_new_unit {
                break;
            }
        }
        debug_assert!(unsafe { (*self.internal).unsat } || self.schedule.is_empty());
        debug_assert!(unsafe { (*self.internal).unsat } || self.lrat_chain.is_empty());
        crate::LOG!("propagated {} congruence equivalences", propagated);
        propagated
    }

}


impl Closure {
    /*--------------------------------------------------------------------*/
    // Gate rewriting ('rewrite_*'/'update_*' in the C++ code):
    // eager in-place rewriting/simplification of gates.
    //
    // Gates are rewritten in place under the eager representatives
    // (imported one scheduled equivalence at a time by
    // 'propagate_equivalence'), simplified under root-level
    // assignments, converted ITE -> AND/XOR where the rewriting
    // or simplification requires it, and re-indexed in the gate
    // table / occurrence lists after every mutation, exactly as
    // upstream ('rewrite_and_gate'/'rewrite_xor_gate'/
    // 'rewrite_ite_gate', 'simplify_*_gate', 'update_*_gate').
    //
    // The LRAT/DRAT chain production of the C++ code (which
    // rewrites the gates' reason clauses in place and builds
    // chains from them) is replaced by the simulation-verified
    // derivations of this port: the named producers below prove
    // the exact target binaries/units upstream's chains derive,
    // from the gates' defining clauses plus representative hops
    // and root units, verify the chains by re-simulation, and
    // the merges/units are then materialised through
    // 'merge_from_chains'/'really_merge_with_tmps' (with
    // 'merge_from_pool' as fallback where a producer's chain
    // cannot be verified).  Reason clauses are kept in their
    // original form except for the LRAT 'force_rewrite' cleaning
    // in 'eager_rewrite_and_gate' and the XOR shrinking
    // replacement in 'add_xor_shrinking_proof_chain'.  The
    // semantic evaluator above ('evaluate_gate' and friends) is
    // retained as a fallback API but is no longer driven from
    // the propagation loop.

    pub fn rewriting_lhs(&mut self, gate_idx: usize, dst: i32) -> bool {
        if self.gates[gate_idx].garbage {
            return false;
        }
        if dst != self.gates[gate_idx].lhs && dst != -self.gates[gate_idx].lhs {
            return false;
        }
        self.mark_garbage_gate(gate_idx);
        true
    }

    pub fn skip_ite_gate(&mut self, gate_idx: usize) -> bool {
        self.gates[gate_idx].garbage
    }

    // 'shrink_and_gate' in the C++ code: reduce a falsified AND
    // gate to arity one ('rhs = [falsifies]') or a clashing one
    // to arity two ('rhs = [clashing, -clashing]').
    pub fn shrink_and_gate(&mut self, gate_idx: usize, falsifies: i32, clashing: i32) {
        if falsifies != 0 {
            self.gates[gate_idx].rhs = vec![falsifies];
        } else if clashing != 0 {
            self.gates[gate_idx].rhs = vec![clashing, -clashing];
        }
    }

    // Prove a unit chain (stored in 'self.lrat_chain') from a
    // subset of a gate's reason clauses (private helper for the
    // ITE producers and conversions below).
    pub fn prove_unit_chain_from_subset(
        &mut self,
        gate_idx: usize,
        indices: &[usize],
        unit: i32,
    ) {
        self.lrat_chain.clear();
        if !self.sim_mode() {
            return;
        }
        let mut pool: Vec<(i64, Vec<i32>)> = Vec::new();
        for &idx in indices.iter() {
            if let Some(pair) = self.gates[gate_idx].pos_lhs_ids.get(idx) {
                if !pair.clause.is_null() {
                    pool.push((
                        unsafe { (*pair.clause).id },
                        unsafe { (*pair.clause).lits().to_vec() },
                    ));
                }
            }
        }
        if pool.is_empty() {
            return;
        }
        let lhs = self.gates[gate_idx].lhs;
        let mut rhs = self.gates[gate_idx].rhs.clone();
        rhs.push(lhs);
        rhs.push(unit);
        self.augment_pool_all(&mut pool, &rhs);
        if let Some(chain) = self.prove_unit_from_pool(&pool, unit) {
            if self.verify_stored_chain(&[unit], &chain) {
                self.lrat_chain = chain;
            }
        }
    }

    // Learn 'unit' using the chain a producer just built into
    // 'self.lrat_chain' if it verifies; otherwise fall back to
    // proving the unit from the gate's whole defining-clause pool
    // by simulation (never learning it without a verified
    // derivation in proof modes).
    pub fn learn_unit_with_chain_fallback(
        &mut self,
        gate_idx: usize,
        unit: i32,
        extra: &[i32],
    ) -> bool {
        let internal_ptr = self.internal;
        if unsafe { (*internal_ptr).val(unit) } > 0 {
            self.lrat_chain.clear();
            return true;
        }
        if !self.sim_mode() {
            self.lrat_chain.clear();
            return self.learn_congruence_unit(unit);
        }
        if !self.lrat_chain.is_empty() {
            let chain = self.lrat_chain.clone();
            if self.verify_stored_chain(&[unit], &chain) {
                return self.learn_congruence_unit(unit);
            }
        }
        self.lrat_chain.clear();
        let pool = self.gate_pool(gate_idx);
        self.prove_and_learn_unit_from_pool(&pool, unit, extra)
    }

    // Rewrite (and drop tautological) reason clauses of a gate in
    // place ('rewrite_clauses_and_clean' on 'pos_lhs_ids' and on
    // 'neg_lhs_id'); used for the LRAT 'force_rewrite' case in
    // 'eager_rewrite_and_gate'.
    pub fn rewrite_gate_reasons_clean(&mut self, gate_idx: usize, except_lhs: i32) {
        let mut pos = std::mem::take(&mut self.gates[gate_idx].pos_lhs_ids);
        self.rewrite_clauses_and_clean(&mut pos, except_lhs);
        self.gates[gate_idx].pos_lhs_ids = pos;
        let mut neg = std::mem::take(&mut self.gates[gate_idx].neg_lhs_id);
        self.rewrite_clauses_and_clean_optional(&mut neg, except_lhs);
        self.gates[gate_idx].neg_lhs_id = neg;
    }

    // 'update_and_gate' in the C++ code (gate already removed
    // from the table by the caller): falsified/clashing gates
    // learn '-lhs', arity-one gates learn '-rhs[0]' if the LHS is
    // false and merge LHS with the remaining input otherwise,
    // and larger gates are merged with an existing gate over the
    // same rhs or re-indexed.
    pub fn update_and_gate(
        &mut self,
        gate_idx: usize,
        src: i32,
        dst: i32,
        id1: i64,
        id2: i64,
        falsifies: i32,
        clashing: i32,
    ) {
        debug_assert!(self.lrat_chain.is_empty());
        let internal_ptr = self.internal;
        let mut garbage = true;
        let lhs = self.gates[gate_idx].lhs;
        let arity = self.gates[gate_idx].arity();
        let rhs0 = if arity >= 1 { self.gates[gate_idx].rhs[0] } else { 0 };
        if arity == 1 {
            let v_lhs = unsafe { (*internal_ptr).val(lhs) };
            let v_rhs = unsafe { (*internal_ptr).val(rhs0) };
            if v_lhs != 0 && v_lhs == v_rhs {
                self.mark_garbage_gate(gate_idx);
                return;
            }
        }
        if falsifies != 0 || clashing != 0 {
            let mut unit = -lhs;
            if unit == src {
                unit = dst;
            } else if unit == -src {
                unit = -dst;
            }
            self.learn_congruence_unit_falsifies_lrat_chain(
                gate_idx, src, dst, clashing, falsifies, unit,
            );
            self.learn_unit_with_chain_fallback(gate_idx, unit, &[lhs, src, dst]);
            if self.lrat_mode() {
                self.lrat_chain.clear();
            }
        } else if arity == 1 {
            let v = unsafe { (*internal_ptr).val(lhs) };
            if v > 0 {
                // Upstream asserts 'v <= 0' here (a true LHS is
                // handled by 'skip_and_gate' and by propagation
                // over the defining clauses); drop the gate.
                debug_assert!(false, "update_and_gate with true LHS");
                self.mark_garbage_gate(gate_idx);
                return;
            }
            if v < 0 {
                self.learn_congruence_unit_when_lhs_set(gate_idx, src, id1, id2, rhs0);
                self.learn_unit_with_chain_fallback(gate_idx, -rhs0, &[lhs, rhs0]);
                if self.lrat_mode() {
                    self.lrat_chain.clear();
                }
            } else {
                let mut extra_lit: Vec<i64> = Vec::new();
                let mut extra_ulit: Vec<i64> = Vec::new();
                if self.sim_mode() {
                    self.update_and_gate_unit_build_lrat_chain(
                        gate_idx,
                        src,
                        id1,
                        id2,
                        rhs0,
                        &mut extra_lit,
                        &mut extra_ulit,
                    );
                }
                let merged = self.merge_from_chains(lhs, rhs0, &extra_lit, &extra_ulit)
                    || {
                        let pool = self.gate_pool(gate_idx);
                        if self.sim_mode() {
                            self.merge_from_pool(lhs, rhs0, &pool)
                        } else {
                            self.merge_literals(lhs, rhs0)
                        }
                    };
                if merged {
                    let internal = unsafe { &mut *internal_ptr };
                    internal.stats.congruence_unary += 1;
                    internal.stats.congruence_unary_and += 1;
                }
            }
        } else {
            debug_assert!(arity > 1);
            self.sort_literals_by_var_gate(gate_idx);
            let rhs_now = self.gates[gate_idx].rhs.clone();
            match self.find_and_lits(&rhs_now, Some(gate_idx)) {
                Some(h) => {
                    let h_lhs = self.gates[h].lhs;
                    let mut extra_lit: Vec<i64> = Vec::new();
                    let mut extra_ulit: Vec<i64> = Vec::new();
                    if self.sim_mode() {
                        self.produce_lrat_for_and_merge(
                            gate_idx,
                            h,
                            &mut extra_lit,
                            &mut extra_ulit,
                            true,
                        );
                    }
                    let merged = self.merge_from_chains(lhs, h_lhs, &extra_lit, &extra_ulit)
                        || self.merge_literals_gates(gate_idx, h, lhs, h_lhs);
                    if merged {
                        let internal = unsafe { &mut *internal_ptr };
                        internal.stats.congruence_ands += 1;
                    }
                }
                None => {
                    debug_assert!(!self.gates[gate_idx].indexed);
                    self.index_gate(gate_idx);
                    garbage = false;
                    if self.lrat_mode() {
                        self.lrat_chain.clear();
                    }
                }
            }
        }
        if garbage && !unsafe { (*internal_ptr).unsat } {
            self.mark_garbage_gate(gate_idx);
        }
    }

    // 'update_xor_gate' in the C++ code (gate already removed
    // from the table by the caller): arity zero learns '-lhs',
    // arity one learns the remaining input or its negation if
    // the LHS is assigned and merges otherwise, larger gates are
    // merged with an existing XOR gate over the same rhs or
    // re-indexed.
    pub fn update_xor_gate(&mut self, gate_idx: usize) {
        debug_assert!(!unsafe { (*self.internal).unsat });
        let internal_ptr = self.internal;
        let mut garbage = true;
        let lhs = self.gates[gate_idx].lhs;
        let arity = self.gates[gate_idx].arity();
        if arity == 0 {
            if self.lrat_mode() {
                let source = self.gates[gate_idx].pos_lhs_ids.clone();
                self.simplify_unit_xor_lrat_clauses(&source, lhs);
                self.clause.clear();
            }
            self.learn_unit_with_chain_fallback(gate_idx, -lhs, &[lhs]);
        } else if arity == 1 {
            let rhs0 = self.gates[gate_idx].rhs[0];
            let v = unsafe { (*internal_ptr).val(lhs) };
            if v > 0 {
                let pool = self.gate_pool(gate_idx);
                self.prove_and_learn_unit_from_pool(&pool, rhs0, &[lhs, rhs0]);
            } else if v < 0 {
                let pool = self.gate_pool(gate_idx);
                self.prove_and_learn_unit_from_pool(&pool, -rhs0, &[lhs, rhs0]);
            } else {
                if self.lrat_mode() {
                    let source = self.gates[gate_idx].pos_lhs_ids.clone();
                    let mut first: Vec<LitClausePair> = Vec::new();
                    self.simplify_and_sort_xor_lrat_clauses(&source, &mut first, lhs, 0, false);
                    self.gates[gate_idx].pos_lhs_ids = first;
                }
                let merged = {
                    let pool = self.gate_pool(gate_idx);
                    if self.sim_mode() {
                        self.merge_from_pool(lhs, rhs0, &pool)
                    } else {
                        self.merge_literals(lhs, rhs0)
                    }
                };
                if merged {
                    let internal = unsafe { &mut *internal_ptr };
                    internal.stats.congruence_unary += 1;
                    // Upstream increments 'congruence_unary_and'
                    // here as well (see 'update_xor_gate').
                    internal.stats.congruence_unary_and += 1;
                }
            }
        } else {
            debug_assert!(arity > 1);
            match self.find_xor_gate(gate_idx, Some(gate_idx)) {
                Some(h) => {
                    let h_lhs = self.gates[h].lhs;
                    let h_pos = self.gates[h].pos_lhs_ids.clone();
                    let mut imp: Vec<i64> = Vec::new();
                    let mut back: Vec<i64> = Vec::new();
                    if self.sim_mode() {
                        self.produce_lrat_chain_for_xor_merge(
                            gate_idx, lhs, &h_pos, h_lhs, &mut imp, &mut back,
                        );
                    }
                    let merged = self.merge_from_chains(lhs, h_lhs, &imp, &back)
                        || self.merge_literals_gates(gate_idx, h, lhs, h_lhs);
                    if merged {
                        let internal = unsafe { &mut *internal_ptr };
                        internal.stats.congruence_xors += 1;
                    }
                    self.delete_proof_chain();
                }
                None => {
                    if self.gates[gate_idx].indexed {
                        self.remove_gate(gate_idx);
                    }
                    self.index_gate(gate_idx);
                    garbage = false;
                }
            }
        }
        if garbage && !unsafe { (*internal_ptr).unsat } {
            self.mark_garbage_gate(gate_idx);
        }
    }

    // 'simplify_and_gate' in the C++ code: drop true inputs, note
    // a falsified input (or the negated LHS, defensively, as a
    // clash), shrink, and update the gate in place.
    pub fn eager_simplify_and_gate(&mut self, gate_idx: usize) {
        if self.skip_and_gate(gate_idx) {
            return;
        }
        let old_rhs = self.gates[gate_idx].rhs.clone();
        let mut lhs = self.gates[gate_idx].lhs;
        self.remove_gate(gate_idx);
        if self.gates[gate_idx].degenerated_gate != SPECIAL_NORMAL {
            let old_lhs = lhs;
            lhs = self.find_eager_representative(lhs);
            self.gates[gate_idx].lhs = lhs;
            if self.lrat_mode() {
                for pair in self.gates[gate_idx].pos_lhs_ids.iter_mut() {
                    if pair.current_lit == old_lhs {
                        pair.current_lit = lhs;
                    }
                    if pair.current_lit == -old_lhs {
                        pair.current_lit = -lhs;
                    }
                }
            }
        }
        let internal_ptr = self.internal;
        let mut falsifies = 0i32;
        let mut clashing = 0i32;
        let mut kept: Vec<i32> = Vec::new();
        for lit in old_rhs.iter() {
            let lit = *lit;
            let v = unsafe { (*internal_ptr).val(lit) };
            if v > 0 {
                continue;
            }
            if v < 0 {
                falsifies = lit;
                continue;
            }
            if lit == -lhs {
                // 'lhs = -lhs & ...' forces '-lhs' (upstream
                // asserts this is handled by rewriting).
                clashing = lit;
                continue;
            }
            kept.push(lit);
            if lit == lhs {
                self.gates[gate_idx].degenerated_gate = SPECIAL_DEGENERATED_AND;
            }
        }
        self.gates[gate_idx].rhs = kept;
        self.shrink_and_gate(gate_idx, falsifies, clashing);
        // LRAT reason filtering of the C++ code is omitted here:
        // the original defining clauses are kept as the
        // simulation pool (see the section header).
        self.update_and_gate(gate_idx, 0, 0, 0, 0, falsifies, clashing);
        {
            let internal = unsafe { &mut *internal_ptr };
            internal.stats.congruence_simp_ands += 1;
            internal.stats.congruence_simplified += 1;
        }
        let new_rhs = self.gates[gate_idx].rhs.clone();
        self.reconcile_goccs(gate_idx, &old_rhs, &new_rhs);
    }

    // 'simplify_xor_gate' in the C++ code: drop assigned rhs
    // variables (flipping the LHS for each true one), then update.
    pub fn eager_simplify_xor_gate(&mut self, gate_idx: usize) {
        if self.skip_xor_gate(gate_idx) {
            return;
        }
        self.check_xor_gate_implied(gate_idx);
        let old_rhs = self.gates[gate_idx].rhs.clone();
        let mut lhs = self.gates[gate_idx].lhs;
        self.remove_gate(gate_idx);
        let internal_ptr = self.internal;
        let mut negate = false;
        let mut kept: Vec<i32> = Vec::new();
        for lit in old_rhs.iter() {
            let v = unsafe { (*internal_ptr).val(*lit) };
            if v > 0 {
                negate = !negate;
            }
            if v == 0 {
                kept.push(*lit);
            }
        }
        if negate {
            lhs = -lhs;
            self.gates[gate_idx].lhs = lhs;
        }
        self.gates[gate_idx].rhs = kept;
        self.check_xor_gate_implied(gate_idx);
        self.update_xor_gate(gate_idx);
        {
            let internal = unsafe { &mut *internal_ptr };
            internal.stats.congruence_simplified += 1;
            internal.stats.congruence_simp_xors += 1;
        }
        self.check_xor_gate_implied(gate_idx);
        let new_rhs = self.gates[gate_idx].rhs.clone();
        self.reconcile_goccs(gate_idx, &old_rhs, &new_rhs);
    }

    // 'simplify_ite_gate' in the C++ code: assigned condition or
    // branches merge/unit, a single assigned branch converts the
    // gate to an AND gate (then possibly merging with an existing
    // AND gate over the converted rhs).
    pub fn eager_simplify_ite_gate(&mut self, gate_idx: usize) {
        if self.skip_ite_gate(gate_idx) {
            return;
        }
        debug_assert_eq!(self.gates[gate_idx].arity(), 3);
        let old_rhs = self.gates[gate_idx].rhs.clone();
        let lhs0 = self.gates[gate_idx].lhs;
        let cond = old_rhs[0];
        let then_lit = old_rhs[1];
        let else_lit = old_rhs[2];
        let internal_ptr = self.internal;
        let v_cond = unsafe { (*internal_ptr).val(cond) };
        let v_then = unsafe { (*internal_ptr).val(then_lit) };
        let v_else = unsafe { (*internal_ptr).val(else_lit) };
        let mut garbage = true;
        let mut early_unsat_return = false;
        let mut extra_lits: Vec<i32> = old_rhs.clone();
        extra_lits.push(lhs0);
        if v_cond != 0 && v_then != 0 && v_else != 0 {
            // Propagation has set all values anyway.
            garbage = true;
        } else if v_cond > 0 {
            let mut imp: Vec<i64> = Vec::new();
            let mut back: Vec<i64> = Vec::new();
            if self.sim_mode() {
                self.simplify_ite_gate_condition_set(gate_idx, &mut imp, &mut back, 0, 1);
            }
            let merged = self.merge_from_chains(lhs0, then_lit, &imp, &back) || {
                let pool = self.gate_pool(gate_idx);
                if self.sim_mode() {
                    self.merge_from_pool(lhs0, then_lit, &pool)
                } else {
                    self.merge_literals(lhs0, then_lit)
                }
            };
            if merged {
                let internal = unsafe { &mut *internal_ptr };
                internal.stats.congruence_unary_ite += 1;
                internal.stats.congruence_unary += 1;
            }
        } else if v_cond < 0 {
            let mut imp: Vec<i64> = Vec::new();
            let mut back: Vec<i64> = Vec::new();
            if self.sim_mode() {
                self.simplify_ite_gate_condition_set(gate_idx, &mut imp, &mut back, 2, 3);
            }
            let merged = self.merge_from_chains(lhs0, else_lit, &imp, &back) || {
                let pool = self.gate_pool(gate_idx);
                if self.sim_mode() {
                    self.merge_from_pool(lhs0, else_lit, &pool)
                } else {
                    self.merge_literals(lhs0, else_lit)
                }
            };
            if merged {
                let internal = unsafe { &mut *internal_ptr };
                internal.stats.congruence_unary_ite += 1;
                internal.stats.congruence_unary += 1;
            }
        } else if v_then > 0 && v_else > 0 {
            self.simplify_ite_gate_produce_unit_lrat(gate_idx, lhs0, 1, 3);
            self.learn_unit_with_chain_fallback(gate_idx, lhs0, &extra_lits);
        } else if v_then < 0 && v_else < 0 {
            self.simplify_ite_gate_produce_unit_lrat(gate_idx, -lhs0, 0, 2);
            self.learn_unit_with_chain_fallback(gate_idx, -lhs0, &extra_lits);
        } else if v_then > 0 && v_else < 0 {
            let mut imp: Vec<i64> = Vec::new();
            let mut back: Vec<i64> = Vec::new();
            if self.sim_mode()
                && self.find_eager_representative(lhs0) != self.find_eager_representative(cond)
            {
                self.simplify_ite_gate_then_else_set(gate_idx, &mut imp, &mut back, 1, 2);
            }
            let merged = self.merge_from_chains(lhs0, cond, &imp, &back) || {
                let pool = self.gate_pool(gate_idx);
                if self.sim_mode() {
                    self.merge_from_pool(lhs0, cond, &pool)
                } else {
                    self.merge_literals(lhs0, cond)
                }
            };
            if merged {
                let internal = unsafe { &mut *internal_ptr };
                internal.stats.congruence_unary_ite += 1;
                internal.stats.congruence_unary += 1;
            }
        } else if v_then < 0 && v_else > 0 {
            let mut imp: Vec<i64> = Vec::new();
            let mut back: Vec<i64> = Vec::new();
            if self.sim_mode()
                && self.find_eager_representative(lhs0) != self.find_eager_representative(-cond)
            {
                self.simplify_ite_gate_then_else_set(gate_idx, &mut imp, &mut back, 0, 3);
            }
            // Upstream merges with the reason vectors swapped;
            // 'merge_from_chains' verifies its chains, and the
            // pool fallback covers the swapped case.
            let merged = self.merge_from_chains(lhs0, -cond, &back, &imp) || {
                let pool = self.gate_pool(gate_idx);
                if self.sim_mode() {
                    self.merge_from_pool(lhs0, -cond, &pool)
                } else {
                    self.merge_literals(lhs0, -cond)
                }
            };
            if merged {
                let internal = unsafe { &mut *internal_ptr };
                internal.stats.congruence_unary_ite += 1;
                internal.stats.congruence_unary += 1;
            }
        } else {
            debug_assert!(v_then != 0 || v_else != 0);
            self.remove_gate(gate_idx);
            let mut to_and_garbage: bool;
            if v_then > 0 {
                self.gates[gate_idx].lhs = -lhs0;
                self.gates[gate_idx].rhs[0] = -cond;
                self.gates[gate_idx].rhs[1] = -else_lit;
                to_and_garbage = self.simplify_ite_gate_to_and(gate_idx, 1, 3, then_lit);
            } else if v_then < 0 {
                self.gates[gate_idx].rhs[0] = -cond;
                self.gates[gate_idx].rhs[1] = else_lit;
                to_and_garbage = self.simplify_ite_gate_to_and(gate_idx, 0, 2, -then_lit);
            } else if v_else > 0 {
                self.gates[gate_idx].lhs = -lhs0;
                self.gates[gate_idx].rhs[0] = -then_lit;
                self.gates[gate_idx].rhs[1] = cond;
                to_and_garbage = self.simplify_ite_gate_to_and(gate_idx, 3, 1, else_lit);
            } else {
                debug_assert!(v_else < 0);
                self.gates[gate_idx].rhs[0] = then_lit;
                self.gates[gate_idx].rhs[1] = cond;
                to_and_garbage = self.simplify_ite_gate_to_and(gate_idx, 2, 0, -else_lit);
            }
            if unsafe { (*internal_ptr).unsat } {
                early_unsat_return = true;
            } else if to_and_garbage {
                garbage = true;
            } else {
                self.gates[gate_idx].rhs.truncate(2);
                self.gates[gate_idx].tag = CongruenceGateType::AndGate;
                self.sort_literals_by_var_gate(gate_idx);
                self.check_and_gate_implied(gate_idx);
                let lhs_now = self.gates[gate_idx].lhs;
                let rhs_now = self.gates[gate_idx].rhs.clone();
                match self.find_and_lits(&rhs_now, Some(gate_idx)) {
                    Some(h) => {
                        let h_lhs = self.gates[h].lhs;
                        let mut imp: Vec<i64> = Vec::new();
                        let mut back: Vec<i64> = Vec::new();
                        if self.sim_mode() {
                            self.produce_lrat_for_and_merge(
                                gate_idx,
                                h,
                                &mut imp,
                                &mut back,
                                true,
                            );
                        }
                        let merged =
                            self.merge_from_chains(lhs_now, h_lhs, &imp, &back)
                                || self.merge_literals_gates(gate_idx, h, lhs_now, h_lhs);
                        if merged {
                            let internal = unsafe { &mut *internal_ptr };
                            internal.stats.congruence_ites += 1;
                        }
                        garbage = true;
                    }
                    None => {
                        self.index_gate(gate_idx);
                        garbage = false;
                        let lhs_now2 = self.gates[gate_idx].lhs;
                        if self.gates[gate_idx].rhs.contains(&-lhs_now2) {
                            self.eager_simplify_and_gate(gate_idx);
                            garbage = self.gates[gate_idx].garbage;
                        }
                    }
                }
            }
        }
        let new_rhs = self.gates[gate_idx].rhs.clone();
        self.reconcile_goccs(gate_idx, &old_rhs, &new_rhs);
        if early_unsat_return {
            return;
        }
        if garbage && !unsafe { (*internal_ptr).unsat } {
            self.mark_garbage_gate(gate_idx);
        }
        {
            let internal = unsafe { &mut *internal_ptr };
            internal.stats.congruence_simplified += 1;
            internal.stats.congruence_simp_ites += 1;
        }
    }

    // 'simplify_gate' in the C++ code: dispatch by gate type.
    pub fn eager_simplify_gate(&mut self, gate_idx: usize) -> bool {
        match self.gates[gate_idx].tag {
            CongruenceGateType::AndGate => self.eager_simplify_and_gate(gate_idx),
            CongruenceGateType::XorGate => self.eager_simplify_xor_gate(gate_idx),
            CongruenceGateType::IteGate => self.eager_simplify_ite_gate(gate_idx),
        }
        debug_assert!(self.lrat_chain.is_empty() || unsafe { (*self.internal).unsat });
        !unsafe { (*self.internal).unsat }
    }

    // 'simplify_gates(lit)' in the C++ code.
    pub fn simplify_gates_eager(&mut self, lit: i32) -> bool {
        let v = self.vlit(lit);
        let todo: Vec<usize> = if v < self.gatetab.len() {
            self.gatetab[v].clone()
        } else {
            Vec::new()
        };
        for gate_idx in todo.iter() {
            let gate_idx = *gate_idx;
            debug_assert!(self.lrat_chain.is_empty());
            if !self.eager_simplify_gate(gate_idx) {
                return false;
            }
        }
        true
    }

    // 'rewrite_and_gate' in the C++ code: replace 'src' by 'dst'
    // in the rhs in place, noting falsified/clashing inputs,
    // deduplicating 'dst', then update the gate.  If 'src' is
    // assigned this degenerates to simplification, as upstream.
    pub fn eager_rewrite_and_gate(
        &mut self,
        gate_idx: usize,
        dst: i32,
        src: i32,
        id1: i64,
        id2: i64,
    ) {
        if self.skip_and_gate(gate_idx) {
            return;
        }
        if !self.gate_contains(gate_idx, src) {
            return;
        }
        let internal_ptr = self.internal;
        if unsafe { (*internal_ptr).val(src) } != 0 {
            self.eager_simplify_and_gate(gate_idx);
            return;
        }
        debug_assert!(src != 0 && dst != 0);
        debug_assert_eq!(
            unsafe { (*internal_ptr).val(src) },
            unsafe { (*internal_ptr).val(dst) }
        );
        let old_rhs = self.gates[gate_idx].rhs.clone();
        self.remove_gate(gate_idx);
        let mut lhs = self.gates[gate_idx].lhs;
        if self.gates[gate_idx].degenerated_gate != SPECIAL_NORMAL {
            lhs = self.find_eager_representative(lhs);
            self.gates[gate_idx].lhs = lhs;
        }
        let mut clashing = 0i32;
        let mut falsifies = 0i32;
        let mut dst_count = 0usize;
        let mut not_dst_count = 0usize;
        let mut force_rewrite = false;
        let mut kept: Vec<i32> = Vec::new();
        for orig_lit in old_rhs.iter() {
            let orig_lit = *orig_lit;
            if orig_lit == -lhs || (orig_lit == src && dst == -lhs) {
                clashing = if orig_lit == src && dst == -lhs { dst } else { orig_lit };
                self.gates[gate_idx].degenerated_gate = SPECIAL_DEGENERATED_AND;
                break;
            }
            let lit = if orig_lit == src { dst } else { orig_lit };
            if lit == lhs {
                self.gates[gate_idx].degenerated_gate = SPECIAL_DEGENERATED_AND;
            }
            let v = unsafe { (*internal_ptr).val(lit) };
            if v > 0 {
                force_rewrite = true;
                continue;
            }
            if v < 0 {
                falsifies = lit;
                break;
            }
            if lit == dst {
                if not_dst_count > 0 {
                    clashing = dst;
                    break;
                }
                dst_count += 1;
                if dst_count > 1 {
                    continue;
                }
            }
            if lit == -dst {
                not_dst_count += 1;
                if kept.contains(&lit) {
                    continue;
                }
            }
            kept.push(lit);
        }
        self.gates[gate_idx].rhs = kept;
        if force_rewrite && self.lrat_mode() {
            self.rewrite_gate_reasons_clean(gate_idx, lhs);
        }
        self.shrink_and_gate(gate_idx, falsifies, clashing);
        self.update_and_gate(gate_idx, src, dst, id1, id2, falsifies, clashing);
        {
            let internal = unsafe { &mut *internal_ptr };
            internal.stats.congruence_rw_ands += 1;
        }
        let new_rhs = self.gates[gate_idx].rhs.clone();
        self.reconcile_goccs(gate_idx, &old_rhs, &new_rhs);
    }

    // 'rewrite_xor_gate' in the C++ code: replace the 'src'
    // variable by the 'dst' variable (flipping the LHS if 'dst'
    // is negated or an input is true), cancel 'dst' occurring
    // twice, then update the gate.
    pub fn eager_rewrite_xor_gate(&mut self, gate_idx: usize, dst: i32, src: i32) {
        if self.skip_xor_gate(gate_idx) {
            return;
        }
        if self.rewriting_lhs(gate_idx, dst) {
            return;
        }
        if !self.gate_contains(gate_idx, src) {
            return;
        }
        self.check_xor_gate_implied(gate_idx);
        let old_rhs = self.gates[gate_idx].rhs.clone();
        self.remove_gate(gate_idx);
        let internal_ptr = self.internal;
        let original_dst_negated = dst < 0;
        let dst_var = dst.abs();
        let mut negate = original_dst_negated;
        let mut dst_count = 0usize;
        let mut kept: Vec<i32> = Vec::new();
        for lit0 in old_rhs.iter() {
            let mut lit = *lit0;
            if lit == src {
                lit = dst_var;
            }
            let v = unsafe { (*internal_ptr).val(lit) };
            if v > 0 {
                negate = !negate;
            }
            if v != 0 {
                continue;
            }
            if lit == dst_var {
                dst_count += 1;
            }
            kept.push(lit);
        }
        if negate {
            let lhs = self.gates[gate_idx].lhs;
            self.gates[gate_idx].lhs = -lhs;
        }
        if dst_count == 2 {
            kept.retain(|&lit| lit != dst_var);
        }
        self.sort_literals_by_var(&mut kept);
        self.gates[gate_idx].rhs = kept;
        debug_assert!(dst_count <= 2);
        if dst_count > 1 {
            self.add_xor_shrinking_proof_chain(gate_idx, dst_var);
        }
        self.update_xor_gate(gate_idx);
        if dst_count > 1 {
            self.delete_proof_chain();
        }
        self.check_xor_gate_implied(gate_idx);
        {
            let internal = unsafe { &mut *internal_ptr };
            internal.stats.congruence_rw_xors += 1;
        }
        let new_rhs = self.gates[gate_idx].rhs.clone();
        self.reconcile_goccs(gate_idx, &old_rhs, &new_rhs);
    }

    // 'rewrite_ite_gate_to_and' in the C++ code: the caller has
    // already set 'rhs[0]'/'rhs[1]' to the AND inputs (and the
    // LHS where negated).  Handles a true LHS by learning the
    // forced unit, a negated-LHS input by learning '-lhs', and
    // otherwise marks degenerated AND gates and (in LRAT mode)
    // adds the binary clause resolving the two reason clauses
    // 'idx1'/'idx2' into the clause database.  Returns true iff
    // the gate is garbage afterwards.
    pub fn rewrite_ite_gate_to_and(
        &mut self,
        gate_idx: usize,
        dst: i32,
        src: i32,
        idx1: usize,
        idx2: usize,
        cond_lit_to_learn_if_degenerated: i32,
    ) -> bool {
        debug_assert!(self.lrat_chain.is_empty());
        if self.gates[gate_idx].garbage {
            return true;
        }
        let internal_ptr = self.internal;
        let lhs0 = self.gates[gate_idx].lhs;
        let rhs0 = self.gates[gate_idx].rhs[0];
        let rhs1 = self.gates[gate_idx].rhs[1];
        let val_lhs = unsafe { (*internal_ptr).val(lhs0) };
        if val_lhs < 0
            && (unsafe { (*internal_ptr).val(rhs0) } < 0
                || unsafe { (*internal_ptr).val(rhs1) } < 0)
        {
            return true;
        }
        if val_lhs > 0 {
            let v = unsafe { (*internal_ptr).val(rhs0) };
            if v > 0 {
                let other = rhs1;
                if unsafe { (*internal_ptr).val(other) } != 0 {
                    return true;
                }
                self.prove_unit_chain_from_subset(gate_idx, &[idx1], other);
                self.learn_unit_with_chain_fallback(gate_idx, other, &[lhs0, rhs0, rhs1]);
                return true;
            }
            if v < 0 {
                // Upstream asserts this cannot happen (propagation
                // would have found the conflict); drop the gate.
                debug_assert!(false, "ITE to AND with true LHS and false input");
                return true;
            }
            self.prove_unit_chain_from_subset(
                gate_idx,
                &[idx1],
                cond_lit_to_learn_if_degenerated,
            );
            self.learn_unit_with_chain_fallback(
                gate_idx,
                cond_lit_to_learn_if_degenerated,
                &[lhs0, rhs0, rhs1],
            );
            return true;
        }
        if src == lhs0 {
            self.gates[gate_idx].lhs = dst;
        } else if src == -lhs0 {
            self.gates[gate_idx].lhs = -dst;
        }
        let lhs = self.gates[gate_idx].lhs;
        if rhs1 == -lhs || rhs0 == -lhs {
            self.gates[gate_idx].degenerated_gate = SPECIAL_DEGENERATED_AND;
        }
        if self.gates[gate_idx].degenerated_gate == SPECIAL_DEGENERATED_AND
            || self.gates[gate_idx].degenerated_gate == SPECIAL_DEGENERATED_AND_LHS_FALSE
        {
            if rhs1 == -lhs || rhs0 == -lhs {
                let pool = self.gate_pool(gate_idx);
                self.prove_and_learn_unit_from_pool(&pool, -lhs, &[lhs, rhs0, rhs1]);
                return true;
            }
        }
        if rhs0 == lhs || rhs1 == lhs {
            self.gates[gate_idx].degenerated_gate = SPECIAL_DEGENERATED_AND;
        }
        if self.lrat_mode() {
            // Add the binary clause (lit, -lhs) obtained by
            // resolving the reason clauses 'idx1'/'idx2'
            // (upstream pushes both ids as the LRAT chain).
            let lit = self.gates[gate_idx]
                .pos_lhs_ids
                .get(idx2)
                .map(|pair| pair.current_lit)
                .unwrap_or(0);
            if lit != 0 && lit != -lhs {
                let pool = self.gate_pool(gate_idx);
                if let Some(chain) =
                    self.prove_binary_from_pool(&pool, lit, -lhs, &[lhs, lit])
                {
                    let internal = unsafe { &mut *internal_ptr };
                    internal.lrat_chain = chain;
                    let _ = self.add_binary_clause(lit, -lhs);
                }
            }
            if val_lhs < 0 {
                self.gates[gate_idx].degenerated_gate = SPECIAL_DEGENERATED_AND_LHS_FALSE;
            }
        }
        false
    }

    // 'rewrite_ite_gate_else_to_not_then' in the C++ code: the
    // gate 'lhs = cond ? then : -then' either learns a unit
    // (degenerated cases 'lhs == cond' / '-lhs == cond') or
    // becomes the XOR gate '-lhs = cond ^ then'.  Returns true
    // iff the gate is garbage afterwards.
    pub fn rewrite_ite_gate_else_to_not_then(
        &mut self,
        gate_idx: usize,
        cond: i32,
        then_lit: i32,
        lhs: i32,
    ) -> bool {
        let mut extra: Vec<i32> = self.gates[gate_idx].rhs.clone();
        extra.push(lhs);
        extra.push(cond);
        extra.push(then_lit);
        if lhs == cond {
            let pool = self.gate_pool(gate_idx);
            self.prove_and_learn_unit_from_pool(&pool, then_lit, &extra);
            true
        } else if -lhs == cond {
            let pool = self.gate_pool(gate_idx);
            self.prove_and_learn_unit_from_pool(&pool, -then_lit, &extra);
            true
        } else {
            self.gates[gate_idx].lhs = -lhs;
            debug_assert_eq!(self.gates[gate_idx].rhs[0], cond);
            debug_assert_eq!(self.gates[gate_idx].rhs[1], then_lit);
            false
        }
    }

    // 'rewrite_ite_gate_to_xor' in the C++ code: the gate has
    // already been retagged to XOR with two rhs literals.  If
    // the (eager) LHS occurs on the rhs, a unit is learned;
    // assigned rhs literals are dropped (flipping the LHS for
    // true ones); arity one merges LHS and remaining input.
    // Returns true iff the gate is garbage afterwards.
    pub fn rewrite_ite_gate_to_xor(&mut self, gate_idx: usize) -> bool {
        debug_assert_eq!(self.gates[gate_idx].tag, CongruenceGateType::XorGate);
        let lhs = self.gates[gate_idx].lhs;
        let repr = self.find_eager_representative(lhs);
        let rhs0 = self.gates[gate_idx].rhs[0];
        let rhs1 = self.gates[gate_idx].rhs[1];
        let mut extra: Vec<i32> = self.gates[gate_idx].rhs.clone();
        extra.push(lhs);
        extra.push(repr);
        if rhs0 == -repr || rhs1 == -repr {
            let other = if rhs0 == -repr { rhs1 } else { rhs0 };
            let pool = self.gate_pool(gate_idx);
            self.prove_and_learn_unit_from_pool(&pool, other, &extra);
            return true;
        }
        if rhs0 == repr || rhs1 == repr {
            let other = if rhs0 == repr { rhs1 } else { rhs0 };
            let pool = self.gate_pool(gate_idx);
            self.prove_and_learn_unit_from_pool(&pool, -other, &extra);
            return true;
        }
        let internal_ptr = self.internal;
        let mut negate = false;
        let mut kept: Vec<i32> = Vec::new();
        for lit in [rhs0, rhs1].iter() {
            let v = unsafe { (*internal_ptr).val(*lit) };
            if v > 0 {
                negate = !negate;
            } else if v == 0 {
                kept.push(*lit);
            }
        }
        if negate {
            self.gates[gate_idx].lhs = -lhs;
        }
        self.gates[gate_idx].rhs = kept.clone();
        if kept.len() == 1 {
            let lhs_now = self.gates[gate_idx].lhs;
            let remaining = kept[0];
            if !self.sim_mode() {
                let _ = self.maybe_add_binary_clause(-lhs_now, remaining);
                let _ = self.maybe_add_binary_clause(lhs_now, -remaining);
            }
            let merged = {
                let pool = self.gate_pool(gate_idx);
                if self.sim_mode() {
                    self.merge_from_pool(lhs_now, remaining, &pool)
                } else {
                    self.merge_literals(lhs_now, remaining)
                }
            };
            let _ = merged;
            return true;
        }
        if kept.is_empty() {
            // Upstream asserts arity >= 1 here; learn '-lhs'
            // defensively (sound from the defining clauses).
            let lhs_now = self.gates[gate_idx].lhs;
            let pool = self.gate_pool(gate_idx);
            self.prove_and_learn_unit_from_pool(&pool, -lhs_now, &extra);
            return true;
        }
        false
    }

    // 'rewrite_ite_gate_to_xor_or_and' in the C++ code: retag
    // the gate to XOR or AND over 'rhs[0]'/'rhs[1]' (already set
    // by the caller), then merge with an existing gate over the
    // same rhs or re-index it (adding the binary clauses of a
    // converted AND gate outside LRAT mode, as upstream).
    // Returns true iff the gate is garbage afterwards.
    pub fn rewrite_ite_gate_to_xor_or_and(
        &mut self,
        gate_idx: usize,
        new_tag: CongruenceGateType,
        src: i32,
        dst: i32,
        cond: i32,
        then_lit: i32,
        else_lit: i32,
    ) -> bool {
        debug_assert!(
            new_tag == CongruenceGateType::XorGate || new_tag == CongruenceGateType::AndGate
        );
        let _ = (src, dst, cond, then_lit, else_lit);
        let mut garbage = false;
        if new_tag == CongruenceGateType::XorGate && self.gates[gate_idx].rhs[1] < 0 {
            self.gates[gate_idx].rhs[1] = -self.gates[gate_idx].rhs[1];
            let lhs = self.gates[gate_idx].lhs;
            self.gates[gate_idx].lhs = -lhs;
        }
        {
            let internal_ptr = self.internal;
            let internal = unsafe { &*internal_ptr };
            if internal.vlit(self.gates[gate_idx].rhs[0])
                > internal.vlit(self.gates[gate_idx].rhs[1])
            {
                self.gates[gate_idx].rhs.swap(0, 1);
            }
        }
        self.gates[gate_idx].rhs.truncate(2);
        self.gates[gate_idx].tag = new_tag;
        if new_tag == CongruenceGateType::XorGate {
            garbage = self.rewrite_ite_gate_to_xor(gate_idx);
        }
        if !garbage && !unsafe { (*self.internal).unsat } {
            let lhs_now = self.gates[gate_idx].lhs;
            let rhs_now = self.gates[gate_idx].rhs.clone();
            let internal_ptr = self.internal;
            if new_tag == CongruenceGateType::AndGate
                && unsafe { (*internal_ptr).val(lhs_now) } == 0
                && (unsafe { (*internal_ptr).val(rhs_now[0]) } < 0
                    || unsafe { (*internal_ptr).val(rhs_now[1]) } < 0)
            {
                let pool = self.gate_pool(gate_idx);
                self.prove_and_learn_unit_from_pool(
                    &pool,
                    -lhs_now,
                    &[lhs_now, rhs_now[0], rhs_now[1]],
                );
                garbage = true;
            } else {
                let h = if new_tag == CongruenceGateType::AndGate {
                    self.find_and_lits(&rhs_now, Some(gate_idx))
                } else {
                    self.find_xor_gate(gate_idx, Some(gate_idx))
                };
                match h {
                    Some(h) => {
                        garbage = true;
                        let h_lhs = self.gates[h].lhs;
                        if new_tag == CongruenceGateType::XorGate {
                            self.check_xor_gate_implied(gate_idx);
                            let h_pos = self.gates[h].pos_lhs_ids.clone();
                            let mut imp: Vec<i64> = Vec::new();
                            let mut back: Vec<i64> = Vec::new();
                            if self.sim_mode() {
                                self.produce_lrat_chain_for_xor_merge(
                                    gate_idx,
                                    lhs_now,
                                    &h_pos,
                                    h_lhs,
                                    &mut imp,
                                    &mut back,
                                );
                            }
                            let merged =
                                self.merge_from_chains(lhs_now, h_lhs, &imp, &back)
                                    || self.merge_literals_gates(
                                        gate_idx,
                                        h,
                                        lhs_now,
                                        h_lhs,
                                    );
                            if merged {
                                let internal = unsafe { &mut *internal_ptr };
                                internal.stats.congruence_xors += 1;
                            }
                        } else {
                            self.check_and_gate_implied(gate_idx);
                            self.add_ite_turned_and_binary_clauses(gate_idx);
                            let mut imp: Vec<i64> = Vec::new();
                            let mut back: Vec<i64> = Vec::new();
                            if self.sim_mode() {
                                self.produce_lrat_for_and_merge(
                                    gate_idx,
                                    h,
                                    &mut imp,
                                    &mut back,
                                    false,
                                );
                            }
                            let merged =
                                self.merge_from_chains(lhs_now, h_lhs, &imp, &back)
                                    || self.merge_literals_gates(
                                        gate_idx,
                                        h,
                                        lhs_now,
                                        h_lhs,
                                    );
                            if merged {
                                let internal = unsafe { &mut *internal_ptr };
                                internal.stats.congruence_ands += 1;
                            }
                        }
                        self.delete_proof_chain();
                    }
                    None => {
                        garbage = false;
                        self.index_gate(gate_idx);
                        if new_tag == CongruenceGateType::AndGate {
                            if self.sim_mode() {
                                // Prove and add the binary clauses
                                // (-lhs, rhs_i) of the converted AND
                                // gate (upstream adds one real binary
                                // in LRAT mode and both outside it;
                                // by simulation both are added here
                                // in proof modes, skipping failures).
                                for r in rhs_now.iter() {
                                    let a = -lhs_now;
                                    let b = *r;
                                    if a == b || a == -b {
                                        continue;
                                    }
                                    let pool = self.gate_pool(gate_idx);
                                    if let Some(chain) = self.prove_binary_from_pool(
                                        &pool,
                                        a,
                                        b,
                                        &[lhs_now, b],
                                    ) {
                                        let internal = unsafe { &mut *internal_ptr };
                                        internal.lrat_chain = chain;
                                        let _ = self.add_binary_clause(a, b);
                                    }
                                }
                            } else {
                                for r in rhs_now.iter() {
                                    let _ =
                                        self.maybe_add_binary_clause(-lhs_now, *r);
                                }
                            }
                        }
                    }
                }
            }
        }
        garbage
    }

    // 'rewrite_ite_gate_update_lrat_reasons' in the C++ code:
    // update the 'current_lit' keys of the reason clauses after
    // rewriting 'src' to 'dst' (LRAT mode only).
    pub fn rewrite_ite_gate_update_lrat_reasons(
        &mut self,
        gate_idx: usize,
        src: i32,
        dst: i32,
    ) {
        if !self.lrat_mode() {
            return;
        }
        for pair in self.gates[gate_idx].pos_lhs_ids.iter_mut() {
            if pair.current_lit == src {
                pair.current_lit = dst;
            }
            if pair.current_lit == -src {
                pair.current_lit = -dst;
            }
        }
        self.check_ite_lrat_reasons(gate_idx);
    }

    // 'simplify_ite_gate_to_and' in the C++ code: the caller has
    // set 'rhs[0]'/'rhs[1]' to the AND inputs and possibly
    // negated the LHS.  A negated-LHS input learns '-lhs';
    // otherwise the degenerated flag is set from the new rhs.
    // (The LRAT reason-clause surgery of the C++ code is omitted
    // here: the original ITE clauses stay in the simulation pool,
    // with the 'DEGENERATED_AND_LHS_FALSE' flag set in the case
    // upstream moves the sole clause to 'neg_lhs_id'.)
    pub fn simplify_ite_gate_to_and(
        &mut self,
        gate_idx: usize,
        _idx1: usize,
        _idx2: usize,
        removed_lit: i32,
    ) -> bool {
        debug_assert!(self.lrat_chain.is_empty());
        debug_assert_eq!(self.gates[gate_idx].rhs.len(), 3);
        let lhs = self.gates[gate_idx].lhs;
        let rhs0 = self.gates[gate_idx].rhs[0];
        let rhs1 = self.gates[gate_idx].rhs[1];
        if lhs == -rhs0 || lhs == -rhs1 {
            self.gates[gate_idx].degenerated_gate = SPECIAL_DEGENERATED_AND;
            let pool = self.gate_pool(gate_idx);
            self.prove_and_learn_unit_from_pool(&pool, -lhs, &[lhs, rhs0, rhs1]);
            return true;
        }
        if rhs0 == lhs || rhs1 == lhs {
            self.gates[gate_idx].degenerated_gate = SPECIAL_DEGENERATED_AND;
        } else {
            self.gates[gate_idx].degenerated_gate = SPECIAL_NORMAL;
        }
        let internal_ptr = self.internal;
        if lhs == -removed_lit && unsafe { (*internal_ptr).val(-removed_lit) } != 0 {
            self.gates[gate_idx].degenerated_gate = SPECIAL_DEGENERATED_AND_LHS_FALSE;
        }
        false
    }

    // 'rewrite_ite_gate' in the C++ code: rewrite 'src' to 'dst'
    // in the ITE gate in place.  Depending on which component
    // 'src' rewrites to (the other branch, the condition, the
    // LHS or an unrelated literal) the gate stays an ITE gate,
    // converts to an AND or XOR gate, merges its LHS with a
    // branch, or learns a unit.  The case table is ported from
    // upstream (which took it one-to-one from Kissat); the LRAT
    // chain production in each branch is replaced by the
    // simulation-backed producers/merges of this port.
    pub fn eager_rewrite_ite_gate(&mut self, gate_idx: usize, dst: i32, src: i32) {
        if self.skip_ite_gate(gate_idx) {
            return;
        }
        if !self.gate_contains(gate_idx, src) {
            return;
        }
        debug_assert_eq!(self.gates[gate_idx].arity(), 3);
        let old_rhs = self.gates[gate_idx].rhs.clone();
        let lhs0 = self.gates[gate_idx].lhs;
        let cond = old_rhs[0];
        let then_lit = old_rhs[1];
        let else_lit = old_rhs[2];
        let not_lhs = -lhs0;
        let internal_ptr = self.internal;
        let mut garbage = false;
        let mut shrink = true;
        let mut new_tag = CongruenceGateType::AndGate;
        self.remove_gate(gate_idx);
        let vc = unsafe { (*internal_ptr).val(cond) };
        let vt = unsafe { (*internal_ptr).val(then_lit) };
        let ve = unsafe { (*internal_ptr).val(else_lit) };
        if (vc != 0 && vt != 0 && ve != 0) || (unsafe { (*internal_ptr).val(lhs0) } != 0 && vc != 0) {
            garbage = true;
        } else if src == cond {
            if dst == then_lit {
                self.gates[gate_idx].lhs = not_lhs;
                self.gates[gate_idx].rhs[0] = -then_lit;
                self.gates[gate_idx].rhs[1] = -else_lit;
                if then_lit == lhs0 || else_lit == lhs0 {
                    garbage = true;
                } else {
                    garbage = self.rewrite_ite_gate_to_and(gate_idx, dst, src, 1, 3, -dst);
                }
            } else if -dst == then_lit {
                self.gates[gate_idx].rhs[0] = then_lit;
                self.gates[gate_idx].rhs[1] = else_lit;
                garbage = self.rewrite_ite_gate_to_and(gate_idx, dst, src, 0, 2, -dst);
            } else if dst == else_lit {
                self.gates[gate_idx].rhs[0] = then_lit;
                self.gates[gate_idx].rhs[1] = else_lit;
                garbage = self.rewrite_ite_gate_to_and(gate_idx, dst, src, 2, 0, dst);
            } else if -dst == else_lit {
                self.gates[gate_idx].lhs = not_lhs;
                self.gates[gate_idx].rhs[0] = -then_lit;
                self.gates[gate_idx].rhs[1] = -else_lit;
                if then_lit == lhs0 || else_lit == lhs0 {
                    garbage = true;
                } else {
                    garbage = self.rewrite_ite_gate_to_and(gate_idx, dst, src, 3, 1, dst);
                }
            } else {
                shrink = false;
                self.gates[gate_idx].rhs[0] = dst;
                self.rewrite_ite_gate_update_lrat_reasons(gate_idx, src, dst);
            }
        } else if src == then_lit {
            if -dst == lhs0 {
                self.gates[gate_idx].rhs[1] = dst;
                garbage = self.produce_ite_merge_lhs_then_else_reasons(gate_idx, true, -cond);
                self.delete_proof_chain();
            } else if dst == cond {
                self.gates[gate_idx].lhs = not_lhs;
                self.gates[gate_idx].rhs[0] = -cond;
                self.gates[gate_idx].rhs[1] = -else_lit;
                if else_lit == lhs0 || cond == lhs0 {
                    garbage = true;
                } else {
                    garbage = self.rewrite_ite_gate_to_and(gate_idx, dst, src, 1, 3, -cond);
                }
            } else if -dst == cond {
                self.gates[gate_idx].rhs[0] = -cond;
                self.gates[gate_idx].rhs[1] = else_lit;
                garbage = self.rewrite_ite_gate_to_and(gate_idx, dst, src, 0, 2, -cond);
            } else if dst == else_lit {
                let mut imp: Vec<i64> = Vec::new();
                let mut back: Vec<i64> = Vec::new();
                if self.sim_mode() {
                    self.produce_ite_merge_then_else_reasons(gate_idx, dst, src, &mut imp, &mut back);
                }
                let merged = self.merge_from_chains(lhs0, else_lit, &imp, &back) || {
                    let pool = self.gate_pool(gate_idx);
                    if self.sim_mode() {
                        self.merge_from_pool(lhs0, else_lit, &pool)
                    } else {
                        self.merge_literals(lhs0, else_lit)
                    }
                };
                if merged {
                    let internal = unsafe { &mut *internal_ptr };
                    internal.stats.congruence_unary += 1;
                    internal.stats.congruence_unary_ite += 1;
                }
                self.delete_proof_chain();
                garbage = true;
            } else if -dst == else_lit {
                if lhs0 == cond {
                    self.produce_ite_merge_rhs_cond(gate_idx, else_lit, lhs0);
                    self.learn_unit_with_chain_fallback(
                        gate_idx,
                        -else_lit,
                        &[lhs0, cond, then_lit, else_lit],
                    );
                    garbage = true;
                } else if lhs0 == -cond {
                    self.produce_ite_merge_rhs_cond(gate_idx, -else_lit, lhs0);
                    self.learn_unit_with_chain_fallback(
                        gate_idx,
                        else_lit,
                        &[lhs0, cond, then_lit, else_lit],
                    );
                    garbage = true;
                } else {
                    new_tag = CongruenceGateType::XorGate;
                    self.gates[gate_idx].rhs[1] = else_lit;
                }
            } else {
                shrink = false;
                self.gates[gate_idx].rhs[1] = dst;
                self.rewrite_ite_gate_update_lrat_reasons(gate_idx, src, dst);
            }
        } else {
            debug_assert!(src == else_lit);
            if -dst == lhs0 {
                self.gates[gate_idx].rhs[2] = dst;
                garbage = self.produce_ite_merge_lhs_then_else_reasons(gate_idx, false, cond);
                self.delete_proof_chain();
            } else if dst == cond {
                garbage = self.rewrite_ite_gate_to_and(gate_idx, dst, src, 2, 0, cond);
            } else if -dst == cond {
                self.gates[gate_idx].lhs = not_lhs;
                self.gates[gate_idx].rhs[1] = -then_lit;
                if then_lit == lhs0 || cond == lhs0 {
                    garbage = true;
                } else {
                    garbage = self.rewrite_ite_gate_to_and(gate_idx, dst, src, 3, 1, cond);
                }
            } else if dst == then_lit {
                let mut imp: Vec<i64> = Vec::new();
                let mut back: Vec<i64> = Vec::new();
                if self.sim_mode() {
                    self.produce_ite_merge_then_else_reasons(gate_idx, dst, src, &mut imp, &mut back);
                }
                let merged = self.merge_from_chains(lhs0, then_lit, &imp, &back) || {
                    let pool = self.gate_pool(gate_idx);
                    if self.sim_mode() {
                        self.merge_from_pool(lhs0, then_lit, &pool)
                    } else {
                        self.merge_literals(lhs0, then_lit)
                    }
                };
                if merged {
                    let internal = unsafe { &mut *internal_ptr };
                    internal.stats.congruence_unary += 1;
                    internal.stats.congruence_unary_ite += 1;
                }
                garbage = true;
            } else if -dst == then_lit {
                garbage = self.rewrite_ite_gate_else_to_not_then(gate_idx, cond, then_lit, lhs0);
                new_tag = CongruenceGateType::XorGate;
            } else {
                shrink = false;
                self.gates[gate_idx].rhs[2] = dst;
                self.rewrite_ite_gate_update_lrat_reasons(gate_idx, src, dst);
            }
        }
        if !garbage && !unsafe { (*internal_ptr).unsat } {
            if shrink {
                garbage = self.rewrite_ite_gate_to_xor_or_and(
                    gate_idx,
                    new_tag,
                    src,
                    dst,
                    cond,
                    then_lit,
                    else_lit,
                );
            } else {
                update_ite_flags(&mut self.gates[gate_idx]);
                self.check_ite_gate_implied(gate_idx);
                self.check_ite_lrat_reasons(gate_idx);
                let mut norm_gate = self.gates[gate_idx].clone();
                let negate_lhs = Self::normalize_ite_lits_gate(&mut norm_gate);
                let lhs_orig = self.gates[gate_idx].lhs;
                debug_assert_eq!(lhs_orig, lhs0);
                let normalized_lhs = if negate_lhs { -lhs_orig } else { lhs_orig };
                let rhs_norm = norm_gate.rhs.clone();
                let normalized_flags = norm_gate.degenerated_gate;
                let h = self.find_gate_lits(&rhs_norm, CongruenceGateType::IteGate, Some(gate_idx));
                self.gates[gate_idx].rhs = rhs_norm;
                self.gates[gate_idx].lhs = normalized_lhs;
                self.gates[gate_idx].degenerated_gate = normalized_flags;
                update_ite_flags(&mut self.gates[gate_idx]);
                self.check_ite_lrat_reasons(gate_idx);
                match h {
                    Some(h) => {
                        garbage = true;
                        self.check_ite_gate_implied(gate_idx);
                        self.check_ite_lrat_reasons(gate_idx);
                        self.check_ite_gate_implied(h);
                        self.check_ite_lrat_reasons(h);
                        let h_lhs = self.gates[h].lhs;
                        let mut imp: Vec<i64> = Vec::new();
                        let mut back: Vec<i64> = Vec::new();
                        if self.sim_mode() {
                            self.add_ite_matching_proof_chain(
                                gate_idx,
                                h,
                                normalized_lhs,
                                h_lhs,
                                &mut imp,
                                &mut back,
                            );
                        }
                        let merged = self.merge_from_chains(normalized_lhs, h_lhs, &imp, &back)
                            || self.merge_literals_gates(gate_idx, h, normalized_lhs, h_lhs);
                        if merged {
                            let internal = unsafe { &mut *internal_ptr };
                            internal.stats.congruence_ites += 1;
                        }
                        self.delete_proof_chain();
                    }
                    None => {
                        garbage = false;
                        self.index_gate(gate_idx);
                    }
                }
            }
        }
        let new_rhs = self.gates[gate_idx].rhs.clone();
        self.reconcile_goccs(gate_idx, &old_rhs, &new_rhs);
        if garbage && !unsafe { (*internal_ptr).unsat } {
            self.mark_garbage_gate(gate_idx);
        }
        debug_assert!(self.chain.is_empty());
        {
            let internal = unsafe { &mut *internal_ptr };
            internal.stats.congruence_rw_ites += 1;
        }
    }

    pub fn rewrite_and_gate(
        &mut self,
        gate_idx: usize,
        dst: i32,
        src: i32,
        id1: i64,
        id2: i64,
    ) {
        self.eager_rewrite_and_gate(gate_idx, dst, src, id1, id2);
    }

    pub fn rewrite_xor_gate(&mut self, gate_idx: usize, dst: i32, src: i32) {
        self.eager_rewrite_xor_gate(gate_idx, dst, src);
    }

    pub fn rewrite_ite_gate(&mut self, gate_idx: usize, dst: i32, src: i32) {
        self.eager_rewrite_ite_gate(gate_idx, dst, src);
    }

    pub fn rewrite_gate(
        &mut self,
        gate_idx: usize,
        dst: i32,
        src: i32,
        id1: i64,
        id2: i64,
    ) -> bool {
        match self.gates[gate_idx].tag {
            CongruenceGateType::AndGate => {
                self.eager_rewrite_and_gate(gate_idx, dst, src, id1, id2)
            }
            CongruenceGateType::XorGate => self.eager_rewrite_xor_gate(gate_idx, dst, src),
            CongruenceGateType::IteGate => self.eager_rewrite_ite_gate(gate_idx, dst, src),
        }
        debug_assert!(unsafe { (*self.internal).unsat } || self.lrat_chain.is_empty());
        !unsafe { (*self.internal).unsat }
    }

    // 'rewrite_gates(dst, src, ...)' in the C++ code: rewrite
    // every gate containing 'src' in place (the occurrence lists
    // are reconciled per gate by the rewrite functions, and the
    // 'src' list is cleared at the end, as upstream).
    pub fn rewrite_gates(&mut self, dst: i32, src: i32, id1: i64, id2: i64) -> bool {
        let v = self.vlit(src);
        let todo: Vec<usize> = if v < self.gatetab.len() {
            self.gatetab[v].clone()
        } else {
            Vec::new()
        };
        for gate_idx in todo.iter() {
            let gate_idx = *gate_idx;
            debug_assert!(self.lrat_chain.is_empty());
            if !self.rewrite_gate(gate_idx, dst, src, id1, id2) {
                return false;
            }
        }
        let v = self.vlit(src);
        if v < self.gatetab.len() {
            self.gatetab[v].clear();
        }
        true
    }

    pub fn reset_extraction(&mut self) {
        self.full_watching = true;
        let internal_ptr = self.internal;
        let internal = unsafe { &mut *internal_ptr };
        if !internal.unsat && !internal.propagate() {
            internal.learn_empty_clause();
            return;
        }
        internal.clear_watches();
        internal.connect_watches(false);
    }

    pub fn reset_closure(&mut self) {
        self.scheduled.clear();
        // Gates are owned by 'self.gates' in this port and are
        // dropped here (the C++ code frees them explicitly).
        self.gates.clear();
        self.table.clear();
        for occ in self.gatetab.iter_mut() {
            occ.clear();
        }
        self.gatetab.clear();
        self.garbage.clear();
        self.binaries.clear();
        self.condbin[0].clear();
        self.condbin[1].clear();
        self.condeq[0].clear();
        self.condeq[1].clear();
        self.glargecounts.clear();
        self.gnew_largecounts.clear();
        self.schedule.clear();
        self.lrat_ctx_gate = None;
        // Temporary LRAT clauses are deleted through the proof
        // and freed here (they were only created in LRAT mode).
        if self.sim_mode() || !self.extra_clauses.is_empty() {
            let internal_ptr = self.internal;
            let proof_nonzero = unsafe { (*internal_ptr).proof != 0 };
            let extras = std::mem::take(&mut self.extra_clauses);
            for c in extras.iter() {
                let c = *c;
                if c.is_null() {
                    continue;
                }
                if proof_nonzero {
                    let proof = unsafe { (*internal_ptr).proof }
                        as *mut crate::proof::Proof;
                    let id = unsafe { (*c).id };
                    let lits = unsafe { (*c).lits().to_vec() };
                    unsafe { (*proof).delete_clause(id, false, &lits) };
                }
                unsafe { crate::clause::Clause::free_alloc(c) };
            }
        }
        self.extra_clauses.clear();
    }

    pub fn extract_gates(&mut self) {
        crate::LOG!("congruence extracting gates");
        self.extract_and_gates();
        debug_assert!(unsafe { (*self.internal).unsat } || self.lrat_chain.is_empty());
        debug_assert!(unsafe { (*self.internal).unsat } || self.chain.is_empty());
        if unsafe { (*self.internal).unsat }
            || unsafe { (*self.internal).terminated_asynchronously() }
        {
            return;
        }
        self.extract_xor_gates();
        debug_assert!(unsafe { (*self.internal).unsat } || self.lrat_chain.is_empty());
        debug_assert!(unsafe { (*self.internal).unsat } || self.chain.is_empty());
        if unsafe { (*self.internal).unsat }
            || unsafe { (*self.internal).terminated_asynchronously() }
        {
            return;
        }
        self.extract_ite_gates();
    }
}

/*------------------------------------------------------------------------*/

// Top-level gate extraction ('Internal::extract_gates').

impl Internal {
    pub fn extract_gates(&mut self, remove_units_before_run: bool) -> bool {
        if self.terminated_asynchronously() {
            return false;
        }
        if self.unsat {
            return false;
        }
        if self.opts.congruence == 0 {
            return false;
        }
        if self.level != 0 {
            self.backtrack(0);
        }
        if !self.propagate() {
            self.learn_empty_clause();
            return false;
        }
        if self.congruence_delay.bumpreasons.delay() {
            crate::LOG!(
                "delaying congruence {} more times",
                self.congruence_delay.bumpreasons.limit
            );
            return false;
        }
        // Proof production is ported for LRAT/FRAT and for pure
        // DRAT mode (see the file header): congruence runs in
        // all proof modes, as upstream.  In LRAT/FRAT mode every
        // learned unit/binary is accompanied by a
        // simulation-verified LRAT chain; in pure DRAT mode the
        // same verified resolution derivations are streamed to
        // the DRAT tracer as RUP additions (temporary clauses
        // included, deleted through the proof in
        // 'Closure::reset_closure'), and merges/units whose
        // derivation cannot be produced within the same bounds
        // are skipped exactly as in LRAT mode.
        // 'congruencebinary' is already doing it (and more actually).
        if self.opts.congruencebinaries == 0 {
            if remove_units_before_run {
                self.clear_watches();
                self.mark_satisfied_clauses_as_garbage(); // breaks watches
                self.connect_watches(false);
            }
            let dedup = self.opts.deduplicate;
            self.opts.deduplicate = 1;
            self.mark_duplicated_binary_clauses_as_garbage();
            self.opts.deduplicate = dedup;
        } else if remove_units_before_run {
            // Remove false literals from clauses (makes the
            // technique stronger as long clauses can become binary
            // or ternary).
            self.mark_satisfied_clauses_as_garbage(); // breaks watches
            self.report('.', 0);
        }
        self.stats.congruence_rounds += 1;
        self.clear_watches();
        // MODE_SCOPE_SIMPLIFY(CONGRUENCE) is not ported, as in the
        // other inprocessing modules of this port (the mode bits
        // are not required by the helpers used below at level 0).

        let mut closure = Closure::new(self as *mut Internal);
        closure.init_closure();
        debug_assert!(self.unsat || closure.chain.is_empty());
        debug_assert!(self.unsat || self.lrat_chain.is_empty());
        let initial_old_merged = self.stats.congruent;
        closure.extract_binaries();
        let old_merged = self.stats.congruent;
        debug_assert!(self.unsat || closure.chain.is_empty());
        debug_assert!(self.unsat || self.lrat_chain.is_empty());
        closure.extract_gates();
        debug_assert!(self.unsat || closure.chain.is_empty());
        debug_assert!(self.unsat || self.lrat_chain.is_empty());

        let mut reconnect = true;
        if !self.terminated_asynchronously() {
            closure.reset_extraction(); // reconnect watches
            reconnect = false; // fresh watches
        }
        if !self.unsat && !self.terminated_asynchronously() {
            closure.find_units();
            debug_assert!(self.unsat || closure.chain.is_empty());
            debug_assert!(self.unsat || self.lrat_chain.is_empty());
            if !self.unsat && !self.terminated_asynchronously() {
                closure.find_equivalences();
                debug_assert!(self.unsat || closure.chain.is_empty());
                debug_assert!(self.unsat || self.lrat_chain.is_empty());
                if !self.unsat {
                    let propagated = closure.propagate_units_and_equivalences();
                    debug_assert!(self.unsat || closure.chain.is_empty());
                    if !self.unsat && propagated > 0 && !self.terminated_asynchronously() {
                        closure.forward_subsume_matching_clauses();
                    }
                }
            }
            reconnect = true;
        }
        closure.reset_closure();
        drop(closure);
        if reconnect {
            self.clear_watches();
            self.connect_watches(false);
        }
        if !self.unsat {
            self.propagated2 = 0;
            self.propagated = 0;
        }
        self.reset_occs();
        self.reset_noccs();
        debug_assert!(!self.occurring());
        debug_assert!(self.lrat_chain.is_empty());

        let new_merged = self.stats.congruent;
        crate::PHASE!(
            "congruence-phase",
            self.stats.congruence_rounds,
            "merged {} literals",
            new_merged - old_merged
        );
        if !self.terminated_asynchronously() && !self.unsat && !self.propagate() {
            self.learn_empty_clause();
        }
        let verbose = if self.opts.reportall == 0 && new_merged - old_merged == 0 {
            1
        } else {
            0
        };
        self.report('c', verbose);

        if new_merged == old_merged {
            self.congruence_delay.bumpreasons.bump_delay();
        } else {
            self.congruence_delay.bumpreasons.reduce_delay();
        }
        if initial_old_merged != new_merged {
            self.new_binary_since_dedup = true;
        }
        new_merged != old_merged
    }
}

/*------------------------------------------------------------------------*/
// LRAT proof production, proof-chain handling, debug checks and the
// conditional-equivalence ITE search drivers.
//
// Representative-id chains, temporary clauses, clause rewriting
// for proofs and the proof-chain helpers are ported below.  The
// eager-rewriting merge/unit producers are implemented there on
// top of the simulation helpers near the top of this file (see
// the file header for the remaining deviations).

impl Closure {
    /*--------------------------------------------------------------------*/
    // Representative LRAT ids ('find_representative_lrat' and friends)

    // 'produce_representative_lrat' of the C++ code: collect the
    // representative hop ids along the path from 'lit' to its root
    // into 'self.lrat_chain' (in path order).
    pub fn produce_representative_lrat(&mut self, lit: i32) {
        if !self.sim_mode() {
            return;
        }
        debug_assert!(self.lrat_chain.is_empty());
        let mut res = lit;
        let mut nxt = lit;
        debug_assert!(nxt != self.representative_val(nxt));
        loop {
            res = nxt;
            nxt = self.representative_val(nxt);
            if nxt != res {
                let id = self.representative_id_val(res);
                self.lrat_chain.push(id);
            }
            if nxt == res {
                break;
            }
        }
    }

    pub fn produce_eager_representative_lrat(&mut self, lit: i32) {
        if !self.lrat_mode() {
            return;
        }
        debug_assert!(self.lrat_chain.is_empty());
        let mut res = lit;
        let mut nxt = lit;
        debug_assert!(nxt != self.eager_representative_val(nxt));
        loop {
            res = nxt;
            nxt = self.eager_representative_val(nxt);
            if nxt != res {
                let id = self.eager_representative_id_val(res);
                self.lrat_chain.push(id);
            }
            if nxt == res {
                break;
            }
        }
    }

    // Id of the (compressed) representative clause '(-lit, rep)'.
    // Compresses first (as upstream callers guarantee); 0 if there
    // is no such clause (in particular when 'lit' is a root).
    pub fn find_representative_lrat(&mut self, lit: i32) -> i64 {
        if !self.sim_mode() {
            return 0;
        }
        self.find_representative_and_compress(lit, false);
        if self.representative_val(lit) == lit {
            0
        } else {
            self.representative_id_val(lit)
        }
    }

    pub fn find_eager_representative_lrat(&mut self, lit: i32) -> i64 {
        if !self.lrat_mode() {
            return 0;
        }
        if self.eager_representative_val(lit) == lit {
            0
        } else {
            self.eager_representative_id_val(lit)
        }
    }

    pub fn push_lrat_unit(&mut self, lit: i32) {
        if !unsafe { (*self.internal).lrat } {
            return;
        }
        let internal_ptr = self.internal;
        let internal = unsafe { &*internal_ptr };
        let id = internal.unit_id(lit);
        self.lrat_chain.push(id);
    }

    /*--------------------------------------------------------------------*/
    // LRAT chains for rewriting clauses

    pub fn push_id_on_chain_clause(chain: &mut Vec<i64>, c: *mut Clause) {
        if !c.is_null() {
            chain.push(unsafe { (*c).id });
        }
    }

    pub fn push_id_on_chain_pairs(chain: &mut Vec<i64>, pairs: &[LitClausePair]) {
        for p in pairs.iter() {
            Self::push_id_on_chain_clause(chain, p.clause);
        }
    }

    pub fn push_id_on_chain_optional(chain: &mut Vec<i64>, opt: &MyDummyOptional) {
        if opt.is_present() {
            Self::push_id_on_chain_clause(chain, opt.content.clause);
        }
    }

    pub fn push_id_on_chain_rewrite(chain: &mut Vec<i64>, rewrite: &Rewrite, lit: i32) {
        debug_assert_eq!(lit.abs(), rewrite.src.abs());
        chain.push(if lit == rewrite.src { rewrite.id1 } else { rewrite.id2 });
    }

    // 'produce_lrat_chain_for_rewriting' of the C++ code (ported;
    // note the semantic evaluator above does not rely on it, it
    // builds its chains by simulation instead): extend 'chain'
    // with unit ids, then the clause id (before or after the
    // rewriting ids depending on 'flag'), then the rewriting ids.
    pub fn produce_lrat_chain_for_rewriting(
        &mut self,
        c: *mut Clause,
        rewrite1: Rewrite,
        chain: &mut Vec<i64>,
        flag: bool,
        rewrite2: Rewrite,
        except_lhs: i32,
        except_lhs2: i32,
    ) {
        if c.is_null() {
            return;
        }
        let mut units: Vec<i64> = Vec::new();
        let mut rewriting: Vec<i64> = Vec::new();
        let clits = unsafe { (*c).lits().to_vec() };
        for other in clits.iter() {
            let other = *other;
            if other == except_lhs || other == -except_lhs {
                continue;
            }
            if other == except_lhs2 || other == -except_lhs2 {
                continue;
            }
            let v = unsafe { (*self.internal).val(other) };
            if v < 0 {
                let id = self.unit_clause_id(-other);
                if id != 0 {
                    units.push(id);
                }
            } else if other == rewrite1.src && rewrite1.id1 != 0 {
                Self::push_id_on_chain_rewrite(&mut rewriting, &rewrite1, other);
            } else if other == -rewrite1.src && rewrite1.id2 != 0 {
                Self::push_id_on_chain_rewrite(&mut rewriting, &rewrite1, other);
            } else if other == rewrite2.src && rewrite2.id1 != 0 {
                Self::push_id_on_chain_rewrite(&mut rewriting, &rewrite2, other);
            } else if other == -rewrite2.src && rewrite2.id2 != 0 {
                Self::push_id_on_chain_rewrite(&mut rewriting, &rewrite2, other);
            } else if other != self.find_eager_representative_and_compress(other) {
                let id = self.find_eager_representative_lrat(other);
                if id != 0 {
                    rewriting.push(id);
                }
            }
        }
        for id in units.iter() {
            chain.push(*id);
        }
        if !flag {
            chain.push(unsafe { (*c).id });
        }
        for id in rewriting.iter() {
            if !chain.contains(id) {
                chain.push(*id);
            }
        }
        if flag {
            chain.push(unsafe { (*c).id });
        }
    }

    /*--------------------------------------------------------------------*/
    // Clause rewriting for proofs (unused by evaluation above)

    // Rewrite a clause by the (lazy) representatives, removing
    // falsified literals through their unit clauses unless
    // 'remove_units' is false, excepting 'except_lhs' (and its
    // negation).  Adaptation of upstream 'rewrite_clause' (which
    // uses the eager representatives): on a change a temporary
    // clause with the rewritten literals is created and returned;
    // the original clause is returned when unchanged or when the
    // result is a unit (upstream leaves the chain in
    // 'lrat_chain' then; here the caller's 'lrat_chain' is always
    // restored and the derivation is in the returned temporary /
    // proof).  Returns None for tautologies/satisfied clauses.
    pub fn rewrite_clause(&mut self, c: *mut Clause, except_lhs: i32, remove_units: bool) -> Option<*mut Clause> {
        if c.is_null() {
            return None;
        }
        let saved_chain = std::mem::take(&mut self.lrat_chain);
        let clits = unsafe { (*c).lits().to_vec() };
        let cid = unsafe { (*c).id };
        let mut sim = ResSim::start(cid, &clits);
        let mut ok = sim.is_valid();
        if ok && remove_units {
            for &lit in clits.iter() {
                if lit == except_lhs || lit == -except_lhs {
                    continue;
                }
                if unsafe { (*self.internal).val(lit) } > 0 {
                    ok = false;
                    break;
                }
            }
        }
        if ok {
            for &lit in clits.iter() {
                if lit == except_lhs || lit == -except_lhs {
                    continue;
                }
                let v = unsafe { (*self.internal).val(lit) };
                if v < 0 && remove_units {
                    let uid = self.unit_clause_id(-lit);
                    if uid == 0 || !sim.resolve(uid, &[-lit]) {
                        ok = false;
                        break;
                    }
                } else if !self.sim_rewrite_lit(&mut sim, lit) {
                    ok = false;
                    break;
                }
            }
        }
        if ok && remove_units {
            let current = sim.resolvent().to_vec();
            for lit in current.iter() {
                if *lit == except_lhs || *lit == -except_lhs {
                    continue;
                }
                if unsafe { (*self.internal).val(*lit) } < 0 {
                    let uid = self.unit_clause_id(-*lit);
                    if uid == 0 || !sim.resolve(uid, &[-*lit]) {
                        ok = false;
                        break;
                    }
                }
            }
        }
        self.lrat_chain = saved_chain;
        if !ok {
            return None;
        }
        let final_lits = sim.resolvent().to_vec();
        if final_lits.is_empty() {
            return None;
        }
        let unchanged = final_lits.len() == clits.len()
            && final_lits.iter().all(|l| clits.contains(l));
        if unchanged || final_lits.len() == 1 {
            return Some(c);
        }
        let chain = sim.stored_chain();
        let tmp = self.new_tmp_clause_lits(&final_lits, &chain);
        Some(tmp)
    }

    pub fn rewrite_clauses(&mut self, lits: &mut Vec<LitClausePair>, except_lhs: i32) {
        for pair in lits.iter_mut() {
            if pair.clause.is_null() {
                continue;
            }
            match self.rewrite_clause(pair.clause, except_lhs, true) {
                Some(nc) => pair.clause = nc,
                None => pair.clause = std::ptr::null_mut(),
            }
            if pair.current_lit != 0 {
                pair.current_lit = self.find_eager_representative(pair.current_lit);
            }
        }
    }

    // Write the rewritten clause into 'self.clause' and its
    // derivation chain into 'self.lrat_chain' (upstream
    // 'rewrite_clause_to_clause_vector', lazy-representative
    // adaptation).
    pub fn rewrite_clause_to_clause_vector(&mut self, c: *mut Clause, except: i32) {
        self.clause.clear();
        self.lrat_chain.clear();
        if c.is_null() {
            return;
        }
        let clits = unsafe { (*c).lits().to_vec() };
        let cid = unsafe { (*c).id };
        let mut sim = ResSim::start(cid, &clits);
        let mut ok = sim.is_valid();
        if ok {
            for &lit in clits.iter() {
                if lit == except || lit == -except {
                    continue;
                }
                let v = unsafe { (*self.internal).val(lit) };
                if v > 0 {
                    ok = false;
                    break;
                }
                if v < 0 {
                    let uid = self.unit_clause_id(-lit);
                    if uid == 0 || !sim.resolve(uid, &[-lit]) {
                        ok = false;
                        break;
                    }
                } else if !self.sim_rewrite_lit(&mut sim, lit) {
                    ok = false;
                    break;
                }
            }
        }
        if ok {
            let current = sim.resolvent().to_vec();
            for lit in current.iter() {
                if *lit == except || *lit == -except {
                    continue;
                }
                if unsafe { (*self.internal).val(*lit) } < 0 {
                    let uid = self.unit_clause_id(-*lit);
                    if uid == 0 || !sim.resolve(uid, &[-*lit]) {
                        ok = false;
                        break;
                    }
                }
            }
        }
        if ok {
            self.clause = sim.resolvent().to_vec();
            self.lrat_chain = sim.stored_chain();
        }
    }

    pub fn rewrite_clauses_and_clean(&mut self, lits: &mut Vec<LitClausePair>, except_lhs: i32) {
        let mut kept: Vec<LitClausePair> = Vec::new();
        for mut pair in lits.drain(..) {
            if pair.clause.is_null() {
                continue;
            }
            match self.rewrite_clause(pair.clause, except_lhs, true) {
                Some(nc) => {
                    pair.clause = nc;
                    if pair.current_lit != 0 {
                        pair.current_lit = self.find_eager_representative(pair.current_lit);
                    }
                    kept.push(pair);
                }
                None => continue,
            }
        }
        *lits = kept;
    }

    pub fn rewrite_clauses_and_clean_optional(&mut self, opt: &mut MyDummyOptional, except_lhs: i32) {
        if !opt.is_present() || opt.content.clause.is_null() {
            return;
        }
        match self.rewrite_clause(opt.content.clause, except_lhs, true) {
            Some(nc) => {
                opt.content.clause = nc;
                if opt.content.current_lit != 0 {
                    let cur = opt.content.current_lit;
                    opt.content.current_lit = self.find_eager_representative(cur);
                }
            }
            None => opt.reset(),
        }
    }

    // Upstream 'new_tmp_clause': allocate a temporary clause with
    // the literals in 'clause', deriving it from 'self.lrat_chain'.
    pub fn new_tmp_clause(&mut self, clause: &mut Vec<i32>) -> *mut Clause {
        let chain = std::mem::take(&mut self.lrat_chain);
        self.new_tmp_clause_lits(clause, &chain)
    }

    pub fn maybe_promote_tmp_binary_clause(&mut self, c: *mut Clause) -> Option<*mut Clause> {
        if c.is_null() {
            return Some(c);
        }
        let lits = unsafe { (*c).lits().to_vec() };
        if lits.len() != 2 {
            return Some(c);
        }
        let internal_ptr = self.internal;
        let (v0, v1) = {
            let internal = unsafe { &*internal_ptr };
            (internal.val(lits[0]), internal.val(lits[1]))
        };
        if v0 != 0 || v1 != 0 {
            return Some(c);
        }
        // Already a real clause?
        if let Some(id) = self.real_binary_id(lits[0], lits[1]) {
            let internal = unsafe { &*internal_ptr };
            for &dc in internal.clauses.iter() {
                if unsafe { (*dc).id } == id {
                    return Some(dc);
                }
            }
            return Some(c);
        }
        let chain = vec![unsafe { (*c).id }];
        {
            let internal = unsafe { &mut *internal_ptr };
            internal.lrat_chain = chain;
        }
        match self.add_binary_clause(lits[0], lits[1]) {
            Some(rc) => Some(rc),
            None => match self.real_binary_id(lits[0], lits[1]) {
                Some(id) => {
                    let internal = unsafe { &*internal_ptr };
                    for &dc in internal.clauses.iter() {
                        if unsafe { (*dc).id } == id {
                            return Some(dc);
                        }
                    }
                    Some(c)
                }
                None => Some(c),
            },
        }
    }

    pub fn check_not_tmp_binary_clause(&mut self, c: *mut Clause) {
        debug_assert!(!c.is_null());
        debug_assert_eq!(unsafe { (*c).size }, 2);
        debug_assert!(!self.extra_clauses.contains(&c));
    }

    // Learn a temporary binary clause for proofs, deriving it
    // from 'self.lrat_chain' (upstream 'add_tmp_binary_clause').
    pub fn add_tmp_binary_clause(&mut self, a: i32, b: i32) -> Option<*mut Clause> {
        if a == -b || a == 0 || b == 0 {
            return None;
        }
        if unsafe { (*self.internal).unsat } {
            return None;
        }
        let chain = std::mem::take(&mut self.lrat_chain);
        debug_assert!(!chain.is_empty() || !self.lrat_mode());
        let c = self.new_tmp_clause_lits(&[a, b], &chain);
        Some(c)
    }

    /*--------------------------------------------------------------------*/
    // Proof chains (DRAT/LRAT production for merges)

    // Ported from upstream: allocate a fresh proof id for
    // 'clause' (deduped by the caller), derived from
    // 'self.lrat_chain', which is consumed.  No clause object is
    // created (upstream proof-chain clauses are id-only).
    pub fn check_and_add_to_proof_chain(&mut self, clause: &mut Vec<i32>) -> i64 {
        let internal_ptr = self.internal;
        let internal = unsafe { &mut *internal_ptr };
        internal.clause_id += 1;
        let id = internal.clause_id;
        if internal.proof != 0 {
            let chain = std::mem::take(&mut self.lrat_chain);
            self.record_lrat(clause, &chain);
            let proof = internal.proof as *mut crate::proof::Proof;
            unsafe { (*proof).add_derived_clause_literals(id, true, clause, &chain) };
        }
        id
    }

    // Ported from upstream: dedupe 'unsimplified' (tautologies
    // yield 0), then either delete 'delete_id' through the proof
    // or add the clause to the proof chain and record it in
    // 'self.chain' for 'delete_proof_chain'.
    pub fn simplify_and_add_to_proof_chain(
        &mut self,
        unsimplified: &mut Vec<i32>,
        delete_id: i64,
    ) -> i64 {
        let mut clause: Vec<i32> = Vec::new();
        let mut trivial = false;
        for &lit in unsimplified.iter() {
            if clause.contains(&-lit) {
                trivial = true;
                break;
            }
            if !clause.contains(&lit) {
                clause.push(lit);
            }
        }
        let mut id = 0i64;
        if !trivial {
            if delete_id != 0 {
                let internal_ptr = self.internal;
                let internal = unsafe { &*internal_ptr };
                if internal.proof != 0 {
                    let proof = internal.proof as *mut crate::proof::Proof;
                    unsafe { (*proof).delete_clause(delete_id, true, &clause) };
                }
                self.lrat_chain.clear();
            } else {
                let mut cl = clause.clone();
                id = self.check_and_add_to_proof_chain(&mut cl);
                debug_assert!(id > 0);
                self.add_clause_to_chain(clause, id);
            }
        } else {
            self.lrat_chain.clear();
        }
        id
    }

    pub fn add_clause_to_chain(&mut self, unsimplified: Vec<i32>, id: i64) {
        // Encoding ported from 'add_clause_to_chain': the packed id
        // (high 32 bits, low 32 bits), the literals, and a 0
        // terminator.  Deletion is in 'delete_proof_chain' below.
        self.chain.push(((id >> 32) & 0xFFFF_FFFF) as i32);
        self.chain.push((id & 0xFFFF_FFFF) as i32);
        self.chain.extend_from_slice(&unsimplified);
        self.chain.push(0);
    }

    // Emit deletions (through the proof) for the proof-chain
    // clauses recorded by 'add_clause_to_chain' and clear the
    // chain.  Temporary clauses created by 'new_tmp_clause_lits'
    // are deleted centrally in 'reset_closure' instead, as they
    // may still be referenced by later derivations of this run.
    pub fn delete_proof_chain(&mut self) {
        let internal_ptr = self.internal;
        let proof_nonzero = unsafe { (*internal_ptr).proof != 0 };
        let mut i = 0usize;
        while i + 1 < self.chain.len() {
            let hi = self.chain[i] as i64;
            let lo = self.chain[i + 1] as u32 as i64;
            let id = (hi << 32) | lo;
            i += 2;
            let mut lits: Vec<i32> = Vec::new();
            while i < self.chain.len() && self.chain[i] != 0 {
                lits.push(self.chain[i]);
                i += 1;
            }
            i += 1; // skip terminator
            if proof_nonzero && id != 0 {
                let proof = unsafe { (*internal_ptr).proof } as *mut crate::proof::Proof;
                unsafe { (*proof).delete_clause(id, true, &lits) };
            }
        }
        self.chain.clear();
    }

    // Prove 'unit' from 'pool' by simulation and return the
    // verified stored chain (private helper for the producers
    // below that fill 'self.lrat_chain').
    pub fn prove_unit_chain_from_pool(
        &mut self,
        pool: &[(i64, Vec<i32>)],
        unit: i32,
        extra: &[i32],
    ) -> Option<Vec<i64>> {
        if !self.sim_mode() {
            return None;
        }
        let mut augmented: Vec<(i64, Vec<i32>)> = pool.to_vec();
        let mut ex: Vec<i32> = extra.to_vec();
        ex.push(unit);
        self.augment_pool_all(&mut augmented, &ex);
        let chain = self.prove_unit_from_pool(&augmented, unit)?;
        if self.verify_stored_chain(&[unit], &chain) {
            Some(chain)
        } else {
            None
        }
    }

    // 'add_ite_turned_and_binary_clauses' in the C++ code:
    // supporting binary clauses '(-lhs rhs_i)' of a converted
    // ITE->AND gate for DRAT proofs.  Upstream adds them to the
    // proof chain (deleted by the caller after the merge) and
    // returns early in LRAT mode; here they are proved from the
    // gate's defining clauses by simulation and added through
    // the same proof-chain machinery.
    pub fn add_ite_turned_and_binary_clauses(&mut self, gate_idx: usize) {
        let internal_ptr = self.internal;
        if unsafe { (*internal_ptr).proof } == 0 {
            return;
        }
        if unsafe { (*internal_ptr).lrat } {
            return;
        }
        if self.gates[gate_idx].garbage || self.gates[gate_idx].arity() < 2 {
            return;
        }
        let lhs = self.gates[gate_idx].lhs;
        let pool = self.gate_pool(gate_idx);
        for i in 0..2 {
            let rhs_lit = self.gates[gate_idx].rhs[i];
            if let Some(chain) =
                self.prove_binary_from_pool(&pool, -lhs, rhs_lit, &[lhs, rhs_lit])
            {
                self.lrat_chain = chain;
                let mut unsimplified = vec![-lhs, rhs_lit];
                let _id = self.simplify_and_add_to_proof_chain(&mut unsimplified, 0);
            }
        }
    }

    // 'produce_lrat_for_and_merge' in the C++ code: chains
    // deriving the equivalence binaries of two AND gates with
    // the same rhs.  'extra_reasons_lit' gets the chain for
    // '(h.lhs -g.lhs)' and 'extra_reasons_ulit' the chain for
    // '(-h.lhs g.lhs)' (the shapes 'really_merge_literals'
    // consumes).  Upstream's tautological/degenerated special
    // cases are collapsed into the generic simulation proof
    // here (the defining clauses of converted gates are kept
    // in the pool, so the binaries remain provable; if a proof
    // cannot be produced the caller falls back to
    // 'merge_from_pool' and may skip the merge in proof modes).
    pub fn produce_lrat_for_and_merge(
        &mut self,
        g: usize,
        h: usize,
        extra_reasons_lit: &mut Vec<i64>,
        extra_reasons_ulit: &mut Vec<i64>,
        _remove_units: bool,
    ) {
        if !self.sim_mode() || g == h {
            return;
        }
        let g_lhs = self.gates[g].lhs;
        let h_lhs = self.gates[h].lhs;
        if self.find_representative(g_lhs) == self.find_representative(h_lhs) {
            return;
        }
        let internal_ptr = self.internal;
        let val_g = unsafe { (*internal_ptr).val(g_lhs) };
        if val_g != 0 && val_g == unsafe { (*internal_ptr).val(h_lhs) } {
            return;
        }
        let mut pool = self.gate_pool(g);
        pool.extend(self.gate_pool(h));
        if let Some(chain) =
            self.prove_binary_from_pool(&pool, h_lhs, -g_lhs, &[g_lhs, h_lhs])
        {
            extra_reasons_lit.extend(chain);
        }
        if let Some(chain) =
            self.prove_binary_from_pool(&pool, -h_lhs, g_lhs, &[g_lhs, h_lhs])
        {
            extra_reasons_ulit.extend(chain);
        }
    }

    // 'update_and_gate_unit_build_lrat_chain' in the C++ code:
    // chains for merging an AND gate reduced to arity one
    // ('dst' is the remaining rhs literal): '(dst -lhs)' into
    // 'extra_reasons_lit' and '(-dst lhs)' into
    // 'extra_reasons_ulit', proved from the gate's clauses.
    pub fn update_and_gate_unit_build_lrat_chain(
        &mut self,
        g: usize,
        _src: i32,
        _id1: i64,
        _id2: i64,
        dst: i32,
        extra_reasons_lit: &mut Vec<i64>,
        extra_reasons_ulit: &mut Vec<i64>,
    ) {
        if !self.sim_mode() {
            return;
        }
        let lhs = self.gates[g].lhs;
        if lhs == dst {
            return;
        }
        if self.find_representative(lhs) == self.find_representative(dst) {
            return;
        }
        let pool = self.gate_pool(g);
        if let Some(chain) =
            self.prove_binary_from_pool(&pool, dst, -lhs, &[lhs, dst])
        {
            extra_reasons_lit.extend(chain);
        }
        if let Some(chain) =
            self.prove_binary_from_pool(&pool, -dst, lhs, &[lhs, dst])
        {
            extra_reasons_ulit.extend(chain);
        }
    }

    // 'learn_congruence_unit_falsifies_lrat_chain' in the C++
    // code: fill 'self.lrat_chain' with a verified chain
    // deriving 'unit' from the (falsified/clashing) AND gate;
    // the caller then learns the unit through
    // 'learn_unit_with_chain_fallback'.
    pub fn learn_congruence_unit_falsifies_lrat_chain(
        &mut self,
        g: usize,
        _src: i32,
        _dst: i32,
        _clashing: i32,
        _falsified: i32,
        unit: i32,
    ) {
        self.lrat_chain.clear();
        if !self.sim_mode() {
            return;
        }
        let lhs = self.gates[g].lhs;
        let mut extra: Vec<i32> = self.gates[g].rhs.clone();
        extra.push(lhs);
        extra.push(unit);
        let pool = self.gate_pool(g);
        if let Some(chain) = self.prove_unit_chain_from_pool(&pool, unit, &extra) {
            self.lrat_chain = chain;
        }
    }

    // 'learn_congruence_unit_when_lhs_set' in the C++ code:
    // fill 'self.lrat_chain' with a verified chain deriving
    // '-dst' (the remaining input) when the AND gate's LHS is
    // false ('dst' is 'rhs[0]' at the call site upstream).
    pub fn learn_congruence_unit_when_lhs_set(
        &mut self,
        g: usize,
        _src: i32,
        _id1: i64,
        _id2: i64,
        dst: i32,
    ) {
        self.lrat_chain.clear();
        if !self.sim_mode() {
            return;
        }
        let lhs = self.gates[g].lhs;
        let pool = self.gate_pool(g);
        if let Some(chain) =
            self.prove_unit_chain_from_pool(&pool, -dst, &[lhs, dst])
        {
            self.lrat_chain = chain;
        }
    }

    // 'produce_lrat_chain_for_xor_merge' in the C++ code:
    // chains deriving '(-lhs1 lhs2)' into 'to_lrat' and
    // '(lhs1 -lhs2)' into 'back_lrat' from the two XOR gates'
    // defining clauses (upstream resolves the sign patterns
    // pairwise; here the binaries are proved by saturation
    // from the pooled clauses and verified).
    pub fn produce_lrat_chain_for_xor_merge(
        &mut self,
        g: usize,
        lhs1: i32,
        clauses2: &[LitClausePair],
        lhs2: i32,
        to_lrat: &mut Vec<i64>,
        back_lrat: &mut Vec<i64>,
    ) {
        if !self.sim_mode() || lhs1 == lhs2 {
            return;
        }
        let mut pool = self.gate_pool(g);
        for pair in clauses2.iter() {
            if !pair.clause.is_null() {
                pool.push((
                    unsafe { (*pair.clause).id },
                    unsafe { (*pair.clause).lits().to_vec() },
                ));
            }
        }
        if let Some(chain) =
            self.prove_binary_from_pool(&pool, -lhs1, lhs2, &[lhs1, lhs2])
        {
            to_lrat.extend(chain);
        }
        if let Some(chain) =
            self.prove_binary_from_pool(&pool, lhs1, -lhs2, &[lhs1, lhs2])
        {
            back_lrat.extend(chain);
        }
    }

    // 'add_xor_shrinking_proof_chain' in the C++ code: after
    // 'pivot' was cancelled twice from an XOR gate, materialise
    // the shrunk gate's defining clauses by resolving the
    // original clauses (upstream: pairwise on 'pivot', with
    // supporting proof-chain clauses in DRAT mode deleted by
    // the caller).  Here each pattern clause of the shrunk gate
    // is proved from the original pool (representative hops for
    // the cancelled variable included) and materialised as a
    // temporary clause; the gate's reason list is replaced only
    // if every pattern was proved.
    pub fn add_xor_shrinking_proof_chain(&mut self, gate_idx: usize, pivot: i32) {
        if !self.sim_mode() {
            return;
        }
        if self.gates[gate_idx].garbage {
            return;
        }
        let lhs = self.gates[gate_idx].lhs;
        let rhs = self.gates[gate_idx].rhs.clone();
        if rhs.is_empty() || rhs.len() > 20 {
            return;
        }
        let pool = self.gate_pool(gate_idx);
        if pool.is_empty() {
            return;
        }
        let mut initial: Vec<i32> = vec![-lhs];
        initial.extend(rhs.iter().copied());
        let parity = parity_lits(&initial);
        let max_size = pool
            .iter()
            .map(|(_, clause_lits)| clause_lits.len())
            .max()
            .unwrap_or(2)
            .max(initial.len());
        let mut new_pairs: Vec<LitClausePair> = Vec::new();
        let arity = rhs.len();
        for mask in 0..(1usize << arity) {
            let mut clause: Vec<i32> = vec![-lhs];
            for (i, &var) in rhs.iter().enumerate() {
                clause.push(if (mask >> i) & 1 == 1 { -var } else { var });
            }
            if parity_lits(&clause) != parity {
                continue;
            }
            let mut augmented = pool.clone();
            self.augment_pool_all(&mut augmented, &[lhs, pivot]);
            let chain = match self.prove_from_pool(&augmented, &clause, max_size) {
                Some(chain) => chain,
                None => return,
            };
            if !self.verify_stored_chain(&clause, &chain) {
                return;
            }
            let c = self.new_tmp_clause_lits(&clause, &chain);
            if c.is_null() {
                return;
            }
            new_pairs.push(LitClausePair::new(0, c));
        }
        if !new_pairs.is_empty() {
            self.gates[gate_idx].pos_lhs_ids = new_pairs;
        }
    }

    // 'add_ite_matching_proof_chain' in the C++ code: chains
    // for merging two ITE gates over the same rhs:
    // '(lhs2 -lhs1)' into 'reasons1' and '(-lhs2 lhs1)' into
    // 'reasons2' (the shapes 'really_merge_literals' consumes
    // for 'lit = lhs1', 'other = lhs2'), proved from both
    // gates' defining clauses.  Upstream's degenerated-flag
    // special cases are collapsed into the generic proof.
    pub fn add_ite_matching_proof_chain(
        &mut self,
        g: usize,
        h: usize,
        lhs1: i32,
        lhs2: i32,
        reasons1: &mut Vec<i64>,
        reasons2: &mut Vec<i64>,
    ) {
        if !self.sim_mode() || lhs1 == lhs2 {
            return;
        }
        let mut pool = self.gate_pool(g);
        pool.extend(self.gate_pool(h));
        let mut extra: Vec<i32> = Vec::new();
        extra.extend(self.gates[g].rhs.iter().copied());
        extra.push(lhs1);
        extra.push(lhs2);
        if let Some(chain) =
            self.prove_binary_from_pool(&pool, lhs2, -lhs1, &extra)
        {
            reasons1.extend(chain);
        }
        if let Some(chain) =
            self.prove_binary_from_pool(&pool, -lhs2, lhs1, &extra)
        {
            reasons2.extend(chain);
        }
    }

    // 'simplify_unit_xor_lrat_clauses' in the C++ code: rewrite
    // the source clauses (excepting 'lhs') until one becomes a
    // unit, leaving it in 'self.clause'/'self.lrat_chain'.
    pub fn simplify_unit_xor_lrat_clauses(
        &mut self,
        source: &[LitClausePair],
        lhs: i32,
    ) {
        if !self.lrat_mode() {
            return;
        }
        self.clause.clear();
        self.lrat_chain.clear();
        for pair in source.iter() {
            if pair.clause.is_null() {
                continue;
            }
            self.rewrite_clause_to_clause_vector(pair.clause, lhs);
            if !self.lrat_chain.is_empty() {
                break;
            }
        }
    }

    // 'simplify_and_sort_xor_lrat_clauses' in the C++ code:
    // rewrite every source clause (excepting 'lhs') into
    // 'target' (dropping tautologies) and sort the targets by
    // their XOR reason number.
    pub fn simplify_and_sort_xor_lrat_clauses(
        &mut self,
        source: &[LitClausePair],
        target: &mut Vec<LitClausePair>,
        lhs: i32,
        except2: i32,
        flip: bool,
    ) {
        if !self.sim_mode() {
            return;
        }
        for pair in source.iter() {
            if pair.clause.is_null() {
                continue;
            }
            if let Some(c) = self.rewrite_clause(pair.clause, lhs, true) {
                target.push(LitClausePair::new(0, c));
            }
        }
        self.gate_sort_lrat_reasons(target, lhs, except2, flip);
    }

    // 'gate_sort_lrat_reasons' (single clause) in the C++ code:
    // sort the clause literals by variable excepting 'lhs' and
    // 'except2' (which sort last, positive before negative for
    // 'except2', then 'lhs') and store the XOR reason number
    // in 'current_lit'.
    pub fn gate_sort_lrat_reasons_pair(
        &mut self,
        pair: &mut LitClausePair,
        lhs: i32,
        except2: i32,
        flip: bool,
    ) {
        if pair.clause.is_null() {
            pair.current_lit = 0;
            return;
        }
        let mut lits = unsafe { (*pair.clause).lits().to_vec() };
        let rank = |lit: i32, closure: &Self| -> i64 {
            let res: i64 = if except2 != 0 && lit.abs() == except2.abs() {
                1 - (lit > 0) as i64
            } else if lit.abs() == lhs.abs() {
                3 - (lit > 0) as i64
            } else {
                closure.vlit(lit) as i64 + 2
            };
            -res
        };
        lits.sort_by_key(|&lit| rank(lit, self));
        pair.current_lit = self.number_from_xor_reason(&lits, lhs, except2, flip) as u32 as i32;
    }

    // 'gate_sort_lrat_reasons' (list) in the C++ code: sort
    // every pair, then the list by descending reason number.
    pub fn gate_sort_lrat_reasons(
        &mut self,
        xs: &mut Vec<LitClausePair>,
        lhs: i32,
        except2: i32,
        flip: bool,
    ) {
        if xs.is_empty() {
            return;
        }
        for pair in xs.iter_mut() {
            self.gate_sort_lrat_reasons_pair(pair, lhs, except2, flip);
        }
        xs.sort_by(|a, b| b.current_lit.cmp(&a.current_lit));
    }

    // 'produce_ite_merge_then_else_reasons' in the C++ code:
    // for an ITE gate whose branches became equal ('dst'),
    // chains deriving '(dst -lhs)' into 'reasons_implication'
    // and '(-dst lhs)' into 'reasons_back' (the shapes for
    // merging 'lhs' with 'dst'), proved from the gate clauses.
    pub fn produce_ite_merge_then_else_reasons(
        &mut self,
        g: usize,
        dst: i32,
        _src: i32,
        reasons_implication: &mut Vec<i64>,
        reasons_back: &mut Vec<i64>,
    ) {
        if !self.sim_mode() {
            return;
        }
        let lhs = self.gates[g].lhs;
        if self.find_eager_representative(lhs) == dst {
            return;
        }
        let pool = self.gate_pool(g);
        let mut extra: Vec<i32> = self.gates[g].rhs.clone();
        extra.push(lhs);
        if let Some(chain) =
            self.prove_binary_from_pool(&pool, dst, -lhs, &extra)
        {
            reasons_implication.extend(chain);
        }
        if let Some(chain) =
            self.prove_binary_from_pool(&pool, -dst, lhs, &extra)
        {
            reasons_back.extend(chain);
        }
    }

    // 'produce_ite_merge_lhs_then_else_reasons' in the C++ code:
    // an ITE gate where one branch rewrote to '-lhs' learns the
    // 'unit' (the negated condition when the then-branch matched,
    // the condition when the else-branch matched) and merges
    // 'lhs' with the other branch.  Both steps are proved from
    // the gate's defining clauses here (the unit first, as
    // upstream); returns true iff the gate is consumed.
    pub fn produce_ite_merge_lhs_then_else_reasons(
        &mut self,
        g: usize,
        rewriting_then: bool,
        unit: i32,
    ) -> bool {
        if self.gates[g].garbage || self.gates[g].arity() != 3 {
            return false;
        }
        let lhs = self.gates[g].lhs;
        let rhs = self.gates[g].rhs.clone();
        let lit_to_merge = if rewriting_then { rhs[2] } else { rhs[1] };
        if self.sim_mode() {
            let pool = self.gate_pool(g);
            let mut extra = rhs.clone();
            extra.push(lhs);
            extra.push(unit);
            self.prove_and_learn_unit_from_pool(&pool, unit, &extra);
        } else {
            self.lrat_chain.clear();
            self.learn_congruence_unit(unit);
        }
        if unsafe { (*self.internal).unsat } {
            return true;
        }
        let mut imp: Vec<i64> = Vec::new();
        let mut back: Vec<i64> = Vec::new();
        if self.sim_mode() {
            let pool = self.gate_pool(g);
            let mut extra = rhs.clone();
            extra.push(lhs);
            if let Some(chain) =
                self.prove_binary_from_pool(&pool, lit_to_merge, -lhs, &extra)
            {
                imp.extend(chain);
            }
            if let Some(chain) =
                self.prove_binary_from_pool(&pool, -lit_to_merge, lhs, &extra)
            {
                back.extend(chain);
            }
        }
        let merged = self.merge_from_chains(lhs, lit_to_merge, &imp, &back) || {
            let pool = self.gate_pool(g);
            if self.sim_mode() {
                self.merge_from_pool(lhs, lit_to_merge, &pool)
            } else {
                self.merge_literals(lhs, lit_to_merge)
            }
        };
        if merged {
            let internal_ptr = self.internal;
            let internal = unsafe { &mut *internal_ptr };
            internal.stats.congruence_unary += 1;
            internal.stats.congruence_unary_ite += 1;
        }
        true
    }

    // 'produce_ite_merge_rhs_cond' in the C++ code: fill
    // 'self.lrat_chain' with a verified chain deriving the
    // unit '-else_lit' from the gate 'lhs = lhs ? -else : else'
    // (resp. its negation); the caller learns that unit.
    pub fn produce_ite_merge_rhs_cond(&mut self, g: usize, else_lit: i32, lhs: i32) {
        self.lrat_chain.clear();
        if !self.sim_mode() {
            return;
        }
        let pool = self.gate_pool(g);
        let mut extra: Vec<i32> = self.gates[g].rhs.clone();
        extra.push(lhs);
        if let Some(chain) =
            self.prove_unit_chain_from_pool(&pool, -else_lit, &extra)
        {
            self.lrat_chain = chain;
        }
    }

    // 'simplify_ite_gate_produce_unit_lrat' in the C++ code:
    // fill 'self.lrat_chain' with a verified chain deriving
    // 'lit' from the two reason clauses 'idx1'/'idx2' (both
    // branches set); the caller learns the unit.
    pub fn simplify_ite_gate_produce_unit_lrat(
        &mut self,
        g: usize,
        lit: i32,
        idx1: usize,
        idx2: usize,
    ) {
        self.prove_unit_chain_from_subset(g, &[idx1, idx2], lit);
    }

    // 'produce_lrat_for_ite_merge_same_then_else_lrat' in the
    // C++ code: rewrite the four ITE reason clauses and push
    // their ids (then/else implications and their reverses).
    // Retained for parity with the C++ API; the eager trivial-
    // ITE merge in this port proves its binaries by simulation
    // from the (rewritten) clauses instead of consuming these
    // raw clause ids as chains.
    pub fn produce_lrat_for_ite_merge_same_then_else_lrat(
        &mut self,
        clauses: &mut Vec<LitClausePair>,
        reasons_implication: &mut Vec<i64>,
        reasons_back: &mut Vec<i64>,
    ) {
        self.rewrite_clauses_and_clean(clauses, 0);
        if clauses.len() == 4 {
            debug_assert!(!clauses[0].clause.is_null());
            debug_assert!(!clauses[1].clause.is_null());
            debug_assert!(!clauses[2].clause.is_null());
            debug_assert!(!clauses[3].clause.is_null());
            reasons_implication.push(unsafe { (*clauses[0].clause).id });
            reasons_implication.push(unsafe { (*clauses[2].clause).id });
            reasons_back.push(unsafe { (*clauses[1].clause).id });
            reasons_back.push(unsafe { (*clauses[3].clause).id });
        }
    }

    // 'simplify_ite_gate_then_else_set' in the C++ code: chains
    // for merging 'lhs' with the condition when both branches
    // are set (then true/else false): '(cond -lhs)' into
    // 'reasons_implication' and '(-cond lhs)' into
    // 'reasons_back', proved from clauses 'idx1'/'idx2'.
    pub fn simplify_ite_gate_then_else_set(
        &mut self,
        g: usize,
        reasons_implication: &mut Vec<i64>,
        reasons_back: &mut Vec<i64>,
        idx1: usize,
        idx2: usize,
    ) {
        if !self.sim_mode() {
            return;
        }
        let lhs = self.gates[g].lhs;
        let cond = self.gates[g].rhs[0];
        let mut pool: Vec<(i64, Vec<i32>)> = Vec::new();
        for &idx in [idx1, idx2].iter() {
            if let Some(pair) = self.gates[g].pos_lhs_ids.get(idx) {
                if !pair.clause.is_null() {
                    pool.push((
                        unsafe { (*pair.clause).id },
                        unsafe { (*pair.clause).lits().to_vec() },
                    ));
                }
            }
        }
        let mut extra: Vec<i32> = self.gates[g].rhs.clone();
        extra.push(lhs);
        if let Some(chain) =
            self.prove_binary_from_pool(&pool, cond, -lhs, &extra)
        {
            reasons_implication.extend(chain);
        }
        if let Some(chain) =
            self.prove_binary_from_pool(&pool, -cond, lhs, &extra)
        {
            reasons_back.extend(chain);
        }
    }

    // 'simplify_ite_gate_condition_set' in the C++ code: chains
    // for merging 'lhs' with the selected branch when the
    // condition is set: '(branch -lhs)' into 'reasons_lrat' and
    // '(-branch lhs)' into 'reasons_back_lrat', proved from
    // clauses 'idx1'/'idx2'.
    pub fn simplify_ite_gate_condition_set(
        &mut self,
        g: usize,
        reasons_lrat: &mut Vec<i64>,
        reasons_back_lrat: &mut Vec<i64>,
        idx1: usize,
        idx2: usize,
    ) {
        if !self.sim_mode() {
            return;
        }
        debug_assert!(idx1 == 0 || idx1 == 2);
        let lhs = self.gates[g].lhs;
        let branch = if idx1 == 0 {
            self.gates[g].rhs[1]
        } else {
            self.gates[g].rhs[2]
        };
        let mut pool: Vec<(i64, Vec<i32>)> = Vec::new();
        for &idx in [idx1, idx2].iter() {
            if let Some(pair) = self.gates[g].pos_lhs_ids.get(idx) {
                if !pair.clause.is_null() {
                    pool.push((
                        unsafe { (*pair.clause).id },
                        unsafe { (*pair.clause).lits().to_vec() },
                    ));
                }
            }
        }
        let mut extra: Vec<i32> = self.gates[g].rhs.clone();
        extra.push(lhs);
        if let Some(chain) =
            self.prove_binary_from_pool(&pool, branch, -lhs, &extra)
        {
            reasons_lrat.extend(chain);
        }
        if let Some(chain) =
            self.prove_binary_from_pool(&pool, -branch, lhs, &extra)
        {
            reasons_back_lrat.extend(chain);
        }
    }

    /*--------------------------------------------------------------------*/
    // Forward subsumption after merging

    // 'forward_subsume_matching_clauses' of the C++ code: after
    // merging, clauses containing merged variables may become
    // subsumed by other clauses under the representatives; find
    // and subsume them (smallest first).  Ported faithfully, with
    // two defensive guards where upstream relies on assertions
    // (skipping garbage candidates/subsumers).
    pub fn forward_subsume_matching_clauses(&mut self) {
        self.reset_closure();
        let max_var = unsafe { (*self.internal).max_var };
        let mut matchable = vec![0i8; max_var as usize + 1];
        for idx in 1..=max_var {
            let active = unsafe { (*self.internal).active(idx) };
            if !active {
                self.find_representative_and_compress_no_proofs(idx);
                continue;
            }
            let lit = idx;
            let repr = self.find_representative_and_compress_no_proofs(lit);
            if lit == repr {
                continue;
            }
            matchable[idx as usize] = 1;
            matchable[repr.abs() as usize] = 1;
        }
        let mut candidates: Vec<*mut Clause> = Vec::new();
        let nclauses = unsafe { (*self.internal).clauses.len() };
        for cidx in 0..nclauses {
            let c = unsafe { (&(*self.internal).clauses)[cidx] };
            if unsafe { (*c).garbage() } {
                continue;
            }
            if unsafe { (*c).redundant() } {
                continue;
            }
            if unsafe { (*c).size } == 2 {
                continue;
            }
            debug_assert!(unsafe { (*self.internal).analyzed.is_empty() });
            let mut contains_matchable = false;
            for &lit in unsafe { (*c).lits() } {
                let v = unsafe { (*self.internal).val(lit) };
                if v < 0 {
                    continue;
                }
                if v > 0 {
                    crate::LOG!(c, "mark satisfied (forward subsume)");
                    unsafe { (*self.internal).mark_garbage(c) };
                    break;
                }
                if !contains_matchable && matchable[lit.abs() as usize] != 0 {
                    contains_matchable = true;
                }
                let repr = self.find_representative_and_compress_no_proofs(lit);
                debug_assert_eq!(unsafe { (*self.internal).val(repr) }, 0);
                if self.marked_val(repr) != 0 {
                    continue;
                }
                if self.marked_val(-repr) != 0 {
                    crate::LOG!(c, "matches both in forward subsume");
                    unsafe { (*self.internal).mark_garbage(c) };
                    break;
                }
                *self.marked(repr) = 1;
                unsafe { (*self.internal).analyzed.push(repr) };
            }
            for aidx in 0..unsafe { (*self.internal).analyzed.len() } {
                let lit = unsafe { (&(*self.internal).analyzed)[aidx] };
                *self.marked(lit) = 0;
            }
            unsafe { (*self.internal).analyzed.clear() };
            if unsafe { (*c).garbage() } {
                continue;
            }
            if !contains_matchable {
                continue;
            }
            candidates.push(c);
        }
        candidates.sort_by_key(|&c| unsafe { (*c).size });
        unsafe { (*self.internal).init_occs() };
        for &c in candidates.iter() {
            if unsafe { (*self.internal).terminated_asynchronously() } {
                break;
            }
            if unsafe { (*c).garbage() } {
                continue;
            }
            self.find_subsuming_clause(c);
        }
    }

    // Upstream 'Closure::subsume_clause' used by forward
    // subsumption (stats-faithful; the pre-existing copy above is
    // kept for the binary deduplication path).
    pub fn subsume_clause_forward(&mut self, subsuming: *mut Clause, subsumed: *mut Clause) {
        let internal_ptr = self.internal;
        let internal = unsafe { &mut *internal_ptr };
        internal.stats.subsumed += 1;
        if unsafe { (*subsumed).redundant() } {
            internal.stats.subsumed_redundant += 1;
        } else {
            internal.stats.subsumed_irredundant += 1;
        }
        crate::LOG!(subsumed, "subsumed (forward)");
        debug_assert!(unsafe { (*subsuming).size } <= unsafe { (*subsumed).size });
        if unsafe { (*subsumed).redundant() } || !unsafe { (*subsuming).redundant() } {
            internal.mark_garbage(subsumed);
            return;
        }
        crate::LOG!("turning redundant subsuming clause into irredundant clause (forward)");
        unsafe {
            (*subsuming).set_redundant(false);
        }
        if internal.proof != 0 {
            let proof = internal.proof as *mut crate::proof::Proof;
            let id = unsafe { (*subsuming).id };
            unsafe { (*proof).strengthen(id) };
        }
        internal.mark_garbage(subsumed);
        internal.stats.clauses_now_irr += 1;
        internal.stats.clauses_irredundant += 1;
        internal.stats.irredundant_literals += unsafe { (*subsuming).size } as i64;
        debug_assert!(internal.stats.clauses_now_red > 0);
        internal.stats.clauses_now_red -= 1;
        debug_assert!(internal.stats.clauses_redundant > 0);
        internal.stats.clauses_redundant -= 1;
    }

    // 'find_subsuming_clause' of the C++ code.  Occurrence lists
    // start empty here; clauses that are not subsumed are added
    // to the occurrence list of their least occurring literal.
    pub fn find_subsuming_clause(&mut self, subsumed: *mut Clause) -> bool {
        debug_assert!(!unsafe { (*subsumed).garbage() });
        let internal_ptr = self.internal;
        for &lit in unsafe { (*subsumed).lits() } {
            let repr_lit = self.find_representative_already_compressed(lit);
            let repr_val = unsafe { (*internal_ptr).val(repr_lit) };
            debug_assert!(repr_val <= 0);
            if repr_val < 0 {
                continue;
            }
            if self.marked_val(repr_lit) != 0 {
                continue;
            }
            debug_assert_eq!(self.marked_val(-repr_lit), 0);
            *self.marked(repr_lit) = 1;
        }
        let mut least_occurring_lit = 0i32;
        let mut count_least = usize::MAX;
        let mut subsuming: *mut Clause = std::ptr::null_mut();
        'outer: for &lit in unsafe { (*subsumed).lits() } {
            let repr_lit = self.find_representative_already_compressed(lit);
            let occs_len = {
                let internal = unsafe { &mut *internal_ptr };
                internal.occs(repr_lit).len()
            };
            let count = occs_len;
            if count < count_least {
                count_least = count;
                least_occurring_lit = repr_lit;
            }
            for oidx in 0..occs_len {
                let d = {
                    let internal = unsafe { &mut *internal_ptr };
                    internal.occs(repr_lit)[oidx]
                };
                if d == subsumed || unsafe { (*d).garbage() } {
                    continue;
                }
                if !unsafe { (*subsumed).redundant() } && unsafe { (*d).redundant() } {
                    continue;
                }
                let mut all_marked = true;
                for &other in unsafe { (*d).lits() } {
                    let v = unsafe { (*internal_ptr).val(other) };
                    if v < 0 {
                        continue;
                    }
                    debug_assert_eq!(v, 0);
                    let repr_other =
                        self.find_representative_already_compressed(other);
                    if self.marked_val(repr_other) == 0 {
                        all_marked = false;
                        break;
                    }
                }
                if all_marked {
                    subsuming = d;
                    break 'outer;
                }
            }
        }
        debug_assert_ne!(least_occurring_lit, 0);
        for &lit in unsafe { (*subsumed).lits() } {
            let repr_lit = self.find_representative_already_compressed(lit);
            let v = unsafe { (*internal_ptr).val(lit) };
            if v == 0 {
                *self.marked(repr_lit) = 0;
            }
        }
        if !subsuming.is_null() {
            crate::LOG!(subsumed, "subsumed by forward matching");
            self.subsume_clause_forward(subsuming, subsumed);
            unsafe {
                (*internal_ptr).stats.congruence_subsumed += 1;
            }
            true
        } else {
            let internal = unsafe { &mut *internal_ptr };
            internal.occs(least_occurring_lit).push(subsumed);
            false
        }
    }

    // Debug-only implied-gate checks ('check_*' in the C++ code).
    // Upstream verifies the candidate clauses with the external
    // solution checker ('external->check_learned_clause'), which
    // is not ported anywhere in this Rust port (see the TODOs in
    // 'minimize.rs'/'shrink.rs'); the proof add/delete emission
    // of 'check_ternary' is likewise skipped.  What is ported
    // here is the bookkeeping (building 'internal->clause') plus
    // a bounded semantic verifier for the gate-local candidates:
    // 'check_clause_implied_by_pool' brute-forces assignments to
    // the variables of the gate's defining clauses (capped at 20
    // variables) and asserts that no assignment falsifying the
    // candidate satisfies all of them.  All checks are gated on
    // 'opts.check' and disabled in LRAT mode, as upstream.

    // Defining-clause pool for the semantic checks: the gate's
    // reason clauses, or (when none are stored, as for ITE gates
    // extracted without LRAT) the database clauses over the
    // gate's variables.
    pub fn gate_check_pool(&self, gate_idx: usize) -> Vec<(i64, Vec<i32>)> {
        let pool = self.gate_pool(gate_idx);
        if !pool.is_empty() {
            return pool;
        }
        let g = &self.gates[gate_idx];
        let mut vars: Vec<i32> = vec![g.lhs.abs()];
        for &lit in g.rhs.iter() {
            let var = lit.abs();
            if !vars.contains(&var) {
                vars.push(var);
            }
        }
        let internal_ptr = self.internal;
        let internal = unsafe { &*internal_ptr };
        let mut res: Vec<(i64, Vec<i32>)> = Vec::new();
        for &c in internal.clauses.iter() {
            if unsafe { (*c).garbage() } {
                continue;
            }
            let lits = unsafe { (*c).lits().to_vec() };
            if lits.iter().all(|lit| vars.contains(&lit.abs())) {
                res.push((unsafe { (*c).id }, lits));
            }
        }
        res
    }

    // Assert (in debug builds) that 'candidate' is a semantic
    // consequence of 'pool': brute force over at most 20
    // variables, skipping larger checks.
    pub fn check_clause_implied_by_pool(&self, pool: &[(i64, Vec<i32>)], candidate: &[i32]) {
        let mut vars: Vec<i32> = Vec::new();
        for &lit in candidate.iter() {
            let var = lit.abs();
            if !vars.contains(&var) {
                vars.push(var);
            }
        }
        for (_, clause_lits) in pool.iter() {
            for &lit in clause_lits.iter() {
                let var = lit.abs();
                if !vars.contains(&var) {
                    vars.push(var);
                }
            }
        }
        if vars.len() > 20 {
            return;
        }
        let n = vars.len();
        for mask in 0..(1u64 << n) {
            let value_of = |lit: i32| -> bool {
                // Value of the literal under 'mask' (bit i set:
                // 'vars[i]' is true).
                let pos = vars.iter().position(|&v| v == lit.abs()).unwrap();
                let var_true = (mask >> pos) & 1 == 1;
                if lit > 0 { var_true } else { !var_true }
            };
            // Only assignments falsifying the candidate matter.
            if candidate.iter().any(|&lit| value_of(lit)) {
                continue;
            }
            let all_satisfied = pool
                .iter()
                .all(|(_, clause_lits)| clause_lits.iter().any(|&lit| value_of(lit)));
            debug_assert!(
                !all_satisfied,
                "candidate {:?} is not implied by gate clauses {:?}",
                candidate,
                pool.iter().map(|(_, lits)| lits.clone()).collect::<Vec<_>>()
            );
            if all_satisfied {
                return;
            }
        }
    }

    pub fn check_and_gate_implied(&mut self, gate_idx: usize) {
        if self.gates[gate_idx].garbage {
            return;
        }
        debug_assert_eq!(self.gates[gate_idx].tag, CongruenceGateType::AndGate);
        if self.lrat_mode() {
            // Structural asserts of the C++ code, adapted: a
            // normal AND gate has its long clause, degenerated
            // ones are flagged as such.
            debug_assert!(
                self.gates[gate_idx].degenerated_gate != SPECIAL_NORMAL
                    || self.gates[gate_idx].neg_lhs_id.is_present()
                    || !self.gates[gate_idx].pos_lhs_ids.is_empty()
            );
            return;
        }
        if unsafe { (*self.internal).opts.check } == 0 {
            return;
        }
        let pool = self.gate_check_pool(gate_idx);
        if pool.is_empty() {
            return;
        }
        let lhs = self.gates[gate_idx].lhs;
        let rhs = self.gates[gate_idx].rhs.clone();
        for other in rhs.iter() {
            self.check_clause_implied_by_pool(&pool, &[-lhs, *other]);
        }
    }

    pub fn check_xor_gate_implied(&mut self, gate_idx: usize) {
        if self.gates[gate_idx].garbage {
            return;
        }
        debug_assert_eq!(self.gates[gate_idx].tag, CongruenceGateType::XorGate);
        if self.lrat_mode() {
            return;
        }
        if unsafe { (*self.internal).opts.check } == 0 {
            return;
        }
        let arity = self.gates[gate_idx].arity();
        if arity > 10 {
            return;
        }
        let pool = self.gate_check_pool(gate_idx);
        if pool.is_empty() {
            return;
        }
        let lhs = self.gates[gate_idx].lhs;
        let rhs = self.gates[gate_idx].rhs.clone();
        let mut initial: Vec<i32> = vec![-lhs];
        initial.extend(rhs.iter().copied());
        let parity = parity_lits(&initial);
        for mask in 0..(1usize << arity) {
            let mut clause: Vec<i32> = vec![-lhs];
            for (i, &var) in rhs.iter().enumerate() {
                clause.push(if (mask >> i) & 1 == 1 { -var } else { var });
            }
            if parity_lits(&clause) == parity {
                self.check_clause_implied_by_pool(&pool, &clause);
            }
        }
    }

    pub fn check_ite_gate_implied(&mut self, gate_idx: usize) {
        if self.gates[gate_idx].garbage {
            return;
        }
        debug_assert_eq!(self.gates[gate_idx].tag, CongruenceGateType::IteGate);
        if self.lrat_mode() {
            return;
        }
        let lhs = self.gates[gate_idx].lhs;
        let rhs = self.gates[gate_idx].rhs.clone();
        if rhs.len() == 3 {
            self.check_ite_implied(lhs, rhs[0], rhs[1], rhs[2]);
        }
    }

    pub fn check_ite_lrat_reasons(&mut self, gate_idx: usize) {
        if self.gates[gate_idx].garbage {
            return;
        }
        debug_assert_eq!(self.gates[gate_idx].tag, CongruenceGateType::IteGate);
        debug_assert_eq!(self.gates[gate_idx].arity(), 3);
        // The C++ code additionally asserts four reason clauses
        // in LRAT mode; the simulation pool of this port may
        // hold rewritten/dropped clauses after conversions, so
        // only the shape above is asserted here.
    }

    pub fn check_ite_implied(&mut self, lhs: i32, cond: i32, then_lit: i32, else_lit: i32) {
        if self.lrat_mode() {
            return;
        }
        if unsafe { (*self.internal).opts.check } == 0 {
            return;
        }
        // Semantic verification of the four ternary patterns
        // against the database clauses over these variables
        // ( upstream checks them with the external checker).
        let gate_vars = [lhs.abs(), cond.abs(), then_lit.abs(), else_lit.abs()];
        let internal_ptr = self.internal;
        let internal = unsafe { &*internal_ptr };
        let mut pool: Vec<(i64, Vec<i32>)> = Vec::new();
        for &c in internal.clauses.iter() {
            if unsafe { (*c).garbage() } {
                continue;
            }
            let lits = unsafe { (*c).lits().to_vec() };
            if lits.iter().all(|lit| gate_vars.contains(&lit.abs())) {
                pool.push((unsafe { (*c).id }, lits));
            }
        }
        if pool.is_empty() {
            return;
        }
        self.check_clause_implied_by_pool(&pool, &[cond, -else_lit, lhs]);
        self.check_clause_implied_by_pool(&pool, &[cond, else_lit, -lhs]);
        self.check_clause_implied_by_pool(&pool, &[-cond, -then_lit, lhs]);
        self.check_clause_implied_by_pool(&pool, &[-cond, then_lit, -lhs]);
        self.check_ternary(cond, -else_lit, lhs);
        self.check_ternary(cond, else_lit, -lhs);
        self.check_ternary(-cond, -then_lit, lhs);
        self.check_ternary(-cond, then_lit, -lhs);
    }

    pub fn check_ternary(&mut self, a: i32, b: i32, c: i32) {
        if unsafe { (*self.internal).opts.check } == 0 {
            return;
        }
        if self.lrat_mode() {
            return;
        }
        let internal_ptr = self.internal;
        let internal = unsafe { &mut *internal_ptr };
        debug_assert!(internal.clause.is_empty());
        internal.clause.push(a);
        internal.clause.push(b);
        internal.clause.push(c);
        self.check_implied();
        let internal = unsafe { &mut *internal_ptr };
        internal.clause.clear();
        // Upstream also emits the clause to a traced proof and
        // deletes it again; skipped here (see the section
        // header: the external checker is not ported, and a
        // chain-free emission could be non-RUP for degenerated
        // gates).
    }

    pub fn check_binary_implied(&mut self, a: i32, b: i32) {
        if unsafe { (*self.internal).opts.check } == 0 {
            return;
        }
        if self.lrat_mode() {
            return;
        }
        let internal_ptr = self.internal;
        let internal = unsafe { &mut *internal_ptr };
        debug_assert!(internal.clause.is_empty());
        internal.clause.push(a);
        internal.clause.push(b);
        self.check_implied();
        let internal = unsafe { &mut *internal_ptr };
        internal.clause.clear();
    }

    pub fn check_implied(&mut self) {
        if unsafe { (*self.internal).opts.check } == 0 {
            return;
        }
        if self.lrat_mode() {
            return;
        }
        // 'external->check_learned_clause()' is not ported in
        // this Rust port (as in 'minimize.rs'/'shrink.rs'); the
        // gate-local semantic checks above cover the candidates
        // built by 'check_*_gate_implied'.
    }

    /*--------------------------------------------------------------------*/
    // Conditional-equivalence ITE search drivers (ported from
    // 'congruence.cpp'; iterator ranges become index ranges).

    // 'search_condeq': for each implication in the 'pos' group
    // looking for the complementary implication in the 'neg'
    // group (both groups sorted by 'vlit(second)'), emit the
    // conditional equivalence (and its inverse).
    pub fn search_condeq(
        &mut self,
        lit: i32,
        pos_lit: i32,
        pos: &[LitImplication],
        neg_lit: i32,
        neg: &[LitImplication],
        condeq: &mut LitEquivalences,
    ) {
        debug_assert_eq!(neg_lit, -pos_lit);
        debug_assert!(!pos.is_empty());
        debug_assert!(!neg.is_empty());
        debug_assert_eq!(pos[0].first, pos_lit);
        debug_assert_eq!(neg[0].first, neg_lit);
        for p in pos.iter() {
            let other = p.second;
            let not_other = -other;
            let posidx = neg.partition_point(|q| self.vlit(q.second) < self.vlit(not_other));
            if posidx < neg.len() && neg[posidx].second == not_other {
                let other_clause = &neg[posidx];
                debug_assert!(clause_contains_lit(p.clause, lit));
                debug_assert!(clause_contains_lit(other_clause.clause, neg_lit));
                debug_assert!(clause_contains_lit(p.clause, other));
                let mut equivalence = LitEquivalence::new_with_clauses(
                    neg_lit,
                    other_clause.clause,
                    other,
                    p.clause,
                );
                if pos_lit > 0 {
                    equivalence.negate_both();
                }
                if self.lrat_mode() {
                    equivalence.check_invariant();
                }
                crate::LOG!("found conditional {} equivalence {} = {}", lit, equivalence.first, equivalence.second);
                debug_assert!(equivalence.first > 0);
                debug_assert!(self.vlit(equivalence.first) < self.vlit(equivalence.second));
                self.check_ternary(lit, neg_lit, -other);
                self.check_ternary(lit, -neg_lit, other);
                condeq.push(equivalence);
                if equivalence.second < 0 {
                    let inverse = equivalence.swap().negate_both();
                    condeq.push(inverse);
                    if self.lrat_mode() {
                        inverse.check_invariant();
                    }
                } else {
                    let inverse = equivalence.swap();
                    condeq.push(inverse);
                    if self.lrat_mode() {
                        inverse.check_invariant();
                    }
                }
            }
        }
    }

    // 'extract_condeq_pairs': scan the sorted implications for
    // adjacent groups with first literals 'pos_lit' and '-pos_lit'
    // and search the smaller group in the larger one.
    pub fn extract_condeq_pairs(
        &mut self,
        lit: i32,
        condbin: &[LitImplication],
        condeq: &mut LitEquivalences,
    ) {
        let end = condbin.len();
        let mut pos_begin = 0usize;
        let mut next_lit = 0i32;
        // Search for the first positive literal.
        loop {
            if pos_begin >= end {
                return;
            }
            next_lit = condbin[pos_begin].first;
            if next_lit > 0 {
                break;
            }
            pos_begin += 1;
        }
        loop {
            debug_assert!(pos_begin < end);
            debug_assert_eq!(next_lit, condbin[pos_begin].first);
            debug_assert!(next_lit > 0);
            let pos_lit = next_lit;
            let mut pos_end = pos_begin + 1;
            loop {
                if pos_end >= end {
                    return;
                }
                next_lit = condbin[pos_end].first;
                if next_lit != pos_lit {
                    break;
                }
                pos_end += 1;
            }
            debug_assert!(pos_end < end);
            debug_assert_eq!(next_lit, condbin[pos_end].first);
            let neg_lit = -pos_lit;
            if next_lit != neg_lit {
                if next_lit < 0 {
                    pos_begin = pos_end + 1;
                    loop {
                        if pos_begin >= end {
                            return;
                        }
                        next_lit = condbin[pos_begin].first;
                        if next_lit > 0 {
                            break;
                        }
                        pos_begin += 1;
                    }
                } else {
                    pos_begin = pos_end;
                }
                continue;
            }
            let neg_begin = pos_end;
            let mut neg_end = neg_begin + 1;
            while neg_end < end {
                next_lit = condbin[neg_end].first;
                if next_lit != neg_lit {
                    break;
                }
                neg_end += 1;
            }
            let pos_size = pos_end - pos_begin;
            let neg_size = neg_end - neg_begin;
            if pos_size <= neg_size {
                self.search_condeq(
                    lit,
                    pos_lit,
                    &condbin[pos_begin..pos_end],
                    neg_lit,
                    &condbin[neg_begin..neg_end],
                    condeq,
                );
            } else {
                self.search_condeq(
                    lit,
                    neg_lit,
                    &condbin[neg_begin..neg_end],
                    pos_lit,
                    &condbin[pos_begin..pos_end],
                    condeq,
                );
            }
            if neg_end >= end {
                return;
            }
            debug_assert_eq!(next_lit, condbin[neg_end].first);
            if next_lit < 0 {
                pos_begin = neg_end + 1;
                loop {
                    if pos_begin >= end {
                        return;
                    }
                    next_lit = condbin[pos_begin].first;
                    if next_lit > 0 {
                        break;
                    }
                    pos_begin += 1;
                }
            } else {
                pos_begin = neg_end;
            }
        }
    }

    pub fn find_conditional_equivalences(
        &mut self,
        lit: i32,
        condbin: &mut LitImplications,
        condeq: &mut LitEquivalences,
    ) {
        debug_assert!(condbin.is_empty());
        debug_assert!(condeq.is_empty());
        self.copy_conditional_equivalences(lit, condbin);
        condbin.sort_by_key(|p| self.litpair_rank(p));
        self.extract_condeq_pairs(lit, condbin, condeq);
        condeq.sort_by_key(|p| self.litequivalence_rank(p));
        crate::LOG!("found {} conditional {} equivalences", condeq.len(), lit);
    }

    // 'merge_condeq': merge matching conditional equivalences
    // under 'cond' and '-cond' into ITE gates.
    pub fn merge_condeq(
        &mut self,
        cond: i32,
        condeq: &[LitEquivalence],
        not_condeq: &[LitEquivalence],
    ) {
        crate::LOG!("merging cond for literal {}", cond);
        let mut q = 0usize;
        let end_not = not_condeq.len();
        for p in condeq.iter() {
            let lhs = p.first;
            let then_lit = p.second;
            debug_assert!(lhs > 0);
            while q < end_not && not_condeq[q].first < lhs {
                q += 1;
            }
            let mut q2 = q;
            while q2 < end_not && not_condeq[q2].first == lhs {
                let not_cond_pair = not_condeq[q2];
                q2 += 1;
                let else_lit = not_cond_pair.second;
                let mut clauses: Vec<LitClausePair> = Vec::new();
                if self.sim_mode() {
                    debug_assert!(!p.first_clause.is_null() && !p.second_clause.is_null());
                    debug_assert!(!not_cond_pair.first_clause.is_null()
                        && !not_cond_pair.second_clause.is_null());
                    clauses.push(LitClausePair::new(then_lit, p.second_clause));
                    clauses.push(LitClausePair::new(-then_lit, p.first_clause));
                    clauses.push(LitClausePair::new(else_lit, not_cond_pair.second_clause));
                    clauses.push(LitClausePair::new(-else_lit, not_cond_pair.first_clause));
                    not_cond_pair.check_invariant();
                }
                self.new_ite_gate(lhs, cond, then_lit, else_lit, clauses);
                if unsafe { (*self.internal).unsat } {
                    return;
                }
            }
        }
    }

    pub fn litpair_rank(&self, p: &LitImplication) -> u64 {
        let a = self.vlit(p.first) as u64;
        let b = self.vlit(p.second) as u64;
        (a << 32) | b
    }

    pub fn litequivalence_rank(&self, p: &LitEquivalence) -> u64 {
        let a = self.vlit(p.first) as u64;
        let b = self.vlit(p.second) as u64;
        (a << 32) | b
    }
}

/*========================================================================*/

#[cfg(test)]
mod tests {
    use super::*;
    use crate::flags::Flags;
    use crate::var::Var;
    use std::collections::HashMap;

    /// Minimal 'Internal' setup sufficient for 'extract_gates' (all
    /// variables active, watches initialized), modeled on the test
    /// setups in 'probe.rs'/'decompose.rs'.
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
        internal.stats.vars_active = max_var as i64;
        internal.init_watches();
        internal.opts.quiet = 1;
        internal.opts.congruence = 1;
        internal.opts.congruenceand = 1;
        internal.opts.congruenceandarity = 1_000_000;
        internal.opts.congruencebinaries = 1;
        internal.opts.congruenceite = 1;
        internal.opts.congruencexor = 1;
        internal.opts.congruencexorarity = 4;
        internal.opts.congruencexorcounts = 1;
        internal
    }

    fn add_clause(internal: &mut Internal, literals: Vec<i32>) -> *mut Clause {
        internal.clause_id += 1;
        let id = internal.clause_id;
        let size = literals.len() as i32;
        let c = Clause::new_alloc(id, false, 0, &literals);
        internal.clauses.push(c);
        internal.stats.clauses_now_total += 1;
        internal.stats.clauses += 1;
        internal.stats.irredundant_literals += size as i64;
        internal.stats.clauses_now_irr += 1;
        internal.stats.clauses_irredundant += 1;
        internal.watch_clause(c);
        c
    }

    fn drop_clauses(internal: &Internal) {
        let clauses = internal.clauses.clone();
        for c in clauses {
            unsafe { crate::clause::Clause::free_alloc(c) };
        }
    }

    // 'Internal' with LRAT enabled (as in the
    // 'probe.rs'/'decompose.rs' LRAT test setups); call
    // 'attach_proof' once the 'Internal' is in its final location
    // (the 'Proof' stores a back-pointer to it).
    fn new_internal_lrat(max_var: i32) -> Internal {
        let mut internal = new_internal(max_var);
        internal.lrat = true;
        internal.frat = false;
        internal.unit_clauses_idx = vec![0; 2 * (max_var as usize + 1)];
        internal.i2e = (0..=max_var).collect();
        internal
    }

    fn attach_proof(internal: &mut Internal) {
        let proof =
            Box::into_raw(Box::new(crate::proof::Proof::new(
                internal as *mut Internal,
            )));
        internal.proof = proof as usize;
    }

    fn drop_proof(internal: &mut Internal) {
        if internal.proof != 0 {
            let proof = internal.proof as *mut crate::proof::Proof;
            internal.proof = 0;
            unsafe { drop(Box::from_raw(proof)) };
        }
    }

    // 'Internal' with pure DRAT proof tracing enabled (no
    // LRAT/FRAT, as in 'solver.rs' when only a DRAT tracer is
    // connected); call 'attach_proof_drat' once it is in its
    // final location.  Mirrors 'new_internal_lrat'.
    fn new_internal_drat(max_var: i32) -> Internal {
        let mut internal = new_internal(max_var);
        internal.lrat = false;
        internal.frat = false;
        internal.unit_clauses_idx = vec![0; 2 * (max_var as usize + 1)];
        internal.i2e = (0..=max_var).collect();
        internal
    }

    fn drat_test_path(tag: &str) -> String {
        std::env::temp_dir()
            .join(format!(
                "cadical-congruence-drat-{}-{}.drat",
                std::process::id(),
                tag
            ))
            .to_string_lossy()
            .into_owned()
    }

    // Attach a 'Proof' with a real DRAT tracer writing text
    // DRAT to 'path' (returned tracer pointer must be passed
    // to 'close_and_read_drat'/'drop_proof_and_tracer').
    fn attach_proof_drat(internal: &mut Internal, path: &str) -> usize {
        let file = Box::into_raw(
            Box::new(
                crate::tracer::ProofOutput::new_path(path)
                    .expect("create DRAT test file"),
            ),
        );
        let tracer = crate::tracer::AnyTracer::Drat(Box::new(
            crate::drattracer::DratTracer::new(internal as *mut Internal, file, false),
        ));
        let tracer_ptr = Box::into_raw(Box::new(tracer)) as usize;
        let proof =
            Box::into_raw(Box::new(crate::proof::Proof::new(
                internal as *mut Internal,
            )));
        internal.proof = proof as usize;
        unsafe { (*proof).connect(tracer_ptr) };
        tracer_ptr
    }

    fn close_and_read_drat(tracer_ptr: usize, path: &str) -> Vec<String> {
        unsafe {
            (*(tracer_ptr as *mut crate::tracer::AnyTracer)).close(false);
        }
        let text = std::fs::read_to_string(path).unwrap_or_default();
        let _ = std::fs::remove_file(path);
        text.lines().map(|s| s.to_string()).collect()
    }

    fn drop_proof_and_tracer(internal: &mut Internal, tracer_ptr: usize) {
        if internal.proof != 0 {
            let proof = internal.proof as *mut crate::proof::Proof;
            internal.proof = 0;
            unsafe {
                drop(Box::from_raw(proof));
                drop(Box::from_raw(tracer_ptr as *mut crate::tracer::AnyTracer));
            }
        }
    }

    // In-test DRAT (RUP) checker: seed with the original
    // clauses, then validate every emitted addition line by
    // unit propagation (RUP) and apply deletion lines.
    // Returns the number of addition lines.
    fn assert_drat_proof_rup(originals: &[Vec<i32>], lines: &[String]) -> usize {
        fn is_rup(clauses: &[Vec<i32>], clause: &[i32]) -> bool {
            let mut assign: HashMap<i32, i8> = HashMap::new();
            for &lit in clause {
                assign.insert(
                    lit.unsigned_abs() as i32,
                    if lit > 0 { -1 } else { 1 },
                );
            }
            loop {
                let mut changed = false;
                for c in clauses {
                    let mut unassigned: Vec<i32> = Vec::new();
                    let mut all_false = true;
                    let mut satisfied = false;
                    for &lit in c {
                        let v = assign
                            .get(&(lit.unsigned_abs() as i32))
                            .copied()
                            .unwrap_or(0);
                        let lv = if lit > 0 { v } else { -v };
                        if lv > 0 {
                            satisfied = true;
                            all_false = false;
                            break;
                        } else if lv == 0 {
                            all_false = false;
                            unassigned.push(lit);
                        }
                    }
                    if satisfied {
                        continue;
                    }
                    if all_false {
                        return true;
                    }
                    if unassigned.len() == 1 {
                        let lit = unassigned[0];
                        assign.insert(
                            lit.unsigned_abs() as i32,
                            if lit > 0 { 1 } else { -1 },
                        );
                        changed = true;
                    }
                }
                if !changed {
                    return false;
                }
            }
        }
        fn same_clause(a: &[i32], b: &[i32]) -> bool {
            let mut sa = a.to_vec();
            let mut sb = b.to_vec();
            sa.sort_unstable();
            sb.sort_unstable();
            sa == sb
        }
        let mut clauses: Vec<Vec<i32>> = originals.to_vec();
        let mut additions = 0usize;
        for line in lines {
            let toks: Vec<&str> = line.split_whitespace().collect();
            if toks.is_empty() {
                continue;
            }
            let (deletion, first) = if toks[0] == "d" {
                (true, 1)
            } else {
                (false, 0)
            };
            assert!(toks.len() > first, "malformed DRAT line {:?}", line);
            let mut lits: Vec<i32> = Vec::new();
            for t in &toks[first..] {
                let v: i32 = t.parse().expect("DRAT literal");
                if v == 0 {
                    break;
                }
                lits.push(v);
            }
            if deletion {
                if let Some(pos) = clauses.iter().position(|c| same_clause(c, &lits)) {
                    clauses.remove(pos);
                }
            } else {
                assert!(
                    is_rup(&clauses, &lits),
                    "DRAT addition {:?} is not RUP wrt current checker set {:?}",
                    lits,
                    clauses
                );
                clauses.push(lits);
                additions += 1;
            }
        }
        additions
    }

    // Drive a 'Closure' directly (mirroring 'Internal::extract_gates')
    // with proof recording enabled, and return the recorded
    // (target, chain, antecedent clauses) triples.
    fn run_closure_recorded(
        internal: &mut Internal,
    ) -> Vec<(Vec<i32>, Vec<i64>, Vec<(i64, Vec<i32>)>)> {
        // Mirror the prelude of 'Internal::extract_gates': watches
        // are cleared before the closure connects binary watches
        // for AND extraction.
        assert!(internal.propagate());
        internal.clear_watches();
        let mut closure = Closure::new(internal as *mut Internal);
        closure.record_lrat = true;
        closure.init_closure();
        closure.extract_binaries();
        closure.extract_gates();
        closure.reset_extraction();
        closure.find_units();
        closure.find_equivalences();
        closure.propagate_units_and_equivalences();
        closure.reset_closure();
        let log = closure.lrat_log.clone();
        drop(closure);
        log
    }

    // Verify every recorded chain by re-simulating the regular
    // resolutions (stored chains are in reverse resolution order).
    fn verify_lrat_log(log: &[(Vec<i32>, Vec<i64>, Vec<(i64, Vec<i32>)>)]) {
        assert!(!log.is_empty(), "expected recorded LRAT chains");
        for (target, chain, antecedents) in log.iter() {
            assert_eq!(chain.len(), antecedents.len());
            assert!(chain.iter().all(|&id| id != 0), "zero id in {:?}", chain);
            assert!(
                antecedents.iter().all(|(_, lits)| !lits.is_empty()),
                "empty antecedent for target {:?}",
                target
            );
            let mut rev = antecedents.iter().rev();
            let (first_id, first_lits) = rev.next().unwrap();
            let mut sim = ResSim::start(*first_id, first_lits);
            assert!(sim.is_valid(), "invalid start for target {:?}", target);
            for (id, lits) in rev {
                assert!(
                    sim.resolve(*id, lits),
                    "resolution failed in chain {:?} for target {:?}",
                    chain,
                    target
                );
            }
            assert!(
                sim.set_eq(target),
                "chain {:?} derived {:?}, target {:?}",
                chain,
                sim.resolvent(),
                target
            );
        }
    }

    #[test]
    fn test_extract_gates_finds_and_gate_and_merges() {
        let mut internal = new_internal(4);
        // Two AND gates with the same right-hand side:
        //   -1 = (2 & 3)   from '(-1 -2 -3)', '(1 2)', '(1 3)'
        //   -4 = (2 & 3)   from '(-4 -2 -3)', '(4 2)', '(4 3)'
        // Congruence must find both gates and merge '-1' with '-4'
        // (learning the equivalence binary clauses), so
        // 'extract_gates' reports success.
        add_clause(&mut internal, vec![1, 2]);
        add_clause(&mut internal, vec![1, 3]);
        add_clause(&mut internal, vec![-1, -2, -3]);
        add_clause(&mut internal, vec![4, 2]);
        add_clause(&mut internal, vec![4, 3]);
        add_clause(&mut internal, vec![-4, -2, -3]);

        assert!(internal.extract_gates(true));
        assert_eq!(internal.stats.congruence_rounds, 1);
        assert_eq!(internal.stats.congruence_gates_and, 2);
        assert_eq!(internal.stats.congruence_gates, 1);
        assert_eq!(internal.stats.congruence_ands, 1);
        assert_eq!(internal.stats.congruent, 1);
        assert!(!internal.unsat);

        drop_clauses(&internal);
    }

    #[test]
    fn test_extract_gates_finds_xor_gate() {
        let mut internal = new_internal(3);
        // The four clauses are the XOR gate over variables 1, 2, 3
        // with even parity of negations: congruence extracts the
        // three XOR gates '-1 = 2 ^ 3', '-2 = 1 ^ 3', '-3 = 1 ^ 2'.
        // No literals are merged, so 'extract_gates' returns false
        // (its return value counts merged literals only), but the
        // gates must be found.
        add_clause(&mut internal, vec![1, 2, 3]);
        add_clause(&mut internal, vec![-1, -2, 3]);
        add_clause(&mut internal, vec![-1, 2, -3]);
        add_clause(&mut internal, vec![1, -2, -3]);

        assert!(!internal.extract_gates(true));
        assert_eq!(internal.stats.congruence_rounds, 1);
        assert_eq!(internal.stats.congruence_gates_xor, 3);
        assert_eq!(internal.stats.congruence_gates, 3);
        assert_eq!(internal.stats.congruence_xors, 0);
        assert_eq!(internal.stats.congruent, 0);
        assert!(!internal.unsat);

        drop_clauses(&internal);
    }

    #[test]
    fn test_extract_gates_finds_ite_gate() {
        let mut internal = new_internal(4);
        // The ITE gate '1 = (2 ? 3 : 4)' (clauses as in the
        // 'gates.rs' test).
        add_clause(&mut internal, vec![1, 2, 3]);
        add_clause(&mut internal, vec![1, -2, 4]);
        add_clause(&mut internal, vec![-1, 2, -3]);
        add_clause(&mut internal, vec![-1, -2, -4]);

        assert!(!internal.extract_gates(true));
        assert_eq!(internal.stats.congruence_rounds, 1);
        assert_eq!(internal.stats.congruence_gates_ite, 1);
        assert_eq!(internal.stats.congruence_gates, 1);
        assert_eq!(internal.stats.congruent, 0);
        assert!(!internal.unsat);

        drop_clauses(&internal);
    }

    #[test]
    fn test_extract_gates_no_gate_formula() {
        let mut internal = new_internal(3);
        // A single ternary clause contains no AND gate (no binary
        // side clauses), no XOR gate (too few occurrences) and no
        // ITE gate.
        add_clause(&mut internal, vec![1, 2, 3]);

        assert!(!internal.extract_gates(true));
        assert_eq!(internal.stats.congruence_rounds, 1);
        assert_eq!(internal.stats.congruence_gates, 0);
        assert_eq!(internal.stats.congruent, 0);
        assert_eq!(internal.stats.congruence_units, 0);
        assert!(!internal.unsat);

        // With congruence disabled the technique is skipped
        // entirely (not even a round is counted).
        internal.opts.congruence = 0;
        assert!(!internal.extract_gates(true));
        assert_eq!(internal.stats.congruence_rounds, 1);

        drop_clauses(&internal);
    }

    #[test]
    fn test_extract_gates_lrat_and_gate_merges() {
        let mut internal = new_internal_lrat(4);
        attach_proof(&mut internal);
        // Same AND-gate formula as the non-LRAT test, but with
        // LRAT + proof tracing enabled: 'extract_gates' must run
        // (not no-op) and produce the same merges.
        add_clause(&mut internal, vec![1, 2]);
        add_clause(&mut internal, vec![1, 3]);
        add_clause(&mut internal, vec![-1, -2, -3]);
        add_clause(&mut internal, vec![4, 2]);
        add_clause(&mut internal, vec![4, 3]);
        add_clause(&mut internal, vec![-4, -2, -3]);
        let max_id_before = internal.clause_id;

        assert!(internal.extract_gates(true));
        assert_eq!(internal.stats.congruence_rounds, 1);
        assert_eq!(internal.stats.congruence_gates_and, 2);
        assert_eq!(internal.stats.congruence_gates, 1);
        assert_eq!(internal.stats.congruence_ands, 1);
        assert_eq!(internal.stats.congruent, 1);
        assert!(!internal.unsat);
        // New clause ids were issued for the learned equivalence
        // binaries (and any temporary proof clauses).
        assert!(internal.clause_id > max_id_before);

        drop_proof(&mut internal);
        drop_clauses(&internal);
    }

    #[test]
    fn test_extract_gates_lrat_chains_verify() {
        let mut internal = new_internal_lrat(4);
        attach_proof(&mut internal);
        add_clause(&mut internal, vec![1, 2]);
        add_clause(&mut internal, vec![1, 3]);
        add_clause(&mut internal, vec![-1, -2, -3]);
        add_clause(&mut internal, vec![4, 2]);
        add_clause(&mut internal, vec![4, 3]);
        add_clause(&mut internal, vec![-4, -2, -3]);

        let log = run_closure_recorded(&mut internal);
        assert_eq!(internal.stats.congruent, 1);
        assert!(!internal.unsat);
        verify_lrat_log(&log);
        // At least one learned binary equivalence was recorded.
        assert!(log.iter().any(|(target, _, _)| target.len() == 2));

        drop_proof(&mut internal);
        drop_clauses(&internal);
    }

    #[test]
    fn test_extract_gates_lrat_xor_and_ite_run() {
        // XOR formula in LRAT mode: gates are found as without LRAT.
        let mut internal = new_internal_lrat(3);
        attach_proof(&mut internal);
        add_clause(&mut internal, vec![1, 2, 3]);
        add_clause(&mut internal, vec![-1, -2, 3]);
        add_clause(&mut internal, vec![-1, 2, -3]);
        add_clause(&mut internal, vec![1, -2, -3]);
        assert!(!internal.extract_gates(true));
        assert_eq!(internal.stats.congruence_rounds, 1);
        assert_eq!(internal.stats.congruence_gates_xor, 3);
        assert_eq!(internal.stats.congruent, 0);
        assert!(!internal.unsat);
        drop_proof(&mut internal);
        drop_clauses(&internal);

        // ITE formula in LRAT mode.
        let mut internal = new_internal_lrat(4);
        attach_proof(&mut internal);
        add_clause(&mut internal, vec![1, 2, 3]);
        add_clause(&mut internal, vec![1, -2, 4]);
        add_clause(&mut internal, vec![-1, 2, -3]);
        add_clause(&mut internal, vec![-1, -2, -4]);
        assert!(!internal.extract_gates(true));
        assert_eq!(internal.stats.congruence_rounds, 1);
        assert_eq!(internal.stats.congruence_gates_ite, 1);
        assert_eq!(internal.stats.congruent, 0);
        assert!(!internal.unsat);
        drop_proof(&mut internal);
        drop_clauses(&internal);
    }

    #[test]
    fn test_extract_gates_lrat_unit_from_binaries() {
        // '(1 2)' and '(1 -2)' force the unit '1' in 'find_units';
        // in LRAT mode it must come with a verified chain.
        let mut internal = new_internal_lrat(2);
        attach_proof(&mut internal);
        add_clause(&mut internal, vec![1, 2]);
        add_clause(&mut internal, vec![1, -2]);

        let log = run_closure_recorded(&mut internal);
        assert!(internal.stats.congruence_units >= 1);
        assert_eq!(internal.val(1), 1);
        assert!(!internal.unsat);
        verify_lrat_log(&log);
        assert!(log.iter().any(|(target, _, _)| *target == vec![1]));

        drop_proof(&mut internal);
        drop_clauses(&internal);
    }

    #[test]
    fn test_extract_gates_lrat_xor_shrink_unit() {
        // XOR gate over (1,2,3) plus binaries forcing '1' and '-2'
        // (found by 'find_units'); evaluating the XOR gate then
        // forces '-3'.  All derived units must carry verified
        // LRAT chains.
        let mut internal = new_internal_lrat(3);
        attach_proof(&mut internal);
        add_clause(&mut internal, vec![1, 2, 3]);
        add_clause(&mut internal, vec![-1, -2, 3]);
        add_clause(&mut internal, vec![-1, 2, -3]);
        add_clause(&mut internal, vec![1, -2, -3]);
        add_clause(&mut internal, vec![1, 2]);
        add_clause(&mut internal, vec![1, -2]);
        add_clause(&mut internal, vec![-2, 3]);
        add_clause(&mut internal, vec![-2, -3]);

        let log = run_closure_recorded(&mut internal);
        assert_eq!(internal.val(1), 1);
        assert_eq!(internal.val(-2), 1);
        // '-3' is then forced (by congruence evaluation and/or
        // propagation of the learned units over the XOR clauses).
        assert_eq!(internal.val(3), -1);
        assert!(!internal.unsat);
        verify_lrat_log(&log);
        // The two units found by 'find_units' carry recorded chains.
        assert!(log.iter().any(|(target, _, _)| *target == vec![1]));
        assert!(log.iter().any(|(target, _, _)| *target == vec![-2]));

        drop_proof(&mut internal);
        drop_clauses(&internal);
    }

    #[test]
    fn test_extract_gates_finds_multiple_ite_gates() {
        // Two ITE gates with the same LHS:
        //   1 = (2 ? 3 : 4)   and   1 = (2 ? 3 : 5)
        // The conditional-equivalence search (ported from
        // upstream) finds both gates for literal '1'; the earlier
        // pairwise scan found only one.
        let mut internal = new_internal(5);
        add_clause(&mut internal, vec![1, 2, 3]);
        add_clause(&mut internal, vec![1, -2, 4]);
        add_clause(&mut internal, vec![1, -2, 5]);
        add_clause(&mut internal, vec![-1, 2, -3]);
        add_clause(&mut internal, vec![-1, -2, -4]);
        add_clause(&mut internal, vec![-1, -2, -5]);

        assert!(!internal.extract_gates(true));
        assert_eq!(internal.stats.congruence_rounds, 1);
        assert!(internal.stats.congruence_gates_ite >= 2);
        assert!(!internal.unsat);

        drop_clauses(&internal);
    }

    #[test]
    fn test_extract_gates_forward_subsume() {
        // After merging '-4' with '-1', the clause '(-4 -2 -3)'
        // becomes subsumed by '(-1 -2 -3)' under the
        // representatives and is removed by
        // 'forward_subsume_matching_clauses'.
        let mut internal = new_internal(4);
        add_clause(&mut internal, vec![1, 2]);
        add_clause(&mut internal, vec![1, 3]);
        add_clause(&mut internal, vec![-1, -2, -3]);
        add_clause(&mut internal, vec![4, 2]);
        add_clause(&mut internal, vec![4, 3]);
        let subsumed = add_clause(&mut internal, vec![-4, -2, -3]);

        assert!(internal.extract_gates(true));
        assert_eq!(internal.stats.congruent, 1);
        assert_eq!(internal.stats.congruence_subsumed, 1);
        assert!(unsafe { (*subsumed).garbage() });
        assert!(!internal.unsat);

        drop_clauses(&internal);
    }

    /*--------------------------------------------------------------------*/
    // Pure DRAT mode tests: 'extract_gates' must run ('proof' set,
    // LRAT/FRAT off), with the same stats as the LRAT tests, and
    // every emitted DRAT line must be RUP-justified in order.

    #[test]
    fn test_extract_gates_drat_and_gate_merges_rup() {
        let mut internal = new_internal_drat(4);
        let path = drat_test_path("and");
        let tracer_ptr = attach_proof_drat(&mut internal, &path);
        // Same AND-gate formula as the LRAT test.
        let originals: Vec<Vec<i32>> = vec![
            vec![1, 2],
            vec![1, 3],
            vec![-1, -2, -3],
            vec![4, 2],
            vec![4, 3],
            vec![-4, -2, -3],
        ];
        for c in originals.iter() {
            add_clause(&mut internal, c.clone());
        }
        let max_id_before = internal.clause_id;

        assert!(internal.extract_gates(true));
        assert_eq!(internal.stats.congruence_rounds, 1);
        assert_eq!(internal.stats.congruence_gates_and, 2);
        assert_eq!(internal.stats.congruence_gates, 1);
        assert_eq!(internal.stats.congruence_ands, 1);
        assert_eq!(internal.stats.congruent, 1);
        assert!(!internal.unsat);
        assert!(internal.clause_id > max_id_before);

        let lines = close_and_read_drat(tracer_ptr, &path);
        let additions = assert_drat_proof_rup(&originals, &lines);
        // At least the learned equivalence binaries were emitted.
        assert!(additions >= 2, "expected DRAT additions, got {:?}", lines);

        drop_proof_and_tracer(&mut internal, tracer_ptr);
        drop_clauses(&internal);
    }

    #[test]
    fn test_extract_gates_drat_xor_and_ite_run() {
        // XOR formula in pure DRAT mode: same stats as without
        // proof tracing / in LRAT mode; emitted lines (if any)
        // are RUP-valid.
        let mut internal = new_internal_drat(3);
        let path = drat_test_path("xor");
        let tracer_ptr = attach_proof_drat(&mut internal, &path);
        let originals: Vec<Vec<i32>> = vec![
            vec![1, 2, 3],
            vec![-1, -2, 3],
            vec![-1, 2, -3],
            vec![1, -2, -3],
        ];
        for c in originals.iter() {
            add_clause(&mut internal, c.clone());
        }
        assert!(!internal.extract_gates(true));
        assert_eq!(internal.stats.congruence_rounds, 1);
        assert_eq!(internal.stats.congruence_gates_xor, 3);
        assert_eq!(internal.stats.congruent, 0);
        assert!(!internal.unsat);
        let lines = close_and_read_drat(tracer_ptr, &path);
        assert_drat_proof_rup(&originals, &lines);
        drop_proof_and_tracer(&mut internal, tracer_ptr);
        drop_clauses(&internal);

        // ITE formula in pure DRAT mode.
        let mut internal = new_internal_drat(4);
        let path = drat_test_path("ite");
        let tracer_ptr = attach_proof_drat(&mut internal, &path);
        let originals: Vec<Vec<i32>> = vec![
            vec![1, 2, 3],
            vec![1, -2, 4],
            vec![-1, 2, -3],
            vec![-1, -2, -4],
        ];
        for c in originals.iter() {
            add_clause(&mut internal, c.clone());
        }
        assert!(!internal.extract_gates(true));
        assert_eq!(internal.stats.congruence_rounds, 1);
        assert_eq!(internal.stats.congruence_gates_ite, 1);
        assert_eq!(internal.stats.congruent, 0);
        assert!(!internal.unsat);
        let lines = close_and_read_drat(tracer_ptr, &path);
        assert_drat_proof_rup(&originals, &lines);
        drop_proof_and_tracer(&mut internal, tracer_ptr);
        drop_clauses(&internal);
    }

    #[test]
    fn test_extract_gates_drat_chains_verify() {
        // Recorded derivations in pure DRAT mode (Proof attached,
        // LRAT/FRAT off) verify by re-simulation exactly as the
        // LRAT chains do (synthetic DRAT unit ids decode in
        // 'antecedent_lits').
        let mut internal = new_internal_drat(4);
        attach_proof(&mut internal);
        add_clause(&mut internal, vec![1, 2]);
        add_clause(&mut internal, vec![1, 3]);
        add_clause(&mut internal, vec![-1, -2, -3]);
        add_clause(&mut internal, vec![4, 2]);
        add_clause(&mut internal, vec![4, 3]);
        add_clause(&mut internal, vec![-4, -2, -3]);

        let log = run_closure_recorded(&mut internal);
        assert_eq!(internal.stats.congruent, 1);
        assert!(!internal.unsat);
        verify_lrat_log(&log);
        assert!(log.iter().any(|(target, _, _)| target.len() == 2));

        drop_proof(&mut internal);
        drop_clauses(&internal);
    }

    #[test]
    fn test_extract_gates_drat_xor_shrink_unit_rup() {
        // XOR gate plus binaries forcing '1' and '-2'; congruence
        // learns those units (and '-3' follows) in pure DRAT
        // mode, streaming RUP-valid unit additions.
        let mut internal = new_internal_drat(3);
        let path = drat_test_path("xorshrink");
        let tracer_ptr = attach_proof_drat(&mut internal, &path);
        let originals: Vec<Vec<i32>> = vec![
            vec![1, 2, 3],
            vec![-1, -2, 3],
            vec![-1, 2, -3],
            vec![1, -2, -3],
            vec![1, 2],
            vec![1, -2],
            vec![-2, 3],
            vec![-2, -3],
        ];
        for c in originals.iter() {
            add_clause(&mut internal, c.clone());
        }

        assert!(!internal.extract_gates(true));
        assert_eq!(internal.stats.congruence_rounds, 1);
        assert_eq!(internal.val(1), 1);
        assert_eq!(internal.val(-2), 1);
        assert_eq!(internal.val(3), -1);
        assert!(!internal.unsat);

        let lines = close_and_read_drat(tracer_ptr, &path);
        let additions = assert_drat_proof_rup(&originals, &lines);
        assert!(additions >= 2, "expected DRAT unit additions, got {:?}", lines);
        // The learned units '1' and '-2' were streamed.
        assert!(lines.iter().any(|l| l.trim() == "1 0"), "lines {:?}", lines);
        assert!(lines.iter().any(|l| l.trim() == "-2 0"), "lines {:?}", lines);

        drop_proof_and_tracer(&mut internal, tracer_ptr);
        drop_clauses(&internal);
    }

    /*--------------------------------------------------------------------*/
    // Eager in-place rewriting tests: gates are rewritten in
    // place under the eager representatives (upstream
    // 'rewrite_*_gate'/'simplify_*_gate'/'update_*_gate'), ITE
    // gates convert to AND/XOR gates during rewriting and
    // simplification, and converted gates merge with existing
    // gates over the same rhs in the hash table.

    // Drive a 'Closure' directly (as in 'Internal::extract_gates')
    // but keep the gates for white-box inspection afterwards.
    // Non-proof mode only (no temporary clauses are created).
    fn run_closure_keep_gates(internal: &mut Internal) -> Closure {
        assert!(internal.propagate());
        internal.clear_watches();
        let mut closure = Closure::new(internal as *mut Internal);
        closure.init_closure();
        closure.extract_binaries();
        closure.extract_gates();
        closure.reset_extraction();
        closure.find_units();
        closure.find_equivalences();
        closure.propagate_units_and_equivalences();
        closure
    }

    #[test]
    fn test_eager_rewrite_and_gate_duplicate_after_rhs_merge() {
        // '-1 = (2 & 3)' and '-4 = (5 & 3)' with the equivalence
        // '2 = 5' from binary clauses.  Propagating the scheduled
        // equivalence rewrites the second gate's rhs '5 -> 2' in
        // place; the rewritten gate then duplicates the first
        // gate and their LHS literals are merged
        // ('update_and_gate' duplicate path).
        let mut internal = new_internal(5);
        add_clause(&mut internal, vec![1, 2]);
        add_clause(&mut internal, vec![1, 3]);
        add_clause(&mut internal, vec![-1, -2, -3]);
        add_clause(&mut internal, vec![4, 5]);
        add_clause(&mut internal, vec![4, 3]);
        add_clause(&mut internal, vec![-4, -5, -3]);
        add_clause(&mut internal, vec![-2, 5]);
        add_clause(&mut internal, vec![2, -5]);

        assert!(internal.extract_gates(true));
        assert_eq!(internal.stats.congruence_gates_and, 2);
        assert_eq!(internal.stats.congruence_gates, 2);
        // One merge for '2 = 5' (from the binaries) and one for
        // the duplicate AND gates after the eager rewrite.
        assert_eq!(internal.stats.congruent, 2);
        assert_eq!(internal.stats.congruence_ands, 1);
        assert_eq!(internal.stats.congruence_rw_ands, 1);
        assert!(!internal.unsat);

        drop_clauses(&internal);
    }

    #[test]
    fn test_eager_rewrite_and_gate_duplicate_lrat_chains() {
        // Same formula in LRAT mode: the eager rewrite merge
        // (producer chain + simulation fallback) must still
        // happen and every recorded chain must verify.
        let mut internal = new_internal_lrat(5);
        attach_proof(&mut internal);
        add_clause(&mut internal, vec![1, 2]);
        add_clause(&mut internal, vec![1, 3]);
        add_clause(&mut internal, vec![-1, -2, -3]);
        add_clause(&mut internal, vec![4, 5]);
        add_clause(&mut internal, vec![4, 3]);
        add_clause(&mut internal, vec![-4, -5, -3]);
        add_clause(&mut internal, vec![-2, 5]);
        add_clause(&mut internal, vec![2, -5]);

        let log = run_closure_recorded(&mut internal);
        assert_eq!(internal.stats.congruent, 2);
        assert_eq!(internal.stats.congruence_ands, 1);
        assert!(!internal.unsat);
        verify_lrat_log(&log);

        drop_proof(&mut internal);
        drop_clauses(&internal);
    }

    #[test]
    fn test_eager_rewrite_xor_cancels_duplicate_rhs() {
        // XOR gates over (1,2,3) plus the equivalence '2 = 3'.
        // Rewriting '3 -> 2' in the gate '-1 = (2 ^ 3)' cancels
        // both occurrences (arity zero: unit '1' is learned).
        // The gate '-2 = (1 ^ 3)' is discarded by
        // 'rewriting_lhs' (its rewritten input '2' is '-lhs'),
        // exactly as upstream, so no duplicate merge happens.
        let mut internal = new_internal(3);
        add_clause(&mut internal, vec![1, 2, 3]);
        add_clause(&mut internal, vec![-1, -2, 3]);
        add_clause(&mut internal, vec![-1, 2, -3]);
        add_clause(&mut internal, vec![1, -2, -3]);
        add_clause(&mut internal, vec![-2, 3]);
        add_clause(&mut internal, vec![2, -3]);

        assert!(internal.extract_gates(true));
        assert_eq!(internal.val(1), 1);
        assert_eq!(internal.stats.congruent, 1);
        assert_eq!(internal.stats.congruence_xors, 0);
        assert_eq!(internal.stats.congruence_rw_xors, 1);
        assert!(!internal.unsat);

        drop_clauses(&internal);
    }

    #[test]
    fn test_eager_rewrite_xor_cancel_lrat_chains() {
        // Same formula in LRAT mode: the arity-zero unit and
        // the '2 = 3' merge must carry verified chains.
        let mut internal = new_internal_lrat(3);
        attach_proof(&mut internal);
        add_clause(&mut internal, vec![1, 2, 3]);
        add_clause(&mut internal, vec![-1, -2, 3]);
        add_clause(&mut internal, vec![-1, 2, -3]);
        add_clause(&mut internal, vec![1, -2, -3]);
        add_clause(&mut internal, vec![-2, 3]);
        add_clause(&mut internal, vec![2, -3]);

        let log = run_closure_recorded(&mut internal);
        assert_eq!(internal.val(1), 1);
        assert_eq!(internal.stats.congruent, 1);
        assert!(!internal.unsat);
        verify_lrat_log(&log);
        assert!(log.iter().any(|(target, _, _)| *target == vec![1]));

        drop_proof(&mut internal);
        drop_clauses(&internal);
    }

    #[test]
    fn test_eager_simplify_and_falsified_learns_unit() {
        // AND gate '-1 = (2 & 3)' with '-2' forced by binaries.
        // Eager simplification of the gate for the unit '-2'
        // finds the falsified input and learns '-lhs' = '1'.
        let mut internal = new_internal(4);
        add_clause(&mut internal, vec![1, 2]);
        add_clause(&mut internal, vec![1, 3]);
        add_clause(&mut internal, vec![-1, -2, -3]);
        add_clause(&mut internal, vec![-2, 4]);
        add_clause(&mut internal, vec![-2, -4]);

        assert!(!internal.extract_gates(true));
        assert_eq!(internal.val(-2), 1);
        // '1' itself follows by propagation over the binary
        // clause '(1 2)' when '-2' is learned, so only the
        // find_units unit is counted in 'congruence_units'
        // (upstream 'learn_congruence_unit' likewise returns
        // early for the already-assigned literal); the eager
        // simplification of the falsified AND gate still runs.
        assert_eq!(internal.val(1), 1);
        assert_eq!(internal.stats.congruence_units, 1);
        assert!(internal.stats.congruence_simp_ands >= 1);
        assert!(!internal.unsat);

        drop_clauses(&internal);
    }

    #[test]
    fn test_eager_simplify_and_falsified_lrat_chain() {
        // Same formula in LRAT mode: the falsified-AND unit '1'
        // must carry a verified chain.
        let mut internal = new_internal_lrat(4);
        attach_proof(&mut internal);
        add_clause(&mut internal, vec![1, 2]);
        add_clause(&mut internal, vec![1, 3]);
        add_clause(&mut internal, vec![-1, -2, -3]);
        add_clause(&mut internal, vec![-2, 4]);
        add_clause(&mut internal, vec![-2, -4]);

        let log = run_closure_recorded(&mut internal);
        assert_eq!(internal.val(1), 1);
        assert!(internal.stats.congruence_simp_ands >= 1);
        assert!(!internal.unsat);
        verify_lrat_log(&log);

        drop_proof(&mut internal);
        drop_clauses(&internal);
    }

    #[test]
    fn test_eager_simplify_xor_arity_one_merge() {
        // XOR gates over (1,2,3) with '2' forced true.  Eager
        // simplification drops '2' (flipping the LHS), leaving
        // arity-one gates that merge '1' with '3' (upstream
        // 'update_xor_gate' counts this under both
        // 'congruence_unary' and 'congruence_unary_and').
        let mut internal = new_internal(4);
        add_clause(&mut internal, vec![1, 2, 3]);
        add_clause(&mut internal, vec![-1, -2, 3]);
        add_clause(&mut internal, vec![-1, 2, -3]);
        add_clause(&mut internal, vec![1, -2, -3]);
        add_clause(&mut internal, vec![2, 4]);
        add_clause(&mut internal, vec![2, -4]);

        assert!(internal.extract_gates(true));
        assert_eq!(internal.val(2), 1);
        assert_eq!(internal.stats.congruent, 1);
        assert!(internal.stats.congruence_unary >= 1);
        assert!(internal.stats.congruence_unary_and >= 1);
        assert!(!internal.unsat);

        drop_clauses(&internal);
    }

    #[test]
    fn test_eager_simplify_ite_to_and_merges_with_and_gate() {
        // ITE gate '1 = (2 ? 3 : 4)' with '3' forced true
        // converts during simplification to the AND gate
        // '1 = (2 & -4)' (in the normalized form stored by
        // extraction), which duplicates the extracted AND gate
        // '5 = (2 & -4)'; their LHS merge (counted as
        // 'congruence_ites' upstream in this branch).
        let mut internal = new_internal(6);
        add_clause(&mut internal, vec![1, 2, 3]);
        add_clause(&mut internal, vec![1, -2, 4]);
        add_clause(&mut internal, vec![-1, 2, -3]);
        add_clause(&mut internal, vec![-1, -2, -4]);
        add_clause(&mut internal, vec![-5, 2]);
        add_clause(&mut internal, vec![-5, -4]);
        add_clause(&mut internal, vec![5, -2, 4]);
        add_clause(&mut internal, vec![3, 6]);
        add_clause(&mut internal, vec![3, -6]);

        assert!(internal.extract_gates(true));
        assert_eq!(internal.val(3), 1);
        assert_eq!(internal.stats.congruent, 1);
        assert_eq!(internal.stats.congruence_ites, 1);
        assert!(internal.stats.congruence_simp_ites >= 1);
        assert!(!internal.unsat);

        drop_clauses(&internal);
    }

    #[test]
    fn test_eager_simplify_ite_to_and_gate_whitebox() {
        // Same conversion without a duplicate AND gate: the
        // converted AND gate remains in the gate table.
        let mut internal = new_internal(5);
        add_clause(&mut internal, vec![1, 2, 3]);
        add_clause(&mut internal, vec![1, -2, 4]);
        add_clause(&mut internal, vec![-1, 2, -3]);
        add_clause(&mut internal, vec![-1, -2, -4]);
        add_clause(&mut internal, vec![3, 5]);
        add_clause(&mut internal, vec![3, -5]);

        let closure = run_closure_keep_gates(&mut internal);
        assert_eq!(internal.val(3), 1);
        assert!(closure.gates.iter().any(|g| {
            !g.garbage
                && g.tag == CongruenceGateType::AndGate
                && g.lhs == 1
                && g.rhs == vec![2, -4]
        }));
        assert!(!internal.unsat);
        drop(closure);

        drop_clauses(&internal);
    }

    #[test]
    fn test_eager_simplify_ite_to_and_drat_rup() {
        // The ITE->AND conversion merge in pure DRAT mode: all
        // emitted DRAT lines must be RUP-valid in order.
        let mut internal = new_internal_drat(6);
        let path = drat_test_path("itetoand");
        let tracer_ptr = attach_proof_drat(&mut internal, &path);
        let originals: Vec<Vec<i32>> = vec![
            vec![1, 2, 3],
            vec![1, -2, 4],
            vec![-1, 2, -3],
            vec![-1, -2, -4],
            vec![-5, 2],
            vec![-5, -4],
            vec![5, -2, 4],
            vec![3, 6],
            vec![3, -6],
        ];
        for c in originals.iter() {
            add_clause(&mut internal, c.clone());
        }

        assert!(internal.extract_gates(true));
        assert_eq!(internal.val(3), 1);
        assert_eq!(internal.stats.congruent, 1);
        assert_eq!(internal.stats.congruence_ites, 1);
        assert!(!internal.unsat);

        let lines = close_and_read_drat(tracer_ptr, &path);
        let additions = assert_drat_proof_rup(&originals, &lines);
        assert!(additions >= 2, "expected DRAT additions, got {:?}", lines);

        drop_proof_and_tracer(&mut internal, tracer_ptr);
        drop_clauses(&internal);
    }

    #[test]
    fn test_eager_rewrite_ite_to_xor_gate_whitebox() {
        // ITE gate '1 = (2 ? 3 : 4)' with the equivalence
        // '4 = -3' from binary clauses.  Rewriting '4 -> -3'
        // converts the gate to the XOR gate '-1 = (2 ^ 3)'.
        let mut internal = new_internal(4);
        add_clause(&mut internal, vec![1, 2, 3]);
        add_clause(&mut internal, vec![1, -2, 4]);
        add_clause(&mut internal, vec![-1, 2, -3]);
        add_clause(&mut internal, vec![-1, -2, -4]);
        add_clause(&mut internal, vec![-4, -3]);
        add_clause(&mut internal, vec![4, 3]);

        let closure = run_closure_keep_gates(&mut internal);
        assert_eq!(internal.stats.congruent, 1);
        assert_eq!(internal.stats.congruence_rw_ites, 1);
        assert!(closure.gates.iter().any(|g| {
            !g.garbage
                && g.tag == CongruenceGateType::XorGate
                && g.lhs == -1
                && g.rhs == vec![2, 3]
        }));
        assert!(!internal.unsat);
        drop(closure);

        drop_clauses(&internal);
    }

    #[test]
    fn test_eager_rewrite_ite_trivial_merge() {
        // ITE gate '1 = (2 ? 3 : 4)' with '3 = 4' from binaries.
        // Rewriting '4 -> 3' makes the branches equal and merges
        // '1' with '3' (the 'congruence_unary_ite' path).
        let mut internal = new_internal(4);
        add_clause(&mut internal, vec![1, 2, 3]);
        add_clause(&mut internal, vec![1, -2, 4]);
        add_clause(&mut internal, vec![-1, 2, -3]);
        add_clause(&mut internal, vec![-1, -2, -4]);
        add_clause(&mut internal, vec![-3, 4]);
        add_clause(&mut internal, vec![3, -4]);

        assert!(internal.extract_gates(true));
        // '3 = 4' plus '1 = 3' after the eager rewrite.
        assert_eq!(internal.stats.congruent, 2);
        assert!(internal.stats.congruence_unary_ite >= 1);
        assert_eq!(internal.stats.congruence_rw_ites, 1);
        assert!(!internal.unsat);

        drop_clauses(&internal);
    }

}
