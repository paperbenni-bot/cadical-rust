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
//  * Reimplemented (same observable effect, simpler mechanism): the
//    eager gate rewriting/simplification part of the closure
//    ('rewrite_gates', 'simplify_gates' and the per-gate-type rewrite
//    functions in the C++ code, several thousand lines predominantly
//    concerned with LRAT proof production).  Here gates are kept in
//    their extracted form and are *evaluated* under the current
//    representatives and root-level assignments to a fixpoint
//    ('evaluate_gate' and friends).  Derivations are exactly the
//    semantic consequences of the gate definitions: a falsified AND
//    input forces the LHS to false, an arity-one gate merges its LHS
//    with the remaining input, two gates over the same normalized
//    right-hand side merge their left-hand sides, an ITE gate with
//    assigned condition branches merges, and so on.  This is
//    incomplete relative to upstream (upstream also converts ITE
//    gates to AND/XOR gates during rewriting and propagates through
//    degenerated gates), but it is sound: every learned unit and
//    every added binary clause is a logical consequence of the
//    clauses defining the extracted gates.
//
//  * ITE extraction: ported from upstream — conditional
//    equivalences are searched ('find_conditional_equivalences',
//    'search_condeq'/'extract_condeq_pairs') and merged into ITE
//    gates ('merge_condeq'), finding all ITE gates for a literal.
//    (An earlier pairwise ternary scan is retained as
//    'extract_ite_gates_of_literal_scan', unused.)
//
//  * LRAT proof production (ported, adapted to the semantic
//    evaluator above): when LRAT (or FRAT) is enabled,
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
//    only weaker).  This differs from upstream's mechanism
//    (which rewrites gates eagerly in place and builds the
//    chains from the eagerly rewritten reason clauses) but
//    produces chains in the same format: the stored chain is
//    the reverse of the resolution sequence (main clause last).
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
//    upstream's unbounded DRAT-only producers (below) learn
//    a unit/binary that our bounded simulation cannot
//    derive; such merges/units are skipped in DRAT mode
//    exactly as in LRAT mode (sound weakening).
//    Still stubbed (precisely): the eager-rewriting merge
//    chain producers tied to upstream's in-place rewriting
//    ('produce_lrat_for_and_merge',
//    'produce_lrat_chain_for_xor_merge',
//    'add_xor_shrinking_proof_chain', the ITE merge/unit
//    chain producers, 'add_ite_turned_and_binary_clauses'
//    and friends; superseded here by the
//    simulation-verified derivations, which need no
//    supporting binary clauses because every intermediate
//    resolvent is itself emitted as a temporary clause),
//    upstream's 'check_and_add_to_proof_chain'/'chain'
//    intermediate-clause flow (ported as helpers, unused by
//    the semantic evaluator), and the debug-only
//    'check_*_implied' verifiers.
//
//  * 'forward_subsume_matching_clauses' is ported faithfully
//    (with garbage guards where upstream relies on assertions).
//
//  * 'propagate_binary_clauses_in_and_gates' is gated by
//    'congruenceanddummy' (and 'congruenceand') as upstream.
//
//  * Gates are stored in an owned 'Vec<Gate>' and referenced by index
//    instead of heap pointers in a custom hash table; the table is a
//    'HashMap' keyed by (gate type, right-hand side) instead of the
//    nonce hash of the C++ code.  Eager and lazy representatives
//    coincide without LRAT (as in the C++ code,
//    'find_eager_representative_and_compress' delegates to the lazy
//    representative when 'lrat' is off).

use crate::clause::Clause;
use crate::internal::Internal;
use std::collections::{HashMap, HashSet, VecDeque};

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
    !c.is_null() && unsafe { (*c).literals.contains(&lit) }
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
// ('Rewrite' in 'congruence.hpp').  Retained for the stubbed LRAT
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
    pub table: HashMap<(i32, Vec<i32>), usize>,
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
    // removed later by 'mark_duplicated_binary_clauses_as_garbage'.)
    pub binary_set: HashSet<(i32, i32)>,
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
            table: HashMap::new(),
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
            binary_set: HashSet::new(),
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
                return unsafe { (*c).literals.clone() };
            }
        }
        let internal_ptr = self.internal;
        let internal = unsafe { &*internal_ptr };
        for &c in internal.clauses.iter() {
            if unsafe { (*c).id } == id {
                return unsafe { (*c).literals.clone() };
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
        let c = Box::into_raw(Box::new(Clause::new(
            id,
            false,
            lits.len() as i32,
            lits.to_vec(),
        )));
        self.extra_clauses.push(c);
        if internal.proof != 0 {
            let proof = internal.proof as *mut crate::proof::Proof;
            unsafe { (*proof).add_derived_clause_literals(id, false, lits, chain) };
        }
        self.record_lrat(lits, chain);
        c
    }

    // Defining clauses (id, literals) of a gate.
    pub fn gate_pool(&self, gate_idx: usize) -> Vec<(i64, Vec<i32>)> {
        let mut pool: Vec<(i64, Vec<i32>)> = Vec::new();
        let mut seen: HashSet<i64> = HashSet::new();
        let g = &self.gates[gate_idx];
        if g.neg_lhs_id.is_present() && !g.neg_lhs_id.content.clause.is_null() {
            let c = g.neg_lhs_id.content.clause;
            let id = unsafe { (*c).id };
            if id != 0 && seen.insert(id) {
                pool.push((id, unsafe { (*c).literals.clone() }));
            }
        }
        for p in g.pos_lhs_ids.iter() {
            if p.clause.is_null() {
                continue;
            }
            let id = unsafe { (*p.clause).id };
            if id != 0 && seen.insert(id) {
                pool.push((id, unsafe { (*p.clause).literals.clone() }));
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
        let mut seen_ids: HashSet<i64> = pool.iter().map(|&(id, _)| id).collect();
        let mut vars: HashSet<i32> = HashSet::new();
        for &lit in lits.iter() {
            vars.insert(lit.abs());
        }
        for (_, clits) in pool.iter() {
            for &lit in clits.iter() {
                vars.insert(lit.abs());
            }
        }
        for &lit in lits.iter() {
            for l in [lit, -lit] {
                if let Some(hops) = self.rep_hops(l) {
                    for (id, hop_lits) in hops {
                        if seen_ids.insert(id) {
                            pool.push((id, hop_lits));
                        }
                    }
                }
            }
        }
        for v in vars {
            for l in [v, -v] {
                let id = self.unit_clause_id(l);
                if id != 0 && seen_ids.insert(id) {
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
        pool.push((unsafe { (*c).id }, unsafe { (*c).literals.clone() }));
        self.augment_pool(&mut pool, &[unit]);
        self.prove_unit_from_pool(&pool, unit)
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
                        (*equiv).hyper = true;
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
            self.gates[gate_idx].garbage = true;
            self.garbage.push(gate_idx);
        }
    }

    pub fn remove_gate(&mut self, gate_idx: usize) -> bool {
        if !self.gates[gate_idx].indexed {
            return false;
        }
        let key = (self.gates[gate_idx].tag as i32, self.gates[gate_idx].rhs.clone());
        if self.table.get(&key) == Some(&gate_idx) {
            self.table.remove(&key);
        }
        self.gates[gate_idx].indexed = false;
        true
    }

    pub fn index_gate(&mut self, gate_idx: usize) {
        debug_assert!(!self.gates[gate_idx].indexed);
        debug_assert!(self.gates[gate_idx].arity() > 1);
        let key = (self.gates[gate_idx].tag as i32, self.gates[gate_idx].rhs.clone());
        self.table.insert(key, gate_idx);
        self.gates[gate_idx].indexed = true;
    }

    // Search for a gate with the given rhs and type
    // ('find_gate_lits').  The C++ hash table can hold several gates
    // with the same rhs (one of them being the gate currently being
    // rewritten, passed as 'except'); this port's table holds at
    // most one gate per key, so an 'except' hit yields 'None'.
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
        let key = (tag as i32, rhs_lits.to_vec());
        match self.table.get(&key) {
            Some(&idx) if Some(idx) != except => {
                if self.gates[idx].garbage {
                    None
                } else {
                    Some(idx)
                }
            }
            _ => None,
        }
    }

    pub fn find_and_lits(&mut self, rhs_lits: &[i32], except: Option<usize>) -> Option<usize> {
        self.find_gate_lits(rhs_lits, CongruenceGateType::AndGate, except)
    }

    pub fn find_xor_lits(&mut self, rhs_lits: &[i32], except: Option<usize>) -> Option<usize> {
        self.find_gate_lits(rhs_lits, CongruenceGateType::XorGate, except)
    }

    pub fn find_xor_gate(&mut self, gate_idx: usize, except: Option<usize>) -> Option<usize> {
        let rhs_lits = self.gates[gate_idx].rhs.clone();
        self.find_gate_lits(&rhs_lits, CongruenceGateType::XorGate, except)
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
        // 'add_binary_clause'.
        self.binary_set.clear();
        let clauses = internal.clauses.clone();
        for &c in clauses.iter() {
            if unsafe { (*c).garbage } || unsafe { (*c).size } != 2 {
                continue;
            }
            let lits = unsafe { (*c).literals.clone() };
            if lits.len() >= 2 {
                self.binary_set.insert(binary_key(internal, lits[0], lits[1]));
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
                unsafe { ((*c).garbage, (*c).size, (*c).redundant) };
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
            let lits = unsafe { (*c).literals.clone() };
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
                unsafe { ((*d).garbage, (*d).redundant, (*d).size) };
            if garbage || redundant || size != 3 {
                continue;
            }
            let lits = unsafe { (*d).literals.clone() };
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
                                &unsafe { (*d).literals.clone() },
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
        let key = binary_key(internal, a, b);
        if self.binary_set.contains(&key) {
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
        if c.is_null() || !unsafe { (*c).redundant } {
            return;
        }
        let internal_ptr = self.internal;
        let internal = unsafe { &mut *internal_ptr };
        unsafe {
            (*c).redundant = false;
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
        if unsafe { (*subsumed).redundant } || !unsafe { (*subsuming).redundant } {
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
                unsafe { ((*c).garbage, (*c).redundant, (*c).size) };
            if garbage {
                continue;
            }
            if redundant && size != 2 {
                continue;
            }
            if size != 2 {
                continue;
            }
            let lits = unsafe { (*c).literals.clone() };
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
            let merged = if self.sim_mode() {
                let mut pool = self.gate_pool(h);
                if !base_clause.is_null() {
                    pool.push((
                        unsafe { (*base_clause).id },
                        unsafe { (*base_clause).literals.clone() },
                    ));
                }
                for p in self.lrat_chain_and_gate.iter() {
                    if !p.clause.is_null() {
                        pool.push((unsafe { (*p.clause).id }, unsafe { (*p.clause).literals.clone() }));
                    }
                }
                self.merge_from_pool(lhs, h_lhs, &pool)
            } else {
                self.merge_literals(lhs, h_lhs)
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
            if unsafe { (*w.clause).garbage } {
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
            if unsafe { (*w.clause).garbage } {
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
        debug_assert!(!unsafe { (*c).garbage });
        debug_assert!(self.lrat_chain.is_empty());
        crate::LOG!(c, "extracting and gates with clause");
        let arity_limit =
            std::cmp::min(internal.opts.congruenceandarity, MAX_ARITY) as usize;
        let size_limit = arity_limit + 1;
        let mut max_negbincount = 0usize;
        self.lits.clear();
        let clits = unsafe { (*c).literals.clone() };
        let mut size = 0usize;
        for lit in clits.iter() {
            let lit = *lit;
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
            if unsafe { (*c).garbage } {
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
                unsafe { ((*c).garbage, (*c).size, (*c).hyper, (*c).redundant) };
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
        self.glargecounts = vec![0u64; need];
        let clauses = internal.clauses.clone();
        for &c in clauses.iter() {
            crate::LOG!(c, "considering clause for XOR");
            let (redundant, garbage, size) =
                unsafe { ((*c).redundant, (*c).garbage, (*c).size) };
            if redundant || garbage || size < 3 {
                continue;
            }
            let lits = unsafe { (*c).literals.clone() };
            let mut size_unassigned = 0u32;
            let mut skip = false;
            for lit in lits.iter() {
                let v = internal.val(*lit);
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
            for lit in lits.iter() {
                if internal.val(*lit) == 0 {
                    *self.largecount(*lit) += 1;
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
            self.gnew_largecounts = vec![0u64; need];
            let cand_len = candidates.len();
            let mut j = 0usize;
            for i in 0..cand_len {
                let c = candidates[i];
                let lits = unsafe { (*c).literals.clone() };
                let mut size_unassigned = 0u32;
                for lit in lits.iter() {
                    if internal.val(*lit) == 0 {
                        size_unassigned += 1;
                    }
                }
                debug_assert!(size_unassigned >= 3);
                debug_assert!(size_unassigned <= size_limit);
                let arity = size_unassigned - 1;
                let needed_clauses = 1u64 << (arity - 1);
                let mut enough = true;
                for lit in lits.iter() {
                    if self.largecount_val(*lit) < needed_clauses {
                        enough = false;
                        break;
                    }
                }
                if !enough {
                    removed += 1;
                    continue;
                }
                for lit in lits.iter() {
                    if internal.val(*lit) == 0 {
                        *self.new_largecounts_ref(*lit) += 1;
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
        let candidates_snapshot = candidates.clone();
        for &c in candidates_snapshot.iter() {
            if internal.terminated_asynchronously() {
                return;
            }
            let lits = unsafe { (*c).literals.clone() };
            for lit in lits.iter() {
                internal.occs(*lit).push(c);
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
            if unsafe { (*c).garbage } {
                continue;
            }
            if (unsafe { (*c).size } as usize) < size_lits {
                continue;
            }
            let clits = unsafe { (*c).literals.clone() };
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
            if !bad && found == size_lits && !unsafe { (*c).garbage } {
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
            let merged = if self.sim_mode() {
                let mut pool = self.gate_pool(h);
                for p in glauses.iter() {
                    if !p.clause.is_null() {
                        pool.push((unsafe { (*p.clause).id }, unsafe { (*p.clause).literals.clone() }));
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
        let clits = unsafe { (*c).literals.clone() };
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
                debug_assert!(!unsafe { (*d).redundant });
                glauses.push(LitClausePair::new(i as i32, d));
            } else {
                debug_assert!(!unsafe { (*c).redundant });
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
            if unsafe { (*c).garbage } {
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
    // 'extract_condeq_pairs', 'merge_condeq' below, retained as
    // stubs).  Here the same four-clause ITE definition is searched
    // by a pairwise scan of the ternary clauses containing the LHS
    // literal, as in 'gates.rs::find_if_then_else'.  This finds one
    // ITE gate per literal (the C++ search finds all of them).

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
        if unsafe { (*d).garbage } || unsafe { (*d).size } < 3 {
            return None;
        }
        let lits = unsafe { (*d).literals.clone() };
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
        if unsafe { (*d).garbage } {
            return false;
        }
        let lits = unsafe { (*d).literals.clone() };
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
            let merged = if self.sim_mode() {
                let pool: Vec<(i64, Vec<i32>)> = clauses
                    .iter()
                    .filter(|p| !p.clause.is_null())
                    .map(|p| (unsafe { (*p.clause).id }, unsafe { (*p.clause).literals.clone() }))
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
            let merged = if self.sim_mode() {
                let mut pool = self.gate_pool(h_idx);
                for p in g.pos_lhs_ids.iter() {
                    if !p.clause.is_null() {
                        pool.push((unsafe { (*p.clause).id }, unsafe { (*p.clause).literals.clone() }));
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

    fn check_ite_gate_implied_gate(&mut self, _rhs: &[i32], _lhs: i32) {
        // Debug-only verification in the C++ code
        // ('check_ite_gate_implied'); see the 'check_*' stubs below.
    }

    pub fn init_ite_gate_extraction(&mut self, candidates: &mut Vec<ClauseSize>) {
        let internal_ptr = self.internal;
        let internal = unsafe { &mut *internal_ptr };
        let max_var = internal.max_var as usize;
        let need = 2 * max_var + 3;
        self.glargecounts = vec![0u64; need];
        let mut ternary: Vec<*mut Clause> = Vec::new();
        let clauses = internal.clauses.clone();
        for &c in clauses.iter() {
            let (garbage, redundant, size) =
                unsafe { ((*c).garbage, (*c).redundant, (*c).size) };
            if garbage || redundant || size < 3 {
                continue;
            }
            let lits = unsafe { (*c).literals.clone() };
            let mut size_unassigned = 0u32;
            let mut skip = false;
            for lit in lits.iter() {
                let v = internal.val(*lit);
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
            for lit in lits.iter() {
                if internal.val(*lit) == 0 {
                    *self.largecount(*lit) += 1;
                }
            }
        }
        crate::LOG!("counted {} ternary ITE candidates", ternary.len());
        for &c in ternary.iter() {
            debug_assert!(!unsafe { (*c).garbage });
            debug_assert!(!unsafe { (*c).redundant });
            if internal.terminated_asynchronously() {
                break;
            }
            let lits = unsafe { (*c).literals.clone() };
            let mut positive = 0u32;
            let mut negative = 0u32;
            let mut twice = 0u32;
            let mut skip = false;
            for lit in lits.iter() {
                if internal.val(*lit) != 0 {
                    continue;
                }
                let count_not_lit = self.largecount_val(-*lit);
                if count_not_lit == 0 {
                    skip = true;
                    break;
                }
                let count_lit = self.largecount_val(*lit);
                debug_assert!(count_lit > 0);
                if count_lit > 1 && count_not_lit > 1 {
                    twice += 1;
                }
                if *lit < 0 {
                    negative += 1;
                } else {
                    positive += 1;
                }
            }
            if skip || twice < 2 {
                continue;
            }
            debug_assert_ne!(unsafe { (*c).size }, 2);
            for lit in lits.iter() {
                internal.occs(*lit).push(c);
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
        let occs = internal.occs(lit).clone();
        for &c in occs.iter() {
            debug_assert_ne!(unsafe { (*c).size }, 2);
            let clits = unsafe { (*c).literals.clone() };
            let (mut first, mut second) = (0i32, 0i32);
            let mut valid = true;
            for other in clits.iter() {
                let other = *other;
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
            if unsafe { (*c).garbage } || unsafe { (*c).size } != 2 {
                continue;
            }
            let lits = unsafe { (*c).literals.clone() };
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
            (unsafe { (*c1).id }, unsafe { (*c1).literals.clone() }),
            (unsafe { (*c2).id }, unsafe { (*c2).literals.clone() }),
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
                .sim_derive(unsafe { (*c1).id }, &unsafe { (*c1).literals.clone() }, &target_a)
                .or_else(|| self.sim_derive(unsafe { (*c2).id }, &unsafe { (*c2).literals.clone() }, &target_a))
                .or_else(|| self.prove_from_pool(&pool, &target_a, 4));
            let chain_b = self
                .sim_derive(unsafe { (*c2).id }, &unsafe { (*c2).literals.clone() }, &target_b)
                .or_else(|| self.sim_derive(unsafe { (*c1).id }, &unsafe { (*c1).literals.clone() }, &target_b))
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
    // Gate *, ...)', non-LRAT part).  The C++ special case for
    // degenerated AND gates with a false LHS cannot occur here
    // because this port never creates such gates (they arise from
    // ITE-to-AND conversion during rewriting, which is replaced by
    // 'evaluate_ite_gate').
    pub fn merge_literals_gates(
        &mut self,
        g_idx: usize,
        h_idx: usize,
        lit: i32,
        other: i32,
    ) -> bool {
        debug_assert_eq!(self.gates[g_idx].lhs, lit);
        debug_assert!(g_idx == h_idx || self.gates[h_idx].lhs == other);
        if self.gates[g_idx].degenerated_gate == SPECIAL_DEGENERATED_AND_LHS_FALSE
            || self.gates[h_idx].degenerated_gate == SPECIAL_DEGENERATED_AND_LHS_FALSE
        {
            // TODO(congruence): degenerated-AND/false special case
            // (only reachable after ITE-to-AND conversion, which
            // this port does not perform).  Fall back to the plain
            // literal merge.
            crate::LOG!("merging special AND case with both side < 0 (fallback)");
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
                        if unsafe { (*w.clause).garbage } {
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
                                            &unsafe { (*c_other).literals.clone() },
                                        );
                                        if sim.resolve(
                                            unsafe { (*w.clause).id },
                                            &unsafe { (*w.clause).literals.clone() },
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
                    if unsafe { (*w.clause).garbage } {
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
                    if unsafe { (*w.clause).garbage } {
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
    // Gate evaluation: the representative-based replacement for the
    // C++ eager rewriting/simplification machinery
    // ('rewrite_gates'/'simplify_gates' and the per-type rewrite
    // functions, which are retained below as evaluation delegates /
    // stubs).  Gates keep their extracted form; each evaluation
    // maps the LHS and RHS through the lazy representatives and
    // derives the semantic consequences of the gate definition
    // under the current root-level assignments.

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

    // 'simplify_gate' in the C++ code: dispatch by gate type.  Here
    // simplification and rewriting are unified in 'evaluate_gate'.
    pub fn simplify_gate(&mut self, gate_idx: usize) -> bool {
        let _ = self.evaluate_gate(gate_idx);
        !unsafe { (*self.internal).unsat }
    }

    pub fn simplify_and_gate(&mut self, gate_idx: usize) {
        let _ = self.evaluate_gate(gate_idx);
    }

    pub fn simplify_xor_gate(&mut self, gate_idx: usize) {
        let _ = self.evaluate_gate(gate_idx);
    }

    pub fn simplify_ite_gate(&mut self, gate_idx: usize) {
        let _ = self.evaluate_gate(gate_idx);
    }

    // Merge gates whose normalized right-hand sides coincide
    // ('update_and_gate'/'update_xor_gate' duplicate detection in
    // the C++ code, applied here after representative mapping).
    pub fn merge_duplicate_gates(&mut self) -> bool {
        let mut changed = false;
        let mut seen: HashMap<(i32, Vec<i32>), (i32, usize)> = HashMap::new();
        let ngates = self.gates.len();
        for gate_idx in 0..ngates {
            if unsafe { (*self.internal).unsat } {
                break;
            }
            if self.gates[gate_idx].garbage {
                continue;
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
                    (mapped_lhs, mapped_rhs.clone())
                }
            };
            let key = (tag as i32, key_rhs);
            match seen.get(&key).copied() {
                Some((existing_lhs, existing_idx)) => {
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
                None => {
                    seen.insert(key, (key_lhs, gate_idx));
                }
            }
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
        // Evaluate the gates containing 'lit' or '-lit'
        // ('simplify_gates(lit) && simplify_gates(-lit)').
        let mut todo: Vec<usize> = Vec::new();
        for l in [lit, -lit] {
            let v = self.vlit(l);
            if v < self.gatetab.len() {
                for &gi in self.gatetab[v].iter() {
                    if !todo.contains(&gi) {
                        todo.push(gi);
                    }
                }
            }
        }
        for gi in todo {
            if !self.simplify_gate(gi) {
                return false;
            }
        }
        true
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

    // Propagate one scheduled equivalence ('propagate_equivalence'):
    // import it into the eager representatives and evaluate the
    // gates containing the literal.
    pub fn propagate_equivalence(&mut self, lit: i32) -> bool {
        if unsafe { (*self.internal).val(lit) } != 0 {
            return true;
        }
        crate::LOG!("propagating literal {}", lit);
        self.import_lazy_and_find_eager_representative_and_compress_both(lit);
        let _repr = self.find_eager_representative_and_compress(lit);
        let mut todo: Vec<usize> = Vec::new();
        for l in [lit, -lit] {
            let v = self.vlit(l);
            if v < self.gatetab.len() {
                for &gi in self.gatetab[v].iter() {
                    if !todo.contains(&gi) {
                        todo.push(gi);
                    }
                }
            }
        }
        for gi in todo {
            if !self.simplify_gate(gi) {
                return false;
            }
        }
        true
    }

    // A binary clause 'a v b' can be seen as the gate
    // 'false = -a & -b' ('propagate_binary_clauses_in_and_gates').
    // If such an AND gate exists, its LHS is forced to false.
    pub fn propagate_binary_clauses_in_and_gates(&mut self) -> bool {
        {
            let internal_ptr = self.internal;
            let internal = unsafe { &*internal_ptr };
            if internal.opts.congruenceanddummy == 0 || internal.opts.congruenceand == 0 {
                return false;
            }
        }
        let mut found_new_unit = false;
        // Map normalized AND right-hand sides to their LHS.
        let mut and_map: HashMap<Vec<i32>, (i32, usize)> = HashMap::new();
        let ngates = self.gates.len();
        for gate_idx in 0..ngates {
            if self.gates[gate_idx].garbage
                || self.gates[gate_idx].tag != CongruenceGateType::AndGate
            {
                continue;
            }
            let (lhs, rhs_stored) = {
                let g = &self.gates[gate_idx];
                (g.lhs, g.rhs.clone())
            };
            let mapped_lhs = self.map_rep(lhs);
            let mut mapped_rhs: Vec<i32> = Vec::with_capacity(rhs_stored.len());
            for lit in rhs_stored.iter() {
                mapped_rhs.push(self.map_rep(*lit));
            }
            if let Some(kept) = self.normalized_and_lits(mapped_lhs, &mapped_rhs) {
                and_map.entry(kept).or_insert((mapped_lhs, gate_idx));
            }
        }
        if and_map.is_empty() {
            return false;
        }
        let clauses = {
            let internal_ptr = self.internal;
            unsafe { (*internal_ptr).clauses.clone() }
        };
        for &c in clauses.iter() {
            if unsafe { (*self.internal).unsat } {
                break;
            }
            let (garbage, size) = unsafe { ((*c).garbage, (*c).size) };
            if garbage || size != 2 {
                continue;
            }
            let lits = unsafe { (*c).literals.clone() };
            if lits.len() < 2 {
                continue;
            }
            let mut rhs_pair = [
                self.map_rep(-lits[0]),
                self.map_rep(-lits[1]),
            ];
            if rhs_pair[0] == -rhs_pair[1] {
                continue; // tautological after rewriting
            }
            // Clause is satisfied after rewriting: skip.
            let satisfied = {
                let internal_ptr = self.internal;
                let internal = unsafe { &*internal_ptr };
                internal.val(-rhs_pair[0]) > 0 || internal.val(-rhs_pair[1]) > 0
            };
            if satisfied {
                continue;
            }
            self.sort_literals_by_var(&mut rhs_pair);
            if let Some(&(glhs, gate_idx)) = and_map.get(&rhs_pair.to_vec()) {
                let glhs_val = unsafe { (*self.internal).val(glhs) };
                if glhs_val < 0 {
                    continue;
                }
                crate::LOG!(c, "binary clause as dummy AND gate forces {}", -glhs);
                // In LRAT mode also include the binary clause in
                // the proof pool by way of the gate context: the
                // unit derivation is over the AND gate enlarged
                // with this clause, handled by temporarily
                // extending the ctx gate pool in
                // 'learn_unit_if_new' via a synthetic context.
                let saved_ctx = self.lrat_ctx_gate;
                if self.sim_mode() {
                    self.lrat_ctx_gate = Some(gate_idx);
                    if let Some(chain) = self.prove_dummy_and_unit(c, gate_idx, -glhs) {
                        self.lrat_chain = chain;
                        self.lrat_ctx_gate = saved_ctx;
                        self.learn_congruence_unit(-glhs);
                        unsafe { (*self.internal).stats.congruence_dummy_ands += 1 };
                        found_new_unit = true;
                        continue;
                    }
                    self.lrat_ctx_gate = saved_ctx;
                    continue;
                }
                if self.learn_unit_if_new(-glhs) {
                    let internal_ptr = self.internal;
                    unsafe { (*internal_ptr).stats.congruence_dummy_ands += 1 };
                    found_new_unit = true;
                }
            }
        }
        found_new_unit
    }

    // Fixpoint propagation of the scheduled equivalences and the
    // units appearing during evaluation
    // ('propagate_units_and_equivalences').  Returns the number of
    // scheduled equivalences propagated.
    pub fn propagate_units_and_equivalences(&mut self) -> usize {
        if unsafe { (*self.internal).terminated_asynchronously() } {
            return 0;
        }
        crate::LOG!("propagating {} units/equivalences in congruence", self.schedule.len());
        let mut propagated = 0usize;
        loop {
            // Propagate new units over gates, importing scheduled
            // equivalences one by one (as in the C++ code).
            while self.propagate_units() && !self.schedule.is_empty() {
                if unsafe { (*self.internal).terminated_asynchronously() } {
                    return 0;
                }
                debug_assert!(!unsafe { (*self.internal).unsat });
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
            // Evaluate all gates (covers the gates not reached by
            // the per-literal propagation above) and the dummy
            // binary-AND propagation.
            let changed = self.evaluate_gates_once();
            let found_new_unit = self.propagate_binary_clauses_in_and_gates();
            if unsafe { (*self.internal).unsat } {
                break;
            }
            if !changed && !found_new_unit && self.schedule.is_empty() {
                break;
            }
            if self.units >= unsafe { (*self.internal).trail.len() }
                && self.schedule.is_empty()
                && !changed
                && !found_new_unit
            {
                break;
            }
            // Otherwise loop: new units/merges from the evaluation
            // are propagated by the next iteration.  Termination:
            // every iteration that continues learned a new unit or
            // merged representatives (finite).
        }
        debug_assert!(unsafe { (*self.internal).unsat } || self.schedule.is_empty());
        crate::LOG!("propagated {} congruence equivalences", propagated);
        propagated
    }
}


impl Closure {
    /*--------------------------------------------------------------------*/
    // Gate rewriting ('rewrite_*'/'update_*' in the C++ code).
    //
    // In this port gates are not rewritten in place: evaluation
    // maps literals through the representatives, so 'rewrite_*'
    // delegate to 'evaluate_gate'.  The ITE-to-AND/XOR conversion
    // functions and the LRAT update functions are stubbed (their
    // observable effects on the clause database are covered by
    // 'evaluate_ite_gate', which handles assigned conditions and
    // the 'then == -else' XOR case directly).

    pub fn rewriting_lhs(&mut self, gate_idx: usize, dst: i32) -> bool {
        if dst != self.gates[gate_idx].lhs && dst != -self.gates[gate_idx].lhs {
            return false;
        }
        self.mark_garbage_gate(gate_idx);
        true
    }

    pub fn rewrite_and_gate(&mut self, gate_idx: usize, _dst: i32, _src: i32, _id1: i64, _id2: i64) {
        let _ = self.evaluate_gate(gate_idx);
    }

    pub fn rewrite_xor_gate(&mut self, gate_idx: usize, _dst: i32, _src: i32) {
        let _ = self.evaluate_gate(gate_idx);
    }

    pub fn rewrite_ite_gate(&mut self, gate_idx: usize, _dst: i32, _src: i32) {
        let _ = self.evaluate_gate(gate_idx);
    }

    pub fn rewrite_gate(&mut self, gate_idx: usize, dst: i32, src: i32, id1: i64, id2: i64) -> bool {
        match self.gates[gate_idx].tag {
            CongruenceGateType::AndGate => self.rewrite_and_gate(gate_idx, dst, src, id1, id2),
            CongruenceGateType::XorGate => self.rewrite_xor_gate(gate_idx, dst, src),
            CongruenceGateType::IteGate => self.rewrite_ite_gate(gate_idx, dst, src),
        }
        !unsafe { (*self.internal).unsat }
    }

    // Evaluate all gates containing 'src' ('rewrite_gates').  The
    // C++ code additionally moves the gates from the 'src'
    // occurrence list to the 'dst' list because it rewrites them in
    // place; here the stored rhs never changes (rewriting is
    // virtual, through representatives), so the occurrence lists
    // are left unchanged.
    pub fn rewrite_gates(&mut self, _dst: i32, src: i32, _id1: i64, _id2: i64) -> bool {
        let v = self.vlit(src);
        let todo: Vec<usize> = if v < self.gatetab.len() {
            self.gatetab[v].clone()
        } else {
            Vec::new()
        };
        for gi in todo {
            if !self.rewrite_gate(gi, _dst, src, _id1, _id2) {
                return false;
            }
        }
        true
    }

    // TODO(congruence): the in-place gate update/shrink functions
    // below are replaced by representative-based evaluation
    // ('evaluate_*_gate', 'merge_duplicate_gates'); they are kept
    // as no-op stubs for parity with the C++ API and are not called
    // on any reachable path in this port.
    pub fn shrink_and_gate(&mut self, _gate_idx: usize, _falsifies: i32, _clashing: i32) {}
    pub fn update_and_gate(&mut self, _gate_idx: usize) {}
    pub fn update_xor_gate(&mut self, _gate_idx: usize) {}

    // TODO(congruence): ITE-to-AND/XOR conversion during gate
    // rewriting.  The semantic cases (condition assigned, branches
    // assigned/equal/opposite) are handled directly in
    // 'evaluate_ite_gate'.
    pub fn rewrite_ite_gate_to_xor_or_and(
        &mut self,
        _gate_idx: usize,
        _tag: CongruenceGateType,
        _src: i32,
        _dst: i32,
        _cond: i32,
        _then_lit: i32,
        _else_lit: i32,
    ) -> bool {
        false
    }
    pub fn rewrite_ite_gate_else_to_not_then(&mut self, _gate_idx: usize, _a: i32, _b: i32, _c: i32) -> bool {
        false
    }
    pub fn rewrite_ite_gate_to_and(
        &mut self,
        _gate_idx: usize,
        _dst: i32,
        _src: i32,
        _c: usize,
        _d: usize,
        _cond_lit_to_learn_if_degenerated: i32,
    ) -> bool {
        false
    }
    pub fn rewrite_ite_gate_to_xor(&mut self, _gate_idx: usize) -> bool {
        false
    }
    pub fn rewrite_ite_gate_update_lrat_reasons(&mut self, _gate_idx: usize, _src: i32, _dst: i32) {}
    pub fn simplify_ite_gate_to_and(&mut self, _gate_idx: usize, _idx1: usize, _idx2: usize, _removed: i32) -> bool {
        false
    }

    /*--------------------------------------------------------------------*/
    // Overall scheduling / reset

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
                    let lits = unsafe { (*c).literals.clone() };
                    unsafe { (*proof).delete_clause(id, false, &lits) };
                }
                unsafe { drop(Box::from_raw(c)) };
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
        // TODO(post-3.1.0): upstream sets 'new_binary_since_dedup'
        // here when 'initial_old_merged != new_merged'; that field
        // is not ported yet (see 'analyze.rs').
        let _ = initial_old_merged;
        new_merged != old_merged
    }
}

/*------------------------------------------------------------------------*/
// LRAT proof production, proof-chain handling, debug checks and the
// conditional-equivalence ITE search drivers.
//
// Representative-id chains, temporary clauses, clause rewriting
// for proofs and the proof-chain helpers are ported below (the
// semantic evaluator's derivations mostly use the simulation
// helpers near the top of this file instead).  The remaining
// eager-rewriting merge producers are retained as documented
// stubs (see the file header).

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
        let clits = unsafe { (*c).literals.clone() };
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
        let clits = unsafe { (*c).literals.clone() };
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
        let clits = unsafe { (*c).literals.clone() };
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
            Some(nc) => opt.content.clause = nc,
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
        let lits = unsafe { (*c).literals.clone() };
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
        // terminator.  Deletion is in 'delete_proof_chain' (stubbed).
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

    pub fn add_ite_turned_and_binary_clauses(&mut self, _gate_idx: usize) {
        // TODO(lrat): supporting binary clauses for DRAT proofs.
    }

    pub fn produce_lrat_for_and_merge(
        &mut self,
        _g: usize,
        _h: usize,
        _extra_reasons_lit: &mut Vec<i64>,
        _extra_reasons_ulit: &mut Vec<i64>,
        _remove_units: bool,
    ) {
        // TODO(lrat): LRAT reasons for merging two AND gates.
    }

    pub fn update_and_gate_unit_build_lrat_chain(
        &mut self,
        _g: usize,
        _src: i32,
        _id1: i64,
        _id2: i64,
        _dst: i32,
        _extra_reasons_lit: &mut Vec<i64>,
        _extra_reasons_ulit: &mut Vec<i64>,
    ) {
        // TODO(lrat): LRAT chain for an AND gate reduced to a unit.
    }

    pub fn learn_congruence_unit_falsifies_lrat_chain(
        &mut self,
        _g: usize,
        _src: i32,
        _dst: i32,
        _clashing: i32,
        _falsified: i32,
        _unit: i32,
    ) {
        // TODO(lrat): LRAT chain for a falsified AND gate.
    }

    pub fn learn_congruence_unit_when_lhs_set(
        &mut self,
        _g: usize,
        _src: i32,
        _id1: i64,
        _id2: i64,
        _dst: i32,
    ) {
        // TODO(lrat): LRAT reasons when the AND LHS is already set.
    }

    pub fn produce_lrat_chain_for_xor_merge(
        &mut self,
        _g: usize,
        _lhs1: i32,
        _clauses2: &[LitClausePair],
        _lhs2: i32,
        _to_lrat: &mut Vec<i64>,
        _back_lrat: &mut Vec<i64>,
    ) {
        // TODO(lrat): LRAT chain for merging two XOR gates.
    }

    pub fn add_xor_shrinking_proof_chain(&mut self, _gate_idx: usize, _src: i32) {
        // TODO(lrat): proof chain for a shrinking XOR gate.
    }

    pub fn add_ite_matching_proof_chain(
        &mut self,
        _g: usize,
        _h: usize,
        _lhs1: i32,
        _lhs2: i32,
        _reasons1: &mut Vec<i64>,
        _reasons2: &mut Vec<i64>,
    ) {
        // TODO(lrat): proof chain for matching two ITE gates.
    }

    pub fn simplify_unit_xor_lrat_clauses(&mut self, _source: &[LitClausePair], _lhs: i32) {
        // TODO(lrat): rewrite XOR reasons down to a unit clause.
    }

    pub fn simplify_and_sort_xor_lrat_clauses(
        &mut self,
        _source: &[LitClausePair],
        _target: &mut Vec<LitClausePair>,
        _lhs: i32,
        _except2: i32,
        _flip: bool,
    ) {
        // TODO(lrat): rewrite and sort XOR reason clauses.
    }

    pub fn gate_sort_lrat_reasons_pair(
        &mut self,
        _pair: &mut LitClausePair,
        _lhs: i32,
        _except2: i32,
        _flip: bool,
    ) {
        // TODO(lrat): sort one XOR reason clause.
    }

    pub fn gate_sort_lrat_reasons(
        &mut self,
        _xs: &mut Vec<LitClausePair>,
        _lhs: i32,
        _except2: i32,
        _flip: bool,
    ) {
        // TODO(lrat): sort XOR reason clauses.
    }

    pub fn produce_ite_merge_then_else_reasons(
        &mut self,
        _g: usize,
        _dst: i32,
        _src: i32,
        _reasons_implication: &mut Vec<i64>,
        _reasons_back: &mut Vec<i64>,
    ) {
        // TODO(lrat): reasons for 'lhs = (cond ? t : t)' merging.
    }

    pub fn produce_ite_merge_lhs_then_else_reasons(
        &mut self,
        _g: usize,
        _flag: bool,
        _lit: i32,
    ) -> bool {
        // TODO(lrat): reasons for the '-lhs = cond ? lhs : else' case.
        false
    }

    pub fn produce_ite_merge_rhs_cond(&mut self, _g: usize, _else_lit: i32, _lhs: i32) {
        // TODO(lrat): unit proof for 'c := c ? !e : e'.
    }

    pub fn simplify_ite_gate_produce_unit_lrat(
        &mut self,
        _g: usize,
        _lit: i32,
        _idx1: usize,
        _idx2: usize,
    ) {
        // TODO(lrat): unit proof for an ITE with both branches set.
    }

    pub fn produce_lrat_for_ite_merge_same_then_else_lrat(
        &mut self,
        _clauses: &mut Vec<LitClausePair>,
        _reasons_implication: &mut Vec<i64>,
        _reasons_back: &mut Vec<i64>,
    ) {
        // TODO(lrat): same-then/else merge reasons.
    }

    pub fn simplify_ite_gate_then_else_set(
        &mut self,
        _g: usize,
        _reasons_implication: &mut Vec<i64>,
        _reasons_back: &mut Vec<i64>,
        _idx1: usize,
        _idx2: usize,
    ) {
        // TODO(lrat): reasons for an ITE reduced to an equivalence.
    }

    pub fn simplify_ite_gate_condition_set(
        &mut self,
        _g: usize,
        _reasons_lrat: &mut Vec<i64>,
        _reasons_back_lrat: &mut Vec<i64>,
        _idx1: usize,
        _idx2: usize,
    ) {
        // TODO(lrat): reasons for an ITE with assigned condition.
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
        let clauses = unsafe { (*self.internal).clauses.clone() };
        for &c in clauses.iter() {
            if unsafe { (*c).garbage } {
                continue;
            }
            if unsafe { (*c).redundant } {
                continue;
            }
            if unsafe { (*c).size } == 2 {
                continue;
            }
            debug_assert!(unsafe { (*self.internal).analyzed.is_empty() });
            let mut contains_matchable = false;
            let clits = unsafe { (*c).literals.clone() };
            for lit in clits.iter() {
                let lit = *lit;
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
            let analyzed_snapshot = unsafe { (*self.internal).analyzed.clone() };
            for lit in analyzed_snapshot.iter() {
                *self.marked(*lit) = 0;
            }
            unsafe { (*self.internal).analyzed.clear() };
            if unsafe { (*c).garbage } {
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
            if unsafe { (*c).garbage } {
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
        if unsafe { (*subsumed).redundant } {
            internal.stats.subsumed_redundant += 1;
        } else {
            internal.stats.subsumed_irredundant += 1;
        }
        crate::LOG!(subsumed, "subsumed (forward)");
        debug_assert!(unsafe { (*subsuming).size } <= unsafe { (*subsumed).size });
        if unsafe { (*subsumed).redundant } || !unsafe { (*subsuming).redundant } {
            internal.mark_garbage(subsumed);
            return;
        }
        crate::LOG!("turning redundant subsuming clause into irredundant clause (forward)");
        unsafe {
            (*subsuming).redundant = false;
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
        debug_assert!(!unsafe { (*subsumed).garbage });
        let internal_ptr = self.internal;
        let subsumed_lits = unsafe { (*subsumed).literals.clone() };
        for lit in subsumed_lits.iter() {
            let repr_lit = self.find_representative_already_compressed(*lit);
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
        'outer: for lit in subsumed_lits.iter() {
            let repr_lit = self.find_representative_already_compressed(*lit);
            let occs_snapshot = {
                let internal = unsafe { &mut *internal_ptr };
                internal.occs(repr_lit).clone()
            };
            let count = occs_snapshot.len();
            if count < count_least {
                count_least = count;
                least_occurring_lit = repr_lit;
            }
            for &d in occs_snapshot.iter() {
                if d == subsumed || unsafe { (*d).garbage } {
                    continue;
                }
                if !unsafe { (*subsumed).redundant } && unsafe { (*d).redundant } {
                    continue;
                }
                let dlits = unsafe { (*d).literals.clone() };
                let mut all_marked = true;
                for other in dlits.iter() {
                    let v = unsafe { (*internal_ptr).val(*other) };
                    if v < 0 {
                        continue;
                    }
                    debug_assert_eq!(v, 0);
                    let repr_other =
                        self.find_representative_already_compressed(*other);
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
        for lit in subsumed_lits.iter() {
            let repr_lit = self.find_representative_already_compressed(*lit);
            let v = unsafe { (*internal_ptr).val(*lit) };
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

    /*--------------------------------------------------------------------*/
    // Debug-only implied-gate checks ('check_*' in the C++ code).
    // These only assert in debug builds upstream; they have no
    // effect on the clause database.

    pub fn check_and_gate_implied(&mut self, _gate_idx: usize) {
        // TODO(congruence): debug check (opts.check / NDEBUG only).
    }

    pub fn check_xor_gate_implied(&mut self, _gate_idx: usize) {
        // TODO(congruence): debug check.
    }

    pub fn check_ite_gate_implied(&mut self, _gate_idx: usize) {
        // TODO(congruence): debug check.
    }

    pub fn check_ite_lrat_reasons(&mut self, _gate_idx: usize) {
        // TODO(lrat): debug check of ITE reason clauses.
    }

    pub fn check_ite_implied(&mut self, _lhs: i32, _cond: i32, _then_lit: i32, _else_lit: i32) {
        // TODO(congruence): debug check.
    }

    pub fn check_ternary(&mut self, _a: i32, _b: i32, _c: i32) {
        // TODO(congruence): debug check.
    }

    pub fn check_binary_implied(&mut self, _a: i32, _b: i32) {
        // TODO(congruence): debug check.
    }

    pub fn check_implied(&mut self) {
        // TODO(congruence): debug check.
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
        let c = Box::into_raw(Box::new(Clause::new(id, false, 0, literals)));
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
            unsafe { drop(Box::from_raw(c)) };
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
        assert!(unsafe { (*subsumed).garbage });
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
}
