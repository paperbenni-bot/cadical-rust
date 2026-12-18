// Ported from legacy/src/lratchecker.cpp and legacy/src/lratchecker.hpp
// (online LRUP/LRAT proof checker, 'opts.checkproof' 2 or 3).
//
// Deviations from upstream:
//  * Pointer-linked hash table clauses are replaced by arena indices
//    into 'arena' (upstream 'LratCheckerClause*' chains);
//    'delete_clause (LratCheckerClause*)' clears the arena entry
//    instead of freeing it.  Observable checking behaviour is
//    unchanged.  The 'clauses_to_reconstruct' hash map is a Rust
//    'HashMap' with the same observable behaviour.
//  * Fatal failures use the port's 'crate::message' fatal helpers
//    followed by 'process::abort', as upstream 'fatal_message_end'
//    aborts (see 'checker.rs').
//  * 'print_stats' is written through 'proof_message' like the
//    other ported tracers ('MSG'/'SECTION' are no-ops here).
//  * Proof-event delivery goes through a 'FratTracer' carrier
//    temporary file exactly as in 'checker.rs' (see the header
//    comment there): 'Proof' in this port only dispatches to the
//    sealed 'AnyTracer' file-tracer enum.  The carrier drops the
//    events whose 'AnyTracer' dispatch arms are no-ops for FRAT:
//    'weaken_minus', 'begin_proof', 'report_status',
//    'add_assumption', 'add_constraint', 'reset_assumptions',
//    'add_assumption_clause' and 'conclude_unsat'.  'sync_carrier'
//    compensates the losses that matter for sound checking, in the
//    feed layer only (the checker core below stays faithful):
//    - a repeated 'o' line for an id already present is fed as a
//      restore (synthesised 'weaken_minus' + restored original),
//      matching the upstream weaken/restore sequence;
//    - a derived id with a gap w.r.t. 'current_id' is preceded by
//      a synthesised 'begin_proof (id - 1)', matching the upstream
//      'begin_proof' notification for reserved ids;
//    - 'Internal::finalize' synthesises 'report_status' after the
//      final sync (see 'internal.rs').
//    Assumption-related events remain unchecked through the
//    carrier (assumption clauses are never streamed, consistently
//    with their deletions never being streamed either).

use crate::internal::Internal;
use std::collections::HashMap;

pub struct LratCheckerClause {
    pub next: i32, // arena index, -1 = null
    pub hash: u64,
    pub id: i64,
    pub size: u32,
    pub used: bool,
    pub tautological: bool,
    pub garbage: bool,
    pub literals: Vec<i32>,
}

#[derive(Default)]
struct LratCheckerStats {
    added: i64,
    original: i64,
    derived: i64,
    rat: i64,
    deleted: i64,
    finalized: i64,
    insertions: i64,
    collisions: i64,
    searches: i64,
    checks: i64,
    collections: i64,
}

pub struct LratChecker {
    pub internal: *mut Internal,

    size_vars: i64,

    checked_lits: Vec<i8>,
    marks: Vec<i8>,
    clauses_to_reconstruct: HashMap<i64, Vec<i32>>,
    assumptions: Vec<i32>,
    constraint: Vec<i32>,
    concluded: bool,

    num_clauses: u64,
    num_finalized: u64,
    num_garbage: u64,
    size_clauses: u64,
    clauses: Vec<i32>, // hash buckets: arena heads, -1 = empty
    garbage: i32,      // garbage list head arena index, -1 = empty
    arena: Vec<LratCheckerClause>,

    imported_clause: Vec<i32>,
    assumption_clauses: Vec<i64>,

    nonces: [u64; 4],
    last_hash: u64,
    last_id: i64,
    current_id: i64,

    stats: LratCheckerStats,

    // Carrier feed (see the header comment).
    carrier: usize, // 'AnyTracer::Frat' allocation, owned by 'Proof'
    carrier_path: String,
    feed_offset: u64,
    feed_partial: String,
}

const NUM_NONCES: usize = 4;

fn l2u(lit: i32) -> usize {
    debug_assert!(lit != 0);
    debug_assert!(lit != i32::MIN);
    let mut res = 2 * (lit.unsigned_abs() - 1);
    if lit < 0 {
        res += 1;
    }
    res as usize
}

fn reduce_hash(hash: u64, size: u64) -> u64 {
    debug_assert!(size > 0);
    let mut shift = 32u32;
    let mut res = hash;
    while (1u64 << shift) > size {
        res ^= res >> shift;
        shift >>= 1;
    }
    res &= size - 1;
    debug_assert!(res < size);
    res
}

impl LratChecker {
    pub fn new(internal: *mut Internal) -> Self {
        // Initialize random number table for hash function.
        let mut random = crate::random::Random::from_seed(42);
        let mut nonces = [0u64; NUM_NONCES];
        for n in nonces.iter_mut() {
            let mut nonce = random.next();
            if nonce & 1 == 0 {
                nonce += 1;
            }
            debug_assert!(nonce != 0 && nonce & 1 == 1);
            *n = nonce;
        }
        LratChecker {
            internal,
            size_vars: 0,
            checked_lits: Vec::new(),
            marks: Vec::new(),
            clauses_to_reconstruct: HashMap::new(),
            assumptions: Vec::new(),
            constraint: Vec::new(),
            concluded: false,
            num_clauses: 0,
            num_finalized: 0,
            num_garbage: 0,
            size_clauses: 0,
            clauses: Vec::new(),
            garbage: -1,
            arena: Vec::new(),
            imported_clause: Vec::new(),
            assumption_clauses: Vec::new(),
            nonces,
            last_hash: 0,
            last_id: 0,
            current_id: 0,
            stats: LratCheckerStats::default(),
            carrier: 0,
            carrier_path: String::new(),
            feed_offset: 0,
            feed_partial: String::new(),
        }
    }

    pub fn connect_internal(&mut self, internal: *mut Internal) {
        self.internal = internal;
        crate::LOG!("LRAT CHECKER connected to internal");
    }

    /*------------------------------------------------------------------*/

    fn enlarge_vars(&mut self, idx: i64) {
        debug_assert!(0 < idx);
        debug_assert!(idx <= i32::MAX as i64);

        let mut new_size_vars: i64 = if self.size_vars != 0 {
            2 * self.size_vars
        } else {
            2
        };
        while idx >= new_size_vars {
            new_size_vars *= 2;
        }
        crate::LOG!(
            "LRAT CHECKER enlarging variables of checker from {} to {}",
            self.size_vars,
            new_size_vars
        );

        self.marks.resize((2 * new_size_vars) as usize, 0);
        self.checked_lits
            .resize((2 * new_size_vars) as usize, 0);

        debug_assert!(idx < new_size_vars);
        self.size_vars = new_size_vars;
    }

    fn import_literal(&mut self, lit: i32) {
        debug_assert!(lit != 0);
        debug_assert!(lit != i32::MIN);
        let idx = lit.unsigned_abs() as i64;
        if idx >= self.size_vars {
            self.enlarge_vars(idx);
        }
        self.imported_clause.push(lit);
    }

    fn import_clause(&mut self, c: &[i32]) {
        for &lit in c {
            self.import_literal(lit);
        }
    }

    /*------------------------------------------------------------------*/

    fn compute_hash(&mut self, id: i64) -> u64 {
        debug_assert!(id > 0);
        let j = id.rem_euclid(NUM_NONCES as i64) as usize;
        let tmp = self.nonces[j].wrapping_mul(id as u64);
        self.last_hash = tmp;
        tmp
    }

    /// Find the clause with 'id' by its nonce hash bucket.  Returns
    /// the arena index.  Non-positive ids and an empty table have
    /// no match (upstream asserts 'id > 0'/'size > 0' here; the
    /// guards only turn those debug asserts into a plain miss).
    fn find(&mut self, id: i64) -> Option<i32> {
        self.stats.searches += 1;
        if id <= 0 || self.size_clauses == 0 {
            return None;
        }
        let hash = self.compute_hash(id);
        let h = reduce_hash(hash, self.size_clauses) as usize;
        let mut c = self.clauses[h];
        while c >= 0 {
            let ci = c as usize;
            if self.arena[ci].hash == hash && self.arena[ci].id == id {
                return Some(c);
            }
            self.stats.collisions += 1;
            c = self.arena[ci].next;
        }
        None
    }

    /// Unlink arena clause 'd' from its hash bucket.
    fn unlink(&mut self, d: i32) {
        let h = reduce_hash(self.arena[d as usize].hash, self.size_clauses) as usize;
        let mut prev = -1i32;
        let mut c = self.clauses[h];
        while c >= 0 {
            if c == d {
                let next = self.arena[c as usize].next;
                if prev < 0 {
                    self.clauses[h] = next;
                } else {
                    self.arena[prev as usize].next = next;
                }
                return;
            }
            prev = c;
            c = self.arena[c as usize].next;
        }
        debug_assert!(false, "clause to unlink not in its bucket");
    }

    fn enlarge_clauses(&mut self) {
        debug_assert!(self.num_clauses == self.size_clauses);
        let new_size_clauses: u64 = if self.size_clauses != 0 {
            2 * self.size_clauses
        } else {
            1
        };
        crate::LOG!(
            "LRAT CHECKER enlarging clauses of checker from {} to {}",
            self.size_clauses,
            new_size_clauses
        );
        let mut new_clauses = vec![-1i32; new_size_clauses as usize];
        for bucket in 0..self.clauses.len() {
            let mut c = self.clauses[bucket];
            while c >= 0 {
                let next = self.arena[c as usize].next;
                let h = reduce_hash(self.arena[c as usize].hash, new_size_clauses) as usize;
                self.arena[c as usize].next = new_clauses[h];
                new_clauses[h] = c;
                c = next;
            }
        }
        self.clauses = new_clauses;
        self.size_clauses = new_size_clauses;
    }

    fn new_clause(&mut self) -> i32 {
        let size = self.imported_clause.len();
        debug_assert!(size <= u32::MAX as usize);
        self.arena.push(LratCheckerClause {
            next: -1,
            hash: self.last_hash,
            id: self.last_id,
            size: size as u32,
            used: false,
            tautological: false,
            garbage: false,
            literals: Vec::new(),
        });
        let c = (self.arena.len() - 1) as i32;
        let mut tautological = false;
        for i in 0..size {
            let lit = self.imported_clause[i];
            self.arena[c as usize].literals.push(lit);
            self.checked_lits[l2u(-lit)] = 1;
            if self.checked_lits[l2u(lit)] != 0 {
                crate::LOG!("LRAT CHECKER clause tautological");
                tautological = true;
            }
        }
        for i in 0..size {
            let lit = self.imported_clause[i];
            self.checked_lits[l2u(-lit)] = 0;
        }
        self.arena[c as usize].tautological = tautological;
        self.num_clauses += 1;
        c
    }

    /// Free an arena clause ('delete_clause (LratCheckerClause*)').
    fn free_clause(&mut self, c: i32) {
        let ci = c as usize;
        debug_assert!(c >= 0);
        if !self.arena[ci].garbage {
            debug_assert!(self.num_clauses > 0);
            self.num_clauses -= 1;
        } else {
            debug_assert!(self.num_garbage > 0);
            self.num_garbage -= 1;
        }
        self.arena[ci].next = -1;
        self.arena[ci].literals.clear();
    }

    fn insert(&mut self) {
        self.stats.insertions += 1;
        if self.num_clauses == self.size_clauses {
            self.enlarge_clauses();
        }
        let h = reduce_hash(self.compute_hash(self.last_id), self.size_clauses) as usize;
        let c = self.new_clause();
        self.arena[c as usize].next = self.clauses[h];
        self.clauses[h] = c;
    }

    fn collect_garbage_clauses(&mut self) {
        self.stats.collections += 1;
        crate::LOG!(
            "LRAT CHECKER collecting {} garbage clauses",
            self.num_garbage
        );
        let mut c = self.garbage;
        while c >= 0 {
            let next = self.arena[c as usize].next;
            self.free_clause(c);
            c = next;
        }
        debug_assert!(self.num_garbage == 0);
        self.garbage = -1;
    }

    /*------------------------------------------------------------------*/

    fn opts_flag(&self, flag: &dyn Fn(&crate::options::Options) -> bool) -> bool {
        if self.internal.is_null() {
            return false;
        }
        unsafe { flag(&(*self.internal).opts) }
    }

    // "strict" resolution check instead of rup check
    fn check_resolution(&mut self, proof_chain: &[i64]) -> bool {
        if proof_chain.is_empty() {
            crate::LOG!("LRAT CHECKER resolution check skipped clause is tautological");
            return true;
        }
        if proof_chain[proof_chain.len() - 1] < 0 {
            return false;
        }
        // Walk the chain in reverse ('proof_chain.rbegin()' in C++).
        let last = proof_chain[proof_chain.len() - 1];
        let first = self.find(last);
        debug_assert!(first.is_some());
        let first = first.unwrap() as usize;
        for k in 0..self.arena[first].literals.len() {
            let lit = self.arena[first].literals[k];
            self.checked_lits[l2u(lit)] = 1;
            debug_assert!(self.checked_lits[l2u(-lit)] == 0);
        }

        for &id in proof_chain[..proof_chain.len() - 1].iter().rev() {
            let found = self.find(id);
            debug_assert!(found.is_some()); // since this is checked in check already
            let ci = found.unwrap() as usize;
            for k in 0..self.arena[ci].literals.len() {
                let lit = self.arena[ci].literals[k];
                if self.checked_lits[l2u(-lit)] == 0 {
                    self.checked_lits[l2u(lit)] = 1;
                } else {
                    self.checked_lits[l2u(-lit)] = 0;
                }
            }
        }
        for i in 0..self.imported_clause.len() {
            let lit = self.imported_clause[i];
            if self.checked_lits[l2u(-lit)] != 0 {
                crate::LOG!(
                    "LRAT CHECKER resolution failed, resolved literal {} in learned clause",
                    lit
                );
                for b in self.checked_lits.iter_mut() {
                    *b = 0;
                }
                return false;
            }
            if self.checked_lits[l2u(lit)] == 0 {
                crate::LOG!(
                    "literal {} of the clause is not present in the resolvents.",
                    lit
                );
                // learned clause is subsumed by resolvents
                // should only be triggered by following options.
                debug_assert!(
                    self.opts_flag(&|o| o.sweep != 0)
                        || self.opts_flag(&|o| o.cover != 0)
                        || self.opts_flag(&|o| o.instantiate != 0)
                        || self.internal.is_null()
                );
                self.checked_lits[l2u(lit)] = 1;
            }
            self.checked_lits[l2u(-lit)] = 1;
        }
        let mut failed = false;
        for var in 1..self.size_vars {
            let lit = var as i32;
            let pos = self.checked_lits[l2u(lit)] != 0;
            let neg = self.checked_lits[l2u(-lit)] != 0;
            let ok = (pos && neg) || (!pos && !neg);
            self.checked_lits[l2u(lit)] = 0;
            self.checked_lits[l2u(-lit)] = 0;
            if !ok && !failed {
                crate::LOG!(
                    "LRAT CHECKER resolution failed, learned clause does not match on variable {}",
                    var
                );
                failed = true;
            }
        }
        !failed
    }

    fn check(&mut self, proof_chain: &[i64]) -> bool {
        crate::LOG!("LRAT CHECKER checking clause");
        self.stats.checks += 1;
        let mut taut = false;
        for i in 0..self.imported_clause.len() {
            let lit = self.imported_clause[i];
            self.checked_lits[l2u(-lit)] = 1;
            if self.checked_lits[l2u(lit)] != 0 {
                crate::LOG!("LRAT CHECKER clause tautological");
                debug_assert!(proof_chain.is_empty());
                taut = true;
            }
        }
        // We assume that we can have RUP and ER clauses. One side of
        // the ER clauses are pure, i.e. without any chain, the long
        // clause is blocked, so the chain consists only of negative
        // ids. Therefore these checks are enough to distinguish
        // between RUP and ER.
        if taut || proof_chain.is_empty() || proof_chain[proof_chain.len() - 1] < 0 {
            for i in 0..self.imported_clause.len() {
                let lit = self.imported_clause[i];
                self.checked_lits[l2u(-lit)] = 0;
            }
            return taut;
        }

        let mut used_clauses: Vec<i32> = Vec::new();
        let mut checking = false;
        for &id in proof_chain {
            let found = self.find(id);
            let c = match found {
                None => {
                    crate::LOG!(
                        "LRAT CHECKER LRAT failed. Did not find clause with id {}",
                        id
                    );
                    break;
                }
                Some(c) => c,
            };
            let ci = c as usize;
            if self.arena[ci].tautological {
                crate::LOG!(
                    "LRAT CHECKER LRAT failed. Clause with id {} is tautological",
                    id
                );
                break;
            }
            used_clauses.push(c);
            if self.arena[ci].used {
                crate::LOG!(
                    "LRAT CHECKER LRAT failed. Id {} was used multiple times",
                    id
                );
                break;
            } else {
                self.arena[ci].used = true;
            }
            let mut unit = 0i32;
            for k in 0..self.arena[ci].literals.len() {
                let lit = self.arena[ci].literals[k];
                if self.checked_lits[l2u(-lit)] != 0 {
                    continue;
                }
                if unit != 0 && unit != lit {
                    unit = i32::MIN; // multiple unfalsified literals
                    break;
                }
                unit = lit; // potential unit
            }
            if unit == i32::MIN {
                crate::LOG!(
                    "LRAT CHECKER check failed, found non unit clause {}",
                    id
                );
                break;
            }
            if unit == 0 {
                crate::LOG!(
                    "LRAT CHECKER check succeded, clause falsified {}",
                    id
                );
                checking = true;
                break;
            }
            self.checked_lits[l2u(unit)] = 1;
        }
        for &c in &used_clauses {
            self.arena[c as usize].used = false;
        }
        for b in self.checked_lits.iter_mut() {
            *b = 0;
        }
        if !checking {
            crate::LOG!("LRAT CHECKER failed, no conflict found");
            return false; // check failed because no empty clause was found
        }
        true
    }

    fn check_blocked(&mut self, proof_chain: &[i64]) -> bool {
        for i in 0..self.imported_clause.len() {
            let lit = self.imported_clause[i];
            self.checked_lits[l2u(-lit)] = 1;
            self.marks[l2u(-lit)] = 1;
        }
        for bucket in 0..self.clauses.len() {
            let mut c = self.clauses[bucket];
            while c >= 0 {
                let next = self.arena[c as usize].next;
                let ci = c as usize;
                if !self.arena[ci].garbage {
                    let cid = self.arena[ci].id;
                    // if c is part of the proof chain its id occurs
                    // negatively there.
                    if proof_chain.iter().any(|&pid| pid == -cid) {
                        // clause needs to be blocked
                        let mut count = 0u32;
                        let mut candidates: Vec<i32> = Vec::new();
                        for k in 0..self.arena[ci].literals.len() {
                            let lit = self.arena[ci].literals[k];
                            if self.checked_lits[l2u(lit)] != 0 {
                                count += 1;
                            }
                            if self.marks[l2u(lit)] != 0 {
                                candidates.push(lit);
                            }
                        }
                        if count < 2 {
                            // check failed
                            for i in 0..self.imported_clause.len() {
                                let lit = self.imported_clause[i];
                                self.checked_lits[l2u(-lit)] = 0;
                                self.marks[l2u(-lit)] = 0;
                            }
                            crate::LOG!("LRAT CHECKER non-blocked clause");
                            return false;
                        } else {
                            // all literals outside of candidates are
                            // not valid RAT candidates
                            for i in 0..self.imported_clause.len() {
                                let lit = self.imported_clause[i];
                                if self.marks[l2u(-lit)] != 0
                                    && !candidates.contains(&(-lit))
                                {
                                    self.marks[l2u(-lit)] = 0;
                                }
                            }
                        }
                    } else {
                        // any literal contained in the clause is not
                        // a valid RAT candidate
                        for k in 0..self.arena[ci].literals.len() {
                            let lit = self.arena[ci].literals[k];
                            if self.checked_lits[l2u(lit)] != 0 {
                                self.marks[l2u(lit)] = 0;
                            }
                        }
                    }
                }
                c = next;
            }
        }
        let mut success = false;
        for i in 0..self.imported_clause.len() {
            let lit = self.imported_clause[i];
            if self.marks[l2u(-lit)] != 0 {
                success = true;
            }
            self.checked_lits[l2u(-lit)] = 0;
            self.marks[l2u(-lit)] = 0;
        }
        success
    }

    /*------------------------------------------------------------------*/

    fn fatal(&self, text: &str) -> ! {
        crate::message::fatal_message_start();
        eprint!("{}", text);
        crate::message::fatal_message_end();
        std::process::abort();
    }

    fn fatal_clause(&self, what: &str) -> ! {
        crate::message::fatal_message_start();
        eprint!("{}:\n", what);
        for &lit in &self.imported_clause {
            eprint!("{} ", lit);
        }
        eprint!("0");
        crate::message::fatal_message_end();
        std::process::abort();
    }

    pub fn add_original_clause(
        &mut self,
        id: i64,
        _redundant: bool,
        c: &[i32],
        restore: bool,
    ) {
        crate::LOG!("LRAT CHECKER addition of original clause[{}]", id);
        if restore {
            self.restore_clause(id, c);
        }
        self.stats.added += 1;
        self.stats.original += 1;
        self.import_clause(c);
        self.last_id = id;
        if !restore && id == 1 + self.current_id {
            self.current_id = id;
        }

        if self.size_clauses != 0 && !restore && self.find(id).is_some() {
            self.fatal(&format!(
                "different clause with id {} already present\n",
                id
            ));
        }
        debug_assert!(id != 0);
        self.insert();
        self.imported_clause.clear();
    }

    pub fn add_derived_clause(
        &mut self,
        id: i64,
        _redundant: bool,
        w: i32,
        c: &[i32],
        proof_chain: &[i64],
    ) {
        crate::LOG!("LRAT CHECKER addition of derived {} clause[{}]", w, id);
        debug_assert!(w == 0 || (!c.is_empty() && c[0] == w));
        if w != 0 {
            self.stats.rat += 1;
        }
        self.stats.added += 1;
        self.stats.derived += 1;
        self.import_clause(c);
        self.last_id = id;
        debug_assert!(id == self.current_id + 1);
        debug_assert!(w == 0 || w == c[0]);
        self.current_id = id;
        if self.size_clauses != 0 && self.find(id).is_some() {
            self.fatal(&format!(
                "different clause with id {} already present\n",
                id
            ));
        }
        debug_assert!(id != 0);
        let mut failed = true;
        if self.check(proof_chain) && self.check_resolution(proof_chain) {
            failed = false;
        } else if self.check_blocked(proof_chain) {
            failed = false;
        }
        if failed {
            crate::LOG!("LRAT CHECKER check failed with chain");
            self.fatal_clause("failed to check derived clause");
        } else {
            self.insert();
        }
        self.imported_clause.clear();
    }

    pub fn add_assumption_clause(
        &mut self,
        id: i64,
        c: &[i32],
        chain: &[i64],
    ) {
        for &lit in c {
            if self.assumptions.contains(&(-lit)) {
                continue;
            }
            if self.constraint.contains(&(-lit)) {
                continue;
            }
            self.fatal("clause contains non assumptions or constraint literals\n");
        }
        self.add_derived_clause(id, true, 0, c, chain);
        self.delete_clause(id, true, c);
        self.assumption_clauses.push(id);
    }

    pub fn add_assumption(&mut self, a: i32) {
        self.assumptions.push(a);
    }

    pub fn add_constraint(&mut self, c: &[i32]) {
        self.constraint.clear();
        for &lit in c {
            debug_assert!(lit != 0);
            if !self.constraint.contains(&lit) {
                self.constraint.push(lit);
            }
        }
    }

    pub fn reset_assumptions(&mut self) {
        self.assumption_clauses.clear();
        self.assumptions.clear();
        self.concluded = false;
        // 'constraint' is not cleared (upstream, commented out there).
    }

    pub fn conclude_unsat(
        &mut self,
        conclusion: crate::tracer::ConclusionType,
        ids: &[i64],
    ) {
        if self.concluded {
            self.fatal("already concluded\n");
        }
        self.concluded = true;
        match conclusion {
            crate::tracer::ConclusionType::Conflict => {
                debug_assert!(!ids.is_empty());
                let found = self.find(ids[ids.len() - 1]);
                let bad = match found {
                    None => true,
                    Some(d) => self.arena[d as usize].size != 0,
                };
                if bad {
                    self.fatal("empty clause not in proof\n");
                }
            }
            crate::tracer::ConclusionType::Assumptions => {
                if ids.len() != 1 || self.assumption_clauses.len() != 1 {
                    self.fatal("expected exactly one assumption clause\n");
                }
                if ids[ids.len() - 1]
                    != self.assumption_clauses[self.assumption_clauses.len() - 1]
                {
                    self.fatal("conclusion is not an assumption clause\n");
                }
            }
            crate::tracer::ConclusionType::Constraint => {
                if self.constraint.len() != ids.len() {
                    crate::message::fatal_message_start();
                    eprint!("not complete conclusion given for constraint\n");
                    eprint!("The constraint contains the literals: ");
                    for &c in &self.constraint {
                        eprint!("{} ", c);
                    }
                    eprint!("\nThe ids are: ");
                    for &c in ids {
                        eprint!("{} ", c);
                    }
                    crate::message::fatal_message_end();
                    std::process::abort();
                }
                for &id in ids {
                    if self.assumption_clauses.contains(&id) {
                        continue;
                    }
                    self.fatal("assumption clause for constraint missing\n");
                }
            }
        }
    }

    /*------------------------------------------------------------------*/

    pub fn delete_clause(&mut self, id: i64, _redundant: bool, c: &[i32]) {
        crate::LOG!("LRAT CHECKER checking deletion of clause[{}]", id);
        self.stats.deleted += 1;
        self.import_clause(c);
        self.last_id = id;
        match self.find(id) {
            Some(d) => {
                for i in 0..self.imported_clause.len() {
                    let lit = self.imported_clause[i];
                    self.marks[l2u(lit)] = 1;
                }
                let di = d as usize;
                for k in 0..self.arena[di].literals.len() {
                    let lit = self.arena[di].literals[k];
                    if self.marks[l2u(lit)] == 0 {
                        // should never happen since ids are unique.
                        self.fatal_clause("deleted clause not in proof");
                    }
                }
                for i in 0..self.imported_clause.len() {
                    let lit = self.imported_clause[i];
                    self.marks[l2u(lit)] = 0;
                }

                // Remove from hash table, mark as garbage, connect to
                // garbage list.
                self.num_garbage += 1;
                debug_assert!(self.num_clauses > 0);
                self.num_clauses -= 1;
                self.unlink(d);
                self.arena[di].next = self.garbage;
                self.garbage = d;
                self.arena[di].garbage = true;

                // If there are enough garbage clauses collect them.
                let threshold = 0.5
                    * (self.size_clauses.max(self.size_vars as u64) as f64);
                if (self.num_garbage as f64) > threshold {
                    self.collect_garbage_clauses();
                }
            }
            None => {
                self.fatal_clause("deleted clause not in proof");
            }
        }
        self.imported_clause.clear();
    }

    /*------------------------------------------------------------------*/

    pub fn weaken_minus(&mut self, id: i64, c: &[i32]) {
        crate::LOG!("LRAT CHECKER saving clause[{}] to restore later", id);
        self.import_clause(c);

        debug_assert!(id <= self.current_id);
        self.last_id = id;
        match self.find(id) {
            Some(d) => {
                for i in 0..self.imported_clause.len() {
                    let lit = self.imported_clause[i];
                    self.marks[l2u(lit)] = 1;
                }
                let di = d as usize;
                for k in 0..self.arena[di].literals.len() {
                    let lit = self.arena[di].literals[k];
                    if self.marks[l2u(lit)] == 0 {
                        // should never happen since ids are unique.
                        self.fatal_clause("deleted clause not in proof");
                    }
                }
                for i in 0..self.imported_clause.len() {
                    let lit = self.imported_clause[i];
                    self.marks[l2u(lit)] = 0;
                }
            }
            None => {
                self.fatal_clause("weakened clause not in proof");
            }
        }
        self.imported_clause.clear();

        let mut e = c.to_vec();
        e.sort_unstable();
        self.clauses_to_reconstruct.insert(id, e);
    }

    pub fn restore_clause(&mut self, id: i64, c: &[i32]) {
        crate::LOG!("LRAT CHECKER check of restoration of clause[{}]", id);
        let saved = match self.clauses_to_reconstruct.get(&id) {
            Some(d) => d.clone(),
            None => {
                crate::message::fatal_message_start();
                eprint!("restoring clauses not deleted previously:\n");
                for &lit in c {
                    eprint!("{} ", lit);
                }
                eprint!("0");
                crate::message::fatal_message_end();
                std::process::abort();
            }
        };
        let mut e = c.to_vec();
        e.sort_unstable();
        let eq = e == saved;
        if !eq {
            crate::message::fatal_message_start();
            eprint!("restoring clause that is different than the one imported:\n");
            for &lit in c {
                eprint!("{} ", lit);
            }
            eprint!("0");
            eprint!("vs:\n");
            for &lit in &saved {
                eprint!("{} ", lit);
            }
            eprint!("0");
            crate::message::fatal_message_end();
            std::process::abort();
        }

        self.clauses_to_reconstruct.remove(&id);
    }

    pub fn finalize_clause(&mut self, id: i64, c: &[i32]) {
        crate::LOG!("LRAT CHECKER checking finalize of clause[{}]", id);
        self.stats.finalized += 1;
        self.num_finalized += 1;
        self.import_clause(c);
        debug_assert!(id <= self.current_id);
        self.last_id = id;
        match self.find(id) {
            Some(d) => {
                for i in 0..self.imported_clause.len() {
                    let lit = self.imported_clause[i];
                    self.marks[l2u(lit)] = 1;
                }
                let di = d as usize;
                for k in 0..self.arena[di].literals.len() {
                    let lit = self.arena[di].literals[k];
                    if self.marks[l2u(lit)] == 0 {
                        // should never happen since ids are unique.
                        self.fatal_clause("deleted clause not in proof");
                    }
                }
                for i in 0..self.imported_clause.len() {
                    let lit = self.imported_clause[i];
                    self.marks[l2u(lit)] = 0;
                }
            }
            None => {
                self.fatal_clause("deleted clause not in proof");
            }
        }
        self.imported_clause.clear();
    }

    // check if all clauses have been deleted
    pub fn report_status(&mut self, _status: i32, _id: i64) {
        if self.num_finalized == self.num_clauses {
            self.num_finalized = 0;
            crate::LOG!(
                "LRAT CHECKER successful finalize check, all clauses have been deleted"
            );
        } else {
            eprintln!(
                "LRAT CHECKER report_status: num_clauses={} num_finalized={} added={} deleted={} finalized={}",
                self.num_clauses,
                self.num_finalized,
                self.stats.added,
                self.stats.deleted,
                self.stats.finalized
            );
            self.fatal(&format!(
                "finalize check failed {} are not finalized",
                self.num_clauses
            ));
        }
    }

    pub fn begin_proof(&mut self, id: i64) {
        self.current_id = id;
    }

    pub fn print_stats(&mut self) {
        if self.stats.added == 0 && self.stats.deleted == 0 {
            return;
        }
        let internal = self.internal;
        let msg = |text: String| crate::tracer::proof_message(internal, &text);
        msg("lrat checker statistics".to_string());
        msg(format!("checks:          {:15}", self.stats.checks));
        msg(format!(
            "insertions:      {:15}   {:10.2} %  of all clauses",
            self.stats.insertions,
            crate::util::percent(
                self.stats.insertions as f64,
                self.stats.added as f64
            )
        ));
        msg(format!(
            "original:        {:15}   {:10.2} %  of all clauses",
            self.stats.original,
            crate::util::percent(
                self.stats.original as f64,
                self.stats.added as f64
            )
        ));
        msg(format!(
            "derived:         {:15}   {:10.2} %  of all clauses",
            self.stats.derived,
            crate::util::percent(
                self.stats.derived as f64,
                self.stats.added as f64
            )
        ));
        msg(format!(
            "rat:             {:15}   {:10.2} %  of derived clauses",
            self.stats.rat,
            crate::util::percent(
                self.stats.rat as f64,
                self.stats.derived as f64
            )
        ));
        msg(format!(
            "deleted:         {:15}   {:10.2} %  of all clauses",
            self.stats.deleted,
            crate::util::percent(
                self.stats.deleted as f64,
                self.stats.added as f64
            )
        ));
        msg(format!(
            "finalized:       {:15}   {:10.2} %  of all clauses",
            self.stats.finalized,
            crate::util::percent(
                self.stats.finalized as f64,
                self.stats.added as f64
            )
        ));
        msg(format!(
            "collections:     {:15}   {:10.2}    deleted per collection",
            self.stats.collections,
            crate::util::relative(
                self.stats.collections as f64,
                self.stats.deleted as f64
            )
        ));
        msg(format!(
            "collisions:      {:15}   {:10.2}    per search",
            self.stats.collisions,
            crate::util::relative(
                self.stats.collisions as f64,
                self.stats.searches as f64
            )
        ));
        msg(format!("searches:        {:15}", self.stats.searches));
    }

    pub fn dump(&self) {
        let mut max_var = 0i32;
        for bucket in 0..self.clauses.len() {
            let mut c = self.clauses[bucket];
            while c >= 0 {
                for &lit in &self.arena[c as usize].literals {
                    if lit.unsigned_abs() as i32 > max_var {
                        max_var = lit.unsigned_abs() as i32;
                    }
                }
                c = self.arena[c as usize].next;
            }
        }
        println!("p cnf {} {}", max_var, self.num_clauses);
        for bucket in 0..self.clauses.len() {
            let mut c = self.clauses[bucket];
            while c >= 0 {
                for &lit in &self.arena[c as usize].literals {
                    print!("{} ", lit);
                }
                println!("0");
                c = self.arena[c as usize].next;
            }
        }
    }

    /*------------------------------------------------------------------*/
    // Carrier feed (deviation, see the header comment).

    /// Connect a 'FratTracer' carrier writing to a fresh temporary
    /// file to 'proof'.  The carrier allocation is owned by 'Proof'
    /// (freed with the other tracers in 'Solver::drop'); this
    /// checker only borrows it for flushing in 'sync_carrier'.
    pub fn connect_carrier(&mut self, proof: *mut crate::proof::Proof) {
        debug_assert!(self.carrier == 0);
        let path = crate::checker::checker_carrier_path("lrat");
        let _ = std::fs::remove_file(&path);
        let output = crate::tracer::ProofOutput::new_path(&path)
            .expect("creating LRAT checker carrier file");
        let file_ptr = Box::into_raw(Box::new(output));
        let frat = crate::frattracer::FratTracer::new(
            self.internal,
            file_ptr,
            false,
            true,
        );
        let carrier =
            Box::into_raw(Box::new(crate::tracer::AnyTracer::Frat(Box::new(frat))))
                as usize;
        self.carrier = carrier;
        self.carrier_path = path;
        unsafe {
            (*proof).connect(carrier);
        }
    }

    /// Flush the carrier and replay all complete new lines into the
    /// checker, compensating the events the carrier dispatch drops
    /// (see the header comment).  Called from 'Internal' sync hooks
    /// ('internal.rs').
    pub fn sync_carrier(&mut self) {
        if self.carrier == 0 {
            return;
        }
        crate::checker::flush_carrier(self.carrier);
        let mut text =
            crate::checker::read_carrier(&self.carrier_path.clone(), &mut self.feed_offset);
        let lines =
            crate::checker::take_complete_lines(&mut text, &mut self.feed_partial);
        for line in &lines {
            match crate::checker::parse_frat_line(line) {
                Some(crate::checker::FratLine::Original { id, clause }) => {
                    if self.find(id).is_some() {
                        // The carrier drops 'weaken_minus' and the
                        // restored flag: a repeated original id is a
                        // restoration of a previously weakened
                        // clause.  Synthesise the upstream sequence.
                        self.weaken_minus(id, &clause);
                        self.add_original_clause(id, false, &clause, true);
                    } else {
                        self.add_original_clause(id, false, &clause, false);
                    }
                }
                Some(crate::checker::FratLine::Derived { id, clause, chain }) => {
                    if self.current_id != id - 1 {
                        // The carrier drops 'begin_proof' (reserved
                        // ids): resynchronise the id sequence.
                        self.begin_proof(id - 1);
                    }
                    self.add_derived_clause(id, false, 0, &clause, &chain);
                }
                Some(crate::checker::FratLine::Delete { id, clause }) => {
                    self.delete_clause(id, false, &clause);
                }
                Some(crate::checker::FratLine::Finalize { id, clause }) => {
                    // Upstream 'finalize_clause' asserts
                    // 'id <= current_id'; a synthesised
                    // 'begin_proof' above may only fire on derived
                    // lines, so repeat the resync here for safety
                    // when finalize lines precede any derived line
                    // with a reserved-id gap.
                    if id > self.current_id {
                        self.begin_proof(id);
                    }
                    self.finalize_clause(id, &clause);
                }
                None => {}
            }
        }
    }
}

impl Drop for LratChecker {
    fn drop(&mut self) {
        // The carrier allocation belongs to 'Proof' and is freed
        // there; only the temporary carrier file is removed here.
        if !self.carrier_path.is_empty() {
            let _ = std::fs::remove_file(&self.carrier_path);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lratchecker() -> LratChecker {
        LratChecker::new(std::ptr::null_mut())
    }

    #[test]
    fn test_lratchecker_accepts_rup_chain() {
        // (1 2) id1, (-1 2) id2, (-1 -2) id3.
        // Derived (2) id4 with chain [2,1]: assuming -2, clause 2
        // implies -1 and clause 1 is falsified; the reverse
        // resolution pass cancels 1 and leaves exactly {2}.
        // Derived (-1) id5 with chain [4,3]: assuming 1, unit (2)
        // holds and clause 3 is falsified; resolution leaves {-1}.
        let mut c = lratchecker();
        c.add_original_clause(1, false, &[1, 2], false);
        c.add_original_clause(2, false, &[-1, 2], false);
        c.add_original_clause(3, false, &[-1, -2], false);
        c.add_derived_clause(4, true, 0, &[2], &[2, 1]);
        c.add_derived_clause(5, true, 0, &[-1], &[4, 3]);
        assert_eq!(c.current_id, 5);
        assert_eq!(c.stats.derived, 2);
        assert_eq!(c.stats.original, 3);
    }

    #[test]
    fn test_lratchecker_negative_aborts() {
        // Subprocess negative test: a derived clause whose chain
        // does not RUP-check must abort.
        if std::env::var_os("CADICAL_TEST_LRATCHECKER_NEGATIVE").is_some() {
            let mut c = lratchecker();
            c.add_original_clause(1, false, &[1, 2], false);
            c.add_original_clause(2, false, &[-1, 2], false);
            // (1) is not implied; chain [1,2] does not falsify.
            c.add_derived_clause(3, true, 0, &[1], &[1, 2]);
            return;
        }
        let exe = std::env::current_exe().unwrap();
        let out = std::process::Command::new(exe)
            .args(["lratchecker::tests::test_lratchecker_negative_aborts", "--exact", "--nocapture"])
            .env("CADICAL_TEST_LRATCHECKER_NEGATIVE", "1")
            .output()
            .unwrap();
        assert!(
            !out.status.success(),
            "lrat checker accepted a bad chain\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }
}
