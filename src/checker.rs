// Ported from legacy/src/checker.cpp and legacy/src/checker.hpp
// (online forward DRUP/RAT proof checker, 'opts.checkproof' 1 or 3).
//
// Deviations from upstream:
//  * Pointer-linked hash table and watcher clauses are replaced by
//    arena indices into 'arena' (upstream 'CheckerClause*' chains);
//    'delete_clause (CheckerClause*)' clears the arena entry instead
//    of freeing it.  Observable checking behaviour is unchanged.
//  * Fatal failures use the port's 'crate::message' fatal helpers
//    followed by 'process::abort', as upstream 'fatal_message_end'
//    aborts (see 'solution.rs' for the same pattern).
//  * 'print_stats' is written through 'proof_message' like the other
//    ported tracers, because the 'MSG'/'SECTION' macros are no-ops
//    in this port.
//  * Proof-event delivery: upstream 'Internal::check' connects the
//    checker directly to 'Proof' (virtual dispatch to every
//    'Tracer').  In this port 'Proof' only dispatches to the sealed
//    'AnyTracer' enum of file tracers (see 'proof.rs'/'tracer.rs'),
//    which cannot be extended from this file.  The checker is
//    therefore driven through a 'FratTracer' carrier connected to
//    'Proof' in its place: the carrier serialises every proof event
//    it receives (original/derived clauses with ids and antecedent
//    chains, deletions, finalisations) as text to a temporary file,
//    and 'sync_carrier' (called from 'Internal' hooks in
//    'internal.rs') flushes the carrier and replays the new lines
//    into the checker methods below.  Events the carrier's
//    'AnyTracer' dispatch arms drop (see 'sync_carrier') are not
//    replayed; for this checker that only affects assumption
//    clauses (never emitted by the carrier, consistently).
//    Checking therefore lags the streamed events by at most one
//    'Internal' sync point instead of aborting at the exact event.

use crate::internal::Internal;
use std::sync::atomic::{AtomicU64, Ordering};

#[derive(Clone, Copy)]
pub struct CheckerWatch {
    pub blit: i32,
    pub size: u32,
    pub clause: i32, // arena index
}

pub struct CheckerClause {
    pub next: i32, // arena index, -1 = null
    pub hash: u64,
    pub size: u32, // zero if garbage
    pub literals: Vec<i32>,
}

#[derive(Default)]
struct CheckerStats {
    added: i64,
    original: i64,
    derived: i64,
    deleted: i64,
    assumptions: i64,
    propagations: i64,
    insertions: i64,
    collisions: i64,
    searches: i64,
    checks: i64,
    collections: i64,
    units: i64,
}

pub struct Checker {
    pub internal: *mut Internal,

    size_vars: i64,
    // Assignment indexed by literal with offset 'size_vars'
    // (upstream 'vals[lit]' in '[-size_vars+1, size_vars-1]').
    vals: Vec<i8>,
    watchers: Vec<Vec<CheckerWatch>>,
    marks: Vec<i8>,

    inconsistent: bool,

    num_clauses: u64,
    num_garbage: u64,
    size_clauses: u64,
    clauses: Vec<i32>, // hash buckets: arena heads, -1 = empty
    garbage: i32,      // garbage list head arena index, -1 = empty
    arena: Vec<CheckerClause>,

    unsimplified: Vec<i32>,
    simplified: Vec<i32>,

    trail: Vec<i32>,
    next_to_propagate: usize,

    nonces: [u64; 4],
    last_hash: u64,
    last_id: i64,

    stats: CheckerStats,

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

/// One serialised proof event from a 'FratTracer' carrier line
/// (shared with 'lratchecker.rs').
pub(crate) enum FratLine {
    Original { id: i64, clause: Vec<i32> },
    Derived { id: i64, clause: Vec<i32>, chain: Vec<i64> },
    Delete { id: i64, clause: Vec<i32> },
    Finalize { id: i64, clause: Vec<i32> },
}

/// Parse one text 'FratTracer' line: `o|a|d|f <id> <lits...> 0 [l <chain...> 0]`.
pub(crate) fn parse_frat_line(line: &str) -> Option<FratLine> {
    let mut toks = line.split_whitespace();
    let kind = toks.next()?;
    if kind.len() != 1 {
        return None;
    }
    let id: i64 = toks.next()?.parse().ok()?;
    let mut clause: Vec<i32> = Vec::new();
    let mut chain: Vec<i64> = Vec::new();
    let mut in_chain = false;
    let mut clause_done = false;
    for tok in toks {
        if tok == "l" {
            in_chain = true;
            clause_done = true;
            continue;
        }
        let v: i64 = tok.parse().ok()?;
        if in_chain {
            if v == 0 {
                break;
            }
            chain.push(v);
        } else if clause_done {
            // Stray token after the clause terminator: ignore.
            continue;
        } else if v == 0 {
            clause_done = true;
        } else {
            clause.push(v as i32);
        }
    }
    match kind {
        "o" => Some(FratLine::Original { id, clause }),
        "a" => Some(FratLine::Derived { id, clause, chain }),
        "d" => Some(FratLine::Delete { id, clause }),
        "f" => Some(FratLine::Finalize { id, clause }),
        _ => None,
    }
}

static CARRIER_COUNTER: AtomicU64 = AtomicU64::new(0);

pub(crate) fn checker_carrier_path(kind: &str) -> String {
    let n = CARRIER_COUNTER.fetch_add(1, Ordering::Relaxed);
    let mut path = std::env::temp_dir();
    path.push(format!(
        "cadical-{}-checker-{}-{}.frat",
        kind,
        std::process::id(),
        n
    ));
    path.to_string_lossy().into_owned()
}

/// Flush the 'FratTracer' carrier behind 'carrier' (an 'AnyTracer'
/// pointer) without printing its flush statistics.
pub(crate) fn flush_carrier(carrier: usize) {
    if carrier == 0 {
        return;
    }
    unsafe {
        if let crate::tracer::AnyTracer::Frat(t) = &mut *(carrier as *mut crate::tracer::AnyTracer) {
            if !t.file.is_null() {
                (*t.file).flush();
            }
        }
    }
}

/// Read the carrier file bytes appended since 'offset', returning
/// the text and the new offset.  A missing file yields no text.
pub(crate) fn read_carrier(path: &str, offset: &mut u64) -> String {
    use std::io::{Read, Seek, SeekFrom};
    let mut f = match std::fs::File::open(path) {
        Ok(f) => f,
        Err(_) => return String::new(),
    };
    if f.seek(SeekFrom::Start(*offset)).is_err() {
        return String::new();
    }
    let mut buf = Vec::new();
    if f.read_to_end(&mut buf).is_err() {
        return String::new();
    }
    *offset += buf.len() as u64;
    String::from_utf8_lossy(&buf).into_owned()
}

/// Split 'buf' into complete lines, keeping the trailing partial
/// line in 'partial'.
pub(crate) fn take_complete_lines(buf: &mut String, partial: &mut String) -> Vec<String> {
    let mut text = std::mem::take(partial);
    text.push_str(buf);
    let mut lines = Vec::new();
    let mut start = 0usize;
    for (i, ch) in text.char_indices() {
        if ch == '\n' {
            lines.push(text[start..=i].to_string());
            start = i + 1;
        }
    }
    *partial = text[start..].to_string();
    lines
}

impl Checker {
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
        Checker {
            internal,
            size_vars: 0,
            vals: Vec::new(),
            watchers: Vec::new(),
            marks: Vec::new(),
            inconsistent: false,
            num_clauses: 0,
            num_garbage: 0,
            size_clauses: 0,
            clauses: Vec::new(),
            garbage: -1,
            arena: Vec::new(),
            unsimplified: Vec::new(),
            simplified: Vec::new(),
            trail: Vec::new(),
            next_to_propagate: 0,
            nonces,
            last_hash: 0,
            last_id: 0,
            stats: CheckerStats::default(),
            carrier: 0,
            carrier_path: String::new(),
            feed_offset: 0,
            feed_partial: String::new(),
        }
    }

    pub fn connect_internal(&mut self, internal: *mut Internal) {
        self.internal = internal;
        crate::LOG!("CHECKER connected to internal");
    }

    /*------------------------------------------------------------------*/

    fn val(&self, lit: i32) -> i8 {
        debug_assert!(lit != 0);
        debug_assert!(lit != i32::MIN);
        debug_assert!(lit.unsigned_abs() as i64 <= self.size_vars);
        // Upstream asserts 'abs (lit) < size_vars'; literals are only
        // imported after 'enlarge_vars', so '<=' with the symmetric
        // slot check below is the reachable range here.
        let idx = (lit as i64 + self.size_vars) as usize;
        let res = self.vals[idx];
        debug_assert!(res == -self.vals[(-lit as i64 + self.size_vars) as usize]);
        res
    }

    fn val_idx(&self, lit: i32) -> usize {
        (lit as i64 + self.size_vars) as usize
    }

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
            "CHECKER enlarging variables of checker from {} to {}",
            self.size_vars,
            new_size_vars
        );

        let mut new_vals = vec![0i8; (2 * new_size_vars) as usize];
        if self.size_vars != 0 {
            let shift = (new_size_vars - self.size_vars) as usize;
            for (i, &v) in self.vals.iter().enumerate() {
                new_vals[i + shift] = v;
            }
        }
        self.vals = new_vals;
        self.size_vars = new_size_vars;

        self.watchers.resize((2 * new_size_vars) as usize, Vec::new());
        self.marks.resize((2 * new_size_vars) as usize, 0);

        debug_assert!(idx < new_size_vars);
    }

    fn import_literal(&mut self, lit: i32) {
        debug_assert!(lit != 0);
        debug_assert!(lit != i32::MIN);
        let idx = lit.unsigned_abs() as i64;
        if idx >= self.size_vars {
            self.enlarge_vars(idx);
        }
        self.simplified.push(lit);
        self.unsimplified.push(lit);
    }

    fn import_clause(&mut self, c: &[i32]) {
        for &lit in c {
            self.import_literal(lit);
        }
    }

    fn tautological(&mut self) -> bool {
        self.simplified
            .sort_by_key(|&lit| (lit.unsigned_abs(), lit));
        let mut j = 0usize;
        let mut prev = 0i32;
        for i in 0..self.simplified.len() {
            let lit = self.simplified[i];
            if lit == prev {
                continue; // duplicated literal
            }
            if lit == -prev {
                return true; // tautological clause
            }
            let tmp = self.val(lit);
            if tmp > 0 {
                return true; // satisfied literal and clause
            }
            self.simplified[j] = lit;
            j += 1;
            prev = lit;
        }
        self.simplified.truncate(j);
        false
    }

    /*------------------------------------------------------------------*/

    fn compute_hash(&mut self) -> u64 {
        let j = self.last_id.rem_euclid(NUM_NONCES as i64) as usize;
        let tmp = self.nonces[j].wrapping_mul(self.last_id as u64);
        self.last_hash = tmp;
        tmp
    }

    /// Find the clause equal to 'simplified' in the bucket of the
    /// current 'last_id' hash.  Returns (bucket, arena index,
    /// predecessor arena index).
    fn find(&mut self) -> Option<(usize, i32, i32)> {
        self.stats.searches += 1;
        if self.size_clauses == 0 {
            return None; // upstream 'reduce_hash' asserts a size
        }
        let hash = self.compute_hash();
        let size = self.simplified.len() as u32;
        let h = reduce_hash(hash, self.size_clauses) as usize;
        for i in 0..self.simplified.len() {
            let lit = self.simplified[i];
            self.marks[l2u(lit)] = 1;
        }
        let mut found = None;
        let mut prev = -1i32;
        let mut c = self.clauses[h];
        while c >= 0 {
            let ci = c as usize;
            if self.arena[ci].hash == hash && self.arena[ci].size == size {
                let mut ok = true;
                for k in 0..self.arena[ci].literals.len() {
                    let lit = self.arena[ci].literals[k];
                    if self.marks[l2u(lit)] == 0 {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    found = Some((h, c, prev));
                    break;
                }
            }
            self.stats.collisions += 1;
            prev = c;
            c = self.arena[ci].next;
        }
        for i in 0..self.simplified.len() {
            let lit = self.simplified[i];
            self.marks[l2u(lit)] = 0;
        }
        found
    }

    fn enlarge_clauses(&mut self) {
        debug_assert!(self.num_clauses == self.size_clauses);
        let new_size_clauses: u64 = if self.size_clauses != 0 {
            2 * self.size_clauses
        } else {
            1
        };
        crate::LOG!(
            "CHECKER enlarging clauses of checker from {} to {}",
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
        let size = self.simplified.len();
        debug_assert!(size > 1);
        debug_assert!(size <= u32::MAX as usize);

        let mut literals = self.simplified.clone();
        self.arena.push(CheckerClause {
            next: -1,
            hash: self.last_hash,
            size: size as u32,
            literals: Vec::new(),
        });
        let c = (self.arena.len() - 1) as i32;
        self.num_clauses += 1;

        // First two literals are used as watches and should not be false.
        for i in 0..2 {
            let lit = literals[i];
            if self.val(lit) == 0 {
                continue;
            }
            for j in (i + 1)..size {
                let other = literals[j];
                if self.val(other) == 0 {
                    literals.swap(i, j);
                    break;
                }
            }
        }
        debug_assert!(self.val(literals[0]) == 0);
        debug_assert!(self.val(literals[1]) == 0);

        let (l0, l1) = (literals[0], literals[1]);
        self.arena[c as usize].literals = literals;
        let u0 = l2u(l0);
        let u1 = l2u(l1);
        self.watchers[u0].push(CheckerWatch {
            blit: l1,
            size: size as u32,
            clause: c,
        });
        self.watchers[u1].push(CheckerWatch {
            blit: l0,
            size: size as u32,
            clause: c,
        });
        c
    }

    /// Free an arena clause ('delete_clause (CheckerClause*)' in C++:
    /// updates the clause/garbage counters and releases the clause).
    fn free_clause(&mut self, c: i32) {
        let ci = c as usize;
        if self.arena[ci].size != 0 {
            debug_assert!(self.arena[ci].size > 1);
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
        let h = reduce_hash(self.compute_hash(), self.size_clauses) as usize;
        let c = self.new_clause();
        self.arena[c as usize].next = self.clauses[h];
        self.clauses[h] = c;
    }

    fn clause_satisfied(&self, c: i32) -> bool {
        for k in 0..self.arena[c as usize].literals.len() {
            if self.val(self.arena[c as usize].literals[k]) > 0 {
                return true;
            }
        }
        false
    }

    fn collect_garbage_clauses(&mut self) {
        self.stats.collections += 1;

        for bucket in 0..self.clauses.len() {
            let mut prev = -1i32;
            let mut c = self.clauses[bucket];
            while c >= 0 {
                let next = self.arena[c as usize].next;
                if self.clause_satisfied(c) {
                    self.arena[c as usize].size = 0; // mark as garbage
                    if prev < 0 {
                        self.clauses[bucket] = next;
                    } else {
                        self.arena[prev as usize].next = next;
                    }
                    self.arena[c as usize].next = self.garbage;
                    self.garbage = c;
                    self.num_garbage += 1;
                    debug_assert!(self.num_clauses > 0);
                    self.num_clauses -= 1;
                } else {
                    prev = c;
                }
                c = next;
            }
        }

        crate::LOG!(
            "CHECKER collecting {} garbage clauses",
            self.num_garbage
        );

        for lit in (-self.size_vars + 1)..self.size_vars {
            if lit == 0 {
                continue;
            }
            let u = l2u(lit as i32);
            let ws = &mut self.watchers[u];
            let mut j = 0usize;
            for i in 0..ws.len() {
                if self.arena[ws[i].clause as usize].size != 0 {
                    let w = ws[i];
                    ws[j] = w;
                    j += 1;
                }
            }
            ws.truncate(j);
        }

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

    fn assign(&mut self, lit: i32) {
        debug_assert!(self.val(lit) == 0);
        let i1 = self.val_idx(lit);
        let i2 = self.val_idx(-lit);
        self.vals[i1] = 1;
        self.vals[i2] = -1;
        self.trail.push(lit);
    }

    fn assume(&mut self, lit: i32) {
        let tmp = self.val(lit);
        if tmp > 0 {
            return;
        }
        debug_assert!(tmp == 0);
        self.stats.assumptions += 1;
        self.assign(lit);
    }

    fn backtrack(&mut self, previously_propagated: usize) {
        debug_assert!(previously_propagated <= self.trail.len());
        while self.trail.len() > previously_propagated {
            let lit = self.trail.pop().unwrap();
            debug_assert!(self.val(lit) > 0);
            debug_assert!(self.val(-lit) < 0);
            let i1 = self.val_idx(lit);
            let i2 = self.val_idx(-lit);
            self.vals[i1] = 0;
            self.vals[i2] = 0;
        }
        debug_assert!(self.trail.len() == previously_propagated);
        self.next_to_propagate = previously_propagated;
    }

    fn propagate(&mut self) -> bool {
        let mut res = true;
        while res && self.next_to_propagate < self.trail.len() {
            let lit = self.trail[self.next_to_propagate];
            self.next_to_propagate += 1;
            self.stats.propagations += 1;
            debug_assert!(self.val(lit) > 0);
            debug_assert!((lit.unsigned_abs() as i64) < self.size_vars);
            let ws_idx = l2u(-lit);
            let mut j = 0usize;
            let mut i = 0usize;
            while res && i < self.watchers[ws_idx].len() {
                let w = self.watchers[ws_idx][i];
                self.watchers[ws_idx][j] = w;
                j += 1;
                i += 1;
                let blit = w.blit;
                debug_assert!(blit != -lit);
                let blit_val = self.val(blit);
                if blit_val > 0 {
                    continue;
                }
                let size = w.size;
                if size == 2 {
                    // not precise since the clause might be garbage,
                    // but still sound (as upstream)
                    if blit_val < 0 {
                        res = false;
                    } else {
                        self.assign(w.blit);
                    }
                } else {
                    debug_assert!(size > 2);
                    let c = w.clause as usize;
                    if self.arena[c].size == 0 {
                        j -= 1;
                        continue;
                    } // skip garbage clauses
                    debug_assert!(size == self.arena[c].size);
                    let other = self.arena[c].literals[0]
                        ^ self.arena[c].literals[1]
                        ^ (-lit);
                    debug_assert!(other != -lit);
                    let other_val = self.val(other);
                    if other_val > 0 {
                        self.watchers[ws_idx][j - 1].blit = other;
                        continue;
                    }
                    self.arena[c].literals[0] = other;
                    self.arena[c].literals[1] = -lit;
                    let sz = self.arena[c].size as usize;
                    let mut replacement = 0i32;
                    let mut replacement_val: i8 = -1;
                    let mut k = 2usize;
                    while k < sz {
                        replacement = self.arena[c].literals[k];
                        replacement_val = self.val(replacement);
                        if replacement_val >= 0 {
                            break;
                        }
                        k += 1;
                    }
                    if replacement_val >= 0 {
                        let ridx = l2u(replacement);
                        self.watchers[ridx].push(CheckerWatch {
                            blit: -lit,
                            size: w.size,
                            clause: w.clause,
                        });
                        self.arena[c].literals.swap(1, k);
                        j -= 1;
                    } else if other_val == 0 {
                        self.assign(other);
                    } else {
                        res = false;
                    }
                }
            }
            while i < self.watchers[ws_idx].len() {
                let w = self.watchers[ws_idx][i];
                self.watchers[ws_idx][j] = w;
                j += 1;
                i += 1;
            }
            self.watchers[ws_idx].truncate(j);
        }
        res
    }

    fn check(&mut self) -> bool {
        self.stats.checks += 1;
        if self.inconsistent {
            return true;
        }
        let previously_propagated = self.next_to_propagate;
        for i in 0..self.simplified.len() {
            let lit = self.simplified[i];
            self.assume(-lit);
        }
        let res = !self.propagate();
        self.backtrack(previously_propagated);
        res
    }

    fn check_blocked(&mut self) -> bool {
        for i in 0..self.unsimplified.len() {
            let lit = self.unsimplified[i];
            self.marks[l2u(-lit)] = 1;
        }
        let mut not_blocked: Vec<i32> = Vec::new();
        for bucket in 0..self.clauses.len() {
            let mut c = self.clauses[bucket];
            while c >= 0 {
                let next = self.arena[c as usize].next;
                let mut count = 0u32;
                let mut first = 0i32;
                for k in 0..self.arena[c as usize].literals.len() {
                    let lit = self.arena[c as usize].literals[k];
                    if self.val(lit) > 0 {
                        count = 2;
                        break;
                    }
                    if self.marks[l2u(lit)] != 0 {
                        count += 1;
                        first = lit;
                    }
                }
                if count == 1 {
                    not_blocked.push(first);
                    crate::LOG!("CHECKER non-blocked {} clause", first);
                }
                c = next;
            }
        }
        for &lit in &not_blocked {
            self.marks[l2u(lit)] = 0;
        }
        let mut blocked = false;
        for i in 0..self.unsimplified.len() {
            let lit = self.unsimplified[i];
            if self.marks[l2u(-lit)] != 0 {
                blocked = true;
            }
            self.marks[l2u(-lit)] = 0;
        }
        blocked
    }

    /*------------------------------------------------------------------*/

    fn fatal_clause(&self, what: &str) -> ! {
        crate::message::fatal_message_start();
        eprint!("{}:\n", what);
        for &lit in &self.unsimplified {
            eprint!("{} ", lit);
        }
        eprint!("0");
        crate::message::fatal_message_end();
        std::process::abort();
    }

    fn add_clause(&mut self, ty: &str) {
        // If there are enough garbage clauses collect them first.
        let threshold = 0.5
            * (self.size_clauses.max(self.size_vars as u64) as f64);
        if (self.num_garbage as f64) > threshold {
            self.collect_garbage_clauses();
        }

        let mut unit = 0i32;
        for i in 0..self.simplified.len() {
            let lit = self.simplified[i];
            let tmp = self.val(lit);
            if tmp < 0 {
                continue;
            }
            debug_assert!(tmp == 0);
            if unit != 0 {
                unit = i32::MIN;
                break;
            }
            unit = lit;
        }

        if self.simplified.is_empty() {
            crate::LOG!("CHECKER added empty {} clause", ty);
            self.inconsistent = true;
        }
        if unit == 0 {
            crate::LOG!("CHECKER added and checked falsified {} clause", ty);
            self.inconsistent = true;
        } else if unit != i32::MIN {
            crate::LOG!("CHECKER added and checked {} unit clause {}", ty, unit);
            self.assign(unit);
            self.stats.units += 1;
            if !self.propagate() {
                crate::LOG!("CHECKER inconsistent after propagating {} unit", ty);
                self.inconsistent = true;
            }
        } else {
            self.insert();
        }
    }

    pub fn add_original_clause(
        &mut self,
        id: i64,
        _redundant: bool,
        c: &[i32],
        _restored: bool,
    ) {
        if self.inconsistent {
            return;
        }
        crate::LOG!("CHECKER addition of original clause");
        self.stats.added += 1;
        self.stats.original += 1;
        self.import_clause(c);
        self.last_id = id;
        if self.tautological() {
            crate::LOG!("CHECKER ignoring satisfied original clause");
        } else {
            self.add_clause("original");
        }
        self.simplified.clear();
        self.unsimplified.clear();
    }

    pub fn add_derived_clause(
        &mut self,
        id: i64,
        _redundant: bool,
        _witness: i32,
        c: &[i32],
        _chain: &[i64],
    ) {
        if self.inconsistent {
            return;
        }
        crate::LOG!("CHECKER addition of derived clause");
        self.stats.added += 1;
        self.stats.derived += 1;
        self.import_clause(c);
        self.last_id = id;
        if self.tautological() {
            crate::LOG!("CHECKER ignoring satisfied derived clause");
        } else if !self.check() && !self.check_blocked() {
            // needed for ER proof support
            self.fatal_clause("failed to check derived clause");
        } else {
            self.add_clause("derived");
        }
        self.simplified.clear();
        self.unsimplified.clear();
    }

    pub fn delete_clause(&mut self, id: i64, _redundant: bool, c: &[i32]) {
        if self.inconsistent {
            return;
        }
        crate::LOG!("CHECKER checking deletion of clause");
        self.stats.deleted += 1;
        self.simplified.clear();
        self.unsimplified.clear();
        self.import_clause(c);
        self.last_id = id;
        if !self.tautological() {
            match self.find() {
                Some((bucket, d, prev)) => {
                    let di = d as usize;
                    debug_assert!(self.arena[di].size > 1);
                    // Remove from hash table, mark as garbage, connect
                    // to garbage list.
                    self.num_garbage += 1;
                    debug_assert!(self.num_clauses > 0);
                    self.num_clauses -= 1;
                    let next = self.arena[di].next;
                    if prev < 0 {
                        self.clauses[bucket] = next;
                    } else {
                        self.arena[prev as usize].next = next;
                    }
                    self.arena[di].next = self.garbage;
                    self.garbage = d;
                    self.arena[di].size = 0;
                }
                None => {
                    self.fatal_clause("deleted clause not in proof");
                }
            }
        }
        self.simplified.clear();
        self.unsimplified.clear();
    }

    pub fn add_assumption_clause(
        &mut self,
        id: i64,
        c: &[i32],
        chain: &[i64],
    ) {
        self.add_derived_clause(id, true, 0, c, chain);
        self.delete_clause(id, true, c);
    }

    pub fn finalize_clause(&mut self, _id: i64, _clause: &[i32]) {
        // skip (upstream inline no-op)
    }

    pub fn report_status(&mut self, _status: i32, _id: i64) {
        // skip (upstream inline no-op)
    }

    pub fn begin_proof(&mut self, _id: i64) {
        // skip (upstream inline no-op)
    }

    pub fn print_stats(&mut self) {
        if self.stats.added == 0 && self.stats.deleted == 0 {
            return;
        }
        let internal = self.internal;
        let msg = |text: String| crate::tracer::proof_message(internal, &text);
        msg("checker statistics".to_string());
        msg(format!("checks:          {:15}", self.stats.checks));
        msg(format!(
            "assumptions:     {:15}   {:10.2}    per check",
            self.stats.assumptions,
            crate::util::relative(
                self.stats.assumptions as f64,
                self.stats.checks as f64
            )
        ));
        msg(format!(
            "propagations:    {:15}   {:10.2}    per check",
            self.stats.propagations,
            crate::util::relative(
                self.stats.propagations as f64,
                self.stats.checks as f64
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
            "deleted:         {:15}   {:10.2} %  of all clauses",
            self.stats.deleted,
            crate::util::percent(
                self.stats.deleted as f64,
                self.stats.added as f64
            )
        ));
        msg(format!(
            "insertions:      {:15}   {:10.2} %  of all clauses",
            self.stats.insertions,
            crate::util::percent(
                self.stats.insertions as f64,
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
        msg(format!("units:           {:15}", self.stats.units));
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
        let path = checker_carrier_path("drat");
        let _ = std::fs::remove_file(&path);
        let output = crate::tracer::ProofOutput::new_path(&path)
            .expect("creating DRAT checker carrier file");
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
    /// checker.  Called from 'Internal' sync hooks ('internal.rs').
    pub fn sync_carrier(&mut self) {
        if self.carrier == 0 {
            return;
        }
        flush_carrier(self.carrier);
        let mut text = read_carrier(&self.carrier_path.clone(), &mut self.feed_offset);
        let lines = take_complete_lines(&mut text, &mut self.feed_partial);
        for line in &lines {
            match parse_frat_line(line) {
                Some(FratLine::Original { id, clause }) => {
                    self.add_original_clause(id, false, &clause, false);
                }
                Some(FratLine::Derived { id, clause, chain }) => {
                    self.add_derived_clause(id, false, 0, &clause, &chain);
                }
                Some(FratLine::Delete { id, clause }) => {
                    self.delete_clause(id, false, &clause);
                }
                Some(FratLine::Finalize { id, clause }) => {
                    self.finalize_clause(id, &clause);
                }
                None => {}
            }
        }
    }
}

impl Drop for Checker {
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

    fn checker() -> Checker {
        Checker::new(std::ptr::null_mut())
    }

    #[test]
    fn test_checker_accepts_rup_derived() {
        // (1 2), (-1 2), (-1 -2): the derived unit (2) is RUP
        // (assuming -2 propagates 1 from (-1 2) and falsifies
        // (1 2)).  Adding it assigns 2 and propagates -1 from
        // (-1 -2) without a conflict.
        let mut c = checker();
        c.add_original_clause(1, false, &[1, 2], false);
        c.add_original_clause(2, false, &[-1, 2], false);
        c.add_original_clause(3, false, &[-1, -2], false);
        c.add_derived_clause(4, true, 0, &[2], &[]);
        assert!(!c.inconsistent);
        assert_eq!(c.stats.original, 3);
        assert_eq!(c.stats.derived, 1);
        assert_eq!(c.stats.units, 1);
    }

    #[test]
    fn test_checker_delete_roundtrip() {
        // Deleting live (non-satisfied) clauses removes them from
        // the hash table onto the garbage list.
        let mut c = checker();
        c.add_original_clause(1, false, &[1, 2], false);
        c.add_original_clause(2, false, &[-1, 2], false);
        c.add_original_clause(3, false, &[-1, -2], false);
        c.delete_clause(1, false, &[1, 2]);
        c.delete_clause(3, false, &[-1, -2]);
        assert_eq!(c.num_clauses, 1);
        assert_eq!(c.num_garbage, 2);
        assert_eq!(c.stats.deleted, 2);
    }

    #[test]
    fn test_checker_negative_aborts() {
        // Subprocess negative test: a derived clause that is neither
        // RUP nor RAT w.r.t. the checker set must abort (upstream
        // 'fatal_message_end' aborts the process).
        if std::env::var_os("CADICAL_TEST_CHECKER_NEGATIVE").is_some() {
            let mut c = checker();
            c.add_original_clause(1, false, &[1, 2], false);
            c.add_original_clause(2, false, &[-1, 2], false);
            // (1) is not implied by {(1 2), (-1 2)}.
            c.add_derived_clause(3, true, 0, &[1], &[]);
            // Reaching here means the checker failed to abort.
            return;
        }
        let exe = std::env::current_exe().unwrap();
        let out = std::process::Command::new(exe)
            .args(["checker::tests::test_checker_negative_aborts", "--exact", "--nocapture"])
            .env("CADICAL_TEST_CHECKER_NEGATIVE", "1")
            .output()
            .unwrap();
        assert!(
            !out.status.success(),
            "checker accepted a non-RUP derived clause\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }
}
