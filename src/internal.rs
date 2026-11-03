// Ported from legacy/src/internal.hpp (Internal struct definition)

use crate::arena::Arena;
use crate::averages::Averages;
use crate::bins::Bins;
use crate::clause::Clause;
use crate::flags::Flags;
use crate::format::Format;
use crate::level::Level;
use crate::limit::{Delay, Inc, Last, Limit};
use crate::occs::Occs;
use crate::options::Options;
use crate::phases::Phases;
use crate::profile::Profiles;
use crate::queue::{Link, Links, Queue};
use crate::reap::Reap;
use crate::score::ScoreSchedule;
use crate::stats::Stats;
use crate::var::Var;
use crate::watch::{Watch, Watches};
use std::sync::OnceLock;

// We are using the address of 'decision_reason' as pseudo reason for
// decisions to distinguish assignment decisions from other assignments.
// Before we added chronological backtracking all learned units were
// assigned at decision level zero ('Internal.level == 0') and we just used
// a zero pointer as reason.  After allowing chronological backtracking
// units were also assigned at higher decision level (but with assignment
// level zero), and it was not possible anymore to just distinguish the
// case 'unit' versus 'decision' by just looking at the current level.
// Both had a zero pointer as reason.  Now only units have a zero reason
// and decisions need to use the pseudo reason 'decision_reason'.
//
// External propagation steps use the pseudo reason 'external_reason'.
// The corresponding actual reason clauses are learned only when they are
// relevant in conflict analysis or in root-level fixing steps.

static DECISION_REASON_CLAUSE: OnceLock<usize> = OnceLock::new();
static EXTERNAL_REASON_CLAUSE: OnceLock<usize> = OnceLock::new();

pub fn decision_reason_clause() -> *mut Clause {
    *DECISION_REASON_CLAUSE
        .get_or_init(|| Box::into_raw(Box::new(Clause::new(0, false, 0, Vec::new()))) as usize)
        as *mut Clause
}

pub fn external_reason_clause() -> *mut Clause {
    *EXTERNAL_REASON_CLAUSE
        .get_or_init(|| Box::into_raw(Box::new(Clause::new(0, false, 0, Vec::new()))) as usize)
        as *mut Clause
}
// Donald Knuth's reluctant doubling sequence ('Reluctant' in
// legacy/src/reluctant.hpp).
#[derive(Clone, Copy, Default)]
pub struct Reluctant {
    pub u: u64,
    pub v: u64,
    pub limit: u64,
    pub period: u64,
    pub countdown: u64,
    pub trigger: bool,
    pub limited: bool,
}

impl Reluctant {
    pub fn enable(&mut self, p: i32, l: i64) {
        assert!(p > 0);
        self.u = 1;
        self.v = 1;
        self.period = p as u64;
        self.countdown = p as u64;
        self.trigger = false;
        if l <= 0 {
            self.limited = false;
        } else {
            self.limited = true;
            self.limit = l as u64;
        }
    }

    pub fn disable(&mut self) {
        self.period = 0;
        self.trigger = false;
    }

    // Increments the count until the 'period' is hit.  Then it performs the
    // actual increment of reluctant doubling.  This gives the common 'Luby'
    // sequence with the specified base interval period.  As soon the limit
    // is reached (countdown goes to zero) we remember this event and then
    // disable updating the reluctant sequence until the signal is delivered.
    pub fn tick(&mut self) {
        if self.period == 0 {
            return; // disabled
        }
        if self.trigger {
            return; // already triggered
        }
        self.countdown -= 1;
        if self.countdown != 0 {
            return; // not there yet
        }
        if (self.u & self.u.wrapping_neg()) == self.v {
            self.u += 1;
            self.v = 1;
        } else {
            self.v = 2 * self.v; // (DK)
        }
        if self.limited && self.v >= self.limit {
            self.u = 1;
            self.v = 1;
        }
        self.countdown = self.v * self.period;
        self.trigger = true;
    }

    // The 'operator bool ()' of the C++ version.
    pub fn triggered(&mut self) -> bool {
        if !self.trigger {
            return false;
        }
        self.trigger = false;
        true
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(i32)]
pub enum Mode {
    Block = 1 << 0,
    Condition = 1 << 1,
    Congruence = 1 << 2,
    Cover = 1 << 3,
    Decomp = 1 << 4,
    Dedup = 1 << 5,
    Elim = 1 << 6,
    Factor = 1 << 7,
    Lucky = 1 << 8,
    Probe = 1 << 9,
    Search = 1 << 10,
    Simplify = 1 << 11,
    Subsume = 1 << 12,
    Sweep = 1 << 13,
    Ternary = 1 << 14,
    Transred = 1 << 15,
    Vivify = 1 << 16,
    Walk = 1 << 17,
    Backbone = 1 << 18,
}

pub struct Internal {
    pub mode: i32,
    pub tier1: [i32; 2],
    pub tier2: [i32; 2],
    pub unsat: bool,
    pub iterating: bool,
    pub localsearching: bool,
    pub lookingahead: bool,
    pub preprocessing: bool,
    pub protected_reasons: bool,
    pub force_saved_phase: bool,
    pub searching_lucky_phases: bool,
    pub stable: bool,
    pub reported: bool,
    pub external_prop: bool,
    pub did_external_prop: bool,
    pub external_prop_is_lazy: bool,
    pub forced_backt_allowed: bool,
    pub private_steps: bool,
    pub out_of_order_level: i32,
    pub out_of_order_trail: i32,
    pub rephased: i8,
    pub reluctant: Reluctant,
    pub vsize: usize,
    pub max_var: i32,
    pub clause_id: i64,
    pub original_id: i64,
    pub reserved_ids: i64,
    pub conflict_id: i64,
    pub saved_decisions: i64,
    pub concluded: bool,
    pub conclusion: Vec<i64>,
    pub unit_clauses_idx: Vec<i64>,
    pub lrat_chain: Vec<i64>,
    pub mini_chain: Vec<i64>,
    pub minimize_chain: Vec<i64>,
    pub unit_chain: Vec<i64>,
    pub inst_chain: Vec<*mut Clause>,
    pub probehbr_chains: Vec<Vec<Vec<i64>>>,
    pub lrat: bool,
    pub frat: bool,
    pub level: i32,
    pub phases: Phases,
    pub vals: *mut i8,
    pub marks: Vec<i8>,
    pub frozentab: Vec<u32>,
    pub i2e: Vec<i32>,
    pub relevanttab: Vec<u32>,
    pub e2i: Vec<i32>,
    pub ervars: Vec<bool>,
    pub is_observed: Vec<bool>,
    pub propagator: usize,
    pub forgettable_original: std::collections::HashMap<i64, Vec<i32>>,
    pub queue: Queue,
    pub links: Links,
    pub score_inc: f64,
    pub scores: ScoreSchedule,
    pub stab: Vec<f64>,
    pub vtab: Vec<Var>,
    pub parents: Vec<i32>,
    pub ftab: Vec<Flags>,
    pub btab: Vec<i64>,
    pub gtab: Vec<i64>,
    pub otab: Vec<Occs>,
    pub rtab: Vec<Occs>,
    pub ptab: Vec<i32>,
    pub ntab: Vec<i64>,
    pub big: Vec<Bins>,
    pub wtab: Vec<Watches>,
    pub conflict: *mut Clause,
    pub ignore: *mut Clause,
    pub dummy_binary: *mut Clause,
    pub external_reason: *mut Clause,
    pub decision_reason: *mut Clause,
    pub newest_clause: *mut Clause,
    pub force_no_backtrack: bool,
    pub from_propagator: bool,
    pub ext_clause_forgettable: bool,
    pub changed_val: i32,
    pub notified: usize,
    pub notified_level: i32,
    pub probe_reason: *mut Clause,
    pub propagated: usize,
    pub propagated2: usize,
    pub propergated: usize,
    pub best_assigned: usize,
    pub target_assigned: usize,
    pub no_conflict_until: usize,
    pub trail: Vec<i32>,
    pub clause: Vec<i32>,
    pub extension: Vec<i32>,
    pub tainted: Vec<bool>,
    pub witness: Vec<bool>,
    pub ext_units: Vec<i64>,
    pub ext_flags: Vec<bool>,
    pub eclause: Vec<i32>,
    pub ext_max_var: i32,
    pub extended: bool,
    /// Given solution used for checking the solver's result (debugging only).
    pub solution: Vec<i8>,
    pub solution_size: i32,
    pub assumptions: Vec<i32>,
    pub constraint: Vec<i32>,
    pub unsat_constraint: bool,
    pub marked_failed: bool,
    pub original: Vec<i32>,
    pub levels: Vec<i32>,
    pub analyzed: Vec<i32>,
    pub unit_analyzed: Vec<i32>,
    pub sign_marked: Vec<i32>,
    pub minimized: Vec<i32>,
    pub shrinkable: Vec<i32>,
    pub reap: Reap,
    pub factorcheckdone: bool,
    pub sweep_schedule: Vec<i32>,
    pub sweep_incomplete: bool,
    pub randomized_deciding: u64,
    pub cittent: usize,
    pub num_assigned: usize,
    pub probes: Vec<i32>,
    pub control: Vec<Level>,
    pub clauses: Vec<*mut Clause>,
    pub averages: Averages,
    pub delay: [Delay; 2],
    pub congruence_delay: Delay,
    pub lim: Limit,
    pub last: Last,
    pub inc: Inc,
    pub delaying_vivify_irredundant: Delay,
    pub delaying_sweep: Delay,
    pub proof: usize,
    pub tracers: Vec<usize>,
    pub file_tracers: Vec<usize>,
    pub stat_tracers: Vec<usize>,
    pub opts: Options,
    pub stats: Stats,
    pub profiles: Profiles,
    pub arena: Arena,
    pub error_message: Format,
    pub prefix: String,
    pub internal: usize,
    pub external: usize,
    pub termination_forced: bool,
}

impl Internal {
    pub fn in_mode(&self, m: Mode) -> bool {
        (self.mode & (m as i32)) != 0
    }
    pub fn set_mode(&mut self, m: Mode) {
        self.mode |= m as i32;
    }
    pub fn reset_mode(&mut self, m: Mode) {
        self.mode &= !(m as i32);
    }
    pub fn require_mode(&self, m: Mode) {
        assert!(self.in_mode(m));
    }

    /// Asynchronous terminating check ('terminated_asynchronously' in C++).
    ///
    /// The first way of asynchronous termination is through 'terminate' or
    /// 'catch_signal' which sets the 'termination_forced' flag directly.
    /// The second way is through the internal forced termination limit,
    /// which is only used for testing and debugging.
    pub fn terminated_asynchronously(&mut self) -> bool {
        if self.termination_forced {
            crate::LOG!("termination asynchronously forced");
            return true;
        }

        if self.lim.terminate.forced > 0 {
            if self.lim.terminate.forced == 1 {
                self.lim.terminate.forced -= 1;
                crate::LOG!("internally forcing termination");
                self.termination_forced = true;
                return true;
            }
            self.lim.terminate.forced -= 1;
            crate::LOG!(
                "decremented internal forced termination limit to {}",
                self.lim.terminate.forced
            );
        }

        false
    }

    /// Force asynchronous termination ('terminate' in C++).
    pub fn terminate(&mut self) {
        crate::LOG!("forcing asynchronous termination");
        self.termination_forced = true;
    }

    // ------------------------------------------------------------------
    // Inline helpers ported from 'internal.hpp': literal and variable
    // accessors and small utilities (also used in the hot propagation
    // loops).

    /// Unsigned literal (abs) with checks ('vidx' in C++).
    pub fn vidx(&self, lit: i32) -> i32 {
        assert!(lit != 0);
        assert!(lit != i32::MIN);
        let idx = lit.abs();
        assert!(idx <= self.max_var);
        idx
    }

    /// Unsigned version with LSB denoting sign.  This is used in indexing
    /// arrays by literals ('vlit' in C++).
    pub fn vlit(&self, lit: i32) -> usize {
        ((lit < 0) as usize) + 2 * self.vidx(lit) as usize
    }

    /// Get the value of an internal literal: -1=false, 0=unassigned, 1=true.
    pub fn val(&self, lit: i32) -> i8 {
        assert!(-self.max_var <= lit);
        assert!(lit != 0);
        assert!(lit <= self.max_var);
        unsafe { *self.vals.offset(lit as isize) }
    }

    /// Set the value of a literal and its negation ('set_val' in C++).
    pub fn set_val(&mut self, lit: i32, val: i8) {
        assert!((-1..=1).contains(&val));
        assert!(-self.max_var <= lit);
        assert!(lit != 0);
        assert!(lit <= self.max_var);
        unsafe {
            *self.vals.offset(lit as isize) = val;
            *self.vals.offset((-lit) as isize) = -val;
        }
    }

    pub fn var(&self, lit: i32) -> &Var {
        &self.vtab[self.vidx(lit) as usize]
    }

    pub fn var_mut(&mut self, lit: i32) -> &mut Var {
        let idx = self.vidx(lit) as usize;
        &mut self.vtab[idx]
    }

    pub fn flags(&self, lit: i32) -> &Flags {
        &self.ftab[self.vidx(lit) as usize]
    }

    pub fn flags_mut(&mut self, lit: i32) -> &mut Flags {
        let idx = self.vidx(lit) as usize;
        &mut self.ftab[idx]
    }

    pub fn watching(&self) -> bool {
        !self.wtab.is_empty()
    }

    pub fn watches(&mut self, lit: i32) -> &mut Watches {
        let idx = self.vlit(lit);
        &mut self.wtab[idx]
    }

    /// The solver currently uses occurrence lists ('occurring' in C++).
    pub fn occurring(&self) -> bool {
        !self.otab.is_empty()
    }

    /// Occurrence lists of a literal ('occs' in C++).
    pub fn occs(&mut self, lit: i32) -> &mut Occs {
        let idx = self.vlit(lit);
        &mut self.otab[idx]
    }

    /// As 'val' but restricted to the root-level value of a literal.  It is
    /// not that time critical and also needs to check the decision level of
    /// the variable anyhow ('fixed' in C++).
    pub fn fixed(&self, lit: i32) -> i32 {
        assert!(-self.max_var <= lit);
        assert!(lit != 0);
        assert!(lit <= self.max_var);
        let idx = self.vidx(lit);
        let mut res = unsafe { *self.vals.offset(idx as isize) } as i32;
        if res != 0 && self.vtab[idx as usize].level != 0 {
            res = 0;
        }
        if lit < 0 {
            res = -res;
        }
        res
    }

    /// Watch literal 'lit' in clause with blocking literal 'blit'
    /// ('watch_literal' in C++).
    pub fn watch_literal(&mut self, lit: i32, blit: i32, c: *mut Clause) {
        assert!(lit != blit);
        let ws = self.watches(lit);
        ws.push(Watch::new(blit, c));
        crate::LOG!(c, "watch {} blit {} in", lit, blit);
    }

    /// Add two watches to a clause.  This is used initially during
    /// allocation of a clause and during connecting back all watches after
    /// preprocessing ('watch_clause' in C++).
    pub fn watch_clause(&mut self, c: *mut Clause) {
        let lits = unsafe { std::slice::from_raw_parts((*c).literals.as_ptr(), (*c).size as usize) };
        let (l0, l1) = (lits[0], lits[1]);
        self.watch_literal(l0, l1, c);
        self.watch_literal(l1, l0, c);
    }

    // Map back an internal literal to an external one ('externalize' in C++).
    pub fn externalize(&self, lit: i32) -> i32 {
        assert!(lit != i32::MIN);
        let idx = lit.unsigned_abs() as usize;
        assert!(idx != 0);
        assert!(idx <= self.max_var as usize);
        let mut res = self.i2e[idx];
        if lit < 0 {
            res = -res;
        }
        res
    }

    /// The 'unit_id' of a literal assigned as root-level unit
    /// ('unit_id' in C++).
    pub fn unit_id(&self, lit: i32) -> i64 {
        assert!(self.lrat || self.frat);
        assert!(self.val(lit) > 0);
        let uidx = self.vlit(lit);
        let id = self.unit_clauses_idx[uidx];
        assert!(id != 0);
        id
    }

    pub fn unit_clauses(&mut self, uidx: usize) -> &mut i64 {
        assert!(self.lrat || self.frat);
        assert!(uidx > 0);
        assert!(uidx < self.unit_clauses_idx.len());
        &mut self.unit_clauses_idx[uidx]
    }

    /// Number of cache lines for a number of bytes ('cache_lines' in C++).
    pub fn cache_lines(&self, bytes: usize) -> i64 {
        ((bytes + 127) / 128) as i64
    }

    /// Number of cache lines for 'n' objects of 'bytes' bytes each.
    pub fn cache_lines_of(&self, n: usize, bytes: usize) -> i64 {
        self.cache_lines(n * bytes)
    }

    /// The 'link' of a variable in the VMTF queue ('link' in C++).
    pub fn link(&self, lit: i32) -> &Link {
        &self.links[self.vidx(lit) as usize]
    }

    pub fn link_mut(&mut self, lit: i32) -> &mut Link {
        let idx = self.vidx(lit) as usize;
        &mut self.links[idx]
    }

    /// Last time the variable was bumped ('bumped' in C++).
    pub fn bumped(&self, lit: i32) -> i64 {
        self.btab[self.vidx(lit) as usize]
    }

    /// The EVSIDS score of a variable ('score' in C++).
    pub fn score(&self, lit: i32) -> f64 {
        self.stab[self.vidx(lit) as usize]
    }

    /// Set the EVSIDS score of a variable (the 'score (idx) = ...' lvalue
    /// use in C++).
    pub fn set_score(&mut self, lit: i32, s: f64) {
        let idx = self.vidx(lit) as usize;
        self.stab[idx] = s;
    }

    /// Variable is active, i.e., not fixed, eliminated or substituted
    /// ('active' in C++).
    pub fn active(&self, lit: i32) -> bool {
        self.flags(lit).active()
    }

    // Signed marking of single literals ('mark'/'marked'/'unmark' in C++).
    //
    /// ('marked' in C++)
    pub fn marked_lit(&self, lit: i32) -> i8 {
        let mut res = self.marks[self.vidx(lit) as usize];
        if lit < 0 {
            res = -res;
        }
        res
    }

    /// ('mark' in C++)
    pub fn mark_lit(&mut self, lit: i32) {
        assert!(self.marked_lit(lit) == 0);
        let idx = self.vidx(lit) as usize;
        self.marks[idx] = crate::util::sign(lit) as i8;
        assert!(self.marked_lit(lit) > 0);
        assert!(self.marked_lit(-lit) < 0);
    }

    /// ('unmark' in C++)
    pub fn unmark_lit(&mut self, lit: i32) {
        let idx = self.vidx(lit) as usize;
        self.marks[idx] = 0;
        assert!(self.marked_lit(lit) == 0);
    }

    // Marking of individual literals as 'subsumption' or 'ternary'
    // resolution candidates ('mark_subsume'/'mark_ternary' in C++).
    pub fn mark_subsume(&mut self, lit: i32) {
        if self.flags(lit).subsume {
            return;
        }
        crate::LOG!("marking {} as subsuming literal candidate", lit.abs());
        self.stats.mark.subsume += 1;
        self.flags_mut(lit).subsume = true;
    }

    pub fn mark_ternary(&mut self, lit: i32) {
        if self.flags(lit).ternary {
            return;
        }
        crate::LOG!("marking {} as ternary resolution literal candidate", lit.abs());
        self.stats.mark.ternary += 1;
        self.flags_mut(lit).ternary = true;
    }

    pub fn mark_factor(&mut self, lit: i32) {
        let bit = crate::util::bign(lit);
        if (self.flags(lit).factor as u32 & bit) != 0 {
            return;
        }
        crate::LOG!("marking {} as factor literal candidate", lit);
        self.stats.mark.factor += 1;
        self.flags_mut(lit).factor |= bit as u8;
    }

    /// Mark a variable to be reconsidered in the next variable elimination
    /// phase ('mark_elim' in C++).
    pub fn mark_elim(&mut self, lit: i32) {
        if self.flags(lit).elim {
            return;
        }
        crate::LOG!("marking {} as elimination literal candidate", lit);
        self.stats.mark.elim += 1;
        self.flags_mut(lit).elim = true;
    }

    /// Mark a literal as a blocking clause candidate ('mark_block' in C++).
    pub fn mark_block(&mut self, lit: i32) {
        let bit = crate::util::bign(lit);
        if (self.flags(lit).block as u32 & bit) != 0 {
            return;
        }
        crate::LOG!("marking {} as blocking literal candidate", lit);
        self.stats.mark.block += 1;
        self.flags_mut(lit).block |= bit as u8;
    }

    /// Mark the variable of 'lit' as removed (of an irredundant clause) and
    /// reconsider blocking clauses on the negated literal
    /// ('mark_removed (int)' in C++).
    pub fn mark_removed(&mut self, lit: i32) {
        self.mark_elim(lit);
        self.mark_block(-lit);
    }

    /// Mark a variable as fixed ('mark_fixed' in legacy/src/flags.cpp).
    pub fn mark_fixed(&mut self, lit: i32) {
        if self.external != 0 {
            // TODO: notify 'external->fixed_listener' through
            // 'externalize'/'ervars' (not ported yet).
        }
        {
            let f = self.flags_mut(lit);
            assert!(f.status == Flags::ACTIVE);
            f.status = Flags::FIXED;
        }
        crate::LOG!("fixed {}", lit.abs());
        self.stats.all.fixed += 1;
        self.stats.now.fixed += 1;
        self.stats.inactive += 1;
        assert!(self.stats.active > 0);
        self.stats.active -= 1;
        assert!(!self.active(lit));
        assert!(self.flags(lit).fixed());

        if self.external_prop && self.private_steps {
            // If pre/inprocessing found a fixed assignment, we want the
            // propagator to know about it.  But at that point it is not
            // guaranteed to be already on the trail, so notification will
            // happen only later.
            assert!(self.level == 0 || self.in_mode(Mode::Backbone));
        }
    }

    /// Variable bumping through exponential VSIDS (EVSIDS) as in MiniSAT
    /// ('use_scores' in C++).
    pub fn use_scores(&self) -> bool {
        self.opts.score != 0 && self.stable
    }

    /// Marked as assumption ('assumed' in C++).
    pub fn assumed(&self, lit: i32) -> bool {
        let f = self.flags(lit);
        let bit = crate::util::bign(lit);
        (f.assumed as u32 & bit) != 0
    }

    /// Mark a variable as substituted, i.e., it has been replaced by its
    /// representative during 'decompose' ('mark_substituted' in
    /// legacy/src/flags.cpp).
    pub fn mark_substituted(&mut self, lit: i32) {
        {
            let f = self.flags_mut(lit);
            assert!(f.status == Flags::ACTIVE);
            f.status = Flags::SUBSTITUTED;
        }
        crate::LOG!("substituted {}", lit.abs());
        self.stats.all.substituted += 1;
        self.stats.now.substituted += 1;
        self.stats.inactive += 1;
        assert!(self.stats.active > 0);
        self.stats.active -= 1;
        assert!(!self.active(lit));
        assert!(self.flags(lit).substituted());
    }

    /// Update queue to point to last potentially still unassigned variable.
    /// All variables after 'queue.unassigned' in bump order are assumed to be
    /// assigned.  Then update the 'queue.bumped' field and log it.  This is
    /// inlined here since it occurs in several inner loops
    /// ('update_queue_unassigned' in C++).
    pub fn update_queue_unassigned(&mut self, idx: i32) {
        assert!(0 < idx);
        assert!(idx <= self.max_var);
        self.queue.unassigned = idx;
        self.queue.bumped = self.btab[idx as usize];
        crate::LOG!("queue unassigned now {} bumped {}", idx, self.btab[idx as usize]);
    }
}

fn score_less(_a: u32, _b: u32) -> bool {
    false
}

impl Default for Internal {
    fn default() -> Self {
        Internal {
            mode: Mode::Search as i32,
            tier1: [2, 2],
            tier2: [6, 6],
            unsat: false,
            iterating: false,
            localsearching: false,
            lookingahead: false,
            preprocessing: false,
            protected_reasons: false,
            force_saved_phase: false,
            searching_lucky_phases: false,
            stable: false,
            reported: false,
            external_prop: false,
            did_external_prop: false,
            external_prop_is_lazy: true,
            forced_backt_allowed: false,
            private_steps: false,
            out_of_order_level: -1,
            out_of_order_trail: -1,
            rephased: 0,
            reluctant: Reluctant::default(),
            vsize: 0,
            max_var: 0,
            clause_id: 0,
            original_id: 0,
            reserved_ids: 0,
            conflict_id: 0,
            saved_decisions: 0,
            concluded: false,
            conclusion: Vec::new(),
            unit_clauses_idx: Vec::new(),
            lrat_chain: Vec::new(),
            mini_chain: Vec::new(),
            minimize_chain: Vec::new(),
            unit_chain: Vec::new(),
            inst_chain: Vec::new(),
            probehbr_chains: Vec::new(),
            lrat: false,
            frat: false,
            level: 0,
            phases: Phases::default(),
            vals: std::ptr::null_mut(),
            marks: Vec::new(),
            frozentab: Vec::new(),
            i2e: Vec::new(),
            relevanttab: Vec::new(),
            e2i: Vec::new(),
            ervars: Vec::new(),
            is_observed: Vec::new(),
            propagator: 0,
            forgettable_original: std::collections::HashMap::new(),
            queue: Queue::default(),
            links: Links::default(),
            score_inc: 1.0,
            scores: ScoreSchedule::new(score_less),
            stab: Vec::new(),
            vtab: Vec::new(),
            parents: Vec::new(),
            ftab: Vec::new(),
            btab: Vec::new(),
            gtab: Vec::new(),
            otab: Vec::new(),
            rtab: Vec::new(),
            ptab: Vec::new(),
            ntab: Vec::new(),
            big: Vec::new(),
            wtab: Vec::new(),
            conflict: std::ptr::null_mut(),
            ignore: std::ptr::null_mut(),
            dummy_binary: std::ptr::null_mut(),
            external_reason: external_reason_clause(),
            decision_reason: decision_reason_clause(),
            newest_clause: std::ptr::null_mut(),
            force_no_backtrack: false,
            from_propagator: false,
            ext_clause_forgettable: false,
            changed_val: 0,
            notified: 0,
            notified_level: 0,
            probe_reason: std::ptr::null_mut(),
            propagated: 0,
            propagated2: 0,
            propergated: 0,
            best_assigned: 0,
            target_assigned: 0,
            no_conflict_until: 0,
            trail: Vec::new(),
            clause: Vec::new(),
            extension: Vec::new(),
            tainted: Vec::new(),
            witness: Vec::new(),
            ext_units: Vec::new(),
            ext_flags: Vec::new(),
            eclause: Vec::new(),
            ext_max_var: 0,
            extended: false,
            solution: Vec::new(),
            solution_size: 0,
            assumptions: Vec::new(),
            constraint: Vec::new(),
            unsat_constraint: false,
            marked_failed: true,
            original: Vec::new(),
            levels: Vec::new(),
            analyzed: Vec::new(),
            unit_analyzed: Vec::new(),
            sign_marked: Vec::new(),
            minimized: Vec::new(),
            shrinkable: Vec::new(),
            reap: Reap::default(),
            factorcheckdone: false,
            sweep_schedule: Vec::new(),
            sweep_incomplete: false,
            randomized_deciding: 0,
            cittent: 0,
            num_assigned: 0,
            probes: Vec::new(),
            control: vec![Level::default()],
            clauses: Vec::new(),
            averages: Averages::default(),
            delay: [Delay::default(); 2],
            congruence_delay: Delay::default(),
            lim: Limit::default(),
            last: Last::default(),
            inc: Inc::default(),
            delaying_vivify_irredundant: Delay::default(),
            delaying_sweep: Delay::default(),
            proof: 0,
            tracers: Vec::new(),
            file_tracers: Vec::new(),
            stat_tracers: Vec::new(),
            opts: Options::new(std::ptr::null_mut()),
            stats: Stats::new(),
            profiles: Profiles::new(0),
            arena: Arena::new(0),
            error_message: Format::new(),
            prefix: "c ".to_string(),
            internal: 0,
            external: 0,
            termination_forced: false,
        }
    }
}

impl Internal {
    pub fn new() -> Self {
        Self::default()
    }
}
