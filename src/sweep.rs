// Ported from legacy/src/sweep.cpp

use crate::clause::Clause;
use crate::internal::Internal;
use crate::random::Random;

pub struct SweepProofClause {
    pub sweep_id: u32,
    pub cad_id: i64,
    pub kit_id: u32,
    pub learned: bool,
    pub literals: Vec<i32>,
    pub chain: Vec<u32>,
}

pub struct SweepBlockedClause {
    pub blit: i32,
    pub id: i64,
    pub literals: Vec<i32>,
}

pub struct SweepBinary {
    pub lit: i32,
    pub other: i32,
    pub id: i64,
}

pub struct Sweeper {
    pub internal: *mut Internal,
    pub random: Random,
    pub depths: Vec<u32>,
    pub reprs: *mut i32,
    pub next: Vec<i32>,
    pub prev: Vec<i32>,
    pub first: i32,
    pub last: i32,
    pub blit: i32,
    pub encoded: u32,
    pub save: u32,
    pub vars: Vec<i32>,
    pub clauses: Vec<*mut Clause>,
    pub blocked_clauses: Vec<SweepBlockedClause>,
    pub flush_blocked_clauses: bool,
    pub blockable: Vec<i32>,
    pub clause: Vec<i32>,
    pub propagate: Vec<i32>,
    pub backbone: Vec<i32>,
    pub partition: Vec<i32>,
    pub prev_units: Vec<bool>,
    pub binaries: Vec<SweepBinary>,
    pub core: Vec<Vec<SweepProofClause>>,
    pub current_ticks: u64,
    pub limit_ticks: u64,
    pub limit_clauses: u32,
    pub limit_depth: u32,
    pub limit_vars: u32,
}

impl Sweeper {
    pub fn new(internal: *mut Internal) -> Self {
        Sweeper {
            internal,
            random: Random::new(),
            depths: Vec::new(),
            reprs: std::ptr::null_mut(),
            next: Vec::new(),
            prev: Vec::new(),
            first: 0,
            last: 0,
            blit: 0,
            encoded: 0,
            save: 0,
            vars: Vec::new(),
            clauses: Vec::new(),
            blocked_clauses: Vec::new(),
            flush_blocked_clauses: false,
            blockable: Vec::new(),
            clause: Vec::new(),
            propagate: Vec::new(),
            backbone: Vec::new(),
            partition: Vec::new(),
            prev_units: Vec::new(),
            binaries: Vec::new(),
            core: vec![Vec::new(), Vec::new()],
            current_ticks: 0,
            limit_ticks: 0,
            limit_clauses: 0,
            limit_depth: 0,
            limit_vars: 0,
        }
    }
}

impl Internal {
    pub fn sweep_solve(&mut self) -> i32 {
        unimplemented!()
    }

    pub fn sweep_flip(&mut self, _p0: i32) -> bool {
        unimplemented!()
    }

    pub fn sweep_flip_and_implicant(&mut self, _p0: i32) -> i32 {
        unimplemented!()
    }

    pub fn sweep_set_kitten_ticks_limit(&mut self, _p0: &mut Sweeper) {
        unimplemented!()
    }

    pub fn sweep_update_noccs(&mut self, _p0: *mut Clause) {
        unimplemented!()
    }

    pub fn can_sweep_clause(&mut self, _p0: *mut Clause) -> bool {
        unimplemented!()
    }

    pub fn sweep_dense_mode_and_watch_irredundant(&mut self) {
        unimplemented!()
    }

    pub fn sweep_sparse_mode(&mut self) {
        unimplemented!()
    }

    pub fn sweep_dense_propagate(&mut self, _p0: &mut Sweeper) {
        unimplemented!()
    }

    pub fn kitten_ticks_limit_hit(&mut self, _p0: &mut Sweeper, _p1: *const i8) -> bool {
        unimplemented!()
    }

    pub fn init_sweeper(&mut self, _p0: &mut Sweeper) {
        unimplemented!()
    }

    pub fn release_sweeper(&mut self, _p0: &mut Sweeper) {
        unimplemented!()
    }

    pub fn clear_sweeper(&mut self, _p0: &mut Sweeper) {
        unimplemented!()
    }

    pub fn sweep_repr(&mut self, _p0: &mut Sweeper, _p1: i32) -> i32 {
        unimplemented!()
    }

    pub fn add_literal_to_environment(&mut self, _p0: &mut Sweeper, _p1: usize, _p2: i32) {
        unimplemented!()
    }

    pub fn sweep_add_clause(&mut self, _p0: &mut Sweeper, _p1: usize) {
        unimplemented!()
    }

    pub fn sweep_clause(&mut self, _p0: &mut Sweeper, _p1: usize, _p2: *mut Clause) {
        unimplemented!()
    }

    pub fn citten_clear_track_log_terminate(&mut self) {
        unimplemented!()
    }

    pub fn add_core(&mut self, _p0: &mut Sweeper, _p1: usize) {
        unimplemented!()
    }

    pub fn save_core(&mut self, _p0: &mut Sweeper, _p1: usize) {
        unimplemented!()
    }

    pub fn clear_core(&mut self, _p0: &mut Sweeper, _p1: usize) {
        unimplemented!()
    }

    pub fn save_add_clear_core(&mut self, _p0: &mut Sweeper) {
        unimplemented!()
    }

    pub fn init_backbone_and_partition(&mut self, _p0: &mut Sweeper) {
        unimplemented!()
    }

    pub fn sweep_empty_clause(&mut self, _p0: &mut Sweeper) {
        unimplemented!()
    }

    pub fn sweep_refine_partition(&mut self, _p0: &mut Sweeper) {
        unimplemented!()
    }

    pub fn sweep_refine_backbone(&mut self, _p0: &mut Sweeper) {
        unimplemented!()
    }

    pub fn sweep_refine(&mut self, _p0: &mut Sweeper) {
        unimplemented!()
    }

    pub fn flip_backbone_literals(&mut self, _p0: &mut Sweeper) {
        unimplemented!()
    }

    pub fn sweep_extract_fixed(&mut self, _p0: &mut Sweeper, _p1: i32) -> bool {
        unimplemented!()
    }

    pub fn sweep_backbone_candidate(&mut self, _p0: &mut Sweeper, _p1: i32) -> bool {
        unimplemented!()
    }

    pub fn add_sweep_binary(&mut self, _p0: SweepProofClause, _p1: i32, _p2: i32) -> i64 {
        unimplemented!()
    }

    pub fn delete_sweep_binary(&mut self, _p0: &SweepBinary) {
        unimplemented!()
    }

    pub fn scheduled_variable(&mut self, _p0: &mut Sweeper, _p1: i32) -> bool {
        unimplemented!()
    }

    pub fn schedule_inner(&mut self, _p0: &mut Sweeper, _p1: i32) {
        unimplemented!()
    }

    pub fn schedule_outer(&mut self, _p0: &mut Sweeper, _p1: i32) {
        unimplemented!()
    }

    pub fn next_scheduled(&mut self, _p0: &mut Sweeper) -> i32 {
        unimplemented!()
    }

    pub fn sweep_substitute_lrat(&mut self, _p0: *mut Clause, _p1: i64) {
        unimplemented!()
    }

    pub fn substitute_connected_clauses(&mut self, _p0: &mut Sweeper, _p1: i32, _p2: i32, _p3: i64) {
        unimplemented!()
    }

    pub fn sweep_substitute_new_equivalences(&mut self, _p0: &mut Sweeper) {
        unimplemented!()
    }

    pub fn sweep_remove(&mut self, _p0: &mut Sweeper, _p1: i32) {
        unimplemented!()
    }

    pub fn flip_partition_literals(&mut self, _p0: &mut Sweeper) {
        unimplemented!()
    }

    pub fn sweep_equivalence_candidates(&mut self, _p0: &mut Sweeper, _p1: i32, _p2: i32) -> bool {
        unimplemented!()
    }

    pub fn scheduable_variable(&mut self, _p0: &mut Sweeper, _p1: i32, _p2: *mut usize) -> bool {
        unimplemented!()
    }

    pub fn schedule_all_other_not_scheduled_yet(&mut self, _p0: &mut Sweeper) -> usize {
        unimplemented!()
    }

    pub fn reschedule_previously_remaining(&mut self, _p0: &mut Sweeper) -> usize {
        unimplemented!()
    }

    pub fn incomplete_variables(&mut self) -> usize {
        unimplemented!()
    }

    pub fn mark_incomplete(&mut self, _p0: &mut Sweeper) {
        unimplemented!()
    }

    pub fn schedule_sweeping(&mut self, _p0: &mut Sweeper) -> usize {
        unimplemented!()
    }

    pub fn unschedule_sweeping(&mut self, _p0: &mut Sweeper, _p1: usize, _p2: usize) {
        unimplemented!()
    }

    pub fn sweep(&mut self) -> bool {
        unimplemented!()
    }

}
