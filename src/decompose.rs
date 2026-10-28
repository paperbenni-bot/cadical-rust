// Ported from legacy/src/decompose.cpp and legacy/src/decompose.hpp

use crate::clause::Clause;
use crate::internal::Internal;

pub const TRAVERSED: u32 = u32::MAX;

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

impl Internal {
    pub fn decompose_analyze_binary_chain(&mut self, _dfs: *mut DFS, _from: i32) {
        unimplemented!()
    }

    pub fn decompose_analyze_binary_clauses(
        &mut self,
        _dfs: *mut DFS,
        _from: i32,
    ) -> Vec<*mut Clause> {
        unimplemented!()
    }

    pub fn decompose_conflicting_scc_lrat(&mut self, _dfs: *mut DFS, _scc: &mut Vec<i32>) {
        unimplemented!()
    }

    pub fn build_lrat_for_clause(
        &mut self,
        _dfs_chains: &Vec<Vec<*mut Clause>>,
        _invert: bool,
    ) {
        unimplemented!()
    }

    pub fn clear_sign_marked_literals(&mut self) {
        unimplemented!()
    }

    pub fn decompose_round(&mut self) -> bool {
        unimplemented!()
    }

    pub fn decompose(&mut self) {
        unimplemented!()
    }
}
