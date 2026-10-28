// Ported from legacy/src/lookahead.cpp

use crate::internal::Internal;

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
    pub fn lookahead_populate_locc(&mut self) -> Vec<i32> {
        unimplemented!()
    }

    pub fn lookahead_locc(&mut self, _loccs: &Vec<i32>) -> i32 {
        unimplemented!()
    }

    pub fn most_occurring_literal(&mut self) -> i32 {
        unimplemented!()
    }

    pub fn lookahead_flush_probes(&mut self) {
        unimplemented!()
    }

    pub fn lookahead_generate_probes(&mut self) {
        unimplemented!()
    }

    pub fn lookahead_next_probe(&mut self) -> i32 {
        unimplemented!()
    }

    pub fn terminating_asked(&mut self) -> bool {
        unimplemented!()
    }

    pub fn lookahead_probing(&mut self) -> i32 {
        unimplemented!()
    }

    pub fn generate_cubes(&mut self, _depth: i32, _min_depth: i32) -> CubesWithStatus {
        unimplemented!()
    }
}

pub fn non_tautological_cube(_cube: Vec<i32>) -> bool {
    unimplemented!()
}