// Ported from legacy/src/vivify.cpp and legacy/src/vivify.hpp

use crate::clause::Clause;
use crate::internal::Internal;

pub enum VivifyMode {
    Tier1,
    Tier2,
    Tier3,
    Irredundant,
}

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
}

impl Internal {
    pub fn vivify(&mut self) -> bool {
        unimplemented!()
    }
}
