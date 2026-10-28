// Ported from legacy/src/score.hpp and score.cpp

use crate::heap::Heap;

pub struct ScoreSmaller {
    pub internal: usize,
}

pub type ScoreSchedule = Heap<fn(u32, u32) -> bool>;