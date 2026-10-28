// Ported from legacy/src/averages.hpp

use crate::ema::EMA;

#[derive(Clone, Copy, Default)]
pub struct AveragesGlue {
    pub fast: EMA,
    pub slow: EMA,
}

#[derive(Clone, Copy, Default)]
pub struct AveragesTrail {
    pub fast: EMA,
    pub slow: EMA,
}

#[derive(Clone, Copy, Default)]
pub struct AveragesCurrent {
    pub glue: AveragesGlue,
    pub trail: AveragesTrail,
    pub decisions: EMA,
    pub size: EMA,
    pub jump: EMA,
    pub level: EMA,
}

#[derive(Clone, Copy, Default)]
pub struct Averages {
    pub swapped: i64,
    pub current: AveragesCurrent,
    pub saved: AveragesCurrent,
}
