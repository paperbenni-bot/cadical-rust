// Ported from legacy/src/averages.hpp

#![forbid(unsafe_code)]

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

// Ported from legacy/src/averages.cpp
use crate::internal::Internal;

impl Internal {
    /// ('init_averages' in C++; the 'INIT_EMA' macro constructs the EMA with
    /// its target 'alpha' from the window option.)
    pub fn init_averages(&mut self) {
        crate::LOG!("initializing averages");

        self.averages.current.jump = EMA::with_alpha(1.0 / self.opts.emajump as f64);
        self.averages.current.level = EMA::with_alpha(1.0 / self.opts.emalevel as f64);
        self.averages.current.size = EMA::with_alpha(1.0 / self.opts.emasize as f64);

        self.averages.current.glue.fast = EMA::with_alpha(1.0 / self.opts.emagluefast as f64);
        self.averages.current.glue.slow = EMA::with_alpha(1.0 / self.opts.emaglueslow as f64);

        self.averages.current.decisions = EMA::with_alpha(1.0 / self.opts.emadecisions as f64);

        self.averages.current.trail.fast = EMA::with_alpha(1.0 / self.opts.ematrailfast as f64);
        self.averages.current.trail.slow = EMA::with_alpha(1.0 / self.opts.ematrailslow as f64);

        debug_assert_eq!(self.averages.swapped, 0);
    }

    pub fn swap_averages(&mut self) {
        crate::LOG!("saving current averages");
        std::mem::swap(&mut self.averages.current, &mut self.averages.saved);
        if self.averages.swapped == 0 {
            self.init_averages();
        } else {
            crate::LOG!("swapping in previously saved averages");
        }
        self.averages.swapped += 1;
    }
}
