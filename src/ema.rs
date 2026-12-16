// Ported from legacy/src/ema.hpp and ema.cpp

#![forbid(unsafe_code)]

use std::ops::Deref;

#[derive(Clone, Copy)]
pub struct EMA {
    #[cfg(feature = "logging")]
    pub updated: u64,
    #[cfg(not(feature = "logging"))]
    pub updated: u64,
    pub value: f64,
    pub biased: f64,
    pub alpha: f64,
    pub beta: f64,
    pub exp: f64,
}

impl Default for EMA {
    fn default() -> Self {
        EMA {
            updated: 0,
            value: 0.0,
            biased: 0.0,
            alpha: 0.0,
            beta: 0.0,
            exp: 0.0,
        }
    }
}

impl EMA {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn with_alpha(a: f64) -> Self {
        let beta = 1.0 - a;
        EMA {
            updated: 0,
            value: 0.0,
            biased: 0.0,
            alpha: a,
            beta,
            exp: if beta != 0.0 { 1.0 } else { 0.0 },
        }
    }

    pub fn update(&mut self, y: f64) {
        self.updated += 1;
        let old_biased = self.biased;
        let delta = y - old_biased;
        let scaled_delta = self.alpha * delta;
        let new_biased = old_biased + scaled_delta;
        self.biased = new_biased;
        let old_exp = self.exp;
        if old_exp != 0.0 {
            let new_exp = old_exp * self.beta;
            self.exp = new_exp;
            let div = 1.0 - new_exp;
            self.value = new_biased / div;
        } else {
            self.value = new_biased;
        }
    }

    pub fn update_named(&mut self, y: f64, _name: &str) {
        self.update(y);
    }
}

impl Deref for EMA {
    type Target = f64;
    fn deref(&self) -> &Self::Target {
        &self.value
    }
}
