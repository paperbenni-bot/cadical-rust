// Ported from legacy/src/random.hpp and random.cpp

#![forbid(unsafe_code)]

#[derive(Clone, Copy)]
pub struct Random {
    state: u64,
}

impl Random {
    pub fn new() -> Self {
        let mut r = Random { state: 1 };
        r.add(hash_time());
        r.add(hash_process());
        r.add(hash_clock());
        r
    }

    pub fn from_seed(seed: u64) -> Self {
        Random { state: seed }
    }

    pub fn seed(&self) -> u64 {
        self.state
    }

    pub fn set_seed(&mut self, seed: u64) {
        self.state = seed;
    }

    pub fn add(&mut self, a: u64) {
        self.state = self.state.wrapping_add(a);
        if self.state == 0 {
            self.state = 1;
        }
        self.next();
    }

    pub fn next(&mut self) -> u64 {
        self.state = self.state.wrapping_mul(6364136223846793005);
        self.state = self.state.wrapping_add(1442695040888963407);
        debug_assert!(self.state != 0);
        self.state
    }

    pub fn generate(&mut self) -> u32 {
        self.next();
        (self.state >> 32) as u32
    }

    pub fn generate_int(&mut self) -> i32 {
        self.generate() as i32
    }

    pub fn generate_bool(&mut self) -> bool {
        self.generate() < 2147483648
    }

    pub fn generate_double(&mut self) -> f64 {
        self.generate() as f64 / 4294967295.0
    }

    pub fn pick_int(&mut self, l: i32, r: i32) -> i32 {
        debug_assert!(l <= r);
        let delta = 1u32.wrapping_add(r as u32).wrapping_sub(l as u32);
        let tmp = self.generate();
        let scaled = if delta != 0 {
            let fraction = tmp as f64 / 4294967296.0;
            (delta as f64 * fraction) as u32
        } else {
            tmp
        };
        let res = (scaled as i32).wrapping_add(l);
        debug_assert!(l <= res && res <= r);
        res
    }

    pub fn pick_log(&mut self, l: i32, r: i32) -> i32 {
        debug_assert!(l <= r);
        let delta = 1u32.wrapping_add(r as u32).wrapping_sub(l as u32);
        let mut log_delta = if delta == 0 { 32i32 } else { 0i32 };
        while log_delta < 32 && (1u32 << (log_delta as u32)) < delta {
            log_delta += 1;
        }
        let log_res = self.pick_int(0, log_delta);
        let mut tmp = self.generate();
        if log_res < 32 {
            tmp &= (1u32 << (log_res as u32)) - 1;
        }
        if delta != 0 {
            tmp %= delta;
        }
        let res = l + tmp as i32;
        debug_assert!(l <= res && res <= r);
        res
    }

    pub fn pick_double(&mut self, l: f64, r: f64) -> f64 {
        debug_assert!(l <= r);
        let mut res = (r - l) * self.generate_double();
        res += l;
        debug_assert!(l <= res && res <= r);
        res
    }
}

impl Default for Random {
    fn default() -> Self {
        Random::new()
    }
}

fn hash_time() -> u64 {
    use std::time::{SystemTime, UNIX_EPOCH};
    SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_secs()).unwrap_or(0)
}

fn hash_process() -> u64 {
    std::process::id() as u64
}

fn hash_clock() -> u64 {
    use std::time::{SystemTime, UNIX_EPOCH};
    SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_nanos() as u64).unwrap_or(0)
}
