// Ported from legacy/src/profile.hpp and profile.cpp

#![forbid(unsafe_code)]

pub struct Profile {
    pub active: bool,
    pub value: f64,
    pub started: f64,
    pub name: &'static str,
    pub level: i32,
}

impl Profile {
    pub fn new(name: &'static str, level: i32) -> Self {
        Profile {
            active: false,
            value: 0.0,
            started: 0.0,
            name,
            level,
        }
    }
}

pub struct Profiles {
    pub internal: usize,
}

impl Profiles {
    pub fn new(internal: usize) -> Self {
        Profiles { internal }
    }
}

pub fn start_profiling(profile: &mut Profile, s: f64) {
    assert!(!profile.active);
    profile.started = s;
    profile.active = true;
}

pub fn stop_profiling(profile: &mut Profile, s: f64) {
    assert!(profile.active);
    profile.value += s - profile.started;
    profile.active = false;
}

pub fn update_profile(profile: &mut Profile, now: f64) {
    if profile.active {
        profile.value += now - profile.started;
        profile.started = now;
    }
}

// Ported from legacy/src/profile.cpp ('Internal::solve_time').
use crate::internal::Internal;

impl Internal {
    /// Accumulated time spent in 'solve' ('solve_time' in C++).  Time
    /// profiling ('START'/'STOP') is not ported yet, so the profile values
    /// are not maintained and this always returns zero.
    pub fn solve_time(&self) -> f64 {
        0.0
    }
}
