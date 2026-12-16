// Ported from legacy/src/logging.hpp and logging.cpp

#![forbid(unsafe_code)]

pub const LOGGING: bool = false;

#[macro_export]
macro_rules! LOG {
    ($($t:tt)*) => {};
}

#[macro_export]
macro_rules! LOGLIT {
    ($($t:tt)*) => {
        ""
    };
}

pub struct Logger;

impl Logger {
    pub fn print_log_prefix(_internal: usize) {}

    pub fn log_empty_line(_internal: usize) {}

    pub fn log(_internal: usize, _fmt: &str) {}

    pub fn log_clause(_internal: usize, _clause: usize, _fmt: &str) {}

    pub fn log_gate(_internal: usize, _gate: usize, _fmt: &str) {}

    pub fn log_vector(_internal: usize, _v: &[i32], _fmt: &str) {}

    pub fn log_int64s(_internal: usize, _v: &[i64], _fmt: &str) {}

    pub fn log_literals(_internal: usize, _lits: &[i32], _fmt: &str) {}

    pub fn loglit(_internal: usize, lit: i32) -> String {
        lit.to_string()
    }
}
