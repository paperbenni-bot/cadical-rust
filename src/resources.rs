// Ported from legacy/src/resources.hpp and resources.cpp

pub fn absolute_real_time() -> f64 {
    use std::time::{SystemTime, UNIX_EPOCH};
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs_f64())
        .unwrap_or(0.0)
}

/// Raw `rusage` bytes as filled in by `getrusage(RUSAGE_SELF, ..)`.
///
/// Under Miri the `getrusage` foreign call is not supported, so a zeroed
/// buffer is returned instead: process time and resident set size become
/// deterministic no-ops, which is all solver-logic tests need.
#[cfg(not(miri))]
fn getrusage_self() -> Option<[u8; 256]> {
    let mut buf = [0u8; 256];
    unsafe {
        if getrusage(0, buf.as_mut_ptr()) == 0 {
            Some(buf)
        } else {
            None
        }
    }
}

#[cfg(miri)]
fn getrusage_self() -> Option<[u8; 256]> {
    Some([0u8; 256])
}

/// Page size (`sysconf(_SC_PAGESIZE)`), with a Miri stub.
#[cfg(not(miri))]
fn page_size() -> u64 {
    let page_size = unsafe { sysconf(30) };
    if page_size > 0 {
        page_size as u64
    } else {
        4096
    }
}

#[cfg(miri)]
fn page_size() -> u64 {
    4096
}

pub fn absolute_process_time() -> f64 {
    if let Some(buf) = getrusage_self() {
        let utime_sec = i64::from_ne_bytes(buf[0..8].try_into().unwrap()) as f64;
        let utime_usec = i64::from_ne_bytes(buf[8..16].try_into().unwrap()) as f64;
        let stime_sec = i64::from_ne_bytes(buf[16..24].try_into().unwrap()) as f64;
        let stime_usec = i64::from_ne_bytes(buf[24..32].try_into().unwrap()) as f64;
        utime_sec + utime_usec * 1e-6 + stime_sec + stime_usec * 1e-6
    } else {
        0.0
    }
}

pub fn maximum_resident_set_size() -> u64 {
    if let Some(buf) = getrusage_self() {
        let rss = i64::from_ne_bytes(buf[32..40].try_into().unwrap());
        if rss > 0 {
            (rss as u64) << 10
        } else {
            0
        }
    } else {
        0
    }
}

pub fn current_resident_set_size() -> u64 {
    if let Ok(s) = std::fs::read_to_string("/proc/self/statm") {
        let mut parts = s.split_whitespace();
        let _ = parts.next();
        if let Some(rss) = parts.next() {
            if let Ok(pages) = rss.parse::<u64>() {
                return pages * page_size();
            }
        }
    }
    0
}

#[cfg(not(miri))]
extern "C" {
    fn getrusage(who: i32, usage: *mut u8) -> i32;
    fn sysconf(name: i32) -> i64;
}

// Ported from legacy/src/resources.cpp ('Internal::real_time' and
// 'Internal::process_time') and legacy/src/internal.hpp ('Internal::time').
use crate::internal::Internal;

impl Internal {
    /// Real time passed since the solver was initialized ('real_time').
    pub fn real_time(&self) -> f64 {
        absolute_real_time() - self.stats.time.real
    }

    /// Process time passed since the solver was initialized ('process_time').
    pub fn process_time(&self) -> f64 {
        absolute_process_time() - self.stats.time.process
    }

    /// Either real or process time depending on the 'realtime' option
    /// ('time' in C++).
    pub fn time(&self) -> f64 {
        if self.opts.realtime != 0 {
            self.real_time()
        } else {
            self.process_time()
        }
    }
}
