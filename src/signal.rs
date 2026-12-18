// Ported from legacy/src/signal.hpp and signal.cpp

use std::sync::atomic::{AtomicBool, AtomicI32, AtomicU64, AtomicUsize, Ordering};

pub trait Handler {
    fn catch_signal(&mut self, sig: i32);
    fn catch_alarm(&mut self) {}
}

pub struct Signal;

// The installed handler is a `*mut dyn Handler`, i.e. a data pointer
// plus a vtable pointer.  It is shared with the asynchronous signal
// handler, which may only use async-signal-safe operations: no locking
// (a `Mutex` can deadlock if the signal interrupts the thread holding
// it) and no allocation.  Both halves are therefore plain atomics.
static HANDLER_DATA: AtomicUsize = AtomicUsize::new(0);
static HANDLER_VTABLE: AtomicUsize = AtomicUsize::new(0);
static SIGNAL_VALUE: AtomicI32 = AtomicI32::new(0);
static CAUGHT_SIGNAL: AtomicBool = AtomicBool::new(false);
static CAUGHT_ALARM: AtomicBool = AtomicBool::new(false);
static ALARM_SET: AtomicBool = AtomicBool::new(false);
// Alarm deadline as `f64` bits; `-1.0` means "no alarm set".
static ALARM_TIME: AtomicU64 = AtomicU64::new((-1.0f64).to_bits());

const SIGABRT: i32 = 6;
const SIGINT: i32 = 2;
const SIGSEGV: i32 = 11;
const SIGTERM: i32 = 15;
const SIGALRM: i32 = 14;

extern "C" {
    fn signal(sig: i32, handler: usize) -> usize;
    fn raise(sig: i32) -> i32;
    fn alarm(seconds: u32) -> u32;
}

/// Calls the installed handler.  Only atomic loads and a virtual call,
/// so it is async-signal-safe.
fn call_handler(f: impl FnOnce(&mut dyn Handler)) {
    let data = HANDLER_DATA.load(Ordering::Acquire);
    if data == 0 {
        return;
    }
    let vtable = HANDLER_VTABLE.load(Ordering::Acquire);
    // SAFETY: `Signal::set` stores the vtable before publishing the data
    // pointer (both with `Release`), and `Signal::reset` only clears the
    // data pointer, so observing non-zero `data` implies the matching
    // vtable is already visible.  The handler object stays alive while
    // registered: `reset` is called before it is dropped.
    let handler: *mut dyn Handler = unsafe { std::mem::transmute((data, vtable)) };
    f(unsafe { &mut *handler });
}

extern "C" fn catch_signal(sig: i32) {
    if sig == SIGALRM {
        let alarm_time = f64::from_bits(ALARM_TIME.load(Ordering::Relaxed));
        if alarm_time >= 0.0 && crate::resources::absolute_real_time() >= alarm_time {
            if !CAUGHT_ALARM.swap(true, Ordering::SeqCst) {
                call_handler(|h| h.catch_alarm());
            }
            Signal::reset_alarm();
        }
        return;
    }

    match sig {
        SIGABRT | SIGSEGV => {
            Signal::reset();
            unsafe {
                raise(sig);
            }
        }
        _ => {}
    }

    if !CAUGHT_SIGNAL.swap(true, Ordering::SeqCst) {
        call_handler(|h| h.catch_signal(sig));
    }
}

impl Signal {
    pub fn set(h: *mut dyn Handler) {
        let (data, vtable): (usize, usize) = unsafe { std::mem::transmute(h) };
        // Publish the vtable first: the handler loads `data` first and only
        // then the vtable, so it must never observe new data with an old
        // vtable.
        HANDLER_VTABLE.store(vtable, Ordering::Release);
        HANDLER_DATA.store(data, Ordering::Release);
        for &sig in &[SIGABRT, SIGINT, SIGSEGV, SIGTERM] {
            unsafe {
                signal(sig, catch_signal as *const () as usize);
            }
        }
    }

    pub fn reset() {
        // Clear the data pointer first (the handler gates on it); the vtable
        // is intentionally left in place so that a concurrent handler which
        // already loaded the old data pointer still finds the matching
        // vtable.
        HANDLER_DATA.store(0, Ordering::Release);
        for &sig in &[SIGABRT, SIGINT, SIGSEGV, SIGTERM] {
            unsafe {
                signal(sig, 0);
            }
        }
        Self::reset_alarm();
        CAUGHT_SIGNAL.store(false, Ordering::SeqCst);
        SIGNAL_VALUE.store(0, Ordering::SeqCst);
    }

    pub fn alarm(seconds: i32) {
        debug_assert!(seconds >= 0);
        debug_assert!(!ALARM_SET.load(Ordering::SeqCst));
        unsafe {
            signal(SIGALRM, catch_signal as *const () as usize);
        }
        ALARM_SET.store(true, Ordering::SeqCst);
        ALARM_TIME.store(
            (crate::resources::absolute_real_time() + seconds as f64).to_bits(),
            Ordering::SeqCst,
        );
        unsafe {
            alarm(seconds as u32);
        }
    }

    pub fn reset_alarm() {
        if !ALARM_SET.load(Ordering::SeqCst) {
            return;
        }
        // As upstream ('Signal::reset_alarm' in signal.cpp): reinstall
        // the handler rather than resetting to SIG_DFL.  The alarm
        // timer is intentionally not cancelled; the handler checks
        // 'ALARM_TIME' (now -1) and returns harmlessly if it fires.
        unsafe {
            signal(SIGALRM, catch_signal as *const () as usize);
        }
        CAUGHT_ALARM.store(false, Ordering::SeqCst);
        ALARM_SET.store(false, Ordering::SeqCst);
        ALARM_TIME.store((-1.0f64).to_bits(), Ordering::SeqCst);
    }

    pub fn name(sig: i32) -> &'static str {
        match sig {
            SIGABRT => "SIGABRT",
            SIGINT => "SIGINT",
            SIGSEGV => "SIGSEGV",
            SIGTERM => "SIGTERM",
            SIGALRM => "SIGALRM",
            _ => "UNKNOWN",
        }
    }

    pub fn set_received(sig: i32) {
        SIGNAL_VALUE.store(sig, Ordering::SeqCst);
    }

    pub fn received() -> i32 {
        SIGNAL_VALUE.load(Ordering::SeqCst)
    }

    pub fn interrupted() -> bool {
        let sig = Self::received();
        sig == SIGINT || sig == SIGTERM
    }
}
