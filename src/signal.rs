// Ported from legacy/src/signal.hpp and signal.cpp

use std::sync::atomic::{AtomicBool, AtomicI32, Ordering};
use std::sync::Mutex;

pub trait Handler {
    fn catch_signal(&mut self, sig: i32);
    fn catch_alarm(&mut self) {}
}

pub struct Signal;

#[derive(Clone, Copy)]
struct HandlerPtr {
    data: usize,
    vtable: usize,
}
unsafe impl Send for HandlerPtr {}
unsafe impl Sync for HandlerPtr {}


static SIGNAL_HANDLER: Mutex<HandlerPtr> = Mutex::new(HandlerPtr { data: 0, vtable: 0 });
static SIGNAL_VALUE: AtomicI32 = AtomicI32::new(0);
static CAUGHT_SIGNAL: AtomicBool = AtomicBool::new(false);
static CAUGHT_ALARM: AtomicBool = AtomicBool::new(false);
static ALARM_SET: AtomicBool = AtomicBool::new(false);
static ALARM_TIME: Mutex<f64> = Mutex::new(-1.0);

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

extern "C" fn catch_signal(sig: i32) {
    if sig == SIGALRM {
        let alarm_time = *ALARM_TIME.lock().unwrap();
        if alarm_time >= 0.0 && crate::resources::absolute_real_time() >= alarm_time {
            if !CAUGHT_ALARM.swap(true, Ordering::SeqCst) {
                let hp = *SIGNAL_HANDLER.lock().unwrap();
                if hp.data != 0 {
                    let h: *mut dyn Handler = unsafe { std::mem::transmute((hp.data, hp.vtable)) };
                    unsafe {
                        (*h).catch_alarm();
                    }
                }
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
        let hp = *SIGNAL_HANDLER.lock().unwrap();
        if hp.data != 0 {
            let h: *mut dyn Handler = unsafe { std::mem::transmute((hp.data, hp.vtable)) };
            unsafe {
                (*h).catch_signal(sig);
            }
        }
    }
}

impl Signal {
    pub fn set(h: *mut dyn Handler) {
        let (data, vtable): (usize, usize) = unsafe { std::mem::transmute(h) };
        *SIGNAL_HANDLER.lock().unwrap() = HandlerPtr { data, vtable };
        for &sig in &[SIGABRT, SIGINT, SIGSEGV, SIGTERM] {
            unsafe {
                signal(sig, catch_signal as *const () as usize);
            }
        }
    }

    pub fn reset() {
        *SIGNAL_HANDLER.lock().unwrap() = HandlerPtr { data: 0, vtable: 0 };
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
        assert!(seconds >= 0);
        assert!(!ALARM_SET.load(Ordering::SeqCst));
        unsafe {
            signal(SIGALRM, catch_signal as *const () as usize);
        }
        ALARM_SET.store(true, Ordering::SeqCst);
        *ALARM_TIME.lock().unwrap() = crate::resources::absolute_real_time() + seconds as f64;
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
        *ALARM_TIME.lock().unwrap() = -1.0;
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
