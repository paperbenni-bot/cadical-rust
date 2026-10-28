// Ported from legacy/src/arena.hpp and arena.cpp

use std::ffi::c_char;

pub struct InternalOpaque;

pub struct Arena {
    pub internal: usize,

    pub from_start: *mut u8,
    pub from_top: *mut u8,
    pub from_end: *mut u8,

    pub to_start: *mut u8,
    pub to_top: *mut u8,
    pub to_end: *mut u8,
}

impl Arena {
    pub fn new(internal: usize) -> Self {
        // memset zero
        Arena {
            internal,
            from_start: std::ptr::null_mut(),
            from_top: std::ptr::null_mut(),
            from_end: std::ptr::null_mut(),
            to_start: std::ptr::null_mut(),
            to_top: std::ptr::null_mut(),
            to_end: std::ptr::null_mut(),
        }
    }

    pub fn contains(&self, p: *const std::ffi::c_void) -> bool {
        let c = p as usize;
        let fs = self.from_start as usize;
        let ft = self.from_top as usize;
        let ts = self.to_start as usize;
        let tt = self.to_top as usize;
        (fs <= c && c < ft) || (ts <= c && c < tt)
    }

    // pointer-based contains using usize
    pub fn contains_ptr(&self, p: usize) -> bool {
        let c = p as *const u8;
        self.contains(c as *const std::ffi::c_void)
    }

    pub fn prepare(&mut self, bytes: usize) {
        // allocate 'to' space
        let mut v = vec![0u8; bytes];
        let ptr = v.as_mut_ptr();
        std::mem::forget(v);
        self.to_start = ptr;
        self.to_top = ptr;
        self.to_end = unsafe { ptr.add(bytes) };
    }

    pub fn copy(&mut self, p: *const u8, bytes: usize) -> *mut u8 {
        let res = self.to_top;
        unsafe {
            std::ptr::copy_nonoverlapping(p, res, bytes);
            self.to_top = res.add(bytes);
            assert!(self.to_top <= self.to_end);
        }
        res
    }

    pub fn swap(&mut self) {
        // delete from space
        if !self.from_start.is_null() {
            let len = unsafe { self.from_end.offset_from(self.from_start) as usize };
            unsafe {
                let _ = Vec::from_raw_parts(self.from_start, len, len);
            }
        }
        // from = to
        self.from_start = self.to_start;
        self.from_top = self.to_top;
        self.from_end = self.to_end;
        // to empty
        self.to_start = std::ptr::null_mut();
        self.to_top = std::ptr::null_mut();
        self.to_end = std::ptr::null_mut();
    }
}

impl Drop for Arena {
    fn drop(&mut self) {
        for ptr in [self.from_start, self.to_start] {
            if !ptr.is_null() {
                // best effort: cannot know exact capacity for to if partially used? from allocated full; to allocated full. Use end-start.
            }
        }
        // Free from
        if !self.from_start.is_null() {
            let len = unsafe { self.from_end.offset_from(self.from_start) as usize };
            unsafe {
                let _ = Vec::from_raw_parts(self.from_start, len, len);
            }
        }
        if !self.to_start.is_null() {
            let len = unsafe { self.to_end.offset_from(self.to_start) as usize };
            unsafe {
                let _ = Vec::from_raw_parts(self.to_start, len, len);
            }
        }
    }
}

// convenience alias for char pointer
pub type CharPtr = *mut c_char;