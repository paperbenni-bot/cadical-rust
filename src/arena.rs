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
        // Allocate 'to' space without zero-filling: every slot handed
        // out by 'alloc_bytes'/'copy' is fully overwritten (a whole
        // 'Clause' header by 'copy_clause') before it is ever read.
        // 'MaybeUninit<u8>' slots may hold uninitialized bytes, so
        // 'set_len' here does not claim initialized 'u8's.  'to_end'
        // is based on the allocation's actual capacity (which
        // 'reserve_exact' makes at least 'bytes'), so the 'from_end'-
        // based length used to reconstruct/free the buffer in
        // 'swap'/'Drop' always matches the allocation capacity.
        let mut v: Vec<std::mem::MaybeUninit<u8>> = Vec::new();
        v.reserve_exact(bytes);
        let capacity = v.capacity();
        unsafe { v.set_len(capacity) };
        let ptr = v.as_mut_ptr() as *mut u8;
        std::mem::forget(v);
        self.to_start = ptr;
        self.to_top = ptr;
        self.to_end = unsafe { ptr.add(capacity) };
    }

    /// Reserve 'bytes' in 'to' space and return its start, without
    /// copying into it.  The caller must fully initialize the slot
    /// (e.g. by 'ptr::write' of a whole 'Clause') before reading it.
    pub fn alloc_bytes(&mut self, bytes: usize) -> *mut u8 {
        let res = self.to_top;
        unsafe {
            self.to_top = res.add(bytes);
            assert!(self.to_top <= self.to_end);
        }
        res
    }

    #[allow(dead_code)] // kept for parity with the C++ arena API
    pub fn copy(&mut self, p: *const u8, bytes: usize) -> *mut u8 {
        let res = self.alloc_bytes(bytes);
        unsafe {
            std::ptr::copy_nonoverlapping(p, res, bytes);
        }
        res
    }

    fn free_buffer(start: *mut u8, end: *mut u8) {
        if !start.is_null() {
            // 'end - start' is the allocation capacity recorded by
            // 'prepare' (see above), matching the 'Vec' to reconstruct.
            let len = unsafe { end.offset_from(start) as usize };
            unsafe {
                drop(Vec::<std::mem::MaybeUninit<u8>>::from_raw_parts(
                    start as *mut std::mem::MaybeUninit<u8>,
                    len,
                    len,
                ));
            }
        }
    }

    pub fn swap(&mut self) {
        // delete from space
        Self::free_buffer(self.from_start, self.from_end);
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
        // Both spaces keep 'end - start == allocation capacity' from
        // 'prepare' (moved verbatim by 'swap'), regardless of how much
        // of the space was actually handed out via 'alloc_bytes'/'copy'.
        Self::free_buffer(self.from_start, self.from_end);
        Self::free_buffer(self.to_start, self.to_end);
    }
}

// convenience alias for char pointer
pub type CharPtr = *mut c_char;