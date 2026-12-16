// Ported from legacy/src/format.hpp and format.cpp

#![forbid(unsafe_code)]

use std::ops::Deref;

pub struct Format {
    buffer: String,
    pub count: i64,
    pub size: i64,
}

impl Format {
    pub fn new() -> Self {
        Format {
            buffer: String::new(),
            count: 0,
            size: 0,
        }
    }

    pub fn enlarge(&mut self) {
        // Vec/String grows automatically; keep for parity.
        self.size = if self.size == 0 { 1 } else { self.size * 2 };
    }

    pub fn push_char(&mut self, ch: char) {
        if self.size == self.count as i64 && self.size > 0 {
            self.enlarge();
        }
        self.buffer.push(ch);
        self.count += 1;
    }

    pub fn push_string(&mut self, s: &str) {
        for ch in s.chars() {
            self.push_char(ch);
        }
    }

    pub fn push_int(&mut self, d: i32) {
        self.push_string(&d.to_string());
    }

    pub fn push_uint64(&mut self, u: u64) {
        self.push_string(&u.to_string());
    }

    pub fn init(&mut self, fmt: &str) -> &str {
        self.count = 0;
        self.buffer.clear();
        self.push_string(fmt);
        // trailing NUL not needed in Rust strings
        self.as_str()
    }

    pub fn append(&mut self, fmt: &str) -> &str {
        self.push_string(fmt);
        self.as_str()
    }

    pub fn as_str(&self) -> &str {
        if self.count == 0 {
            ""
        } else {
            &self.buffer
        }
    }
}

impl Default for Format {
    fn default() -> Self {
        Self::new()
    }
}

impl Deref for Format {
    type Target = str;
    fn deref(&self) -> &Self::Target {
        self.as_str()
    }
}

impl Drop for Format {
    fn drop(&mut self) {
        // buffer freed automatically
    }
}
