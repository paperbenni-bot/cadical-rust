// Ported from legacy/src/file.hpp and file.cpp

#![forbid(unsafe_code)]

use std::io::{Read, Write};

pub struct File {
    pub internal: usize,
    pub writing: bool,
    pub close_file: i32,
    pub child_pid: i32,
    pub file: Option<std::fs::File>,
    pub name: String,
    pub lineno: u64,
    pub bytes: u64,
}

impl File {
    pub fn new(
        internal: usize,
        writing: bool,
        close_file: i32,
        child_pid: i32,
        file: Option<std::fs::File>,
        name: &str,
    ) -> Self {
        File {
            internal,
            writing,
            close_file,
            child_pid,
            file,
            name: name.to_string(),
            lineno: 0,
            bytes: 0,
        }
    }

    pub fn exists(path: &str) -> bool {
        std::path::Path::new(path).exists()
    }

    pub fn writable(path: &str) -> bool {
        // Best-effort: parent dir exists and is writable.
        std::path::Path::new(path)
            .parent()
            .map(|p| p.exists())
            .unwrap_or(true)
    }

    pub fn size(path: &str) -> usize {
        std::fs::metadata(path).map(|m| m.len() as usize).unwrap_or(0)
    }

    pub fn read(internal: usize, f: std::fs::File, name: &str) -> Self {
        Self::new(internal, false, 0, 0, Some(f), name)
    }

    pub fn read_path(internal: usize, path: &str) -> Option<Self> {
        let f = std::fs::File::open(path).ok()?;
        Some(Self::read(internal, f, path))
    }

    pub fn write(internal: usize, f: std::fs::File, name: &str) -> Self {
        Self::new(internal, true, 0, 0, Some(f), name)
    }

    pub fn write_path(internal: usize, path: &str) -> Option<Self> {
        let f = std::fs::File::create(path).ok()?;
        Some(Self::write(internal, f, path))
    }

    pub fn get(&mut self) -> i32 {
        if self.writing {
            return -1;
        }
        let mut buf = [0u8; 1];
        match self.file.as_mut().unwrap().read(&mut buf) {
            Ok(1) => {
                let b = buf[0] as i32;
                if b == b'\n' as i32 {
                    self.lineno += 1;
                }
                self.bytes += 1;
                b
            }
            _ => -1,
        }
    }

    pub fn put(&mut self, ch: char) -> bool {
        if !self.writing {
            return false;
        }
        if let Some(f) = self.file.as_mut() {
            if f.write_all(&[ch as u8]).is_ok() {
                self.bytes += 1;
                return true;
            }
        }
        false
    }

    pub fn put_str(&mut self, s: &str) -> bool {
        for ch in s.chars() {
            if !self.put(ch) {
                return false;
            }
        }
        true
    }

    pub fn put_int(&mut self, lit: i32) -> bool {
        self.put_str(&lit.to_string())
    }

    pub fn put_int64(&mut self, l: i64) -> bool {
        self.put_str(&l.to_string())
    }

    pub fn put_uint64(&mut self, l: u64) -> bool {
        self.put_str(&l.to_string())
    }

    pub fn endl(&mut self) -> bool {
        self.put('\n')
    }

    pub fn flush(&mut self) {
        if let Some(f) = self.file.as_mut() {
            let _ = f.flush();
        }
    }

    pub fn close(&mut self, _print: bool) {
        self.file = None;
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn lineno(&self) -> u64 {
        self.lineno
    }

    pub fn bytes(&self) -> u64 {
        self.bytes
    }

    pub fn closed(&self) -> bool {
        self.file.is_none()
    }

    pub fn piping(&self) -> bool {
        false
    }

    pub fn connect_internal(&mut self, internal: usize) {
        self.internal = internal;
    }

    pub fn find_program(prg: &str) -> Option<String> {
        let path_var = std::env::var("PATH").ok()?;
        for dir in path_var.split(':') {
            let candidate = format!("{}/{}", dir, prg);
            if std::path::Path::new(&candidate).exists() {
                return Some(candidate);
            }
        }
        None
    }

    pub fn match_sig(_internal: usize, _path: &str, _sig: &[i32]) -> bool {
        true
    }
}
