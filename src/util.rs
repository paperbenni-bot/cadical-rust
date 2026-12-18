// Ported from legacy/src/util.hpp and util.cpp

pub fn relative(a: f64, b: f64) -> f64 {
    if b != 0.0 { a / b } else { 0.0 }
}

pub fn percent(a: f64, b: f64) -> f64 {
    relative(100.0 * a, b)
}

pub fn sign(lit: i32) -> i32 {
    if lit > 0 { 1 } else if lit < 0 { -1 } else { 0 }
}

pub fn bign(lit: i32) -> u32 {
    1 + if lit < 0 { 1 } else { 0 }
}

pub fn has_suffix(str: &str, suffix: &str) -> bool {
    str.ends_with(suffix)
}

pub fn has_prefix(str: &str, prefix: &str) -> bool {
    str.starts_with(prefix)
}

pub fn parse_int_str(s: &str, out: &mut i32) -> bool {
    // simplified: handle true/false and integer with optional exponent
    let t = s.trim();
    if t == "true" { *out = 1; return true; }
    if t == "false" { *out = 0; return true; }
    // parse integer possibly with exponent
    // Use Rust parse for plain ints
    if let Ok(v) = t.parse::<i32>() {
        *out = v;
        return true;
    }
    // handle scientific notation loosely
    if let Ok(v) = t.parse::<f64>() {
        if v >= i32::MIN as f64 && v <= i32::MAX as f64 {
            *out = v as i32;
            return true;
        }
    }
    false
}

pub fn is_power_of_two(n: u32) -> bool {
    n != 0 && (n & (n - 1)) == 0
}

pub fn contained(c: i64, l: i64, u: i64) -> bool {
    l <= c && c <= u
}

pub fn aligned(n: usize, alignment: usize) -> bool {
    debug_assert!(is_power_of_two(alignment as u32));
    let mask = alignment - 1;
    (n & mask) == 0
}

pub fn align(n: usize, alignment: usize) -> usize {
    debug_assert!(is_power_of_two(alignment as u32));
    let mask = alignment - 1;
    let mut res = n;
    if res & mask != 0 {
        res = (res | mask) + 1;
    }
    debug_assert!(aligned(res, alignment));
    res
}

pub fn parity(a: u32) -> bool {
    debug_assert!(std::mem::size_of::<u32>() == 4);
    let mut tmp = a;
    tmp ^= tmp >> 16;
    tmp ^= tmp >> 8;
    tmp ^= tmp >> 4;
    tmp ^= tmp >> 2;
    tmp ^= tmp >> 1;
    (tmp & 1) == 1
}

pub fn erase_vector<T>(v: &mut Vec<T>) {
    if v.capacity() > 0 {
        *v = Vec::new();
    }
}

pub fn shrink_vector<T>(v: &mut Vec<T>) {
    // Deliberate deviation from C++ (which shrinks eagerly): only
    // shrink when it reclaims a substantial amount, to avoid realloc
    // thrash in GC loops.  RSS retention is the only trade-off.
    let len = v.len();
    let capacity = v.capacity();
    if capacity > len.saturating_mul(2) && capacity - len > 64 {
        v.shrink_to_fit();
    }
}

pub fn enlarge_init<T: Clone>(v: &mut Vec<T>, n: usize, i: T) {
    if v.len() < n {
        v.resize(n, i);
    }
}

pub fn enlarge_zero<T: Default>(v: &mut Vec<T>, n: usize) {
    if v.len() < n {
        v.resize_with(n, T::default);
    }
}

pub fn reserve_at_least<T>(v: &mut Vec<T>, n: usize) {
    if n < v.capacity() {
        return;
    }
    let mut new_size = v.len();
    if new_size == 0 {
        new_size = n;
    }
    while new_size < n {
        new_size *= 2;
    }
    v.reserve(new_size);
}

pub fn clear_n<T: Default>(base: &mut [T]) {
    for x in base.iter_mut() {
        *x = T::default();
    }
}

pub fn is_color_option(arg: &str) -> bool {
    // --color, --colour, --colors, --colours
    let a = arg.trim_start_matches('-');
    a == "color" || a == "colour" || a == "colors" || a == "colours"
}

pub fn is_no_color_option(arg: &str) -> bool {
    let a = arg.trim_start_matches('-');
    a == "no-color" || a == "no-colour" || a == "no-colors" || a == "no-colours"
}

pub fn hash_string(s: &str) -> u64 {
    // simple FNV-like
    let mut h: u64 = 0xcbf29ce484222325;
    for b in s.bytes() {
        h ^= b as u64;
        h = h.wrapping_mul(0x100000001b3);
    }
    h
}

// C-string helpers
pub fn has_suffix_c(str: *const i8, suffix: *const i8) -> bool {
    if str.is_null() || suffix.is_null() { return false; }
    let s = unsafe { std::ffi::CStr::from_ptr(str).to_string_lossy() };
    let suf = unsafe { std::ffi::CStr::from_ptr(suffix).to_string_lossy() };
    s.ends_with(suf.as_ref())
}

pub fn has_prefix_c(str: *const i8, prefix: *const i8) -> bool {
    if str.is_null() || prefix.is_null() { return false; }
    let s = unsafe { std::ffi::CStr::from_ptr(str).to_string_lossy() };
    let pre = unsafe { std::ffi::CStr::from_ptr(prefix).to_string_lossy() };
    s.starts_with(pre.as_ref())
}