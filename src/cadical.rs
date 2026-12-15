// Ported from legacy/src/cadical.cpp (the `App::main` stand-alone
// solver application) and, for the DIMACS/solution parsing that the
// C++ `App` delegated to `Solver::read_dimacs`/`read_solution`,
// legacy/src/parse.cpp.  `legacy/src/cadical.hpp` documents the
// `Solver` API used here; the Rust `Solver` (src/solver.rs) is the
// counterpart.
//
// Control flow, argument handling, messages, exit codes
// (10 = SATISFIABLE, 20 = UNSATISFIABLE, 0 = UNKNOWN, 1 = error)
// and the incremental-cube loop follow the C++ `App::main`
// closely, including a few upstream quirks (noted inline).
//
// Deviations / not yet ported (do not silently fake success):
//
//  * src/parse.rs and src/checker.rs are still stubs and
//    `Solver` has no `read_dimacs`/`read_solution`/`write_dimacs`/
//    `write_extension`/`trace_proof` (see the header of
//    src/solver.rs).  DIMACS and solution parsing is therefore
//    implemented locally in this file, transcribed from
//    legacy/src/parse.cpp.  The whole input (file or stdin) is
//    slurped into memory first instead of being streamed
//    character by character, unlike the C++ `File`.
//  * DRAT/LRAT/FRAT/LIDRUP/IDRUP/VeriPB proof tracing is
//    implemented through `Solver::trace_proof` (see src/solver.rs
//    and the header of src/proof.rs for the remaining gaps from
//    missing streamed proof calls in other modules; the DRAT
//    tracer replays database clauses at the end, see
//    src/drattracer.rs).  A positional proof argument (or '-'
//    for stdout) opens the trace before parsing and closes it in
//    the "closing proof" section after solving (`-` as the proof
//    on stdout forces non-binary output on a terminal, as
//    upstream); `app_error` also closes an open trace so early
//    exits flush/close the proof file.  `mobical` proof calls
//    remain counted no-ops there (src/mobical.rs is out of scope
//    for proof tracing).
//  * `-r <solution>`: the solution file is parsed and checked
//    against the original clauses here (the clauses are kept in
//    memory when `-r` is given), and the solution is stored in
//    `Internal::solution`.  The C++ in-search checking of learned
//    clauses against that solution (`checkwitness` over the
//    saved external clauses, kitten-based checking) is not
//    enforced by the Rust internal solver
//    (`external_check_solution` is a stub there), so `-r` does
//    not make the search itself check every learned clause.
//    A failed assignment/clause check is reported as a normal
//    error (exit code 1) instead of the C++ `FATAL` abort.
//  * `-o` (write simplified DIMACS) and `-e` (write extension
//    stack) are reimplemented on top of the internal clause /
//    witness traversal, mirroring `Solver::write_dimacs` /
//    `Solver::write_extension` in legacy/src/solver.cpp, but
//    with plain (uncoloured) messages.
//  * Compressed input (`.gz`/`.bz2`/`.xz`/`.7z`/`.lzma`) is
//    handled like legacy/src/file.cpp: signature check, then
//    the matching external decompressor (`gzip`, `bzip2`,
//    `xz`, `7z`, `lzma`) if found in `PATH`, otherwise a plain
//    read.  Output files are always written uncompressed, as
//    in the C++ `File::write`.
//  * `--less` is implemented with `popen("less -r")` + `dup2`
//    (and its non-tty / duplicate errors), but is only
//    exercised on the error paths in tests.
//  * Colours: the terminal statics are initialised from
//    `isatty` and `--colors`/`--no-colors` force them, and a
//    few banner/message colour codes are emitted like in C++.
//    Section headers, build info, statistics and options are
//    plain text (matching the plain-text Rust ports of
//    `Solver::build`/`statistics`/`options`); `--help` lists
//    options from `crate::options::TABLE` because
//    `Options::usage` is an empty stub in this port.  Option
//    names/descriptions match C++ exactly, but numeric ranges
//    are printed as decimal integers rather than the C++
//    macro spellings (`1e5`, `2e9`, ...), and the configuration
//    list comes from src/config.rs, which only knows
//    `default`/`plain`/`sat`/`unsat` (legacy also has
//    `competition`/`incremental`, not recognised here).
//    The options section may list `report` as differing from
//    its table default because the standalone default (`1`,
//    replicated in `init`) is not the table default (`0`).
//  * Errors return 1 from `main` instead of calling
//    `exit(1)` (C++ `Solver::error`), so `App::main` can be
//    unit-tested in-process.  Contract violations in `Solver`
//    panic in Rust where C++ aborts; that is inherited from
//    src/solver.rs.
//  * `App::init` replicated the two things the C++ standalone
//    did around `new Solver()`: the standalone default
//    `report=1` (`Options::reportdefault`, absent in Rust) and
//    the `CADICAL_<OPTION>` environment variables (the Rust
//    `Options` constructor does not read them).  Command line
//    and DIMACS-embedded options still win over the environment.
//  * `-l` (logging) is not recognised: this port is built
//    without `LOGGING`, as in a non-logging C++ build (there is
//    no `log` option in the Rust table either).
//  * `--version` prints `Solver::version()` ("3.1.0"); the
//    banner/`--copyright` author strings are taken from
//    legacy/src/version.cpp because src/version.rs is stale
//    (abbreviated authors, "3.0.1") and out of scope here.
//  * Signal handling follows C++ `App` (a `Handler` that
//    terminates the solver, `-t` alarm, timeout message and
//    re-raising the caught signal at the end).  The global
//    `main` in legacy/src/cadical.cpp also re-raises a caught
//    signal after `App::main` returns; with the Rust wiring
//    that final check is expected to be unnecessary because
//    `App::main` itself re-raises (as its C++ counterpart does
//    internally at the end).

use std::io::{Read, Write};
use std::path::{Path, PathBuf};

use crate::signal::{Handler, Signal};
use crate::solver::Solver;
use crate::util::{percent, relative};
use crate::extend::WitnessIterator;

/*========================================================================*/

// Exit codes (see legacy/src/cadical.hpp, enum Status).
pub const SATISFIABLE: i32 = 10;
pub const UNSATISFIABLE: i32 = 20;
pub const UNKNOWN: i32 = 0;

// DIMACS parsing strictness (legacy/src/parse.hpp).
const FORCED: i32 = 0; // force parsing, ignore header counts
const RELAXED: i32 = 1; // relaxed header whitespace (default)
const STRICT: i32 = 2; // strict header whitespace

// Author/copyright strings from legacy/src/version.cpp
// (post-3.1.0).  src/version.rs has abbreviated/stale copies.
const COPYRIGHT: &str = "Copyright (c) 2016-2026";
const AUTHORS: &str =
    "Armin Biere, Mathias Fleury, Nils Froleyks, Katalin Fazekas, \
     Florian Pollitt, Tobias Faller, Emil Landbeck";
const AUTHORS1: &str = "Armin Biere, Mathias Fleury, Nils Froleyks, Katalin Fazekas";
const AUTHORS2: &str = "Florian Pollitt, Tobias Faller, Emil Landbeck";
const AFFILIATIONS: &str = "JKU Linz, University of Freiburg, TU Wien";

const SIGALRM: i32 = 14;

extern "C" {
    fn access(path: *const u8, mode: i32) -> i32;
    fn isatty(fd: i32) -> i32;
    fn raise(sig: i32) -> i32;
    fn popen(cmd: *const u8, mode: *const u8) -> *mut std::ffi::c_void;
    fn pclose(file: *mut std::ffi::c_void) -> i32;
    fn dup2(oldfd: i32, newfd: i32) -> i32;
    fn fileno(file: *mut std::ffi::c_void) -> i32;
    fn close(fd: i32) -> i32;
}

const R_OK: i32 = 4;
const W_OK: i32 = 2;

/*------------------------------------------------------------------------*/
// Small helpers mirroring legacy/src/util.cpp / terminal.cpp.

/// `parse_int_str (val_str, val, cut_to_fit=true)` from
/// legacy/src/util.cpp, including its exponent quirk
/// (`exponent = exponent ? 10 : digit`, so "1e20" means 1e10).
fn parse_int_str_cut(s: &str) -> Option<i32> {
    if s == "true" {
        return Some(1);
    }
    if s == "false" {
        return Some(0);
    }
    let bytes = s.as_bytes();
    let mut i = 0usize;
    let mut sign: i64 = 1;
    if i < bytes.len() && bytes[i] == b'-' {
        sign = -1;
        i += 1;
    }
    if i >= bytes.len() || !bytes[i].is_ascii_digit() {
        return None;
    }
    let bound: i64 = 2_147_483_648; // -(INT_MIN)
    let mut mantissa: i64 = (bytes[i] - b'0') as i64;
    i += 1;
    while i < bytes.len() && bytes[i].is_ascii_digit() {
        let digit = (bytes[i] - b'0') as i64;
        if bound / 10 < mantissa {
            mantissa = bound;
        } else {
            mantissa *= 10;
        }
        if bound - digit < mantissa {
            mantissa = bound;
        } else {
            mantissa += digit;
        }
        i += 1;
    }
    let mut exponent: i64 = 0;
    if i < bytes.len() && bytes[i] == b'e' {
        i += 1;
        while i < bytes.len() && bytes[i].is_ascii_digit() {
            let digit = (bytes[i] - b'0') as i64;
            exponent = if exponent != 0 { 10 } else { digit };
            i += 1;
        }
        if i < bytes.len() {
            return None;
        }
    } else if i < bytes.len() {
        return None;
    }
    let mut val64: i64 = mantissa;
    for _ in 0..exponent {
        if val64 >= bound {
            val64 = bound;
            break;
        }
        val64 *= 10;
        if val64 > bound {
            val64 = bound;
        }
    }
    if sign < 0 {
        val64 = -val64;
        if val64 < i32::MIN as i64 {
            val64 = i32::MIN as i64;
        }
    } else if val64 > i32::MAX as i64 {
        val64 = i32::MAX as i64;
    }
    Some(val64 as i32)
}

/// Exactly the lists in legacy/src/util.cpp `is_color_option`.
fn is_color_option(arg: &str) -> bool {
    matches!(
        arg,
        "--color"
            | "--colors"
            | "--colour"
            | "--colours"
            | "--color=1"
            | "--colors=1"
            | "--colour=1"
            | "--colours=1"
            | "--color=true"
            | "--colors=true"
            | "--colour=true"
            | "--colours=true"
    )
}

/// Exactly the lists in legacy/src/util.cpp `is_no_color_option`.
fn is_no_color_option(arg: &str) -> bool {
    matches!(
        arg,
        "--no-color"
            | "--no-colors"
            | "--no-colour"
            | "--no-colours"
            | "--color=0"
            | "--colors=0"
            | "--colour=0"
            | "--colours=0"
            | "--color=false"
            | "--colors=false"
            | "--colour=false"
            | "--colours=false"
    )
}

fn c_access(path: &str, mode: i32) -> bool {
    match std::ffi::CString::new(path) {
        Ok(c) => unsafe { access(c.as_ptr() as *const u8, mode) == 0 },
        Err(_) => false,
    }
}

/// `File::exists` (legacy/src/file.cpp): exists and readable.
fn path_exists(path: &str) -> bool {
    Path::new(path).exists() && c_access(path, R_OK)
}

/// `File::writable` (legacy/src/file.cpp), collapsed to the
/// boolean the C++ code uses (`!res`): `/dev/null` counts as
/// writable, directories and trailing-slash paths do not, a
/// missing file is writable iff its parent directory is.
fn path_writable(path: &str) -> bool {
    if path.is_empty() {
        return false;
    }
    if path == "/dev/null" {
        return true;
    }
    if path.ends_with('/') {
        return false;
    }
    if let Ok(md) = std::fs::metadata(path) {
        return !md.is_dir() && c_access(path, W_OK);
    }
    let p = Path::new(path);
    let parent: PathBuf = match p.parent() {
        Some(par) if !par.as_os_str().is_empty() => par.to_path_buf(),
        _ => PathBuf::from("."),
    };
    if !parent.is_dir() {
        return false;
    }
    match parent.to_str() {
        Some(s) => c_access(s, W_OK),
        None => false,
    }
}

/// `App::most_likely_existing_cnf_file`.
fn most_likely_existing_cnf_file(path: &str) -> bool {
    if !path_exists(path) {
        return false;
    }
    const SUFFIXES: &[&str] = &[
        ".dimacs", ".dimacs.gz", ".dimacs.xz", ".dimacs.bz2", ".dimacs.7z",
        ".dimacs.lzma", ".cnf", ".cnf.gz", ".cnf.xz", ".cnf.bz2", ".cnf.7z",
        ".cnf.lzma",
    ];
    SUFFIXES.iter().any(|s| path.ends_with(s))
}

fn warning(msg: &str) {
    let _ = writeln!(std::io::stderr(), "cadical: warning: {}", msg);
    let _ = std::io::stderr().flush();
}

fn out_write(s: &str) {
    let mut out = std::io::stdout().lock();
    let _ = out.write_all(s.as_bytes());
    let _ = out.flush();
}

fn code_magenta() -> String {
    unsafe { crate::terminal::TOUT.magenta_code().to_string() }
}
fn code_bright_magenta() -> String {
    unsafe { crate::terminal::TOUT.bright_magenta_code().to_string() }
}
fn code_green() -> String {
    unsafe { crate::terminal::TOUT.green_code().to_string() }
}
fn code_normal() -> String {
    unsafe { crate::terminal::TOUT.normal_code().to_string() }
}
fn code_cyan() -> String {
    unsafe { crate::terminal::TOUT.cyan_code().to_string() }
}

fn solver_prefix(solver: &Solver) -> String {
    if solver.internal.is_null() {
        "c ".to_string()
    } else {
        unsafe { (*solver.internal).prefix.clone() }
    }
}

/// `Solver::message` equivalent used by the parser below:
/// suppressed when `quiet` is set, otherwise `"c "`-prefixed.
fn solver_message(solver: &Solver, text: &str) {
    if solver.get("quiet") != 0 {
        return;
    }
    out_write(&format!("{}{}\n", solver_prefix(solver), text));
}

fn terminated_asynchronously(solver: &mut Solver) -> bool {
    let ptr = solver.internal;
    unsafe { (*ptr).terminated_asynchronously() }
}

/*------------------------------------------------------------------------*/
// Reading input files, with the compressed-file handling of
// legacy/src/file.cpp `File::read`.

fn decompressor_for(path: &str) -> Option<(&'static str, Vec<&'static str>, &[u8])> {
    if path.ends_with(".xz") {
        Some(("xz", vec!["-c", "-d"], &[0xFD, 0x37, 0x7A, 0x58, 0x00]))
    } else if path.ends_with(".lzma") {
        Some(("lzma", vec!["-c", "-d"], &[0x5D]))
    } else if path.ends_with(".bz2") {
        Some(("bzip2", vec!["-c", "-d"], &[0x42, 0x5A, 0x68]))
    } else if path.ends_with(".gz") {
        Some(("gzip", vec!["-c", "-d"], &[0x1F, 0x8B]))
    } else if path.ends_with(".7z") {
        Some((
            "7z",
            vec!["x", "-so"],
            &[0x37, 0x7A, 0xBC, 0xAF, 0x27, 0x1C],
        ))
    } else {
        None
    }
}

/// Read a whole (possibly compressed) input file.  `error` is
/// the message returned when the plain file cannot be read,
/// mirroring the `internal->error_message.init(...)` strings
/// in legacy/src/solver.cpp.
fn read_input_bytes(path: &str, error: &str) -> Result<Vec<u8>, String> {
    let plain = std::fs::read(path).map_err(|_| error.to_string())?;
    if let Some((prg, args, sig)) = decompressor_for(path) {
        if plain.len() < sig.len() || &plain[..sig.len()] != sig {
            warning(&format!("file type signature check for '{}' failed", path));
            return Ok(plain);
        }
        if let Some(found) = crate::file::File::find_program(prg) {
            match std::process::Command::new(&found).args(&args).arg(path).output() {
                Ok(out) if out.status.success() => return Ok(out.stdout),
                _ => {
                    warning(&format!("failed to decompress '{}'", path));
                    return Ok(plain);
                }
            }
        }
        // Program not found: C++ falls back to reading the file plainly.
    }
    Ok(plain)
}

fn read_stdin_bytes(error: &str) -> Result<Vec<u8>, String> {
    let mut buf = Vec::new();
    std::io::stdin()
        .lock()
        .read_to_end(&mut buf)
        .map_err(|_| error.to_string())?;
    Ok(buf)
}

/*------------------------------------------------------------------------*/
// Character input over a slurped byte buffer (legacy/src/file.cpp
// `File::get` plus the helpers in legacy/src/parse.cpp).

struct Input {
    data: Vec<u8>,
    pos: usize,
    lineno: u64,
    name: String,
}

fn ch_as_char(ch: i32) -> char {
    if ch <= 0 {
        '\0'
    } else {
        (ch as u8) as char
    }
}

impl Input {
    fn new(data: Vec<u8>, name: &str) -> Self {
        Input {
            data,
            pos: 0,
            lineno: 1,
            name: name.to_string(),
        }
    }

    fn get(&mut self) -> i32 {
        if self.pos >= self.data.len() {
            -1
        } else {
            let b = self.data[self.pos];
            self.pos += 1;
            if b == b'\n' {
                self.lineno += 1;
            }
            b as i32
        }
    }

    fn perr(&self, msg: String) -> String {
        format!("{}:{}: parse error: {}", self.name, self.lineno, msg)
    }

    fn parse_string(&mut self, s: &str, mut prev: char) -> Result<(), String> {
        for p in s.chars() {
            let ch = self.get();
            if ch == p as i32 {
                prev = p;
            } else if p == ' ' {
                return Err(self.perr(format!("expected space after '{}'", prev)));
            } else {
                return Err(self.perr(format!("expected '{}' after '{}'", p, prev)));
            }
        }
        Ok(())
    }

    fn parse_positive_int(&mut self, ch: &mut i32, name: &str) -> Result<i32, String> {
        debug_assert!(ch_as_char(*ch).is_ascii_digit());
        let mut res: i64 = (*ch - '0' as i32) as i64;
        loop {
            *ch = self.get();
            if !ch_as_char(*ch).is_ascii_digit() {
                break;
            }
            let digit = (*ch - '0' as i32) as i64;
            if (i32::MAX as i64) / 10 < res || (i32::MAX as i64) - digit < 10 * res {
                return Err(self.perr(format!("too large '{}' in header", name)));
            }
            res = 10 * res + digit;
        }
        Ok(res as i32)
    }

    fn parse_positive_u64(&mut self, ch: &mut i32, name: &str) -> Result<u64, String> {
        debug_assert!(ch_as_char(*ch).is_ascii_digit());
        let mut res: u64 = (*ch - '0' as i32) as u64;
        loop {
            *ch = self.get();
            if !ch_as_char(*ch).is_ascii_digit() {
                break;
            }
            let digit = (*ch - '0' as i32) as u64;
            if u64::MAX / 10 < res || u64::MAX - digit < 10 * res {
                return Err(self.perr(format!("too large '{}' in header", name)));
            }
            res = 10 * res + digit;
        }
        Ok(res)
    }

    /// `Parser::parse_lit`.  The returned error string
    /// "unexpected 'a' in CNF" (the C++ `cube_token`) is not a
    /// `PER` string, exactly as in parse.cpp.
    fn parse_lit(
        &mut self,
        ch: &mut i32,
        vars: &mut i32,
        strict: i32,
    ) -> Result<i32, String> {
        if *ch == 'a' as i32 {
            return Err("unexpected 'a' in CNF".to_string());
        }
        let sign: i64;
        if *ch == '-' as i32 {
            *ch = self.get();
            if !ch_as_char(*ch).is_ascii_digit() {
                return Err(self.perr("expected digit after '-'".to_string()));
            }
            sign = -1;
        } else if !ch_as_char(*ch).is_ascii_digit() {
            return Err(self.perr("expected digit or '-'".to_string()));
        } else {
            sign = 1;
        }
        let mut lit: i64 = (*ch - '0' as i32) as i64;
        loop {
            *ch = self.get();
            if !ch_as_char(*ch).is_ascii_digit() {
                break;
            }
            let digit = (*ch - '0' as i32) as i64;
            if (i32::MAX as i64) / 10 < lit || (i32::MAX as i64) - digit < 10 * lit {
                return Err(self.perr("literal too large".to_string()));
            }
            lit = 10 * lit + digit;
        }
        if *ch == '\r' as i32 {
            *ch = self.get();
        }
        if *ch != 'c' as i32
            && *ch != ' ' as i32
            && *ch != '\t' as i32
            && *ch != '\n' as i32
            && *ch != -1
        {
            return Err(self.perr(format!(
                "expected white space after '{}'",
                sign * lit
            )));
        }
        if lit > *vars as i64 {
            if strict != FORCED {
                return Err(self.perr(format!(
                    "literal {} exceeds maximum variable {}",
                    sign * lit,
                    vars
                )));
            } else {
                *vars = lit as i32;
            }
        }
        Ok((sign * lit) as i32)
    }
}

/*------------------------------------------------------------------------*/
// DIMACS / INCCNF parsing (legacy/src/parse.cpp
// `Parser::parse_dimacs_non_profiled`), adding clauses to the
// solver through its public API.

struct DimacsOutcome {
    vars: i32,
    incremental: bool,
    cube_literals: Vec<i32>,
    /// Original clauses; only collected when asked for (for
    /// the `-r` solution check in `App`).
    clauses: Vec<Vec<i32>>,
}

struct DimacsParser<'a> {
    solver: &'a mut Solver,
    input: Input,
    collect: bool,
    clauses: Vec<Vec<i32>>,
    current: Vec<i32>,
}

impl<'a> DimacsParser<'a> {
    fn parse(&mut self, strict_in: i32) -> Result<DimacsOutcome, String> {
        let start = crate::resources::absolute_process_time();
        let mut strict = strict_in;
        let mut found_inccnf_header = false;
        let mut vars: i32 = 0;
        let mut declared: i32 = 0;
        let mut clauses_declared: u64 = 0;
        let mut ch: i32;

        // Comments before the header, with embedded options.
        loop {
            ch = self.input.get();
            if strict != STRICT
                && (ch == ' ' as i32
                    || ch == '\n' as i32
                    || ch == '\t' as i32
                    || ch == '\r' as i32)
            {
                continue;
            }
            if ch != 'c' as i32 {
                break;
            }
            let mut buf: Vec<u8> = Vec::new();
            loop {
                ch = self.input.get();
                if ch == '\n' as i32 {
                    break;
                }
                if ch == -1 {
                    return Err(self
                        .input
                        .perr("unexpected end-of-file in header comment".to_string()));
                } else if ch != '\r' as i32 {
                    buf.push(ch as u8);
                }
            }
            let text = String::from_utf8_lossy(&buf).into_owned();
            if let Some(pos) = text.find('-') {
                // Embedded options still have reporting priority
                // of the C++ code: silently apply if valid.
                let _ = self.solver.set_long_option(&text[pos..]);
            }
        }

        if ch != 'p' as i32 {
            return Err(self.input.perr("expected 'c' or 'p'".to_string()));
        }
        ch = self.input.get();
        if strict == STRICT {
            if ch != ' ' as i32 {
                return Err(self.input.perr("expected space after 'p'".to_string()));
            }
            ch = self.input.get();
        } else if ch != ' ' as i32 && ch != '\t' as i32 {
            return Err(self
                .input
                .perr("expected white space after 'p'".to_string()));
        } else {
            loop {
                ch = self.input.get();
                if ch != ' ' as i32 && ch != '\t' as i32 {
                    break;
                }
            }
        }

        if ch == 'c' as i32 {
            if strict == STRICT {
                self.input.parse_string("nf ", 'c')?;
                ch = self.input.get();
                if !ch_as_char(ch).is_ascii_digit() {
                    return Err(self
                        .input
                        .perr("expected digit after 'p cnf '".to_string()));
                }
                vars = self.input.parse_positive_int(&mut ch, "<max-var>")?;
                if ch != ' ' as i32 {
                    return Err(self
                        .input
                        .perr(format!("expected ' ' after 'p cnf {}'", vars)));
                }
                ch = self.input.get();
                if !ch_as_char(ch).is_ascii_digit() {
                    return Err(self
                        .input
                        .perr(format!("expected digit after 'p cnf {} '", vars)));
                }
                clauses_declared =
                    self.input.parse_positive_u64(&mut ch, "<num-clauses>")?;
                if ch != '\n' as i32 {
                    return Err(self.input.perr(format!(
                        "expected new-line after 'p cnf {} {}'",
                        vars, clauses_declared
                    )));
                }
            } else {
                if self.input.get() != 'n' as i32 {
                    return Err(self
                        .input
                        .perr("expected 'n' after 'p c'".to_string()));
                }
                if self.input.get() != 'f' as i32 {
                    return Err(self
                        .input
                        .perr("expected 'f' after 'p cn'".to_string()));
                }
                ch = self.input.get();
                if !ch_as_char(ch).is_whitespace() {
                    return Err(self
                        .input
                        .perr("expected space after 'p cnf'".to_string()));
                }
                loop {
                    ch = self.input.get();
                    if !ch_as_char(ch).is_whitespace() {
                        break;
                    }
                }
                if !ch_as_char(ch).is_ascii_digit() {
                    return Err(self
                        .input
                        .perr("expected digit after 'p cnf '".to_string()));
                }
                vars = self.input.parse_positive_int(&mut ch, "<max-var>")?;
                if !ch_as_char(ch).is_whitespace() {
                    return Err(self
                        .input
                        .perr(format!("expected space after 'p cnf {}'", vars)));
                }
                loop {
                    ch = self.input.get();
                    if !ch_as_char(ch).is_whitespace() {
                        break;
                    }
                }
                if !ch_as_char(ch).is_ascii_digit() {
                    return Err(self
                        .input
                        .perr(format!("expected digit after 'p cnf {} '", vars)));
                }
                clauses_declared =
                    self.input.parse_positive_u64(&mut ch, "<num-clauses>")?;
                while ch != '\n' as i32 {
                    if ch != '\r' as i32 && !ch_as_char(ch).is_whitespace() {
                        return Err(self.input.perr(format!(
                            "expected new-line after 'p cnf {} {}'",
                            vars, clauses_declared
                        )));
                    }
                    ch = self.input.get();
                }
            }

            solver_message(
                self.solver,
                &format!(
                    "found {}'p cnf {} {}'{} header",
                    code_green(),
                    vars,
                    clauses_declared,
                    code_normal()
                ),
            );

            // `internal->reserve_ids (clauses)` in C++.
            self.solver.transition_to_steady_state();
            if vars != 0 {
                self.solver.resize(vars);
                declared = vars;
            }
            self.solver.reserve_ids(
                clauses_declared.min(i64::MAX as u64) as i64
            );
        } else if ch == 'i' as i32 {
            found_inccnf_header = true;
            self.input.parse_string("nccnf", 'i')?;
            ch = self.input.get();
            if strict == STRICT {
                if ch != '\n' as i32 {
                    return Err(self
                        .input
                        .perr("expected new-line after 'p inccnf'".to_string()));
                }
            } else {
                while ch != '\n' as i32 {
                    if ch != '\r' as i32 && !ch_as_char(ch).is_whitespace() {
                        return Err(self
                            .input
                            .perr("expected new-line after 'p inccnf'".to_string()));
                    }
                    ch = self.input.get();
                }
            }
            solver_message(
                self.solver,
                &format!(
                    "found {}'p inccnf'{} header",
                    code_green(),
                    code_normal()
                ),
            );
            // INCCNF is not compatible with factor (parse.cpp).
            let _ = self.solver.set("factor", 0);
            strict = FORCED;
        } else {
            return Err(self
                .input
                .perr("expected 'c' or 'i' after 'p '".to_string()));
        }

        // Body of the DIMACS part.
        let mut lit: i32 = 0;
        let mut parsed: u64 = 0;
        loop {
            ch = self.input.get();
            if ch == -1 {
                break;
            }
            if ch == ' ' as i32
                || ch == '\n' as i32
                || ch == '\t' as i32
                || ch == '\r' as i32
            {
                continue;
            }
            if ch == 'c' as i32 {
                loop {
                    ch = self.input.get();
                    if ch == '\n' as i32 || ch == -1 {
                        break;
                    }
                }
                if ch == -1 {
                    break;
                }
                continue;
            }
            if terminated_asynchronously(self.solver) {
                return Err("parsing interrupted by signal".to_string());
            }
            if ch == 'a' as i32 && found_inccnf_header {
                break;
            }
            lit = self.input.parse_lit(&mut ch, &mut vars, strict)?;
            if ch == 'c' as i32 {
                loop {
                    ch = self.input.get();
                    if ch == '\n' as i32 {
                        break;
                    }
                    if ch == -1 {
                        return Err(self
                            .input
                            .perr("unexpected end-of-file in comment".to_string()));
                    }
                }
            }
            if vars > declared {
                debug_assert_eq!(strict, FORCED);
                let more_vars = vars - declared;
                let _start = self.solver.declare_more_variables(more_vars);
                declared = vars;
            }
            self.solver.add(lit);
            if self.collect {
                if lit != 0 {
                    self.current.push(lit);
                } else {
                    self.clauses.push(std::mem::take(&mut self.current));
                }
            }
            if !found_inccnf_header && lit == 0 {
                // `parsed++ >= clauses` in C++.
                let too_many = parsed >= clauses_declared;
                parsed += 1;
                if too_many && strict != FORCED {
                    return Err(self.input.perr("too many clauses".to_string()));
                }
            }
        }

        if lit != 0 {
            return Err(self
                .input
                .perr("last clause without terminating '0'".to_string()));
        }
        if !found_inccnf_header && parsed < clauses_declared && strict != FORCED {
            return Err(self.input.perr("clause missing".to_string()));
        }
        {
            let elapsed = crate::resources::absolute_process_time() - start;
            let what = if self.solver.get("realtime") != 0 {
                "real"
            } else {
                "process"
            };
            solver_message(
                self.solver,
                &format!("parsed {} clauses in {:.2} seconds {} time", parsed, elapsed, what),
            );
        }

        // Cubes of an INCCNF file.
        let mut incremental = false;
        let mut cube_literals: Vec<i32> = Vec::new();
        if ch == 'a' as i32 {
            debug_assert!(found_inccnf_header);
            incremental = true;
            let cubes_start = crate::resources::absolute_process_time();
            let mut num_cubes: usize = 0;
            'cubes: loop {
                ch = self.input.get();
                if ch == ' ' as i32
                    || ch == '\n' as i32
                    || ch == '\t' as i32
                    || ch == '\r' as i32
                {
                    continue;
                }
                if ch == 'c' as i32 {
                    loop {
                        ch = self.input.get();
                        if ch == '\n' as i32 || ch == -1 {
                            break;
                        }
                    }
                    if ch == -1 {
                        break 'cubes;
                    }
                    continue;
                }
                if terminated_asynchronously(self.solver) {
                    return Err("parsing interrupted by signal".to_string());
                }
                match self.input.parse_lit(&mut ch, &mut vars, strict) {
                    Ok(v) => lit = v,
                    Err(e) if e == "unexpected 'a' in CNF" => {
                        return Err(self.input.perr("two 'a' in a row".to_string()));
                    }
                    Err(e) => return Err(e),
                }
                if ch == 'c' as i32 {
                    loop {
                        ch = self.input.get();
                        if ch == '\n' as i32 {
                            break;
                        }
                        if ch == -1 {
                            return Err(self
                                .input
                                .perr("unexpected end-of-file in comment".to_string()));
                        }
                    }
                }
                cube_literals.push(lit);
                if lit == 0 {
                    num_cubes += 1;
                    loop {
                        ch = self.input.get();
                        if ch == ' ' as i32
                            || ch == '\n' as i32
                            || ch == '\t' as i32
                            || ch == '\r' as i32
                        {
                            continue;
                        }
                        if ch == 'c' as i32 {
                            loop {
                                ch = self.input.get();
                                if ch == '\n' as i32 || ch == -1 {
                                    break;
                                }
                            }
                            if ch == -1 {
                                break;
                            }
                            continue;
                        }
                        if ch == -1 {
                            break;
                        }
                        if ch != 'a' as i32 {
                            return Err(self.input.perr(
                                "expected 'a' or end-of-file after zero".to_string(),
                            ));
                        }
                        lit = i32::MIN;
                        break;
                    }
                    if ch == -1 {
                        break 'cubes;
                    }
                }
            }
            if lit != 0 {
                return Err(self
                    .input
                    .perr("last cube without terminating '0'".to_string()));
            }
            let elapsed = crate::resources::absolute_process_time() - cubes_start;
            let what = if self.solver.get("realtime") != 0 {
                "real"
            } else {
                "process"
            };
            solver_message(
                self.solver,
                &format!("parsed {} cubes in {:.2} seconds {} time", num_cubes, elapsed, what),
            );
        }

        Ok(DimacsOutcome {
            vars,
            incremental,
            cube_literals,
            clauses: std::mem::take(&mut self.clauses),
        })
    }
}

fn parse_dimacs(
    solver: &mut Solver,
    data: Vec<u8>,
    name: &str,
    strict: i32,
    collect_clauses: bool,
) -> Result<DimacsOutcome, String> {
    let mut parser = DimacsParser {
        solver,
        input: Input::new(data, name),
        collect: collect_clauses,
        clauses: Vec::new(),
        current: Vec::new(),
    };
    parser.parse(strict)
}

/*------------------------------------------------------------------------*/
// Solution file parsing (legacy/src/parse.cpp
// `Parser::parse_solution_non_profiled`) plus the
// `External::check_assignment` check from
// `Solver::read_solution`, over the clauses kept by `App`.

fn parse_and_check_solution(
    solver: &mut Solver,
    data: Vec<u8>,
    name: &str,
    max_var: i32,
    clauses: &[Vec<i32>],
) -> Result<Vec<i8>, String> {
    let mut input = Input::new(data, name);
    let mut solution: Vec<i8> = vec![0; max_var as usize + 1];
    let mut vars = max_var;
    let mut ch: i32;

    loop {
        if terminated_asynchronously(solver) {
            return Err("parsing solution interrupted by signal".to_string());
        }
        ch = input.get();
        if ch == -1 {
            return Err(input.perr("missing 's' line".to_string()));
        } else if ch == 'c' as i32 {
            loop {
                ch = input.get();
                if ch == '\n' as i32 {
                    break;
                }
                if ch == -1 {
                    return Err(input
                        .perr("unexpected end-of-file in comment".to_string()));
                }
            }
        } else if ch == 's' as i32 {
            break;
        } else {
            return Err(input.perr("expected 'c' or 's'".to_string()));
        }
    }
    input.parse_string(" SATISFIABLE", 's')?;
    ch = input.get();
    if ch == '\r' as i32 {
        ch = input.get();
    }
    if ch != '\n' as i32 {
        return Err(input
            .perr("expected new-line after 's SATISFIABLE'".to_string()));
    }
    let mut count: i32 = 0;
    'lines: loop {
        ch = input.get();
        if ch != 'v' as i32 {
            return Err(input.perr("expected 'v' at start-of-line".to_string()));
        }
        if input.get() != ' ' as i32 {
            return Err(input.perr(format!(
                "expected ' ' after 'v', got '{}' instead",
                ch_as_char(ch)
            )));
        }
        let mut lit: i32;
        ch = input.get();
        loop {
            if ch == ' ' as i32 || ch == '\t' as i32 {
                ch = input.get();
                continue;
            }
            // parse.cpp passes strict==false (FORCED) here, so
            // `vars` may grow; grow the solution table with it
            // instead of overflowing it as in C++.
            lit = input.parse_lit(&mut ch, &mut vars, FORCED)?;
            if (lit.unsigned_abs() as usize) >= solution.len() {
                solution.resize(lit.unsigned_abs() as usize + 1, 0);
            }
            if ch == 'c' as i32 {
                return Err(input.perr("unexpected comment".to_string()));
            }
            if lit == 0 {
                break;
            }
            let idx = lit.unsigned_abs() as usize;
            if solution[idx] != 0 {
                return Err(input.perr(format!("variable {} occurs twice", lit.abs())));
            }
            solution[idx] = if lit > 0 { 1 } else { -1 };
            count += 1;
            if ch == '\r' as i32 {
                ch = input.get();
            }
            if ch == '\n' as i32 {
                break;
            }
            if ch == -1 {
                return Err(input.perr("expected 'v' at start-of-line".to_string()));
            }
        }
        if lit == 0 {
            break 'lines;
        }
    }
    solver_message(
        solver,
        &format!(
            "parsed {} values {:.2}%",
            count,
            percent(count as f64, max_var as f64)
        ),
    );

    // External::check_assignment (external.cpp): every
    // variable assigned, and every original clause satisfied.
    // In C++ a failure is a FATAL abort; here it is a parse
    // error reported by the caller.
    for idx in 1..=max_var {
        if solution[idx as usize] == 0 {
            return Err(format!("unassigned variable: {}", idx));
        }
    }
    for clause in clauses {
        let satisfied = clause.iter().any(|&lit| {
            let idx = lit.unsigned_abs() as usize;
            idx < solution.len()
                && solution[idx] == if lit > 0 { 1 } else { -1 }
        });
        if !satisfied {
            let mut text = String::from("unsatisfied clause:\n");
            for lit in clause {
                text.push_str(&format!("{} ", lit));
            }
            text.push('0');
            return Err(text);
        }
    }
    Ok(solution)
}

/*------------------------------------------------------------------------*/
// `Solver::write_dimacs` / `Solver::write_extension`
// (legacy/src/solver.cpp), reimplemented over the merged
// internal layer.  The clause-collection logic mirrors the
// private helper in src/solver.rs used by `Solver::copy`.

fn elit_internal(internal: &crate::internal::Internal, elit: i32) -> i32 {
    let idx = elit.unsigned_abs() as usize;
    if idx == 0 || idx >= internal.e2i.len() {
        0
    } else {
        internal.e2i[idx]
    }
}

fn elit_frozen(internal: &crate::internal::Internal, elit: i32) -> bool {
    if elit == 0 || elit.unsigned_abs() as i32 > internal.ext_max_var {
        return false;
    }
    let ilit = elit_internal(internal, elit);
    ilit != 0 && internal.frozen(ilit)
}

fn elit_fixed(internal: &crate::internal::Internal, elit: i32) -> i32 {
    if elit == 0 || elit.unsigned_abs() as i32 > internal.ext_max_var {
        return 0;
    }
    let iunsigned = elit_internal(internal, elit);
    if iunsigned == 0 {
        return 0;
    }
    let ilit = if elit < 0 { -iunsigned } else { iunsigned };
    internal.fixed(ilit)
}

fn collect_irredundant_clauses(solver: &mut Solver) -> Vec<Vec<i32>> {
    let ptr = solver.internal;
    let internal: &mut crate::internal::Internal = unsafe { &mut *ptr };
    // C++ `Internal::restore_clauses` is a no-op when nothing
    // is tainted and `restoreall` is off; the Rust port asserts
    // that precondition instead, so guard the call here.
    if internal.opts.restoreall != 0 || !internal.tainted.is_empty() {
        let _ = internal.restore_clauses();
    }
    let mut result: Vec<Vec<i32>> = Vec::new();
    if internal.unsat {
        result.push(Vec::new());
        return result;
    }
    let ext_max_var = internal.ext_max_var;
    for idx in 1..=ext_max_var {
        if !elit_frozen(internal, idx) {
            continue;
        }
        let tmp = elit_fixed(internal, idx);
        if tmp == 0 {
            continue;
        }
        result.push(vec![if tmp < 0 { -idx } else { idx }]);
    }
    let clause_ptrs: Vec<*mut crate::clause::Clause> = internal.clauses.clone();
    for c in clause_ptrs {
        if c.is_null() {
            continue;
        }
        let clause = unsafe { &*c };
        if clause.garbage() || clause.redundant() {
            continue;
        }
        let mut satisfied = false;
        let mut eclause: Vec<i32> = Vec::new();
        for &ilit in clause.lits() {
            let tmp = internal.fixed(ilit);
            if tmp > 0 {
                satisfied = true;
                break;
            }
            if tmp < 0 {
                continue;
            }
            let idx = ilit.unsigned_abs() as usize;
            if idx < internal.i2e.len() && internal.i2e[idx] != 0 {
                eclause.push(internal.externalize(ilit));
            }
        }
        if !satisfied {
            result.push(eclause);
        }
    }
    result
}

fn write_dimacs_file(solver: &mut Solver, path: &str, min_max_var: i32) -> Result<(), String> {
    let start = crate::resources::absolute_process_time();
    let clauses = collect_irredundant_clauses(solver);
    let mut counter_vars: i32 = 0;
    for clause in &clauses {
        for &lit in clause {
            counter_vars = counter_vars.max(lit.abs());
        }
    }
    let num_clauses = clauses.len() as i64;
    let actual_max_vars = min_max_var.max(counter_vars);
    solver_message(
        solver,
        &format!(
            "writing {}'p cnf {} {}'{} header",
            code_green(),
            actual_max_vars,
            num_clauses,
            code_normal()
        ),
    );
    let mut text = format!("p cnf {} {}\n", actual_max_vars, num_clauses);
    for clause in &clauses {
        for &lit in clause {
            text.push_str(&format!("{} ", lit));
        }
        text.push_str("0\n");
    }
    std::fs::write(path, text)
        .map_err(|_| format!("failed to open DIMACS file '{}' for writing", path))?;
    let elapsed = crate::resources::absolute_process_time() - start;
    let what = if solver.get("realtime") != 0 {
        "real"
    } else {
        "process"
    };
    solver_message(
        solver,
        &format!(
            "wrote {} clauses in {:.2} seconds {} time",
            num_clauses, elapsed, what
        ),
    );
    Ok(())
}

struct ExtensionCollector {
    text: String,
    wishes: usize,
}

impl ExtensionCollector {
    fn write_entry(&mut self, clause: &[i32], witness: &[i32]) -> bool {
        for &lit in clause {
            self.text.push_str(&format!("{} ", lit));
        }
        self.text.push_str("0 ");
        for &lit in witness {
            self.text.push_str(&format!("{} ", lit));
        }
        self.text.push_str("0\n");
        self.wishes += 1;
        true
    }
}

impl WitnessIterator for ExtensionCollector {
    fn witness(&mut self, clause: &[i32], witness: &[i32], _id: i64) -> bool {
        self.write_entry(clause, witness)
    }
}

fn write_extension_file(solver: &mut Solver, path: &str) -> Result<(), String> {
    let start = crate::resources::absolute_process_time();
    let mut collector = ExtensionCollector {
        text: String::new(),
        wishes: 0,
    };
    // Non-frozen root units are traversed first (as in
    // `External::traverse_all_non_frozen_units_as_witnesses`).
    {
        let ptr = solver.internal;
        let internal: &crate::internal::Internal = unsafe { &*ptr };
        if !internal.unsat {
            for idx in 1..=internal.ext_max_var {
                if elit_frozen(internal, idx) {
                    continue;
                }
                let tmp = elit_fixed(internal, idx);
                if tmp == 0 {
                    continue;
                }
                let unit = if tmp < 0 { -idx } else { idx };
                collector.write_entry(&[unit], &[unit]);
            }
        }
    }
    let ptr = solver.internal;
    let internal: &mut crate::internal::Internal = unsafe { &mut *ptr };
    let _ = internal.traverse_witnesses_backward(&mut collector);
    std::fs::write(path, &collector.text).map_err(|_| {
        format!("failed to open extension file '{}' for writing", path)
    })?;
    let elapsed = crate::resources::absolute_process_time() - start;
    let what = if solver.get("realtime") != 0 {
        "real"
    } else {
        "process"
    };
    solver_message(
        solver,
        &format!(
            "wrote {} witnesses in {:.2} seconds {} time",
            collector.wishes, elapsed, what
        ),
    );
    Ok(())
}

/*------------------------------------------------------------------------*/
// Usage / build printing (legacy/src/cadical.cpp `print_usage`
// and legacy/src/solver.cpp `Solver::build`).

fn print_build(prefix: &str) {
    let mut text = format!("{}Version {}", prefix, Solver::version());
    let identifier = crate::version::identifier();
    if identifier != "0" && !identifier.is_empty() {
        text.push_str(&format!(" {}", identifier));
    }
    text.push('\n');
    let compiler = crate::version::compiler();
    if !compiler.is_empty() && compiler != "0" {
        text.push_str(&format!("{}{}", prefix, compiler));
        let flags = crate::version::flags();
        if !flags.is_empty() && flags != "0" {
            text.push_str(&format!(" {}", flags));
        }
        text.push('\n');
    }
    let date = crate::version::date();
    if !date.is_empty() && date != "0" {
        text.push_str(&format!("{}{}\n", prefix, date));
    }
    out_write(&text);
}

fn print_usage_options() {
    // Mirrors `Options::usage` in legacy/src/options.cpp over
    // the Rust option table (the Rust `Options::usage` is a stub).
    let mut text = String::new();
    for o in crate::options::TABLE.iter() {
        if o.lo == 0 && o.hi == 1 {
            let def = if o.def != 0 { "true" } else { "false" };
            text.push_str(&format!(
                "  {:<28} {} [{}]\n",
                format!("--{}=bool", o.name),
                o.description,
                def
            ));
        } else {
            text.push_str(&format!(
                "  {:<28} {} [{}]\n",
                format!("--{}={}..{}", o.name, o.lo, o.hi),
                o.description,
                o.def
            ));
        }
    }
    out_write(&text);
}

fn print_usage(all: bool) {
    out_write(
        "usage: cadical [ <option> ... ] [ <input> [ <proof> ] ]\n\nwhere '<option>' is one of the following common options:\n\n",
    );
    if !all {
        out_write(
            "  -h             print this short list of common options\n  --help         print complete list of all options\n  --version      print version\n\n  -n             do not print witness\n  -v             increase verbosity\n  -q             be quiet\n\n  -t <sec>       set wall clock time limit\n",
        );
    } else {
        out_write(
            "  -h             print alternatively only a list of common options\n  --help         print this complete list of all options\n  --version      print version\n\n  -n             do not print witness (same as '--no-witness')\n  -v             increase verbosity (see also '--verbose' below)\n  -q             be quiet (same as '--quiet')\n  -t <sec>       set wall clock time limit\n\nOr '<option>' is one of the less common options\n\n  -L<rounds>     run local search initially (default '0' rounds)\n  -O<level>      increase limits by '2^<level>' or '10^<level>'\n  -P<rounds>     initial preprocessing (default '0' rounds)\n\nNote there is no separating space for the options above while the\nfollowing options require a space after the option name:\n\n  -c <limit>     limit the number of conflicts (default unlimited)\n  -d <limit>     limit the number of decisions (default unlimited)\n\n  -o <output>    write simplified CNF in DIMACS format to file\n  -e <extend>    write reconstruction/extension stack to file\n\n  --force | -f   parsing broken DIMACS header and writing proofs\n  --strict       strict parsing (no white space in header)\n\n  -r <sol>       read solution in competition output format\n                 to check consistency of learned clauses\n                 during testing and debugging\n\n  -w <sol>       write result including a potential witness\n                 solution in competition format to the given file\n\n  --colors       force colored output\n  --no-colors    disable colored output to terminal\n  --no-witness   do not print witness (see also '-n' above)\n\n  --build        print build configuration\n  --copyright    print copyright information",
        );
        out_write(
            "\n\nThere are pre-defined configurations of advanced internal options:\n\n",
        );
        Solver::configurations();
        out_write("\nOr '<option>' is one of the following advanced internal options:\n\n");
        print_usage_options();
        out_write(
            "\nThe internal options have their default value printed in brackets\nafter their description.  They can also be used in the form\n'--<name>' which is equivalent to '--<name>=1' and in the form\n'--no-<name>' which is equivalent to '--<name>=0'.  One can also\nuse 'true' instead of '1', 'false' instead of '0', as well as\nnumbers with positive exponent such as '1e3' instead of '1000'.\n\nAlternatively option values can also be specified in the header\nof the DIMACS file, e.g., 'c --elim=false', or through environment\nvariables, such as 'CADICAL_ELIM=false'.  The embedded options in\nthe DIMACS file have highest priority, followed by command line\noptions and then values specified through environment variables.\n",
        );
    }

    out_write(
        "\nThe input is read from '<input>' assumed to be in DIMACS format.\nIncremental 'p inccnf' files are supported too with cubes at the end.\nIf '<proof>' is given then a DRAT proof is written to that file.\n",
    );

    if all {
        out_write(
            "\nIf '<input>' is missing then the solver reads from '<stdin>',\nalso if '-' is used as input path name '<input>'.  Similarly,\n\nFor incremental files each cube is solved in turn. The solver\nstops at the first satisfied cube if there is one and uses that\none for the witness to print.  Conflict and decision limits are\napplied to each individual cube solving call while '-P', '-L' and\n'-t' remain global.  Only if all cubes were unsatisfiable the solver\nprints the standard unsatisfiable solution line ('s UNSATISFIABLE').\n\nBy default the proof is stored in the binary DRAT format unless\nthe option '--no-binary' is specified or the proof is written\nto '<stdout>' and '<stdout>' is connected to a terminal.\n\nThe input is assumed to be compressed if it is given explicitly\nand has a '.gz', '.bz2', '.xz' or '.7z' suffix.  The same applies\nto the output file.  In order to use compression and decompression\nthe corresponding utilities 'gzip', 'bzip', 'xz', and '7z' (depending\non the format) are required and need to be installed on the system.\nThe solver checks file type signatures though and falls back to\nnon-compressed file reading if the signature does not match.\n",
        );
    }
}

/*------------------------------------------------------------------------*/
// The application (legacy/src/cadical.cpp `class App`).

pub struct App {
    solver: Option<Solver>,
    time_limit: i32,
    force_strict_parsing: i32,
    force_writing: bool,
    max_var: i32,
    signal_value: i32,
    sections: usize,
}

impl Default for App {
    fn default() -> Self {
        Self::new()
    }
}

impl App {
    pub fn new() -> App {
        App {
            solver: None,
            time_limit: -1,
            force_strict_parsing: 1,
            force_writing: false,
            max_var: 0,
            signal_value: 0,
            sections: 0,
        }
    }

    /// `App::init`: delayed solver construction.  Also applies
    /// the standalone `report` default and the `CADICAL_*`
    /// environment options (see the header comment).
    fn init(&mut self) {
        self.time_limit = -1;
        self.force_strict_parsing = 1;
        self.force_writing = false;
        self.max_var = 0;
        self.signal_value = 0;
        self.sections = 0;

        unsafe {
            crate::terminal::TOUT = crate::terminal::Terminal::new(1);
            crate::terminal::TERR = crate::terminal::Terminal::new(2);
        }

        let mut solver = Solver::new();
        // Stand-alone default: `Options::reportdefault = 1`.
        let _ = solver.set("report", 1);
        // `CADICAL_<NAME>` environment variables, lowest
        // priority (command line and DIMACS header win).
        for o in crate::options::TABLE.iter() {
            let key = format!("CADICAL_{}", o.name.to_ascii_uppercase());
            if let Ok(val_str) = std::env::var(&key) {
                if let Some(mut val) = parse_int_str_cut(&val_str) {
                    if val < o.lo {
                        val = o.lo;
                    }
                    if val > o.hi {
                        val = o.hi;
                    }
                    let _ = solver.set(o.name, val);
                }
            }
        }
        self.solver = Some(solver);

        let handler: *mut dyn Handler = self;
        Signal::set(handler);
    }

    fn solver_mut(&mut self) -> &mut Solver {
        self.solver.as_mut().expect("solver not initialized")
    }

    fn get(&self, name: &str) -> i32 {
        match &self.solver {
            Some(s) => s.get(name),
            None => 0,
        }
    }

    fn set(&mut self, name: &str, val: i32) -> bool {
        self.solver_mut().set(name, val)
    }

    fn set_long(&mut self, arg: &str) -> bool {
        self.solver_mut().set_long_option(arg)
    }

    fn quiet(&self) -> bool {
        self.solver.is_some() && self.get("quiet") != 0
    }

    fn verbose(&self) -> bool {
        self.solver.is_some() && self.get("verbose") != 0 && self.get("quiet") == 0
    }

    /// `Solver::message` (plain-text, uncoloured).
    fn message(&self, text: &str) {
        if self.quiet() {
            return;
        }
        match &self.solver {
            Some(s) => solver_message(s, text),
            None => out_write(&format!("c {}\n", text)),
        }
    }

    fn message_empty(&self) {
        if self.quiet() {
            return;
        }
        match &self.solver {
            Some(s) => out_write(&format!("{}\n", solver_prefix(s))),
            None => out_write("c \n"),
        }
    }

    /// `Internal::section`, plain-text version.
    fn section(&mut self, title: &str) {
        if self.quiet() {
            return;
        }
        if self.sections > 0 {
            self.message_empty();
        }
        self.sections += 1;
        let prefix = match &self.solver {
            Some(s) => solver_prefix(s),
            None => "c ".to_string(),
        };
        let used = title.len() + prefix.len() + 9;
        let dashes = if used < 78 { 78 - used } else { 0 };
        out_write(&format!(
            "{}--- [ {} ] {}\n",
            prefix,
            title,
            "-".repeat(dashes)
        ));
        self.message_empty();
    }

    /// `Solver::verbose (level, ...)`.
    fn verbose_message(&self, level: i32, text: &str) {
        if self.solver.is_none() || self.quiet() || level > self.get("verbose") {
            return;
        }
        self.message(text);
    }

    /// `APPERR` in cadical.cpp.  C++ `exit (1)`s through
    /// `Solver::error`; here we print the same
    /// `cadical: error: ...` line and return 1 (see header).
    fn app_error(&mut self, text: String) -> i32 {
        // Flush/close an open proof trace on every error path
        // (upstream exits through 'Solver::error', whose
        // destructor closes the proof file).
        if let Some(solver) = &mut self.solver {
            if solver.proof_trace_open() {
                solver.close_proof_trace(false);
            }
        }
        Signal::reset();
        let _ = std::io::stdout().flush();
        let _ = writeln!(std::io::stderr(), "cadical: error: {}", text);
        let _ = std::io::stderr().flush();
        1
    }

    fn signal_message(&self, msg: &str, sig: i32) {
        self.message(&format!("{} signal {} ({})", msg, sig, Signal::name(sig)));
    }

    /// `App::print_witness`.  The Rust external mapping is a
    /// plain vector (no hash-table variant), so the vector
    /// branch of the C++ code is the one ported here.
    fn print_witness(&mut self, out: &mut dyn Write) {
        let solver = self.solver_mut();
        let model_all = solver.get("modelalllits") != 0;
        let ext_max_var = solver.vars();
        let ervars: Vec<bool> = {
            let ptr = solver.internal;
            unsafe { (*ptr).ervars.clone() }
        };
        let is_ervar = |elit: i32| -> bool {
            let idx = elit as usize;
            idx < ervars.len() && ervars[idx]
        };

        let mut c: usize = 0; // characters on the current 'v' line
        for elit in 1..=ext_max_var {
            if c == 0 {
                let _ = out.write_all(b"v");
                c = 1;
            }
            if model_all {
                if Signal::received() != 0 {
                    break;
                }
            } else {
                if is_ervar(elit) {
                    continue;
                }
                let _ = terminated_asynchronously(solver);
            }
            let tmp = if model_all && is_ervar(elit) {
                elit
            } else if solver.val(elit, true) < 0 {
                -elit
            } else {
                elit
            };
            let text = format!(" {}", tmp);
            if c + text.len() > 78 {
                let _ = out.write_all(b"\nv");
                c = 1;
            }
            let _ = out.write_all(text.as_bytes());
            c += text.len();
        }
        if c != 0 {
            let _ = out.write_all(b" 0\n");
        }
    }

    /// `App::main` (legacy/src/cadical.cpp).  `args` follows
    /// the C convention: `args[0]` is the program name.
    pub fn main(&mut self, args: Vec<String>) -> i32 {
        let argc = args.len();

        // Handle options which lead to immediate exit first.
        if argc == 2 {
            match args[1].as_str() {
                "-h" => {
                    print_usage(false);
                    return 0;
                }
                "--help" => {
                    print_usage(true);
                    return 0;
                }
                "--version" => {
                    out_write(&format!("{}\n", Solver::version()));
                    return 0;
                }
                "--build" => {
                    unsafe { crate::terminal::TOUT.disable() };
                    print_build("");
                    return 0;
                }
                "--copyright" => {
                    out_write(&format!("{}\n{}\n{}\n", COPYRIGHT, AUTHORS, AFFILIATIONS));
                    return 0;
                }
                _ => {}
            }
        }

        // Now initialize solver.
        self.init();

        // Set all argument option values to not used yet.
        let mut preprocessing_specified: Option<String> = None;
        let mut optimization_specified: Option<String> = None;
        let mut read_solution_path: Option<String> = None;
        let mut write_result_path: Option<String> = None;
        let mut dimacs_path: Option<String> = None;
        let mut proof_path: Option<String> = None;
        let mut proof_specified = false;
        let mut dimacs_specified = false;
        let mut optimize: i32 = 0;
        let mut preprocessing: i32 = 0;
        let mut localsearch: i32 = 0;
        let mut output_path: Option<String> = None;
        let mut extension_path: Option<String> = None;
        let mut conflict_limit: i32 = -1;
        let mut decision_limit: i32 = -1;
        let mut conflict_limit_specified: Option<String> = None;
        let mut decision_limit_specified: Option<String> = None;
        let mut localsearch_specified: Option<String> = None;
        let mut time_limit_specified: Option<String> = None;
        let mut witness = true;
        let mut less = false;
        let mut status = true;

        let mut i: usize = 1;
        while i < argc {
            let arg = args[i].clone();
            if arg == "-h" || arg == "--help" || arg == "--build"
                || arg == "--version" || arg == "--copyright"
            {
                // In C++ all of these return here; the
                // `APPERR ("can only use ...")` below them is
                // unreachable, so it is not ported.
                match arg.as_str() {
                    "-h" => {
                        print_usage(false);
                        return 0;
                    }
                    "--help" => {
                        print_usage(true);
                        return 0;
                    }
                    "--version" => {
                        out_write(&format!("{}\n", Solver::version()));
                        return 0;
                    }
                    "--build" => {
                        unsafe { crate::terminal::TOUT.disable() };
                        print_build("");
                        return 0;
                    }
                    _ => {
                        out_write(&format!(
                            "{}\n{}\n{}\n",
                            COPYRIGHT, AUTHORS, AFFILIATIONS
                        ));
                        return 0;
                    }
                }
            } else if arg == "-" {
                if proof_specified {
                    return self.app_error("too many arguments".to_string());
                } else if !dimacs_specified {
                    dimacs_specified = true;
                } else {
                    proof_specified = true;
                }
            } else if arg == "-r" {
                i += 1;
                if i >= argc {
                    return self.app_error("argument to '-r' missing".to_string());
                } else if read_solution_path.is_some() {
                    return self.app_error(format!(
                        "multiple read solution file options '-r {}' and '-r {}'",
                        read_solution_path.as_ref().unwrap(),
                        args[i]
                    ));
                } else {
                    read_solution_path = Some(args[i].clone());
                }
            } else if arg == "-w" {
                i += 1;
                if i >= argc {
                    return self.app_error("argument to '-w' missing".to_string());
                } else if write_result_path.is_some() {
                    return self.app_error(format!(
                        "multiple solution file options '-w {}' and '-w {}'",
                        write_result_path.as_ref().unwrap(),
                        args[i]
                    ));
                } else {
                    write_result_path = Some(args[i].clone());
                }
            } else if arg == "-o" {
                i += 1;
                if i >= argc {
                    return self.app_error("argument to '-o' missing".to_string());
                } else if output_path.is_some() {
                    return self.app_error(format!(
                        "multiple output file options '-o {}' and '-o {}'",
                        output_path.as_ref().unwrap(),
                        args[i]
                    ));
                } else if !self.force_writing
                    && most_likely_existing_cnf_file(&args[i])
                {
                    return self.app_error(format!(
                        "output file '{}' most likely existing CNF (use '-f')",
                        args[i]
                    ));
                } else if !path_writable(&args[i]) {
                    return self.app_error(format!(
                        "output file '{}' not writable",
                        args[i]
                    ));
                } else {
                    output_path = Some(args[i].clone());
                }
            } else if arg == "-e" {
                i += 1;
                if i >= argc {
                    return self.app_error("argument to '-e' missing".to_string());
                } else if extension_path.is_some() {
                    return self.app_error(format!(
                        "multiple extension file options '-e {}' and '-e {}'",
                        extension_path.as_ref().unwrap(),
                        args[i]
                    ));
                } else if !self.force_writing
                    && most_likely_existing_cnf_file(&args[i])
                {
                    return self.app_error(format!(
                        "extension file '{}' most likely existing CNF (use '-f')",
                        args[i]
                    ));
                } else if !path_writable(&args[i]) {
                    return self.app_error(format!(
                        "extension file '{}' not writable",
                        args[i]
                    ));
                } else {
                    extension_path = Some(args[i].clone());
                }
            } else if is_color_option(&arg) {
                unsafe {
                    crate::terminal::TOUT.force_colors();
                    crate::terminal::TERR.force_colors();
                }
            } else if is_no_color_option(&arg) {
                unsafe {
                    crate::terminal::TOUT.force_no_colors();
                    crate::terminal::TERR.force_no_colors();
                }
            } else if arg == "--witness" || arg == "--witness=true" || arg == "--witness=1" {
                witness = true;
            } else if arg == "-n"
                || arg == "--no-witness"
                || arg == "--witness=false"
                || arg == "--witness=0"
            {
                witness = false;
            } else if arg == "--status" || arg == "--status=true" || arg == "--status=1" {
                status = true;
            } else if arg == "-n"
                || arg == "--no-status"
                || arg == "--status=false"
                || arg == "--status=0"
            {
                // NOTE: the `-n` alternative here is dead in
                // C++ too (the witness branch above matches
                // first); preserved for faithfulness.
                status = false;
            } else if arg == "--less" {
                if less {
                    return self.app_error("multiple '--less' options".to_string());
                } else if unsafe { isatty(1) } == 0 {
                    return self.app_error(
                        "'--less' without '<stdout>' connected to terminal".to_string(),
                    );
                } else {
                    less = true;
                }
            } else if arg == "-c" {
                i += 1;
                if i >= argc {
                    return self.app_error("argument to '-c' missing".to_string());
                } else if conflict_limit_specified.is_some() {
                    return self.app_error(format!(
                        "multiple conflict limits '-c {}' and '-c {}'",
                        conflict_limit_specified.as_ref().unwrap(),
                        args[i]
                    ));
                }
                match parse_int_str_cut(&args[i]) {
                    None => {
                        return self
                            .app_error(format!("invalid argument in '-c {}'", args[i]));
                    }
                    Some(v) => conflict_limit = v,
                }
                if conflict_limit < 0 {
                    return self.app_error("invalid conflict limit".to_string());
                }
                conflict_limit_specified = Some(args[i].clone());
            } else if arg == "-d" {
                i += 1;
                if i >= argc {
                    return self.app_error("argument to '-d' missing".to_string());
                } else if decision_limit_specified.is_some() {
                    return self.app_error(format!(
                        "multiple decision limits '-d {}' and '-d {}'",
                        decision_limit_specified.as_ref().unwrap(),
                        args[i]
                    ));
                }
                match parse_int_str_cut(&args[i]) {
                    None => {
                        return self
                            .app_error(format!("invalid argument in '-d {}'", args[i]));
                    }
                    Some(v) => decision_limit = v,
                }
                if decision_limit < 0 {
                    return self.app_error("invalid decision limit".to_string());
                }
                decision_limit_specified = Some(args[i].clone());
            } else if arg == "-t" {
                i += 1;
                if i >= argc {
                    return self.app_error("argument to '-t' missing".to_string());
                } else if time_limit_specified.is_some() {
                    return self.app_error(format!(
                        "multiple time limit '-t {}' and '-t {}'",
                        time_limit_specified.as_ref().unwrap(),
                        args[i]
                    ));
                }
                match parse_int_str_cut(&args[i]) {
                    None => {
                        // Upstream prints '-d' here too; kept.
                        return self
                            .app_error(format!("invalid argument in '-d {}'", args[i]));
                    }
                    Some(v) => self.time_limit = v,
                }
                if self.time_limit < 0 {
                    return self.app_error("invalid time limit".to_string());
                }
                time_limit_specified = Some(args[i].clone());
            } else if arg == "-q" {
                self.set_long("--quiet");
            } else if arg == "-v" {
                let v = self.get("verbose") + 1;
                self.set("verbose", v);
            } else if arg == "-f"
                || arg == "--force"
                || arg == "--force=1"
                || arg == "--force=true"
            {
                self.force_strict_parsing = 0;
                self.force_writing = true;
                self.set("factorcheck", 0);
            } else if arg == "--strict" || arg == "--strict=1" || arg == "--strict=true" {
                self.force_strict_parsing = 2;
            } else if arg.starts_with("-O") {
                if optimization_specified.is_some() {
                    return self.app_error(format!(
                        "multiple optimization options '{}' and '{}'",
                        optimization_specified.as_ref().unwrap(),
                        arg
                    ));
                }
                optimization_specified = Some(arg.clone());
                match parse_int_str_cut(&arg[2..]) {
                    None => {
                        return self
                            .app_error(format!("invalid optimization option '{}'", arg));
                    }
                    Some(v) => optimize = v,
                }
                if optimize < -31 || optimize > 31 {
                    return self.app_error(format!(
                        "invalid argument in '{}' (expected '-31..31')",
                        arg
                    ));
                }
            } else if arg.starts_with("-P") {
                if preprocessing_specified.is_some() {
                    return self.app_error(format!(
                        "multiple preprocessing options '{}' and '{}'",
                        preprocessing_specified.as_ref().unwrap(),
                        arg
                    ));
                }
                preprocessing_specified = Some(arg.clone());
                match parse_int_str_cut(&arg[2..]) {
                    None => {
                        return self
                            .app_error(format!("invalid preprocessing option '{}'", arg));
                    }
                    Some(v) => preprocessing = v,
                }
                if preprocessing < 0 {
                    return self.app_error(format!(
                        "invalid argument in '{}' (expected non-negative number)",
                        arg
                    ));
                }
            } else if arg.starts_with("-L") {
                if localsearch_specified.is_some() {
                    return self.app_error(format!(
                        "multiple local search options '{}' and '{}'",
                        localsearch_specified.as_ref().unwrap(),
                        arg
                    ));
                }
                localsearch_specified = Some(arg.clone());
                match parse_int_str_cut(&arg[2..]) {
                    None => {
                        return self
                            .app_error(format!("invalid local search option '{}'", arg));
                    }
                    Some(v) => localsearch = v,
                }
                if localsearch < 0 {
                    return self.app_error(format!(
                        "invalid argument in '{}' (expected non-negative number)",
                        arg
                    ));
                }
            } else if arg.starts_with("--") && Solver::is_valid_configuration(&arg[2..]) {
                self.solver_mut().configure(&arg[2..]);
            } else if self.set_long(&arg) {
                /* nothing to be done */
            } else if arg.starts_with('-') {
                return self.app_error(format!("invalid option '{}'", arg));
            } else if proof_specified {
                return self.app_error("too many arguments".to_string());
            } else if dimacs_specified {
                proof_path = Some(arg.clone());
                proof_specified = true;
                if !self.force_writing
                    && most_likely_existing_cnf_file(&arg)
                {
                    return self.app_error(format!(
                        "DRAT proof file '{}' most likely existing CNF (use '-f')",
                        arg
                    ));
                } else if !path_writable(&arg) {
                    return self.app_error(format!(
                        "DRAT proof file '{}' not writable",
                        arg
                    ));
                }
            } else {
                dimacs_specified = true;
                dimacs_path = Some(arg.clone());
            }
            i += 1;
        }

        /*------------------------------------------------------------------*/

        if dimacs_specified {
            if let Some(p) = &dimacs_path {
                if !path_exists(p) {
                    return self.app_error(format!(
                        "DIMACS input file '{}' does not exist",
                        p
                    ));
                }
            }
        }
        if let Some(p) = &read_solution_path {
            if !path_exists(p) {
                return self.app_error(format!(
                    "solution file '{}' does not exist",
                    p
                ));
            }
        }
        if dimacs_specified && proof_specified {
            if let (Some(d), Some(pr)) = (&dimacs_path, &proof_path) {
                if d == pr && d != "-" {
                    return self.app_error(format!(
                        "DIMACS input file '{}' also specified as DRAT proof file",
                        d
                    ));
                }
            }
        }

        /*------------------------------------------------------------------*/
        // The '--less' option is not fully functional yet (see
        // the C++ comment); we still pipe through 'less -r'.

        let mut less_pipe: *mut std::ffi::c_void = std::ptr::null_mut();
        if less {
            debug_assert!(unsafe { isatty(1) } != 0);
            let cmd = std::ffi::CString::new("less -r").unwrap();
            let mode = std::ffi::CString::new("w").unwrap();
            let _ = std::io::stdout().flush();
            less_pipe = unsafe { popen(cmd.as_ptr() as *const u8, mode.as_ptr() as *const u8) };
            if less_pipe.is_null() {
                return self.app_error(
                    "could not execute and open pipe to 'less -r' command".to_string(),
                );
            }
            unsafe {
                dup2(fileno(less_pipe), 1);
            }
        }

        /*------------------------------------------------------------------*/

        if read_solution_path.is_some() && self.get("check") == 0 {
            self.set_long("--check");
        }
        if self.get("quiet") == 0 {
            self.section("banner");
            let magenta = code_bright_magenta();
            let normal = code_normal();
            self.message(&format!("{}CaDiCaL SAT Solver{}", magenta, normal));
            self.message(&format!("{}{}{}", magenta, COPYRIGHT, normal));
            self.message(&format!("{}{}{}", magenta, AUTHORS1, normal));
            self.message(&format!("{}{}{}", magenta, AUTHORS2, normal));
            self.message(&format!("{}{}{}", magenta, AFFILIATIONS, normal));
            self.message_empty();
            print_build("c ");
        }
        if preprocessing > 0
            || localsearch > 0
            || self.time_limit >= 0
            || conflict_limit >= 0
            || decision_limit >= 0
        {
            self.section("limit");
            if preprocessing > 0 {
                self.message(&format!(
                    "enabling {} initial rounds of preprocessing (due to '{}')",
                    preprocessing,
                    preprocessing_specified.as_ref().unwrap()
                ));
                self.solver_mut().limit("preprocessing", preprocessing);
            }
            if localsearch > 0 {
                self.message(&format!(
                    "enabling {} initial rounds of local search (due to '{}')",
                    localsearch,
                    localsearch_specified.as_ref().unwrap()
                ));
                self.solver_mut().limit("localsearch", localsearch);
            }
            if self.time_limit >= 0 {
                self.message(&format!(
                    "setting time limit to {} seconds real time (due to '-t {}')",
                    self.time_limit,
                    time_limit_specified.as_ref().unwrap()
                ));
                Signal::alarm(self.time_limit);
            }
            if conflict_limit >= 0 {
                self.message(&format!(
                    "setting conflict limit to {} conflicts (due to '{}')",
                    conflict_limit,
                    conflict_limit_specified.as_ref().unwrap()
                ));
                let succeeded = self.solver_mut().limit("conflicts", conflict_limit);
                debug_assert!(succeeded);
            }
            if decision_limit >= 0 {
                self.message(&format!(
                    "setting decision limit to {} decisions (due to '{}')",
                    decision_limit,
                    decision_limit_specified.as_ref().unwrap()
                ));
                let succeeded = self.solver_mut().limit("decisions", decision_limit);
                debug_assert!(succeeded);
            }
        }
        if self.verbose() || proof_specified {
            self.section("proof tracing");
        }
        if proof_specified {
            if let Some(p) = &proof_path {
                if !self.solver_mut().trace_proof(p) {
                    return self.app_error(format!(
                        "can not open and write proof trace to '{}'",
                        p
                    ));
                }
                self.message(&format!(
                    "writing {} proof trace to {}'{}'{}",
                    if self.get("binary") != 0 {
                        "binary"
                    } else {
                        "non-binary"
                    },
                    code_green(),
                    p,
                    code_normal()
                ));
            } else {
                // Proof on '<stdout>' ('-' as proof argument), as
                // in cadical.cpp: force non-binary on a terminal.
                let force_binary =
                    unsafe { isatty(1) } != 0 && self.get("binary") != 0;
                if force_binary {
                    self.set("binary", 0);
                }
                self.message(&format!(
                    "writing {} proof trace to {}'<stdout>'{}",
                    if self.get("binary") != 0 {
                        "binary"
                    } else {
                        "non-binary"
                    },
                    code_green(),
                    code_normal()
                ));
                if force_binary {
                    self.message(
                        "connected to terminal thus non-binary proof forced",
                    );
                }
                self.solver_mut().trace_proof_stdout();
            }
        } else {
            self.verbose_message(1, "will not generate nor write DRAT proof");
        }
        self.section("parsing input");
        let dimacs_name = match &dimacs_path {
            Some(p) => p.clone(),
            None => "<stdin>".to_string(),
        };
        let help = if dimacs_path.is_none() {
            format!(
                " {}(use '-h' for a list of common options){}",
                code_magenta(),
                code_normal()
            )
        } else {
            String::new()
        };
        self.message(&format!(
            "reading DIMACS file from {}'{}'{}{}",
            code_green(),
            dimacs_name,
            code_normal(),
            help
        ));

        let collect_clauses = read_solution_path.is_some();
        let outcome: DimacsOutcome = {
            let data = if let Some(p) = &dimacs_path {
                let err = format!("failed to read DIMACS file '{}'", p);
                match read_input_bytes(p, &err) {
                    Ok(b) => b,
                    Err(e) => return self.app_error(e),
                }
            } else {
                // Otherwise we may catch a SIGINT and continue
                // to wait for user input in getc (C++ comment).
                Signal::reset();
                let err = format!("failed to read DIMACS file '{}'", dimacs_name);
                let bytes = match read_stdin_bytes(&err) {
                    Ok(b) => b,
                    Err(e) => {
                        let handler: *mut dyn Handler = self;
                        Signal::set(handler);
                        return self.app_error(e);
                    }
                };
                let handler: *mut dyn Handler = self;
                Signal::set(handler);
                bytes
            };
            let strict = self.force_strict_parsing;
            match parse_dimacs(
                self.solver_mut(),
                data,
                &dimacs_name,
                strict,
                collect_clauses,
            ) {
                Ok(o) => o,
                Err(e) => return self.app_error(e),
            }
        };
        self.max_var = outcome.vars;
        let incremental = outcome.incremental;
        let cube_literals = outcome.cube_literals.clone();
        let collected_clauses = outcome.clauses;

        if let Some(p) = read_solution_path.clone() {
            self.section("parsing solution");
            self.message(&format!("reading solution file from '{}'", p));
            let data = match read_input_bytes(
                &p,
                &format!("failed to read solution file '{}'", p),
            ) {
                Ok(b) => b,
                Err(e) => return self.app_error(e),
            };
            let external_max_var = self.solver_mut().vars();
            match parse_and_check_solution(
                self.solver_mut(),
                data,
                &p,
                external_max_var,
                &collected_clauses,
            ) {
                Ok(solution) => {
                    let ptr = self.solver_mut().internal;
                    unsafe {
                        (*ptr).solution_size = external_max_var;
                        (*ptr).solution = solution;
                    }
                }
                Err(e) => return self.app_error(e),
            }
        }

        self.section("options");
        if optimize != 0 {
            self.solver_mut().optimize(optimize);
            self.message_empty();
        }
        self.solver_mut().options();

        let mut res: i32 = 0;

        if incremental {
            let reporting = self.get("report") > 1 || self.get("verbose") > 0;
            if !reporting {
                self.set("report", 0);
            }
            if !reporting {
                self.section("incremental solving");
            }
            let cubes: usize = cube_literals.iter().filter(|&&l| l == 0).count();
            let mut solved: usize = 0;
            let mut satisfiable: usize = 0;
            let mut unsatisfiable: usize = 0;
            let mut inconclusive: usize = 0;
            let quiet = self.get("quiet") != 0;
            let mut time_start: f64 = 0.0;
            let mut time_sum: f64 = 0.0;

            if !reporting {
                if cubes != 0 {
                    self.message(&format!("starting to solve {} cubes", cubes));
                    self.message_empty();
                } else {
                    self.message("no cube to solve");
                }
            }
            let mut cube: Vec<i32> = Vec::new();
            let mut failed: Vec<i32> = Vec::new();
            for lit in &cube_literals {
                if *lit != 0 {
                    cube.push(*lit);
                } else {
                    cube.reverse();
                    for other in cube.clone() {
                        self.solver_mut().assume(other);
                    }
                    // `if (solved++)` in C++.
                    let reapply_limits = solved > 0;
                    solved += 1;
                    if reapply_limits {
                        if conflict_limit >= 0 {
                            let _ = self.solver_mut().limit("conflicts", conflict_limit);
                        }
                        if decision_limit >= 0 {
                            let _ = self.solver_mut().limit("decisions", decision_limit);
                        }
                    }
                    if !quiet {
                        if reporting {
                            self.section(&format!(
                                "solving cube {} / {} {:.0}%",
                                solved,
                                cubes,
                                percent(solved as f64, cubes as f64)
                            ));
                        }
                        time_start = crate::resources::absolute_process_time();
                    }
                    res = self.solver_mut().solve();
                    if !quiet {
                        let delta = crate::resources::absolute_process_time() - time_start;
                        time_sum += delta;
                        let buffer = format!(
                            "{}in {:.3} sec ({:.0}% after {:.2} sec at {:.0} ms/cube){}",
                            code_magenta(),
                            delta,
                            percent(solved as f64, cubes as f64),
                            time_sum,
                            relative(1e3 * time_sum, solved as f64),
                            code_normal()
                        );
                        if reporting {
                            self.message_empty();
                        }
                        let (cube_str, status_str, color) = if res == 10 {
                            ("CUBE", "SATISFIABLE", code_green())
                        } else if res == 20 {
                            ("CUBE", "UNSATISFIABLE", code_cyan())
                        } else {
                            ("cube", "inconclusive", code_magenta())
                        };
                        let normal = code_normal();
                        if reporting {
                            self.message(&format!(
                                "{}{} {} {}{} {}",
                                color, cube_str, solved, status_str, normal, buffer
                            ));
                        } else {
                            self.message(&format!(
                                "{}{} {} {:<13}{} {}",
                                color, cube_str, solved, status_str, normal, buffer
                            ));
                        }
                    }
                    if res == 10 {
                        satisfiable += 1;
                        self.solver_mut().conclude();
                        break;
                    } else if res == 20 {
                        unsatisfiable += 1;
                        self.solver_mut().conclude();
                        for &other in &cube {
                            if self.solver_mut().failed(other) {
                                failed.push(other);
                            }
                        }
                        for &other in &failed {
                            self.solver_mut().add(-other);
                        }
                        self.solver_mut().add(0);
                        failed.clear();
                    } else {
                        debug_assert_eq!(res, 0);
                        inconclusive += 1;
                    }
                    cube.clear();
                }
            }
            self.section("incremental summary");
            self.message(&format!(
                "{} cubes solved {:.0}%",
                solved,
                percent(solved as f64, cubes as f64)
            ));
            self.message(&format!(
                "{} cubes inconclusive {:.0}%",
                inconclusive,
                percent(inconclusive as f64, solved as f64)
            ));
            self.message(&format!(
                "{} cubes unsatisfiable {:.0}%",
                unsatisfiable,
                percent(unsatisfiable as f64, solved as f64)
            ));
            self.message(&format!(
                "{} cubes satisfiable {:.0}%",
                satisfiable,
                percent(satisfiable as f64, solved as f64)
            ));
            if inconclusive != 0 && res == 20 {
                res = 0;
            }
        } else {
            self.section("solving");
            res = self.solver_mut().solve();
        }

        if proof_specified {
            self.section("closing proof");
            let print = self.get("quiet") == 0;
            self.solver_mut().close_proof_trace(print);
        }

        if let Some(p) = output_path.clone() {
            self.section("writing output");
            self.message(&format!(
                "writing simplified CNF to DIMACS file {}'{}'{}",
                code_green(),
                p,
                code_normal()
            ));
            let max_var = self.max_var;
            if let Err(e) = write_dimacs_file(self.solver_mut(), &p, max_var) {
                return self.app_error(e);
            }
        }

        if let Some(p) = extension_path.clone() {
            self.section("writing extension");
            self.message(&format!(
                "writing extension stack to {}'{}'{}",
                code_green(),
                p,
                code_normal()
            ));
            if let Err(e) = write_extension_file(self.solver_mut(), &p) {
                return self.app_error(e);
            }
        }

        self.section("result");

        let mut writer: Box<dyn Write> = if let Some(p) = &write_result_path {
            match std::fs::File::create(p) {
                Ok(f) => Box::new(f),
                Err(_) => {
                    return self.app_error(format!(
                        "could not write solution to '{}'",
                        p
                    ));
                }
            }
        } else {
            Box::new(std::io::stdout())
        };
        if let Some(p) = &write_result_path {
            self.message(&format!("writing result to '{}'", p));
        }

        if res == 10 {
            if status {
                let _ = writer.write_all(b"s SATISFIABLE\n");
            }
            if witness {
                self.print_witness(&mut *writer);
            }
        } else if res == 20 && status {
            let _ = writer.write_all(b"s UNSATISFIABLE\n");
        } else if status {
            let _ = writer.write_all(b"c UNKNOWN\n");
        }
        let _ = writer.flush();
        // C++ closes an `-w` file here and then (on timeout)
        // still writes to it; we keep it open until after the
        // timeout message below instead (see header comment
        // in the timeout block).
        self.solver_mut().statistics();
        self.solver_mut().resources();
        self.section("shutting down");
        self.message(&format!("exit {}", res));
        if res == 0 && Signal::received() == SIGALRM && self.get("quiet") == 0 {
            let _ = writer.write_all(
                b"c Timeout reached! \xF0\x9F\x98\x85 This instance is a real thinker.\n\
                  c \xF0\x9F\x9A\xA7 \xF0\x9F\x9A\xA7 \xF0\x9F\x9A\xA7 Please consider contributing it to the page\n\
                  c https://mysolvertimesout.org/#sat in order to improve\n\
                  c automated reasoning. \xF0\x9F\x9A\xA7 \xF0\x9F\x9A\xA7 \xF0\x9F\x9A\xA7\n",
            );
            let _ = writer.flush();
        }
        drop(writer);

        if !less_pipe.is_null() {
            unsafe {
                close(1);
                pclose(less_pipe);
            }
        }
        if self.time_limit > 0 {
            Signal::reset_alarm();
        }

        if self.signal_value != 0 {
            let sig = self.signal_value;
            Signal::reset();
            self.signal_message("raising", sig);
            unsafe {
                raise(sig);
            }
        }

        res
    }
}

impl Handler for App {
    fn catch_signal(&mut self, sig: i32) {
        self.signal_value = sig; // store copy to re-raise in main
        Signal::set_received(sig);
        if let Some(solver) = &mut self.solver {
            solver.terminate(); // immediate asynchronous call
        }
        Signal::reset(); // use the first signal caught only
    }

    fn catch_alarm(&mut self) {
        if let Some(solver) = &mut self.solver {
            solver.terminate();
        }
    }
}

impl Drop for App {
    fn drop(&mut self) {
        if self.solver.is_some() {
            Signal::reset();
        }
    }
}

/*------------------------------------------------------------------------*/

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::Mutex;

    // App::main installs process-global signal handlers and
    // terminal state, so serialise the tests that call it.
    static GATE: Mutex<()> = Mutex::new(());
    static UNIQUE: AtomicUsize = AtomicUsize::new(0);

    fn run(args: &[&str]) -> i32 {
        // Tolerate a poisoned gate: one panicking App test
        // must not cascade into all the others.
        let _gate = GATE.lock().unwrap_or_else(|e| e.into_inner());
        let mut app = App::new();
        app.main(args.iter().map(|s| s.to_string()).collect())
    }

    fn write_tmp(tag: &str, content: &str) -> PathBuf {
        let n = UNIQUE.fetch_add(1, Ordering::SeqCst);
        let path = std::env::temp_dir().join(format!(
            "cadical_app_{}_{}_{}.cnf",
            tag,
            std::process::id(),
            n
        ));
        std::fs::write(&path, content).unwrap();
        path
    }

    fn tmp_path(tag: &str, ext: &str) -> PathBuf {
        let n = UNIQUE.fetch_add(1, Ordering::SeqCst);
        std::env::temp_dir().join(format!(
            "cadical_app_{}_{}_{}.{}",
            tag,
            std::process::id(),
            n,
            ext
        ))
    }

    // (-1 2), (1 2), (-1 -2): only 1=false, 2=true works.
    const SAT_CNF: &str = "p cnf 2 3\n-1 2 0\n1 2 0\n-1 -2 0\n";

    #[test]
    fn immediate_exit_options_return_zero() {
        assert_eq!(run(&["cadical", "--version"]), 0);
        assert_eq!(run(&["cadical", "-h"]), 0);
        assert_eq!(run(&["cadical", "--help"]), 0);
        assert_eq!(run(&["cadical", "--build"]), 0);
        assert_eq!(run(&["cadical", "--copyright"]), 0);
        // Also accepted (and returning) in the main loop.
        assert_eq!(run(&["cadical", "-q", "--version"]), 0);
    }

    #[test]
    fn invalid_arguments_return_one() {
        assert_eq!(run(&["cadical", "--nosuchoptionxyz"]), 1);
        assert_eq!(run(&["cadical", "-Z"]), 1);
        assert_eq!(run(&["cadical", "-c"]), 1);
        assert_eq!(run(&["cadical", "-c", "abc"]), 1);
        assert_eq!(run(&["cadical", "-c", "-1"]), 1);
        assert_eq!(run(&["cadical", "-t", "-1"]), 1);
        assert_eq!(run(&["cadical", "-r"]), 1);
        assert_eq!(run(&["cadical", "-O99"]), 1);
        assert_eq!(run(&["cadical", "-P-1"]), 1);
        assert_eq!(
            run(&["cadical", "-q", "/nonexistent-dir-xyz/missing.cnf"]),
            1
        );
        assert_eq!(run(&["cadical", "--less"]), 1); // not a tty in tests
    }

    #[test]
    fn sat_file_returns_10_and_writes_witness() {
        let cnf = write_tmp("sat", SAT_CNF);
        let result = tmp_path("sat", "out");
        let res = run(&[
            "cadical",
            "-q",
            "-w",
            result.to_str().unwrap(),
            cnf.to_str().unwrap(),
        ]);
        assert_eq!(res, 10);
        let text = std::fs::read_to_string(&result).unwrap();
        assert!(text.contains("s SATISFIABLE\n"), "result: {:?}", text);
        assert!(text.contains("\nv "), "result: {:?}", text);
        assert!(text.contains("-1"), "result: {:?}", text);
        assert!(text.contains(" 2"), "result: {:?}", text);
        let _ = std::fs::remove_file(&cnf);
        let _ = std::fs::remove_file(&result);
    }

    #[test]
    fn unsat_file_returns_20() {
        let cnf = write_tmp("unsat", "p cnf 1 2\n1 0\n-1 0\n");
        let result = tmp_path("unsat", "out");
        let res = run(&[
            "cadical",
            "-q",
            "-w",
            result.to_str().unwrap(),
            cnf.to_str().unwrap(),
        ]);
        assert_eq!(res, 20);
        let text = std::fs::read_to_string(&result).unwrap();
        assert!(text.contains("s UNSATISFIABLE\n"), "result: {:?}", text);
        assert!(!text.contains("\nv "), "result: {:?}", text);
        let _ = std::fs::remove_file(&cnf);
        let _ = std::fs::remove_file(&result);
    }

    #[test]
    fn empty_formula_is_sat() {
        let cnf = write_tmp("empty", "p cnf 0 0\n");
        assert_eq!(run(&["cadical", "-q", cnf.to_str().unwrap()]), 10);
        let _ = std::fs::remove_file(&cnf);
    }

    #[test]
    fn unknown_with_zero_limits_returns_0() {
        // Pigeonhole PHP(3,2), unsatisfiable but with no unit
        // propagation shortcut; with preprocessing and lucky
        // phases off (lucky phases are not bounded by the
        // conflict/decision limits) and zero conflict/decision
        // limits it stays unknown.
        let cnf = write_tmp(
            "php",
            "p cnf 6 9\n\
             1 2 0\n3 4 0\n5 6 0\n\
             -1 -3 0\n-1 -5 0\n-3 -5 0\n\
             -2 -4 0\n-2 -6 0\n-4 -6 0\n",
        );
        let result = tmp_path("php", "out");
        let res = run(&[
            "cadical",
            "-q",
            "--plain",
            "--lucky=false",
            "-c",
            "0",
            "-d",
            "0",
            "-w",
            result.to_str().unwrap(),
            cnf.to_str().unwrap(),
        ]);
        assert_eq!(res, 0);
        let text = std::fs::read_to_string(&result).unwrap();
        assert!(text.contains("c UNKNOWN\n"), "result: {:?}", text);
        let _ = std::fs::remove_file(&cnf);
        let _ = std::fs::remove_file(&result);
    }

    #[test]
    fn malformed_dimacs_returns_one() {
        for (tag, content) in [
            ("bad1", "not dimacs\n"),
            ("bad2", "p cnf 1 1\n1\n"),        // unterminated clause
            ("bad3", "p cnf 1 2\n1 0\n"),      // clause missing
            ("bad4", "p cnf 1 1\n2 0\n"),      // literal exceeds header
            ("bad5", "p cnf 1 1\n1 0\n1 0\n"), // too many clauses
        ] {
            let cnf = write_tmp(tag, content);
            assert_eq!(
                run(&["cadical", "-q", cnf.to_str().unwrap()]),
                1,
                "{}",
                content
            );
            let _ = std::fs::remove_file(&cnf);
        }
    }

    #[test]
    fn proof_file_unsat_writes_drat_ending_in_empty_clause() {
        // `--no-binary` for a readable text DRAT proof; the last
        // proof line must be the empty clause and the solver must
        // report UNSAT (20), with the proof file closed/flushed
        // before `main` returns.
        let cnf = write_tmp("proof", "p cnf 1 2\n1 0\n-1 0\n");
        let proof = tmp_path("proof", "drat");
        assert_eq!(
            run(&[
                "cadical",
                "-q",
                "--no-binary",
                cnf.to_str().unwrap(),
                proof.to_str().unwrap()
            ]),
            20
        );
        let text = std::fs::read_to_string(&proof).unwrap();
        let last = text
            .lines()
            .filter(|l| !l.trim().is_empty())
            .last()
            .expect("empty proof file");
        assert_eq!(last.trim(), "0", "proof: {:?}", text);
        let _ = std::fs::remove_file(&cnf);
        let _ = std::fs::remove_file(&proof);
    }

    #[test]
    fn proof_file_sat_succeeds() {
        let cnf = write_tmp("proofsat", SAT_CNF);
        let proof = tmp_path("proofsat", "drat");
        assert_eq!(
            run(&[
                "cadical",
                "-q",
                "--no-binary",
                cnf.to_str().unwrap(),
                proof.to_str().unwrap()
            ]),
            10
        );
        assert!(Path::new(&proof).exists());
        let _ = std::fs::remove_file(&cnf);
        let _ = std::fs::remove_file(&proof);
    }

    #[test]
    fn no_witness_and_no_status() {
        let cnf = write_tmp("nw", SAT_CNF);
        let result = tmp_path("nw", "out");
        let res = run(&[
            "cadical",
            "-q",
            "-n",
            "--no-status",
            "-w",
            result.to_str().unwrap(),
            cnf.to_str().unwrap(),
        ]);
        assert_eq!(res, 10);
        let text = std::fs::read_to_string(&result).unwrap();
        assert!(!text.contains("SATISFIABLE"), "result: {:?}", text);
        assert!(!text.contains("\nv "), "result: {:?}", text);
        let _ = std::fs::remove_file(&cnf);
        let _ = std::fs::remove_file(&result);
    }

    #[test]
    fn inccnf_cubes() {
        let cnf = write_tmp(
            "inccnf",
            "p inccnf\n1 2 0\na 1 0\na -1 -2 0\n",
        );
        assert_eq!(run(&["cadical", "-q", cnf.to_str().unwrap()]), 10);
        let _ = std::fs::remove_file(&cnf);

        // Single unsatisfiable cube.
        let cnf = write_tmp("inccnf2", "p inccnf\n1 0\na -1 0\n");
        assert_eq!(run(&["cadical", "-q", cnf.to_str().unwrap()]), 20);
        let _ = std::fs::remove_file(&cnf);
    }

    #[test]
    fn read_solution_option_checks_assignment() {
        let cnf = write_tmp("rs", SAT_CNF);
        let good = write_tmp("rsgood", "s SATISFIABLE\nv -1 2 0\n");
        // write_tmp names end in .cnf; the content is what matters.
        assert_eq!(
            run(&[
                "cadical",
                "-q",
                "-r",
                good.to_str().unwrap(),
                cnf.to_str().unwrap()
            ]),
            10
        );
        // (1 2) satisfies the first two clauses but leave
        // (-1 -2) unsatisfied, and also: 1=true, 2=true.
        let bad = write_tmp("rsbad", "s SATISFIABLE\nv 1 2 0\n");
        assert_eq!(
            run(&[
                "cadical",
                "-q",
                "-r",
                bad.to_str().unwrap(),
                cnf.to_str().unwrap()
            ]),
            1
        );
        let _ = std::fs::remove_file(&cnf);
        let _ = std::fs::remove_file(&good);
        let _ = std::fs::remove_file(&bad);
    }

    #[test]
    fn output_and_extension_files() {
        let cnf = write_tmp("outcnf", "p cnf 2 2\n1 0\n-1 2 0\n");
        let out = tmp_path("outcnf", "cnf");
        let ext = tmp_path("ext", "ext");
        let res = run(&[
            "cadical",
            "-q",
            "-o",
            out.to_str().unwrap(),
            "-e",
            ext.to_str().unwrap(),
            cnf.to_str().unwrap(),
        ]);
        assert_eq!(res, 10);
        let text = std::fs::read_to_string(&out).unwrap();
        assert!(text.starts_with("p cnf "), "output: {:?}", text);
        assert!(Path::new(&ext).exists());
        let _ = std::fs::remove_file(&cnf);
        let _ = std::fs::remove_file(&out);
        let _ = std::fs::remove_file(&ext);
    }

    #[test]
    fn too_many_positional_arguments_return_one() {
        let cnf = write_tmp("many", SAT_CNF);
        let proof = tmp_path("many", "drat");
        assert_eq!(
            run(&[
                "cadical",
                "-q",
                cnf.to_str().unwrap(),
                proof.to_str().unwrap(),
                "extra"
            ]),
            1
        );
        let _ = std::fs::remove_file(&cnf);
    }

    #[test]
    fn embedded_dimacs_options_and_strictness() {
        // Embedded DIMACS header options are applied (and
        // invalid ones silently ignored, as in parse.cpp).
        let cnf = write_tmp(
            "embed",
            "c --seed=42\nc --bogusoption=1\np cnf 1 1\n1 0\n",
        );
        assert_eq!(run(&["cadical", "-q", cnf.to_str().unwrap()]), 10);
        let _ = std::fs::remove_file(&cnf);

        // `--strict` rejects extra whitespace in the header.
        let relaxed = write_tmp("strict", "p cnf  1 1\n1 0\n");
        assert_eq!(
            run(&["cadical", "-q", "--strict", relaxed.to_str().unwrap()]),
            1
        );
        assert_eq!(run(&["cadical", "-q", relaxed.to_str().unwrap()]), 10);
        let strictok = write_tmp("strictok", "p cnf 1 1\n1 0\n");
        assert_eq!(
            run(&["cadical", "-q", "--strict", strictok.to_str().unwrap()]),
            10
        );
        let _ = std::fs::remove_file(&relaxed);
        let _ = std::fs::remove_file(&strictok);
    }

    #[test]
    fn forced_parsing_ignores_header_counts() {
        let cnf = write_tmp("forced", "p cnf 0 0\n1 0\n-1 0\n");
        assert_eq!(run(&["cadical", "-q", cnf.to_str().unwrap()]), 1);
        assert_eq!(run(&["cadical", "-q", "-f", cnf.to_str().unwrap()]), 20);
        let _ = std::fs::remove_file(&cnf);
    }

    #[test]
    fn time_limit_option_is_accepted() {
        let cnf = write_tmp("timelimit", SAT_CNF);
        assert_eq!(
            run(&["cadical", "-q", "-t", "5", cnf.to_str().unwrap()]),
            10
        );
        let _ = std::fs::remove_file(&cnf);
    }

    #[test]
    fn exponent_limit_argument_is_accepted() {
        let cnf = write_tmp("exp", SAT_CNF);
        assert_eq!(
            run(&["cadical", "-q", "-c", "1e3", cnf.to_str().unwrap()]),
            10
        );
        let _ = std::fs::remove_file(&cnf);
    }
}
