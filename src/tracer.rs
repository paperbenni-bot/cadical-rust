// Ported from legacy/src/tracer.hpp

use crate::internal::Internal;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(i32)]
pub enum ConclusionType {
    Conflict = 1,
    Assumptions = 2,
    Constraint = 4,
}

pub trait TracerTrait {
    fn add_original_clause(&mut self, _id: i64, _redundant: bool, _clause: Vec<i32>, _restored: bool) {}
    fn add_derived_clause(&mut self, _id: i64, _redundant: bool, _witness: i32, _clause: Vec<i32>, _antecedents: Vec<i64>) {}
    fn delete_clause(&mut self, _id: i64, _redundant: bool, _clause: Vec<i32>) {}
    fn demote_clause(&mut self, _id: u64, _clause: Vec<i32>) {}
    fn weaken_minus(&mut self, _id: i64, _clause: Vec<i32>) {}
    fn strengthen(&mut self, _id: i64) {}
    fn report_status(&mut self, _status: i32, _id: i64) {}
    fn finalize_clause(&mut self, _id: i64, _clause: Vec<i32>) {}
    fn begin_proof(&mut self, _id: i64) {}
    fn solve_query(&mut self) {}
    fn add_assumption(&mut self, _lit: i32) {}
    fn add_constraint(&mut self, _clause: Vec<i32>) {}
    fn reset_assumptions(&mut self) {}
    fn add_assumption_clause(&mut self, _id: i64, _clause: Vec<i32>, _antecedents: Vec<i64>) {}
    fn conclude_unsat(&mut self, _con: ConclusionType, _ids: Vec<i64>) {}
    fn conclude_sat(&mut self, _model: Vec<i32>) {}
    fn conclude_unknown(&mut self, _trail: Vec<i32>) {}
    fn notify_equivalence(&mut self, _a: i32, _b: i32) {}
}

pub trait InternalTracerTrait: TracerTrait {
    fn connect_internal(&mut self, _internal: *mut Internal) {}
}

pub trait StatTracerTrait: InternalTracerTrait {
    fn print_stats(&mut self) {}
}

pub trait FileTracerTrait: InternalTracerTrait {
    fn closed(&self) -> bool {
        false
    }
    fn close(&mut self, _print: bool) {}
    fn flush(&mut self, _print: bool) {}
}

pub struct Tracer {
    pub internal: *mut Internal,
}

impl Tracer {
    pub fn new(internal: *mut Internal) -> Self {
        Tracer { internal }
    }

    pub fn connect_internal(&mut self, _internal: *mut Internal) {}
}

impl crate::tracer::TracerTrait for Tracer {}

pub struct InternalTracer {
    pub internal: *mut Internal,
}

impl InternalTracer {
    pub fn new(internal: *mut Internal) -> Self {
        InternalTracer { internal }
    }

    pub fn connect_internal(&mut self, _internal: *mut Internal) {}
}

impl crate::tracer::InternalTracerTrait for InternalTracer {}
impl crate::tracer::TracerTrait for InternalTracer {}

pub struct StatTracer {
    pub internal: *mut Internal,
}

impl StatTracer {
    pub fn new(internal: *mut Internal) -> Self {
        StatTracer { internal }
    }

    pub fn connect_internal(&mut self, _internal: *mut Internal) {}

    pub fn print_stats(&mut self) {}
}

impl crate::tracer::StatTracerTrait for StatTracer {}
impl crate::tracer::InternalTracerTrait for StatTracer {}
impl crate::tracer::TracerTrait for StatTracer {}

pub struct FileTracer {
    pub internal: *mut Internal,
    pub file: usize,
    pub binary: bool,
}

impl FileTracer {
    pub fn new(internal: *mut Internal, file: usize, binary: bool) -> Self {
        FileTracer {
            internal,
            file,
            binary,
        }
    }

    pub fn connect_internal(&mut self, _internal: *mut Internal) {}

    pub fn closed(&self) -> bool {
        false
    }

    pub fn close(&mut self, _print: bool) {}

    pub fn flush(&mut self, _print: bool) {}
}

impl crate::tracer::FileTracerTrait for FileTracer {}
impl crate::tracer::InternalTracerTrait for FileTracer {}
impl crate::tracer::TracerTrait for FileTracer {}

use crate::drattracer::DratTracer;
use crate::frattracer::FratTracer;
use crate::idruptracer::IdrupTracer;
use crate::lidruptracer::LidrupTracer;
use crate::lrattracer::LratTracer;
use crate::veripbtracer::VeripbTracer;

impl TracerTrait for DratTracer {}
impl TracerTrait for FratTracer {}
impl TracerTrait for IdrupTracer {}
impl TracerTrait for LidrupTracer {}
impl TracerTrait for LratTracer {}
impl TracerTrait for VeripbTracer {}

/*------------------------------------------------------------------------*/
// Proof output sink ('File' in legacy/src/file.hpp, write side only).
//
// The Rust 'crate::file::File' wraps a plain 'std::fs::File' and has
// no buffered writer and no stdout representation, so the proof
// tracers use this small buffered sink instead (path or stdout).
// Deviation from upstream: bytes are written through a 'BufWriter'
// (upstream 'File' writes through buffered 'FILE*'), which matches
// the observable content; 'close' flushes and drops the writer and
// marks the sink closed, like 'File::close'.

pub struct ProofOutput {
    writer: Option<std::io::BufWriter<Box<dyn std::io::Write>>>,
    name: String,
    bytes_count: u64,
    stdout: bool,
}

impl ProofOutput {
    pub fn new_path(path: &str) -> Option<Self> {
        let f = std::fs::File::create(path).ok()?;
        Some(ProofOutput {
            writer: Some(std::io::BufWriter::new(Box::new(f))),
            name: path.to_string(),
            bytes_count: 0,
            stdout: false,
        })
    }

    pub fn new_stdout(name: &str) -> Self {
        ProofOutput {
            writer: Some(std::io::BufWriter::new(Box::new(
                std::io::stdout(),
            ))),
            name: name.to_string(),
            bytes_count: 0,
            stdout: true,
        }
    }

    pub fn closed(&self) -> bool {
        self.writer.is_none()
    }

    pub fn is_stdout(&self) -> bool {
        self.stdout
    }

    pub fn bytes(&self) -> u64 {
        self.bytes_count
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn put_byte(&mut self, b: u8) {
        use std::io::Write;
        if let Some(w) = self.writer.as_mut() {
            if w.write_all(&[b]).is_ok() {
                self.bytes_count += 1;
            }
        }
    }

    pub fn put_str(&mut self, s: &str) {
        use std::io::Write;
        if let Some(w) = self.writer.as_mut() {
            if w.write_all(s.as_bytes()).is_ok() {
                self.bytes_count += s.len() as u64;
            }
        }
    }

    pub fn put_int(&mut self, v: i32) {
        let s = v.to_string();
        self.put_str(&s);
    }

    pub fn put_i64(&mut self, v: i64) {
        let s = v.to_string();
        self.put_str(&s);
    }

    pub fn flush(&mut self) {
        use std::io::Write;
        if let Some(w) = self.writer.as_mut() {
            let _ = w.flush();
        }
    }

    pub fn close(&mut self) {
        use std::io::Write;
        if let Some(mut w) = self.writer.take() {
            let _ = w.flush();
        }
    }
}

/// Whether proof statistics should be printed for 'close'/'flush'
/// ('File::close' in legacy/src/file.cpp): quiet suppresses, verbose
/// forces, otherwise the caller's 'print' argument decides.
pub fn proof_print_enabled(internal: *mut Internal, print: bool) -> bool {
    if internal.is_null() {
        return print;
    }
    unsafe {
        if (*internal).opts.quiet != 0 {
            false
        } else if (*internal).opts.verbose > 0 {
            true
        } else {
            print
        }
    }
}

/// Print a proof-tracer message ('MSG' in C++): internal prefix,
/// suppressed when quiet.
pub fn proof_message(internal: *mut Internal, text: &str) {
    if internal.is_null() {
        println!("c {}", text);
        return;
    }
    unsafe {
        if (*internal).opts.quiet != 0 {
            return;
        }
        let prefix = (*internal).prefix.clone();
        println!("{}{}", prefix, text);
    }
}

/*------------------------------------------------------------------------*/
// Type-erased proof tracer dispatch.
//
// Upstream 'Proof' holds 'Tracer*' pointers and virtual dispatch
// picks the concrete file tracer ('Internal::trace' in
// legacy/src/proof.cpp).  In this port 'Proof' owns the file tracers
// connected by 'Solver::trace_proof' ('owned_tracers') and keeps
// 'TracerKey' handles to non-owned ones connected through the legacy
// raw API; this enum performs the dispatch.  Each concrete tracer
// implements the methods below as inherent methods ported from its
// C++ class.

/// Stable key of a heap-allocated 'AnyTracer' ('Proof::tracers' and
/// 'Internal::file_tracers' hold these instead of untyped 'usize'
/// addresses).  A key is the address of the allocation; it stays valid
/// while the owning 'Box<AnyTracer>' lives.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct TracerKey(usize);

impl TracerKey {
    pub const NULL: TracerKey = TracerKey(0);

    #[inline]
    pub fn from_addr(addr: usize) -> Self {
        TracerKey(addr)
    }

    #[inline]
    pub fn from_ref(tracer: &AnyTracer) -> Self {
        TracerKey(tracer as *const AnyTracer as usize)
    }

    #[inline]
    pub fn addr(self) -> usize {
        self.0
    }

    #[inline]
    pub fn is_null(self) -> bool {
        self.0 == 0
    }

    /// # Safety
    /// The key must refer to a live 'AnyTracer' allocation that the
    /// caller only borrows (never frees through this reference), and
    /// no unique reference to it may exist for the returned lifetime.
    #[inline]
    pub unsafe fn as_mut<'a>(self) -> &'a mut AnyTracer {
        &mut *(self.0 as *mut AnyTracer)
    }

    /// # Safety
    /// Same as 'as_mut', but only a shared reference is created.
    #[inline]
    pub unsafe fn as_ref<'a>(self) -> &'a AnyTracer {
        &*(self.0 as *const AnyTracer)
    }

    /// # Safety
    /// The key must be the unique owning allocation (a 'Box::into_raw'
    /// address transferred to the caller) and must not be used again.
    #[inline]
    pub unsafe fn into_box(self) -> Box<AnyTracer> {
        Box::from_raw(self.0 as *mut AnyTracer)
    }
}

pub enum AnyTracer {
    Drat(Box<DratTracer>),
    Lrat(Box<LratTracer>),
    Frat(Box<FratTracer>),
    Lidrup(Box<LidrupTracer>),
    Idrup(Box<IdrupTracer>),
    Veripb(Box<VeripbTracer>),
}

impl AnyTracer {
    pub fn closed(&self) -> bool {
        match self {
            AnyTracer::Drat(t) => t.closed(),
            AnyTracer::Lrat(t) => t.closed(),
            AnyTracer::Frat(t) => t.closed(),
            AnyTracer::Lidrup(t) => t.closed(),
            AnyTracer::Idrup(t) => t.closed(),
            AnyTracer::Veripb(t) => t.closed(),
        }
    }

    pub fn close(&mut self, print: bool) {
        match self {
            AnyTracer::Drat(t) => t.close(print),
            AnyTracer::Lrat(t) => t.close(print),
            AnyTracer::Frat(t) => t.close(print),
            AnyTracer::Lidrup(t) => t.close(print),
            AnyTracer::Idrup(t) => t.close(print),
            AnyTracer::Veripb(t) => t.close(print),
        }
    }

    pub fn flush(&mut self, print: bool) {
        match self {
            AnyTracer::Drat(t) => t.flush(print),
            AnyTracer::Lrat(t) => t.flush(print),
            AnyTracer::Frat(t) => t.flush(print),
            AnyTracer::Lidrup(t) => t.flush(print),
            AnyTracer::Idrup(t) => t.flush(print),
            AnyTracer::Veripb(t) => t.flush(print),
        }
    }

    pub fn add_original_clause(
        &mut self,
        id: i64,
        _redundant: bool,
        clause: &[i32],
        restored: bool,
    ) {
        match self {
            AnyTracer::Drat(t) => t.add_original_clause(id, clause, restored),
            AnyTracer::Lrat(t) => t.add_original_clause(id, clause, restored),
            AnyTracer::Frat(t) => t.add_original_clause(id, clause, restored),
            AnyTracer::Lidrup(t) => t.add_original_clause(id, clause, restored),
            AnyTracer::Idrup(t) => t.add_original_clause(id, clause, restored),
            AnyTracer::Veripb(t) => t.add_original_clause(id, clause, restored),
        }
    }

    pub fn add_derived_clause(
        &mut self,
        id: i64,
        redundant: bool,
        witness: i32,
        clause: &[i32],
        chain: &[i64],
    ) {
        match self {
            AnyTracer::Drat(t) => t.add_derived_clause(id, clause),
            AnyTracer::Lrat(t) => t.add_derived_clause(id, clause, chain),
            AnyTracer::Frat(t) => t.add_derived_clause(id, clause, chain),
            AnyTracer::Lidrup(t) => t.add_derived_clause(id, clause, chain),
            AnyTracer::Idrup(t) => t.add_derived_clause(id, clause, chain),
            AnyTracer::Veripb(t) => t.add_derived_clause(id, redundant, witness, clause, chain),
        }
    }

    pub fn delete_clause(&mut self, id: i64, redundant: bool, clause: &[i32]) {
        match self {
            AnyTracer::Drat(t) => t.delete_clause(id, clause),
            AnyTracer::Lrat(t) => t.delete_clause(id, clause),
            AnyTracer::Frat(t) => t.delete_clause(id, clause),
            AnyTracer::Lidrup(t) => t.delete_clause(id, clause),
            AnyTracer::Idrup(t) => t.delete_clause(id, redundant, clause),
            AnyTracer::Veripb(t) => t.delete_clause(id, redundant, clause),
        }
    }

    pub fn weaken_minus(&mut self, id: i64, clause: &[i32]) {
        match self {
            AnyTracer::Drat(_) => {}
            AnyTracer::Lrat(_) => {}
            AnyTracer::Frat(_) => {}
            AnyTracer::Lidrup(t) => t.weaken_minus(id, clause),
            AnyTracer::Idrup(t) => t.weaken_minus(id, clause),
            AnyTracer::Veripb(t) => t.weaken_minus(id, clause),
        }
    }

    pub fn strengthen(&mut self, id: i64) {
        match self {
            AnyTracer::Veripb(t) => t.strengthen(id),
            _ => {}
        }
    }

    pub fn finalize_clause(&mut self, id: i64, clause: &[i32]) {
        if let AnyTracer::Frat(t) = self {
            t.finalize_clause(id, clause);
        }
    }

    pub fn begin_proof(&mut self, id: i64) {
        match self {
            AnyTracer::Lrat(t) => t.begin_proof(id),
            AnyTracer::Veripb(t) => t.begin_proof(id),
            _ => {}
        }
    }

    pub fn report_status(&mut self, status: i32, id: i64) {
        match self {
            AnyTracer::Drat(t) => t.report_status(status, id),
            AnyTracer::Lrat(t) => t.report_status(status, id),
            AnyTracer::Frat(_) => {}
            AnyTracer::Lidrup(t) => t.report_status(status, id),
            AnyTracer::Idrup(t) => t.report_status(status, id),
            AnyTracer::Veripb(t) => t.report_status(status, id),
        }
    }

    pub fn solve_query(&mut self) {
        match self {
            AnyTracer::Lidrup(t) => t.solve_query(),
            AnyTracer::Idrup(t) => t.solve_query(),
            _ => {}
        }
    }

    pub fn add_assumption(&mut self, lit: i32) {
        match self {
            AnyTracer::Lidrup(t) => t.add_assumption(lit),
            AnyTracer::Idrup(t) => t.add_assumption(lit),
            _ => {}
        }
    }

    pub fn add_constraint(&mut self, _clause: &[i32]) {
        // No file tracer in upstream overrides 'add_constraint'.
    }

    pub fn reset_assumptions(&mut self) {
        match self {
            AnyTracer::Lidrup(t) => t.reset_assumptions(),
            AnyTracer::Idrup(t) => t.reset_assumptions(),
            _ => {}
        }
    }

    pub fn add_assumption_clause(&mut self, id: i64, clause: &[i32], chain: &[i64]) {
        match self {
            AnyTracer::Lidrup(t) => t.add_assumption_clause(id, clause, chain),
            AnyTracer::Idrup(t) => t.add_assumption_clause(id, clause, chain),
            _ => {}
        }
    }

    pub fn conclude_unsat(&mut self, _con: ConclusionType, conclusion: &[i64]) {
        match self {
            AnyTracer::Lidrup(t) => t.conclude_unsat(conclusion),
            AnyTracer::Idrup(t) => t.conclude_unsat(conclusion),
            _ => {}
        }
    }

    pub fn conclude_sat(&mut self, model: &[i32]) {
        match self {
            AnyTracer::Lidrup(t) => t.conclude_sat(model),
            AnyTracer::Idrup(t) => t.conclude_sat(model),
            _ => {}
        }
    }

    pub fn conclude_unknown(&mut self, trail: &[i32]) {
        match self {
            AnyTracer::Lidrup(t) => t.conclude_unknown(trail),
            AnyTracer::Idrup(t) => t.conclude_unknown(trail),
            _ => {}
        }
    }
}
