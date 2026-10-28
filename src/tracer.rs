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
