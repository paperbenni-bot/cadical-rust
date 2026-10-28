// Ported from legacy/src/clause.hpp and clause.cpp

use crate::util::align;

pub type LiteralIterator = *mut i32;
pub type ConstLiteralIterator = *const i32;

// Flexible array member replaced by Vec.
#[derive(Clone)]
pub struct Clause {
    // union { id; copy; } -> keep id; copy address stored separately if needed.
    pub id: i64,
    pub copy: usize,

    pub used: u32, // USED_SIZE bits, stored as u32
    pub conditioned: bool,
    pub covered: bool,
    pub enqueued: bool,
    pub frozen: bool,
    pub garbage: bool,
    pub gate: bool,
    pub hyper: bool,
    pub instantiated: bool,
    pub moved: bool,
    pub reason: bool,
    pub redundant: bool,
    pub transred: bool,
    pub subsume: bool,
    pub swept: bool,
    pub flushed: bool,
    pub vivified: bool,
    pub vivify: bool,

    pub glue: i32,
    pub size: i32,
    pub pos: i32,

    pub literals: Vec<i32>,
}

impl Clause {
    pub fn new(id: i64, redundant: bool, glue: i32, literals: Vec<i32>) -> Self {
        let size = literals.len() as i32;
        let mut glue = glue;
        if glue > size {
            glue = size;
        }
        Clause {
            id,
            copy: 0,
            used: 0,
            conditioned: false,
            covered: false,
            enqueued: false,
            frozen: false,
            garbage: false,
            gate: false,
            hyper: false,
            instantiated: false,
            moved: false,
            reason: false,
            redundant,
            transred: false,
            subsume: false,
            swept: false,
            flushed: false,
            vivified: false,
            vivify: false,
            glue,
            size,
            pos: 2,
            literals,
        }
    }

    pub fn bytes(size: usize) -> usize {
        // Memory sanitizer insists 8 byte aligned.
        assert!(size > 1);
        let header_bytes = std::mem::size_of::<Clause>();
        let actual_literal_bytes = size * std::mem::size_of::<i32>();
        let mut combined_bytes = header_bytes + actual_literal_bytes;
        // no faked flexible array member in this port
        let aligned_bytes = align(combined_bytes, std::mem::align_of::<*const ClausePlaceholder>());
        aligned_bytes
    }

    pub fn bytes_instance(&self) -> usize {
        Clause::bytes(self.size as usize)
    }

    pub fn begin(&self) -> &[i32] {
        &self.literals
    }

    pub fn end(&self) -> &[i32] {
        &self.literals
    }

    pub fn collect(&self) -> bool {
        !self.reason && self.garbage
    }

    pub fn binary(&self) -> bool {
        self.size == 2
    }
}

// Placeholder for pointer alignment type.
struct ClausePlaceholder;

// Helpers mirroring C++ functors.
pub fn clause_smaller_size(a: &Clause, b: &Clause) -> bool {
    a.size < b.size
}

pub fn clause_lit_less_than(a: i32, b: i32) -> bool {
    let s = a.unsigned_abs() as i32;
    let t = b.unsigned_abs() as i32;
    s < t || (s == t && a < b)
}

// Ensure align import usable (re-export util align already).
// Note: align takes usize; fine.

// Provide a type alias for raw clause pointers used by other modules.
pub type ClausePtr = *mut Clause;