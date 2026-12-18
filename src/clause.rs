// Ported from legacy/src/clause.hpp and clause.cpp

use crate::internal::Internal;
use crate::util::align;

pub type LiteralIterator = *mut i32;
pub type ConstLiteralIterator = *const i32;

// Flexible array member: one allocation holds this header followed
// inline by 'cap' literals (only the first 'size' are live), exactly
// like the C++ 'Clause' in 'legacy/src/clause.hpp'.
//
// Packed header (40 bytes: id/copy word + 'used' + 'flags' +
// glue/size/pos/cap + 'lit_ptr'), mirroring the C++ 24-byte layout
// plus the Rust-only 'cap' word (needed to rebuild the allocation
// layout on free) and 'lit_ptr' (the literal base pointer, see
// below), kept 8-byte aligned:
//
//   * The seventeen former `bool` fields are bits of the single
//     `flags` word below (accessors `garbage()`, `set_garbage(v)`,
//     ...).  `used` keeps its own `u32` word: in the C++ bitfield
//     word it would share this word, but that saves nothing here
//     (the word would be tail padding up to the 8-byte alignment),
//     and keeping it a plain field preserves all `used` sites
//     (including `-= 1`) unchanged.
//   * C++ union { int64_t id; Clause *copy; }: the two uses are
//     mutually exclusive (`copy` valid only while `moved`, inside
//     the copying GC), so they share the first word.  We do not use
//     a Rust `union` (reading the inactive variant would be UB);
//     instead the storage stays a plain `i64` field `id` and
//     `copy()`/`set_copy()` reinterpret its bits (`as usize` /
//     `as i64`, the same exposed-provenance idiom `Var::reason`
//     already uses for clause pointers).  Reading `id` while
//     `moved()` would yield the copy pointer's bits: the GC code
//     in 'collect.rs' reads only `moved()`/`copy()` in that window,
//     and `copy_clause` copies the header (preserving the
//     destination's `id`) before overwriting the source word.
//     This reaches 32 bytes (before the Rust-only `lit_ptr` below);
//     keeping a separate `copy: usize` (the safe alternative) would
//     cost 8 more bytes for no gain.
#[repr(C)]
pub struct Clause {
    pub id: i64,

    pub used: u32,  // USED_SIZE bits, stored as u32
    pub flags: u32, // bitfield word, see FLAG_* below

    pub glue: i32,
    pub size: i32,
    pub pos: i32,
    // Allocated literal capacity of this allocation ('cap >= size';
    // only the first 'size' literals are live).  Needed to rebuild
    // the allocation 'Layout' on free, since 'size' shrinks over the
    // clause's lifetime while the allocation size is fixed at
    // creation (or, for arena copies, at copy time: 'cap == size').
    pub cap: i32,

    // Base pointer of the inline literals (allocation base +
    // HEADER_SIZE), carrying the *allocation's* provenance.
    //
    // Deriving the literal slice from `&self`/`&mut self` instead
    // (`(self as *const Self).add(1)`) is undefined behavior under
    // Stacked Borrows: the reference retag only covers this header, so
    // the derived tag does not exist for the literal bytes behind it.
    // Storing the pointer here gives `lits()`/`lits_mut()` a value whose
    // provenance covers the whole allocation (Miri-reported UB class).
    // It is set by 'new_alloc' and rebased for arena copies by
    // 'set_copy' (the copying GC memcpy's the header, so the copied
    // pointer would otherwise still point into the source clause).
    pub lit_ptr: *mut i32,
}

impl Clause {
    // Physical header size; live literals start at this offset.
    pub const HEADER_SIZE: usize = std::mem::size_of::<Clause>();

    // Bitfield word ('flags'): one bit per former bool field, in
    // the C++ declaration order.
    pub const FLAG_CONDITIONED: u32 = 1 << 0;
    pub const FLAG_COVERED: u32 = 1 << 1;
    pub const FLAG_ENQUEUED: u32 = 1 << 2;
    pub const FLAG_FROZEN: u32 = 1 << 3;
    pub const FLAG_GARBAGE: u32 = 1 << 4;
    pub const FLAG_GATE: u32 = 1 << 5;
    pub const FLAG_HYPER: u32 = 1 << 6;
    pub const FLAG_INSTANTIATED: u32 = 1 << 7;
    pub const FLAG_MOVED: u32 = 1 << 8;
    pub const FLAG_REASON: u32 = 1 << 9;
    pub const FLAG_REDUNDANT: u32 = 1 << 10;
    pub const FLAG_TRANSRED: u32 = 1 << 11;
    pub const FLAG_SUBSUME: u32 = 1 << 12;
    pub const FLAG_SWEPT: u32 = 1 << 13;
    pub const FLAG_FLUSHED: u32 = 1 << 14;
    pub const FLAG_VIVIFIED: u32 = 1 << 15;
    pub const FLAG_VIVIFY: u32 = 1 << 16;

    pub fn conditioned(&self) -> bool {
        self.flags & Self::FLAG_CONDITIONED != 0
    }
    pub fn set_conditioned(&mut self, v: bool) {
        if v { self.flags |= Self::FLAG_CONDITIONED } else { self.flags &= !Self::FLAG_CONDITIONED }
    }
    pub fn covered(&self) -> bool {
        self.flags & Self::FLAG_COVERED != 0
    }
    pub fn set_covered(&mut self, v: bool) {
        if v { self.flags |= Self::FLAG_COVERED } else { self.flags &= !Self::FLAG_COVERED }
    }
    pub fn enqueued(&self) -> bool {
        self.flags & Self::FLAG_ENQUEUED != 0
    }
    pub fn set_enqueued(&mut self, v: bool) {
        if v { self.flags |= Self::FLAG_ENQUEUED } else { self.flags &= !Self::FLAG_ENQUEUED }
    }
    pub fn frozen(&self) -> bool {
        self.flags & Self::FLAG_FROZEN != 0
    }
    pub fn set_frozen(&mut self, v: bool) {
        if v { self.flags |= Self::FLAG_FROZEN } else { self.flags &= !Self::FLAG_FROZEN }
    }
    pub fn garbage(&self) -> bool {
        self.flags & Self::FLAG_GARBAGE != 0
    }
    pub fn set_garbage(&mut self, v: bool) {
        if v { self.flags |= Self::FLAG_GARBAGE } else { self.flags &= !Self::FLAG_GARBAGE }
    }
    pub fn gate(&self) -> bool {
        self.flags & Self::FLAG_GATE != 0
    }
    pub fn set_gate(&mut self, v: bool) {
        if v { self.flags |= Self::FLAG_GATE } else { self.flags &= !Self::FLAG_GATE }
    }
    pub fn hyper(&self) -> bool {
        self.flags & Self::FLAG_HYPER != 0
    }
    pub fn set_hyper(&mut self, v: bool) {
        if v { self.flags |= Self::FLAG_HYPER } else { self.flags &= !Self::FLAG_HYPER }
    }
    pub fn instantiated(&self) -> bool {
        self.flags & Self::FLAG_INSTANTIATED != 0
    }
    pub fn set_instantiated(&mut self, v: bool) {
        if v { self.flags |= Self::FLAG_INSTANTIATED } else { self.flags &= !Self::FLAG_INSTANTIATED }
    }
    pub fn moved(&self) -> bool {
        self.flags & Self::FLAG_MOVED != 0
    }
    pub fn set_moved(&mut self, v: bool) {
        if v { self.flags |= Self::FLAG_MOVED } else { self.flags &= !Self::FLAG_MOVED }
    }
    pub fn reason(&self) -> bool {
        self.flags & Self::FLAG_REASON != 0
    }
    pub fn set_reason(&mut self, v: bool) {
        if v { self.flags |= Self::FLAG_REASON } else { self.flags &= !Self::FLAG_REASON }
    }
    pub fn redundant(&self) -> bool {
        self.flags & Self::FLAG_REDUNDANT != 0
    }
    pub fn set_redundant(&mut self, v: bool) {
        if v { self.flags |= Self::FLAG_REDUNDANT } else { self.flags &= !Self::FLAG_REDUNDANT }
    }
    pub fn transred(&self) -> bool {
        self.flags & Self::FLAG_TRANSRED != 0
    }
    pub fn set_transred(&mut self, v: bool) {
        if v { self.flags |= Self::FLAG_TRANSRED } else { self.flags &= !Self::FLAG_TRANSRED }
    }
    pub fn subsume(&self) -> bool {
        self.flags & Self::FLAG_SUBSUME != 0
    }
    pub fn set_subsume(&mut self, v: bool) {
        if v { self.flags |= Self::FLAG_SUBSUME } else { self.flags &= !Self::FLAG_SUBSUME }
    }
    pub fn swept(&self) -> bool {
        self.flags & Self::FLAG_SWEPT != 0
    }
    pub fn set_swept(&mut self, v: bool) {
        if v { self.flags |= Self::FLAG_SWEPT } else { self.flags &= !Self::FLAG_SWEPT }
    }
    pub fn flushed(&self) -> bool {
        self.flags & Self::FLAG_FLUSHED != 0
    }
    pub fn set_flushed(&mut self, v: bool) {
        if v { self.flags |= Self::FLAG_FLUSHED } else { self.flags &= !Self::FLAG_FLUSHED }
    }
    pub fn vivified(&self) -> bool {
        self.flags & Self::FLAG_VIVIFIED != 0
    }
    pub fn set_vivified(&mut self, v: bool) {
        if v { self.flags |= Self::FLAG_VIVIFIED } else { self.flags &= !Self::FLAG_VIVIFIED }
    }
    pub fn vivify(&self) -> bool {
        self.flags & Self::FLAG_VIVIFY != 0
    }
    pub fn set_vivify(&mut self, v: bool) {
        if v { self.flags |= Self::FLAG_VIVIFY } else { self.flags &= !Self::FLAG_VIVIFY }
    }

    /// The arena copy of this clause ('copy' in the C++ union).
    /// Only valid while `moved()` (see the header comment); the
    /// storage is the `id` word reinterpreted as a pointer.
    pub fn copy(&self) -> *mut Clause {
        debug_assert!(self.moved());
        self.id as usize as *mut Clause
    }

    /// Store the arena copy of this clause in the `id` word
    /// (overwriting `id`, as the C++ union does); callers set
    /// `moved` right after ('copy_clause' in 'collect.rs').
    pub fn set_copy(&mut self, dst: *mut Clause) {
        debug_assert!(!self.moved());
        self.id = dst as usize as i64;
        // 'copy_clause' memcpy'd this clause's header to 'dst' first, so
        // the copy's 'lit_ptr' still points into this clause's
        // allocation.  Rebase it on the copy's own inline literals:
        // 'dst' carries the arena allocation's provenance, which is what
        // 'lit_ptr' must have for 'lits()'/'lits_mut()' on the copy.
        unsafe {
            (*dst).lit_ptr = (dst as *mut u8).add(Self::HEADER_SIZE) as *mut i32;
        }
    }

    // Physical allocation size for a clause with 'cap' literal slots:
    // header plus inline literals, 8-byte aligned (the arena slot
    // stride uses the same formula with 'cap == size' at copy time).
    pub fn alloc_bytes_for_cap(cap: usize) -> usize {
        debug_assert_eq!(std::mem::align_of::<Clause>(), 8);
        debug_assert_eq!(Self::HEADER_SIZE % 8, 0);
        align(Self::HEADER_SIZE + cap * std::mem::size_of::<i32>(), 8)
    }

    /// The live literals, stored inline right behind the header.
    ///
    /// The slice is built from the stored 'lit_ptr' (whose provenance
    /// covers the whole allocation), not from 'self': reading the
    /// pointer field is in bounds of the header reference, while
    /// `(self as *const Self).add(1)` would be outside its retag.
    pub fn lits(&self) -> &[i32] {
        unsafe { std::slice::from_raw_parts(self.lit_ptr, self.size.max(0) as usize) }
    }

    /// The live literals as a mutable slice (bounded by 'size';
    /// shrinking only lowers 'size', dead slots up to 'cap' are
    /// never exposed).
    pub fn lits_mut(&mut self) -> &mut [i32] {
        unsafe { std::slice::from_raw_parts_mut(self.lit_ptr, self.size.max(0) as usize) }
    }

    pub fn lit(&self, i: usize) -> i32 {
        self.lits()[i]
    }

    pub fn set_lit(&mut self, i: usize, v: i32) {
        self.lits_mut()[i] = v;
    }

    /// Copy 'new_lits' over the front of the inline literals.  The
    /// caller keeps ownership of 'size' bookkeeping (as the old
    /// 'Vec' assignment sites did, followed by 'shrink_clause').
    pub fn replace_lits(&mut self, new_lits: &[i32]) {
        debug_assert!(new_lits.len() <= self.cap.max(0) as usize);
        debug_assert!(new_lits.len() <= self.size.max(0) as usize);
        self.lits_mut()[..new_lits.len()].copy_from_slice(new_lits);
    }

    /// Allocate a clause (header plus inline literals) in a single
    /// allocation and return its pointer.  Replaces the old
    /// 'Box::new(Clause::new(...))' constructor (a second allocation
    /// for the literals 'Vec', plus a clone of the caller's buffer).
    pub fn new_alloc(id: i64, redundant: bool, glue: i32, literals: &[i32]) -> *mut Clause {
        let size = literals.len() as i32;
        // Upstream 'new_clause' (legacy/src/clause.cpp:85): glue >= size
        // is capped to size - 1.
        let glue = if glue >= size { size - 1 } else { glue };
        let cap = size;
        let layout =
            std::alloc::Layout::from_size_align(Self::alloc_bytes_for_cap(cap as usize), 8)
                .unwrap();
        let ptr = unsafe { std::alloc::alloc(layout) } as *mut Clause;
        if ptr.is_null() {
            std::alloc::handle_alloc_error(layout);
        }
        unsafe {
            // Derived from the allocation base 'ptr', so 'lit_ptr' has
            // provenance for the whole allocation (header and inline
            // literals), unlike a pointer derived from a '&Clause'.
            let lit_ptr = (ptr as *mut u8).add(Self::HEADER_SIZE) as *mut i32;
            std::ptr::write(
                ptr,
                Clause {
                    id,
                    used: 0,
                    flags: if redundant { Self::FLAG_REDUNDANT } else { 0 },
                    glue,
                    size,
                    pos: 2,
                    cap,
                    lit_ptr,
                },
            );
            if cap > 0 {
                std::ptr::copy_nonoverlapping(literals.as_ptr(), lit_ptr, cap as usize);
            }
        }
        ptr
    }

    /// Free a heap allocation made by 'new_alloc' (never an arena
    /// slot: arena memory is reclaimed in bulk by the arena).
    ///
    /// # Safety
    /// 'ptr' must come from 'new_alloc' and not have been freed.
    pub unsafe fn free_alloc(ptr: *mut Clause) {
        if ptr.is_null() {
            return;
        }
        let cap = (*ptr).cap.max(0) as usize;
        let layout = std::alloc::Layout::from_size_align(Self::alloc_bytes_for_cap(cap), 8)
            .unwrap();
        std::alloc::dealloc(ptr as *mut u8, layout);
    }

    pub fn bytes(size: usize) -> usize {
        // Memory sanitizer insists 8 byte aligned.
        debug_assert!(size > 1);
        // C++-equivalent accounting: the C++ 'Clause' header is 24 bytes
        // (8-byte id/copy union, bitfields, glue/size/pos) with literals
        // in a flexible array member behind it, aligned to 8.  This is
        // deliberately decoupled from the physical Rust header
        // ('HEADER_SIZE', 40 bytes: the C++ layout plus the 'cap' word,
        // 'lit_ptr' and alignment): it is the measure used for
        // 'garbage_bytes'/'collected' statistics (added in
        // 'mark_garbage', subtracted in 'delete_clause', both via this
        // function) and for the arena 'moved_bytes' scheduling totals
        // in 'copy_non_garbage_clauses', for parity with C++.
        // The physical allocation/arena slot size is
        // 'alloc_bytes_for_cap' (see 'copy_clause' in 'collect.rs').
        align(24 + size * std::mem::size_of::<i32>(), 8)
    }

    pub fn bytes_instance(&self) -> usize {
        Clause::bytes(self.size as usize)
    }

    pub fn begin(&self) -> &[i32] {
        self.lits()
    }

    pub fn end(&self) -> &[i32] {
        self.lits()
    }

    pub fn collect(&self) -> bool {
        !self.reason() && self.garbage()
    }

    pub fn binary(&self) -> bool {
        self.size == 2
    }
}

/// Non-owning, non-null handle to a `Clause` (the Rust analogue of a
/// C++ `Clause *`).
///
/// The solver passes clause pointers around everywhere (clause vectors,
/// arenas, watch lists, reasons), so this newtype is the safe facade for
/// accessing one once its validity is established:
///
/// * `from_raw` is `unsafe`: the caller vouches that the pointer is
///   non-null, aligned and points to a live `Clause`, and that the access
///   rights of the operations performed through the handle are held.
/// * Every accessor is safe and `#[inline(always)]`; the dereference is
///   hidden here instead of at each call site.  Accessors are
///   index-based (`lit`, `lits_iter`) or return scalars: no reference
///   with an invented `'static` lifetime is exposed.
///
/// It deliberately carries no lifetime: clause lifetimes are managed
/// manually (arena plus garbage collection), exactly as in the C++ code.
#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(transparent)]
pub struct ClauseRef(std::ptr::NonNull<Clause>);

impl ClauseRef {
    /// # Safety
    /// `ptr` must be non-null, aligned and point to a live `Clause`.
    #[inline(always)]
    pub unsafe fn from_raw(ptr: *mut Clause) -> Self {
        debug_assert!(!ptr.is_null());
        ClauseRef(std::ptr::NonNull::new_unchecked(ptr))
    }

    /// # Safety
    /// Same requirements as `from_raw`.
    #[inline(always)]
    pub unsafe fn from_const(ptr: *const Clause) -> Self {
        debug_assert!(!ptr.is_null());
        ClauseRef(std::ptr::NonNull::new_unchecked(ptr as *mut Clause))
    }

    #[inline(always)]
    pub fn as_ptr(self) -> *mut Clause {
        self.0.as_ptr()
    }

    #[inline(always)]
    pub fn as_const_ptr(self) -> *const Clause {
        self.0.as_ptr() as *const Clause
    }

    /// The clause header for immediate field access.
    ///
    /// # Invariant
    /// The returned reference must not be held across a solver call: the
    /// clause can be moved or freed by garbage collection while a
    /// `ClauseRef` handle still exists.  This is private; only the short
    /// accessors below use it.
    #[inline(always)]
    fn header<'a>(self) -> &'a Clause {
        // SAFETY: `ClauseRef` points to a live clause (type invariant);
        // the borrow is confined to the accessor that calls this.
        unsafe { &*self.0.as_ptr() }
    }

    #[inline(always)]
    pub fn size(self) -> i32 {
        self.header().size
    }

    #[inline(always)]
    pub fn binary(self) -> bool {
        self.size() == 2
    }

    #[inline(always)]
    pub fn id(self) -> i64 {
        self.header().id
    }

    #[inline(always)]
    pub fn glue(self) -> i32 {
        self.header().glue
    }

    #[inline(always)]
    pub fn pos(self) -> i32 {
        self.header().pos
    }

    /// Save the watch-replacement position (the only header field the
    /// propagation loop writes; like the C++ raw pointer write it does
    /// not create a `&mut Clause` that could invalidate a live literal
    /// pointer).
    #[inline(always)]
    pub fn set_pos(self, pos: i32) {
        // SAFETY: `ClauseRef` points to a live clause (type invariant).
        unsafe { (*self.0.as_ptr()).pos = pos }
    }

    #[inline(always)]
    pub fn garbage(self) -> bool {
        self.header().garbage()
    }

    #[inline(always)]
    pub fn redundant(self) -> bool {
        self.header().redundant()
    }

    #[inline(always)]
    pub fn transred(self) -> bool {
        self.header().transred()
    }

    #[inline(always)]
    pub fn conditioned(self) -> bool {
        self.header().conditioned()
    }

    #[inline(always)]
    pub fn instantiated(self) -> bool {
        self.header().instantiated()
    }

    #[inline(always)]
    pub fn gate(self) -> bool {
        self.header().gate()
    }

    #[inline(always)]
    pub fn frozen(self) -> bool {
        self.header().frozen()
    }

    #[inline(always)]
    pub fn covered(self) -> bool {
        self.header().covered()
    }

    #[inline(always)]
    pub fn subsume(self) -> bool {
        self.header().subsume()
    }

    #[inline(always)]
    pub fn used(self) -> u32 {
        self.header().used
    }

    #[inline(always)]
    pub fn swept(self) -> bool {
        self.header().swept()
    }

    #[inline(always)]
    pub fn flags(self) -> u32 {
        self.header().flags
    }

    #[inline(always)]
    pub fn vivify(self) -> bool {
        self.header().vivify()
    }

    #[inline(always)]
    pub fn vivified(self) -> bool {
        self.header().vivified()
    }

    #[inline(always)]
    pub fn hyper(self) -> bool {
        self.header().hyper()
    }

    #[inline(always)]
    pub fn reason(self) -> bool {
        self.header().reason()
    }

    #[inline(always)]
    pub fn moved(self) -> bool {
        self.header().moved()
    }

    #[inline(always)]
    pub fn flushed(self) -> bool {
        self.header().flushed()
    }

    #[inline(always)]
    pub fn collect(self) -> bool {
        self.header().collect()
    }

    #[inline(always)]
    pub fn bytes_instance(self) -> usize {
        self.header().bytes_instance()
    }

    /// The arena copy of a moved clause ('copy' in the C++ union; only
    /// valid while `moved()`).
    #[inline(always)]
    pub fn copy(self) -> ClauseRef {
        // SAFETY: `copy()` is only valid while `moved()` (caller
        // invariant); the arena copy is a live clause as well.
        unsafe { ClauseRef::from_raw(self.header().copy()) }
    }

    /// Raw pointer to the first live literal (the FAM base).  Using the
    /// pointer is unsafe: the caller must stay within `size()` and keep
    /// the clause alive, and must not hold it across a mutation of the
    /// clause's header.
    #[inline(always)]
    pub fn lits_ptr(self) -> *mut i32 {
        // The stored pointer carries the allocation's provenance, so
        // this stays valid even when `self` was built from a pointer
        // with a narrower tag (see `Clause::lit_ptr`).
        self.header().lit_ptr
    }

    /// The `i`-th live literal.
    ///
    /// The bounds check is a `debug_assert` (as in `var`/`var_mut`): the
    /// callers are solver-internal loops that already establish
    /// `i < size()`; release builds get the plain FAM load the raw
    /// pointer access had.
    #[inline(always)]
    pub fn lit(self, i: usize) -> i32 {
        debug_assert!(i < self.size().max(0) as usize, "clause literal out of bounds");
        // SAFETY: `i < size` (debug-asserted invariant) and exactly `size`
        // literals are live.
        unsafe { *self.header().lits().as_ptr().add(i) }
    }

    /// Iterator over the live literals.  It snapshots the literal range
    /// (like the C++ `begin()`/`end()` pair) instead of borrowing, so it
    /// stays valid while the solver is mutated, provided the clause is
    /// not freed in between (a `ClauseRef` invariant).
    #[inline(always)]
    pub fn lits_iter(self) -> ClauseLits {
        let range = self.header().lits().as_ptr_range();
        ClauseLits { next: range.start, end: range.end }
    }
}

/// Iterator over the live literals of a clause, see
/// [`ClauseRef::lits_iter`].
#[derive(Clone, Copy)]
pub struct ClauseLits {
    next: *const i32,
    end: *const i32,
}

impl Iterator for ClauseLits {
    type Item = i32;

    #[inline(always)]
    fn next(&mut self) -> Option<i32> {
        if self.next == self.end {
            return None;
        }
        unsafe {
            // SAFETY: `next < end` and `[next, end)` are live literals of
            // the clause the iterator was created from.
            let lit = *self.next;
            self.next = self.next.add(1);
            Some(lit)
        }
    }

    #[inline(always)]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let remaining = (self.end as usize - self.next as usize) / std::mem::size_of::<i32>();
        (remaining, Some(remaining))
    }
}

impl ExactSizeIterator for ClauseLits {}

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

// Must fit into the 'used' header field ('max_used' in C++).
pub const MAX_USED: u32 = 31;

impl Internal {
    /// Signed marking of all literals of a clause ('mark (Clause *)' in C++).
    pub fn mark_clause_literals(&mut self, c: *mut Clause) {
        // SAFETY: 'c' is a live clause owned by the solver.  Iteration
        // does not create a reference across 'mark_lit' (which does not
        // mutate or reallocate this clause).
        let c = unsafe { ClauseRef::from_raw(c) };
        for lit in c.lits_iter() {
            self.mark_lit(lit);
        }
    }

    /// ('unmark (Clause *)' in C++)
    pub fn unmark_clause_literals(&mut self, c: *mut Clause) {
        // SAFETY: as in 'mark_clause_literals'.
        let c = unsafe { ClauseRef::from_raw(c) };
        for lit in c.lits_iter() {
            self.unmark_lit(lit);
        }
    }

    /// ('mark2 (Clause *)' in legacy/src/clause.cpp; canonical home,
    /// formerly identical private 'block_'/'vivify_' copies.  Clearing
    /// is via the signed 'unmark_clause_literals' above, whose write of
    /// 0 to the 'marks' byte also clears the 'mark2' bits.)
    pub fn mark2_clause_literals(&mut self, c: *mut Clause) {
        // SAFETY: as in 'mark_clause_literals'.
        let c = unsafe { ClauseRef::from_raw(c) };
        for lit in c.lits_iter() {
            self.mark2_lit(lit);
        }
    }

    /// We monitor the maximum size and glue of clauses during 'reduce' and
    /// thus can predict if a redundant extended clause is likely to be kept
    /// in the next 'reduce' phase ('likely_to_be_kept_clause' in C++).
    pub fn likely_to_be_kept_clause(&self, c: *const Clause) -> bool {
        // SAFETY: 'c' is a live clause (upstream takes 'Clause *').
        let c = unsafe { ClauseRef::from_const(c) };
        if !c.redundant() {
            return true;
        }
        if c.glue() <= self.tier2[0] {
            return true;
        }
        if c.glue() > self.lim.keptglue {
            return false;
        }
        if c.size() > self.lim.keptsize {
            return false;
        }
        true
    }

    /// Mark the literals of an added or shrunken clause ('mark_added
    /// (int lit, int size, bool redundant)' in C++).
    pub fn mark_added_literal(&mut self, lit: i32, size: i32, redundant: bool) {
        self.mark_subsume(lit);
        if size == 3 {
            self.mark_ternary(lit);
        }
        if !redundant {
            self.mark_block(lit);
        }
        if !redundant || size == 2 {
            self.mark_factor(lit);
        }
    }

    /// ('mark_added (Clause *)' in C++)
    pub fn mark_added_clause(&mut self, c: *mut Clause) {
        // SAFETY: 'c' is a live clause owned by the solver;
        // 'mark_added_literal' only marks variables, it does not mutate
        // (or reallocate) this clause's literals.
        let c = unsafe { ClauseRef::from_raw(c) };
        let (size, redundant) = (c.size(), c.redundant());
        crate::LOG!(c.as_ptr(), "marking added");
        debug_assert!(self.likely_to_be_kept_clause(c.as_const_ptr()));
        for lit in c.lits_iter() {
            self.mark_added_literal(lit, size, redundant);
        }
    }

    /// Allocate a new clause with the literals of the global 'clause'
    /// ('new_clause' in C++ with the default 'new_id = 0').
    ///
    /// Upstream 'new_clause(red, glue, new_id)' uses the explicit
    /// 'new_id' when it is non-zero and otherwise allocates
    /// '++clause_id' (legacy/src/clause.cpp line 92).  The explicit
    /// form is used by 'add_new_original_clause' (ported in
    /// 'solver.rs' as 'solver_add_new_original_clause'), which is
    /// also the finish path for restored clauses
    /// ('Internal::finish_added_clause_with_id' with 'restore =
    /// true' in legacy/src/internal.cpp, called from 'restore.rs'
    /// here with the clause's original id): it passes the
    /// pre-allocated / restored id explicitly via
    /// 'new_clause_with_id' below, so the internal clause id
    /// always equals the proof id.  In particular a
    /// non-shortened restored clause carries its restored id,
    /// while a shortened one carries the fresh '++clause_id' its
    /// derived proof line was emitted with.  This two-argument
    /// form therefore always allocates a fresh id, exactly as
    /// upstream; it must not guess an id from the 'original'
    /// buffer, since that buffer does not retain the restored
    /// clause's id and guessing would make the internal id
    /// differ from the proof id (breaking LRAT chains that
    /// reference restored clauses).
    pub fn new_clause(&mut self, red: bool, glue: i32) -> *mut Clause {
        self.new_clause_with_id(red, glue, 0)
    }

    /// ('new_clause' in C++ with an explicit 'new_id'; zero means
    /// allocate '++clause_id'.)
    pub fn new_clause_with_id(&mut self, red: bool, glue: i32, new_id: i64) -> *mut Clause {
        let size = self.clause.len() as i32;
        debug_assert!(size >= 2);
        let glue = if glue >= size { size - 1 } else { glue };

        let id = if new_id != 0 {
            new_id
        } else {
            self.clause_id += 1;
            self.clause_id
        };

        // Single allocation: header plus a copy of the literals of
        // the global 'clause' buffer written inline behind it.
        let ptr = Clause::new_alloc(id, red, glue, &self.clause);

        self.stats.clauses_now_total += 1;
        self.stats.clauses += 1;

        if red {
            self.stats.clauses_now_red += 1;
            self.stats.clauses_redundant += 1;
        } else {
            self.stats.irredundant_literals += size as i64;
            self.stats.clauses_now_irr += 1;
            self.stats.clauses_irredundant += 1;
        }

        if size == 2 {
            self.new_binary_since_dedup = true;
        }

        self.clauses.push(ptr);
        crate::LOG!(ptr, "new clause");

        if self.likely_to_be_kept_clause(ptr) {
            self.mark_added_clause(ptr);
        }

        ptr
    }

    /// Makes a redundant clause irredundant and update the statistics
    /// ('make_irredundant' in legacy/src/clause.cpp).
    pub fn make_irredundant(&mut self, subsuming: *mut Clause) {
        // SAFETY: 'subsuming' is a live clause owned by the solver and
        // exclusively accessed here for the header update.
        let subsuming = unsafe { &mut *subsuming };
        debug_assert!(subsuming.redundant());
        debug_assert!(!subsuming.garbage());
        crate::LOG!("turning redundant subsuming clause into irredundant clause");
        subsuming.set_redundant(false);
        if self.proof != 0 {
            let proof = self.proof as *mut crate::proof::Proof;
            let id = subsuming.id;
            unsafe { (*proof).strengthen(id) };
        }
        self.stats.clauses_now_irr += 1;
        self.stats.clauses_irredundant += 1;
        self.stats.irredundant_literals += subsuming.size as i64;
        debug_assert!(self.stats.clauses_now_red > 0);
        self.stats.clauses_now_red -= 1;
        debug_assert!(self.stats.clauses_redundant > 0);
        self.stats.clauses_redundant -= 1;
        // ... and keep 'stats.clauses'.
    }

    /// Add a new clause with same glue and redundancy as 'orig' but literals
    /// are assumed to be in the global 'clause' buffer ('new_clause_as' in
    /// legacy/src/clause.cpp).
    pub fn new_clause_as(&mut self, orig: *const Clause) -> *mut Clause {
        if self.external != 0 {
            // TODO: external->check_learned_clause ();
        }
        let (new_glue, redundant) = unsafe { ((*orig).glue, (*orig).redundant()) };
        let res = self.new_clause(redundant, new_glue);
        if self.proof != 0 {
            let proof = self.proof as *mut crate::proof::Proof;
            let chain = self.lrat_chain.clone();
            unsafe { (*proof).add_derived_clause_clause(res, &chain) };
        }
        debug_assert!(self.watching());
        self.watch_clause(res);
        res
    }

    /// Add learned new clause during conflict analysis and watch it.
    /// Requires that the clause is at least of size 2, and the first two
    /// literals are assigned at the highest decision level
    /// ('new_learned_redundant_clause' in C++).
    pub fn new_learned_redundant_clause(&mut self, glue: i32) -> *mut Clause {
        debug_assert!(self.clause.len() > 1);
        #[cfg(debug_assertions)]
        {
            let c0 = self.clause[0];
            let c1 = self.clause[1];
            for i in 2..self.clause.len() {
                let lit = self.clause[i];
                debug_assert!(self.var(c0).level >= self.var(lit).level);
                debug_assert!(self.var(c1).level >= self.var(lit).level);
            }
        }
        if self.external != 0 {
            // TODO: external->check_learned_clause ();
        }
        let res = self.new_clause(true, glue);
        if self.proof != 0 {
            let proof = self.proof as *mut crate::proof::Proof;
            let chain = self.lrat_chain.clone();
            unsafe { (*proof).add_derived_clause_clause(res, &chain) };
        }
        debug_assert!(self.watching());
        self.watch_clause(res);
        res
    }

    /// Add hyper binary resolved clause during probing ('new_hyper_binary_resolved_clause' in
    /// legacy/src/clause.cpp; formerly a private copy in 'probe.rs').
    pub fn new_hyper_binary_resolved_clause(&mut self, red: bool, glue: i32) -> *mut Clause {
        // external->check_learned_clause (); not ported yet.
        let res = self.new_clause(red, glue);
        if self.proof != 0 {
            let proof = self.proof as *mut crate::proof::Proof;
            let chain = self.lrat_chain.clone();
            unsafe { (*proof).add_derived_clause_clause(res, &chain) };
        }
        debug_assert!(self.watching());
        self.watch_clause(res);
        res
    }

    /// Add hyper ternary resolved clause during 'ternary'
    /// ('new_hyper_ternary_resolved_clause' in legacy/src/clause.cpp;
    /// formerly a private copy in 'ternary.rs').  Deliberately distinct
    /// from 'new_hyper_binary_resolved_clause' above: the glue is the
    /// resolvent size and the clause is not watched here (ternary
    /// resolution runs on occurrence lists and watches are reconnected
    /// by 'ternary' afterwards).
    pub fn new_hyper_ternary_resolved_clause(&mut self, red: bool) -> *mut Clause {
        let size = self.clause.len() as i32;
        let res = self.new_clause(red, size);
        if self.proof != 0 {
            let proof = self.proof as *mut crate::proof::Proof;
            let chain = self.lrat_chain.clone();
            unsafe { (*proof).add_derived_clause_clause(res, &chain) };
        }
        debug_assert!(!self.watching());
        res
    }

    /// Add a resolved clause during resolution, e.g., bounded variable
    /// elimination, but do not connect its occurrences here
    /// ('new_resolved_irredundant_clause' in legacy/src/clause.cpp;
    /// formerly private copies in 'elim.rs'/'elimfast.rs').
    pub fn new_resolved_irredundant_clause(&mut self) -> *mut Clause {
        let res = self.new_clause(false, 0);
        if self.proof != 0 {
            let proof = self.proof as *mut crate::proof::Proof;
            unsafe { (*proof).add_derived_clause_clause(res, &self.lrat_chain) };
        }
        debug_assert!(!self.watching());
        res
    }

    /// Promote the glue of a clause, possibly moving it to another tier
    /// ('promote_clause' in C++).
    pub fn promote_clause(&mut self, c: *mut Clause, new_glue: i32) {
        debug_assert!(unsafe { (*c).redundant() });
        debug_assert!(new_glue != 0);
        let tier1limit = self.tier1[0];
        let tier2limit = std::cmp::max(tier1limit, self.tier2[0]);
        if !unsafe { (*c).redundant() } {
            return;
        }
        if unsafe { (*c).hyper() } {
            return;
        }
        let old_glue = unsafe { (*c).glue };
        if new_glue >= old_glue {
            return;
        }
        unsafe { (*c).used = MAX_USED };
        if old_glue > tier1limit && new_glue <= tier1limit {
            crate::LOG!(c, "promoting with new glue {} to tier1", new_glue);
            self.stats.clause_promoted_tier1 += 1;
        } else if old_glue > tier2limit && new_glue <= tier2limit {
            crate::LOG!(c, "promoting with new glue {} to tier2", new_glue);
            self.stats.clause_promoted_tier2 += 1;
        } else if old_glue <= tier2limit {
            crate::LOG!(c, "keeping with new glue {} in tier2", new_glue);
        } else {
            crate::LOG!(c, "keeping with new glue {} in tier3", new_glue);
        }
        self.stats.clause_improved_glue += 1;
        unsafe { (*c).glue = new_glue };
    }

    /// Like 'promote_clause' but without resetting 'used' ('promote_clause_glue_only' in C++).
    pub fn promote_clause_glue_only(&mut self, c: *mut Clause, new_glue: i32) {
        debug_assert!(unsafe { (*c).redundant() });
        debug_assert!(new_glue != 0);
        if unsafe { (*c).hyper() } {
            return;
        }
        let old_glue = unsafe { (*c).glue };
        let tier1limit = self.tier1[0];
        let tier2limit = std::cmp::max(tier1limit, self.tier2[0]);
        if new_glue >= old_glue {
            return;
        }
        if new_glue <= tier1limit {
            crate::LOG!(c, "promoting with new glue {} to tier1", new_glue);
            self.stats.clause_promoted_tier1 += 1;
        } else if old_glue > tier2limit && new_glue <= tier2limit {
            crate::LOG!(c, "promoting with new glue {} to tier2", new_glue);
            self.stats.clause_promoted_tier2 += 1;
        } else if old_glue <= tier2limit {
            crate::LOG!(c, "keeping with new glue {} in tier2", new_glue);
        } else {
            crate::LOG!(c, "keeping with new glue {} in tier3", new_glue);
        }
        self.stats.clause_improved_glue += 1;
        unsafe { (*c).glue = new_glue };
    }

    /// Shrinking a clause, e.g., removing one or more literals, requires to
    /// fix the 'pos' field, if it exists and points after the new last
    /// literal.  We also have to adjust the global statistics counter of
    /// irredundant literals for irredundant clauses, and also adjust the
    /// glue value of redundant clauses if the size becomes smaller than the
    /// glue.  Also mark the literals in the resulting clause as 'added'.
    /// The result is the number of (aligned) removed bytes, resulting from
    /// shrinking the clause ('shrink_clause' in C++).
    pub fn shrink_clause(&mut self, c: *mut Clause, new_size: i32) -> usize {
        let id = unsafe { (*c).id };
        if self.opts.check != 0 && self.is_external_forgettable(id) {
            self.mark_garbage_external_forgettable(id);
        }
        debug_assert!(new_size >= 2);
        let old_size = unsafe { (*c).size };
        debug_assert!(new_size < old_size);

        unsafe {
            if (*c).pos >= new_size {
                (*c).pos = 2;
            }
            // Only the live size shrinks; the allocation (and its
            // 'cap') is unchanged, dead literals are simply no
            // longer exposed by 'lits()'.
            (*c).size = new_size;
        }

        let old_bytes = Clause::bytes(old_size as usize);
        let new_bytes = Clause::bytes(new_size as usize);
        let res = old_bytes - new_bytes;

        let (redundant, size, glue) = unsafe { ((*c).redundant(), (*c).size, (*c).glue) };
        if redundant {
            self.promote_clause_glue_only(c, std::cmp::min(size - 1, glue));
        } else {
            let delta_size = (old_size - new_size) as i64;
            debug_assert!(self.stats.irredundant_literals >= delta_size);
            self.stats.irredundant_literals -= delta_size;
        }

        if self.likely_to_be_kept_clause(c) {
            self.mark_added_clause(c);
        }

        res
    }

    /// Mark the variables of an irredundant clause to 'have been removed',
    /// which will trigger these variables to be considered again in the
    /// next bounded variable elimination phase ('mark_removed (Clause *,
    /// int)' in C++).
    pub fn mark_removed_clause(&mut self, c: *mut Clause, except: i32) {
        crate::LOG!(c, "marking removed");
        debug_assert!(!unsafe { (*c).redundant() });
        let size = unsafe { (*c).size } as usize;
        for i in 0..size {
            let lit = unsafe { (*c).lits()[i] };
            if lit != except {
                self.mark_removed(lit);
            }
        }
    }

    /// We want to eagerly update statistics as soon clauses are marked
    /// garbage.  Otherwise 'report' for instance gives wrong numbers after
    /// 'subsume' before the next 'reduce'.  Thus we factored out marking
    /// and accounting for garbage clauses ('mark_garbage' in C++).
    pub fn mark_garbage(&mut self, c: *mut Clause) {
        debug_assert!(!unsafe { (*c).garbage() });
        let (id, size, redundant) = unsafe { ((*c).id, (*c).size, (*c).redundant()) };

        // Delay tracing deletion of binary clauses.  See the discussion in
        // 'delete_clause' and also in 'propagate'.
        //
        if self.proof != 0 && (size != 2 || !self.watching()) {
            unsafe { (*c).set_flushed(true) };
            let proof = self.proof as *mut crate::proof::Proof;
            unsafe { (*proof).delete_clause_ptr(c) };
        }

        // Because of the internal model checking, external forgettable
        // clauses must be marked as removed already upon mark_garbage, can
        // not wait until actual deletion.
        if self.opts.check != 0 && self.is_external_forgettable(id) {
            self.mark_garbage_external_forgettable(id);
        }

        debug_assert!(self.stats.clauses_now_total > 0);
        self.stats.clauses_now_total -= 1;

        let bytes = Clause::bytes(size as usize) as i64;
        if redundant {
            debug_assert!(self.stats.clauses_now_red > 0);
            self.stats.clauses_now_red -= 1;
        } else {
            debug_assert!(self.stats.clauses_now_irr > 0);
            self.stats.clauses_now_irr -= 1;
            debug_assert!(self.stats.irredundant_literals >= size as i64);
            self.stats.irredundant_literals -= size as i64;
            self.mark_removed_clause(c, 0);
        }
        self.stats.garbage_bytes += bytes;
        self.stats.garbage_clauses += 1;
        self.stats.garbage_literals += size as i64;
        unsafe {
            (*c).set_garbage(true);
            (*c).used = 0;
        }

        crate::LOG!(c, "marked garbage");
    }

    /// This is the 'raw' deallocation of a clause.  If the clause is in the
    /// arena nothing happens (its memory, header and inline literals
    /// alike, is reclaimed in bulk when the arena space is swapped; there
    /// is no owned 'Vec' to drop).  If the clause is not in the arena its
    /// single allocation is freed immediately with the layout recorded
    /// in its 'cap' field ('deallocate_clause' in C++).
    pub fn deallocate_clause(&mut self, c: *mut Clause) {
        crate::LOG!(c, "deallocate pointer {:p}", c);
        if self.arena.contains(c as *const std::ffi::c_void) {
            return;
        }
        unsafe { Clause::free_alloc(c) };
    }

    /// Free the memory of a (usually garbage) clause and update the
    /// statistics accordingly ('delete_clause' in C++).
    pub fn delete_clause(&mut self, c: *mut Clause) {
        crate::LOG!(c, "delete pointer {:p}", c);
        // Same 'Clause::bytes(size)' measure 'mark_garbage' added to
        // 'garbage_bytes' (clause size does not change while garbage),
        // so the assertion/subtraction below stays consistent.
        // SAFETY: 'c' is a live clause until 'deallocate_clause' below.
        let clause = unsafe { ClauseRef::from_raw(c) };
        let bytes = clause.bytes_instance() as i64;
        self.stats.collected += bytes;
        if clause.garbage() {
            debug_assert!(self.stats.garbage_bytes >= bytes);
            self.stats.garbage_bytes -= bytes;
            debug_assert!(self.stats.garbage_clauses > 0);
            self.stats.garbage_clauses -= 1;
            let size = clause.size() as i64;
            debug_assert!(self.stats.garbage_literals >= size);
            self.stats.garbage_literals -= size;

            // See the discussion in 'propagate' on avoiding to eagerly trace
            // binary clauses as deleted (produce 'd ...' lines) as soon they
            // are marked garbage.  We avoid this and only trace them as
            // deleted when they are actually deleted here.  This allows the
            // solver to propagate binary garbage clauses without producing
            // incorrect 'd' lines.  The effect from the proof perspective is
            // that the deletion of these binary clauses occurs later in the
            // proof file.
            //
            if self.proof != 0 && clause.binary() && !clause.flushed() {
                let proof = self.proof as *mut crate::proof::Proof;
                unsafe { (*proof).delete_clause_ptr(c) };
            }
        }
        self.deallocate_clause(c);
    }
}

#[cfg(test)]
mod tests {
    use crate::solver::Solver;
    use std::collections::{HashMap, HashSet};

    // Unit-propagation (RUP) check of 'clause' against the live
    // clause set: negating 'clause' must propagate to a conflict.
    fn rup(live: &HashMap<i64, Vec<i32>>, clause: &[i32]) -> bool {
        // 'assign' maps a variable to the truth value of its
        // positive literal.
        let mut assign: HashMap<i32, bool> = HashMap::new();
        for &lit in clause {
            assign.insert(lit.unsigned_abs() as i32, lit < 0);
        }
        loop {
            let mut changed = false;
            for c in live.values() {
                let mut satisfied = false;
                let mut unassigned: Vec<i32> = Vec::new();
                for &lit in c {
                    match assign.get(&(lit.unsigned_abs() as i32)) {
                        Some(&v) => {
                            if v == (lit > 0) {
                                satisfied = true;
                                break;
                            }
                        }
                        None => unassigned.push(lit),
                    }
                }
                if satisfied {
                    continue;
                }
                if unassigned.is_empty() {
                    return true;
                }
                if unassigned.len() == 1 {
                    let lit = unassigned[0];
                    assign.insert(lit.unsigned_abs() as i32, lit > 0);
                    changed = true;
                }
            }
            if !changed {
                return false;
            }
        }
    }

    // RAT check (fallback for blocked clauses): some literal of
    // 'clause' such that every resolvent with a live clause
    // containing its negation is RUP (or tautological).
    fn rat(live: &HashMap<i64, Vec<i32>>, clause: &[i32]) -> bool {
        for &pivot in clause {
            let mut ok = true;
            for d in live.values() {
                if !d.contains(&-pivot) {
                    continue;
                }
                let mut resolvent: Vec<i32> = clause
                    .iter()
                    .copied()
                    .filter(|&l| l != pivot)
                    .collect();
                for &l in d.iter().filter(|&&l| l != -pivot) {
                    if !resolvent.contains(&l) {
                        resolvent.push(l);
                    }
                }
                if resolvent.iter().any(|&l| resolvent.contains(&-l)) {
                    continue;
                }
                if !rup(live, &resolvent) {
                    ok = false;
                    break;
                }
            }
            if ok {
                return true;
            }
        }
        false
    }

    // Fully check a plain-text LRAT proof against 'cnf' (original
    // clauses implicitly numbered 1..=cnf.len() in order, as in the
    // DIMACS/reserved-ids assignment): every derived clause must
    // be RUP or RAT w.r.t. the live clauses, every chain id must
    // reference an earlier clause, and exactly one empty clause
    // must be derived.
    fn check_lrat(cnf: &[Vec<i32>], text: &str) {
        let mut clauses: HashMap<i64, Vec<i32>> = HashMap::new();
        let mut live: HashSet<i64> = HashSet::new();
        for (i, c) in cnf.iter().enumerate() {
            clauses.insert(i as i64 + 1, c.clone());
            live.insert(i as i64 + 1);
        }
        let mut derived = 0usize;
        let mut empty = 0usize;
        for line in text.lines() {
            let line = line.trim();
            if line.is_empty() {
                continue;
            }
            let toks: Vec<&str> = line.split_whitespace().collect();
            if toks.len() > 1 && toks[1] == "d" {
                for t in &toks[2..] {
                    let id: i64 = t.parse().unwrap();
                    if id == 0 {
                        break;
                    }
                    live.remove(&id);
                }
                continue;
            }
            if toks[0] == "d" {
                for t in &toks[1..] {
                    let id: i64 = t.parse().unwrap();
                    if id == 0 {
                        break;
                    }
                    live.remove(&id);
                }
                continue;
            }
            let nums: Vec<i64> = toks
                .iter()
                .map(|t| t.parse::<i64>().expect("bad LRAT token"))
                .collect();
            let id = nums[0];
            assert!(id > 0, "non-positive LRAT id: {}", line);
            assert!(
                !clauses.contains_key(&id),
                "duplicate LRAT id: {}\nfull proof:\n{}",
                line,
                text
            );
            let z = nums[1..]
                .iter()
                .position(|&v| v == 0)
                .expect("LRAT line lacks clause terminator")
                + 1;
            let clause: Vec<i32> = nums[1..z].iter().map(|&v| v as i32).collect();
            let clause = clause.as_slice();
            assert_eq!(nums.last(), Some(&0), "LRAT line lacks final 0: {}", line);
            let chain = if nums.len() > z + 1 {
                &nums[z + 1..nums.len() - 1]
            } else {
                &[]
            };
            for &ch in chain {
                assert!(
                    clauses.contains_key(&ch.abs()),
                    "LRAT chain id {} unknown: {}",
                    ch,
                    line
                );
            }
            let live_clauses: HashMap<i64, Vec<i32>> = live
                .iter()
                .map(|&cid| (cid, clauses[&cid].clone()))
                .collect();
            assert!(
                rup(&live_clauses, clause) || rat(&live_clauses, clause),
                "LRAT clause {} {:?} not RUP/RAT (chain {:?})",
                id,
                clause,
                chain
            );
            if clause.is_empty() {
                empty += 1;
            }
            clauses.insert(id, clause.to_vec());
            live.insert(id);
            derived += 1;
        }
        assert!(derived > 1, "LRAT proof not streamed ({} lines): {:?}", derived, text);
        assert_eq!(empty, 1, "expected exactly one empty clause: {:?}", text);
    }

    fn php32_cnf() -> Vec<Vec<i32>> {
        let var = |p: i32, h: i32| p * 2 + h + 1;
        let mut cnf = Vec::new();
        for p in 0..3 {
            cnf.push((0..2).map(|h| var(p, h)).collect());
        }
        for h in 0..2 {
            for p in 0..3 {
                for q in (p + 1)..3 {
                    cnf.push(vec![-var(p, h), -var(q, h)]);
                }
            }
        }
        cnf
    }

    fn solve_with_lrat(cnf: &[Vec<i32>], tag: &str, reserve: bool) -> String {
        let mut path = std::env::temp_dir();
        path.push(format!("cadical-clause-test-{}-{}.lrat", tag, std::process::id()));
        let _ = std::fs::remove_file(&path);
        let path_str = path.to_str().unwrap().to_string();
        let mut solver = Solver::new();
        assert!(solver.set("binary", 0));
        assert!(solver.set("lrat", 1));
        assert!(solver.trace_proof(&path_str));
        if reserve {
            solver.reserve_ids(cnf.len() as i64);
        }
        for clause in cnf {
            solver.clause(clause);
        }
        assert_eq!(solver.solve(), 20);
        solver.close_proof_trace(false);
        let text = std::fs::read_to_string(&path).unwrap();
        let _ = std::fs::remove_file(&path);
        text
    }

    #[test]
    fn test_lrat_proof_validates_on_php32() {
        // Regression test for the streamed LRAT proof calls in
        // 'analyze.rs' (learned unit/empty clauses) and
        // 'clause.rs' ('new_learned_redundant_clause'): before
        // them, PHP(3,2) produced only the final empty line with
        // an empty chain, which does not check.
        let cnf = php32_cnf();
        let text = solve_with_lrat(&cnf, "php32", false);
        check_lrat(&cnf, &text);
    }

    #[test]
    fn test_lrat_proof_validates_on_php32_with_reserved_ids() {
        // Same, with DIMACS-style reserved original ids
        // ('reserve_ids'): internal original clause ids must be
        // exactly the reserved ids 1..=N for LRAT chains to
        // reference the right clauses.
        let cnf = php32_cnf();
        let text = solve_with_lrat(&cnf, "php32-reserved", true);
        check_lrat(&cnf, &text);
    }

    #[test]
    fn test_lrat_proof_validates_on_units_conflict() {
        // With reserved ids (the DIMACS path): original unit
        // clauses keep ids 2 and 3 even though propagating the
        // first unit already learns the derived unit '[2]'.
        let cnf = vec![vec![1, 2], vec![-1], vec![-2]];
        let text = solve_with_lrat(&cnf, "units", true);
        check_lrat(&cnf, &text);
    }
}