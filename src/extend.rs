// Ported from legacy/src/extend.cpp and legacy/src/external.hpp
// (the declaration of the extension-stack methods).
//
// The extension data allows to reconstruct a satisfying assignment for the
// original formula after removing weakened clauses. This was pioneered by
// Niklas Soerensson in MiniSAT and for instance is described in our
// inprocessing paper, published at IJCAR'12. The first few functions are
// used to add clauses to the extension.
//
// For clauses with a single witness literal, we separate the witness
// information from the clause data. Restoration and extension are then
// driven by the 'witness_data' stack, which stores:
//    wit | blit | idx
// Here, 'wit' is the witness literal, 'blit' is a blocking literal, and
// 'idx' is the index of the first element of the corresponding clause
// record in the 'clause_data' stack. Separating witness information from
// clause data improves the average-case runtime of model extension and
// clause restoration.
//
// Clauses with multiple witness literals, i.e., a witness cube, are stored
// differently. Since the blocking literal of a single-witness clause cannot
// be zero, we use the record
//    0 | 0 | idx
// in 'witness_data' to represent a witness cube stack. Here, 'idx' is the
// index of the first element of the corresponding record in 'clause_data'.
// The record consists of the witness cube, terminated by '0', followed by
// one or more clauses sharing that witness cube. The sequence of clauses is
// itself terminated by '0'. Each clause is encoded as usual, with all its
// literals stored explicitly. The clauses within a witness cube stack are
// unordered with respect to the weakening timeline: since they belong to
// the same weakening event, their order of examination during extension and
// restoration does not matter.
//
// Clause Encoding:
// Each clause record in 'clause_data' begins with an encoded size field.
// This field stores the number of literals as well as additional metadata.
// If the number of literals is less than 2^29, the most significant bit is
// set, allowing the next two bits to be used as flags:
//  bit 30: The witness is a subset of the clause and is not stored
//          explicitly as a literal.
//  bit 29: The clause ID fits into 32 bits.
// This allows a more compact representation in the common case.
//
// Deviations from the C++ version, following other ported modules:
//  * In the C++ code these methods are members of 'External'. Since the
//    Rust port keeps the state of the external solver in 'Internal' (see
//    'restore.rs' and 'solution.rs'), they are implemented on 'Internal'
//    here. The old 'impl External' stub is dropped: 'External' is a unit
//    struct in the Rust port and has no callers, so it cannot delegate to
//    an 'Internal' anyway.
//  * 'Internal' has no 'clause_data', 'witness_data' or external 'vals'
//    fields yet (and 'internal.rs' is out of scope for this port), so the
//    three stacks live in the private 'ExtendState' struct below. It is
//    allocated lazily on first use and its pointer is stored in
//    'Internal::external', which is otherwise unused (0) in the Rust port
//    -- the analogue of 'Internal::external' pointing to the 'External'
//    object in C++. The box is leaked (never freed), as clauses are in
//    this port and 'Internal' has no 'Drop' impl. The accessors
//    'ext_clause_data', 'ext_witness_data' and 'ext_vals' expose the
//    stacks for the (future) post-3.1.0 'restore' port, which can then
//    replace this stand-in with real 'Internal' fields.
//  * The Rust 'Stats' fields keep their pre-3.1.0 names: 'weakenedlen'
//    is 'weakened_lengths'. 'weakened_cube_cls' as well as the
//    'extend_clause_blocked' / 'extend_clause_read' accumulators do not
//    exist in 'stats.rs' yet, so those updates are skipped (the local
//    'ExtendStats' counters are still maintained).
//  * 'WitnessIterator' (from 'cadical.hpp') has no canonical home in the
//    Rust port yet, so the trait is defined here.
//  * The pre-3.1.0 streaming primitives ('push_zero_on_extension_stack'
//    and friends) and the flat 'extension' stack format are retained for
//    compatibility with the already ported 'restore.rs', 'cover.rs' and
//    'condition.rs', which still produce and consume that format:
//    'extend' and the 'traverse_witnesses_*' functions first process the
//    new 'witness_data'/'clause_data' stacks (the faithful post-3.1.0
//    port below) and then, if non-empty, the flat 'extension' stack.
//    Records pushed through either API are not interleaved in time; a
//    caller is expected to use one format. The old-named
//    'push_clause_on_extension_stack', 'push_binary_clause_on_extension_stack'
//    and 'push_external_clause_and_witness_on_extension_stack' wrappers
//    delegate to the new-format implementations.  'restore.rs'
//    processes the new-format stacks first (legacy 'restore.cpp')
//    and then the flat 'extension' stack.
//  * Private copies of helpers which are not (yet) provided canonically
//    elsewhere are kept in this file with an 'extend_' prefix: the
//    external-literal marking helpers 'extend_marked'/'extend_mark'
//    (copies of the ones in 'restore.rs'/'cover.rs'), the guarded
//    externalize 'extend_guarded_externalize' (as in 'cover.rs'), and
//    'extend_ensure_external_var' (the 'External::init' stand-in needed
//    by the external-clause pushes; like 'internalize' in 'restore.rs'
//    it is best-effort and does not declare the internal variable in
//    the solver tables). For the external pushes the variable is
//    ensured before the 'abs (elit) <= max_var' assertion of the C++
//    version, so 'ext_max_var' is raised as needed.
//  * Profiling scopes are not ported ('PHASE'/'LOG' are no-op macros in
//    this port whose arguments are not evaluated). Note that the C++
//    'ExtendStats::extension_size' is never assigned before it is logged
//    in 'extend', so it stays zero here as well.

use crate::clause::Clause;
use crate::internal::Internal;

/*------------------------------------------------------------------------*/

const CLAUSE_SMALL: u32 = 1u32 << 31;
const EMBEDDED: u32 = 1u32 << 30;
const ID_LONG: u32 = 1u32 << 29;
const SIZE_MASK: u32 = (1u32 << 29) - 1;

pub(crate) fn decode_size_field(size_field: i32) -> (bool, bool, u32) {
    // In the binary clause case size can be zero but then we have the witness
    // implicit and have set the corresponding bit.
    debug_assert!(size_field != 0);

    let encoded = size_field as u32;
    let clause_small = (encoded & CLAUSE_SMALL) != 0;

    let wit_embedded = clause_small && (encoded & EMBEDDED) != 0;
    let id_long = !clause_small || (encoded & ID_LONG) != 0;
    let other_lits_size = if clause_small {
        encoded & SIZE_MASK
    } else {
        encoded
    };
    (wit_embedded, id_long, other_lits_size)
}

pub(crate) fn decode_id(clause_data: &[i32], p: usize, id_long: bool) -> i64 {
    if !id_long {
        clause_data[p + 1] as u32 as i64
    } else {
        let upper = clause_data[p + 1] as u32 as u64;
        let lower = clause_data[p + 2] as u32 as u64;
        ((upper << 32) | lower) as i64
    }
}

/// Whether an external literal is marked in a boolean map (private copy
/// of 'External::marked' from 'external.hpp', as in 'restore.rs').
fn extend_marked(map: &[bool], elit: i32) -> bool {
    debug_assert!(elit != 0);
    debug_assert!(elit != i32::MIN);
    let ulit = 2 * (elit.unsigned_abs() as usize - 1) + (elit < 0) as usize;
    ulit < map.len() && map[ulit]
}

/// Mark an external literal in a boolean map (private copy of
/// 'External::mark' from 'external.hpp', as in 'restore.rs').
fn extend_mark(map: &mut Vec<bool>, elit: i32) {
    debug_assert!(elit != 0);
    debug_assert!(elit != i32::MIN);
    let ulit = 2 * (elit.unsigned_abs() as usize - 1) + (elit < 0) as usize;
    if ulit >= map.len() {
        map.resize(ulit + 1, false);
    }
    map[ulit] = true;
}

/// One entry of the 'witness_data' stack ('External::WitnessEntry' in
/// 'external.hpp').
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct WitnessEntry {
    pub ewit: i32,
    pub blit: i32,
    pub idx: u64,
}

/// Statistics collected during one 'extend' call ('External::ExtendStats'
/// in 'external.hpp').
#[derive(Clone, Copy, Debug, Default)]
pub struct ExtendStats {
    pub extension_size: i64,
    pub updated: i64,
    pub flipped: i64,
    pub extend_blocked: i64,
    pub clauses_read: i64,
}

/// The 'witness_data' / 'clause_data' / external 'vals' stacks of the
/// C++ 'External' object, kept outside 'Internal' for now (see the
/// header comment).
#[derive(Debug, Default)]
pub struct ExtendState {
    pub clause_data: Vec<i32>,
    pub witness_data: Vec<WitnessEntry>,
    /// The current external (extended) assignment ('External::vals').
    pub vals: Vec<bool>,
    /// Bytes of 'clause_data' belonging to already restored records
    /// ('External::fragmented_clause_data', used by 'restore').
    pub fragmented_clause_data: usize,
}

/// The 'WitnessIterator' interface of 'cadical.hpp': 'witness' is called
/// for every clause on the extension stacks and returns false to abort
/// the traversal early.
pub trait WitnessIterator {
    fn witness(&mut self, clause: &[i32], witness: &[i32], id: i64) -> bool;
}

/// The value of an external literal in the extended assignment
/// ('External::ival' in 'external.hpp'): returns the literal which is
/// true under the current assignment, i.e. 'ival (lit) == ival (-lit)'.
/// Unassigned and out-of-range variables count as false.
fn state_ival(st: &ExtendState, ext_max_var: i32, elit: i32) -> i32 {
    debug_assert!(elit != i32::MIN);
    let eidx = elit.unsigned_abs() as usize;
    let mut val = false;
    if elit != 0 && (eidx as i32) <= ext_max_var && eidx < st.vals.len() {
        val = st.vals[eidx];
    }
    if elit < 0 {
        val = !val;
    }
    if val {
        elit
    } else {
        -elit
    }
}

impl Internal {
    /*------------------------------------------------------------------------*/

    // Access to the 'ExtendState' stand-in described in the header.

    fn extend_state_ptr(&self) -> *mut ExtendState {
        self.external as *mut ExtendState
    }

    fn ensure_extend_state(&mut self) -> &mut ExtendState {
        if self.external == 0 {
            let st = Box::new(ExtendState::default());
            self.external = Box::into_raw(st) as usize;
        }
        unsafe { &mut *(self.external as *mut ExtendState) }
    }

    fn extend_state_ref(&self) -> &ExtendState {
        debug_assert!(self.external != 0);
        unsafe { &*(self.external as *const ExtendState) }
    }

    /// The 'clause_data' stack (see the header comment).
    pub fn ext_clause_data(&mut self) -> &mut Vec<i32> {
        &mut self.ensure_extend_state().clause_data
    }

    /// The 'witness_data' stack (see the header comment).
    pub fn ext_witness_data(&mut self) -> &mut Vec<WitnessEntry> {
        &mut self.ensure_extend_state().witness_data
    }

    /// The external (extended) assignment (see the header comment).
    pub fn ext_vals(&mut self) -> &mut Vec<bool> {
        &mut self.ensure_extend_state().vals
    }

    /// Replace the new-format extension stacks (used by
    /// 'restore.rs' after restoring some records: the kept records
    /// are compacted into fresh stacks, cf. the fragmentation /
    /// defragmentation in legacy 'restore.cpp').
    pub fn ext_replace_stacks(&mut self, clause_data: Vec<i32>, witness_data: Vec<WitnessEntry>) {
        let st = self.ensure_extend_state();
        st.clause_data = clause_data;
        st.witness_data = witness_data;
        st.fragmented_clause_data = 0;
    }

    /// Clear the new-format extension stacks (the flat 'extension'
    /// stack used by 'restore.rs' is not touched).
    pub fn extend_reset_stacks(&mut self) {
        if self.external != 0 {
            let st = self.ensure_extend_state();
            st.clause_data.clear();
            st.witness_data.clear();
            st.vals.clear();
            st.fragmented_clause_data = 0;
        }
        self.extended = false;
    }

    /// The value of an external literal in the extended assignment
    /// ('External::ival' in 'external.hpp').
    pub fn ext_ival(&self, elit: i32) -> i32 {
        debug_assert!(elit != i32::MIN);
        let eidx = elit.unsigned_abs() as usize;
        let mut val = false;
        if elit != 0 && (eidx as i32) <= self.ext_max_var {
            let ptr = self.extend_state_ptr();
            if !ptr.is_null() {
                let st = unsafe { &*ptr };
                if eidx < st.vals.len() {
                    val = st.vals[eidx];
                }
            }
        }
        if elit < 0 {
            val = !val;
        }
        if val {
            elit
        } else {
            -elit
        }
    }

    /// Ensure that a mapping for the external variable 'eidx' exists
    /// (the 'External::init' call in the external-clause pushes of
    /// 'extend.cpp', which should never trigger during actual solver
    /// runtime). Best-effort stand-in like 'internalize' in
    /// 'restore.rs': allocates the mapping but does not declare the
    /// internal variable in the solver tables, and does not taint.
    fn extend_ensure_external_var(&mut self, eidx: usize) {
        if eidx == 0 {
            return;
        }
        if eidx >= self.e2i.len() {
            self.e2i.resize(eidx + 1, 0);
        }
        if eidx >= self.ext_flags.len() {
            self.ext_flags.resize(eidx + 1, false);
        }
        if eidx >= self.ervars.len() {
            self.ervars.resize(eidx + 1, false);
        }
        if 2 * eidx + 1 >= self.ext_units.len() {
            self.ext_units.resize(2 * eidx + 2, 0);
        }
        if eidx >= self.i2e.len() {
            self.i2e.resize(eidx + 1, 0);
        }
        if self.e2i[eidx] == 0 {
            self.max_var += 1;
            let new_var = self.max_var;
            if self.i2e.len() <= new_var as usize {
                self.i2e.resize(new_var as usize + 1, 0);
            }
            self.i2e[new_var as usize] = eidx as i32;
            self.e2i[eidx] = new_var;
        }
        if (eidx as i32) > self.ext_max_var {
            self.ext_max_var = eidx as i32;
        }
    }

    /// Map an internal literal to an external one, if possible (private
    /// copy as in 'cover.rs': without an external mapping there is
    /// nothing to reconstruct and the entry is skipped). Only used by
    /// the flat-format streaming primitives below.
    fn extend_guarded_externalize(&self, ilit: i32) -> i32 {
        let idx = ilit.unsigned_abs() as usize;
        if idx == 0 || idx >= self.i2e.len() {
            return 0;
        }
        let mut res = self.i2e[idx];
        if ilit < 0 {
            res = -res;
        }
        res
    }

    /*------------------------------------------------------------------------*/
    // Pushing single-witness clauses (post-3.1.0 format).

    /// Shared implementation of the three single-witness pushes of
    /// 'extend.cpp': 'elits' are the externalized clause literals and
    /// 'ewit' the externalized witness literal. If 'require_blit' the
    /// clause must contain a literal besides the witness (the internal
    /// overloads assert this); otherwise a unit clause consisting of
    /// the witness alone is allowed (the external overload).
    fn push_single_witness_record(
        &mut self,
        id: i64,
        ewit: i32,
        elits: &[i32],
        require_blit: bool,
    ) {
        debug_assert!(ewit != 0);
        debug_assert!(!elits.is_empty());
        let size = elits.len();

        let compactable = size < (1usize << 29);
        let id_long = id > u32::MAX as i64;

        // Now we will push the literals.
        // We will skip the witness literal if possible, i.e. if the clause is
        // compactable and the witness is included in the clause.
        let mut blit = 0;
        let mut embedded = false;
        let mut other_lits: Vec<i32> = Vec::with_capacity(size);
        for &elit in elits {
            if elit == ewit {
                if compactable {
                    // Do not store the witness literal.
                    embedded = true;
                    continue;
                }
            } else if blit == 0 {
                // Also pick some blit. It is stored on witness_data.
                blit = elit;
                continue;
            }
            other_lits.push(elit);
        }
        if require_blit {
            debug_assert!(blit != 0);
        } else {
            debug_assert!(blit != 0 || size == 1);
        }

        // Finally we update the size fields accordingly.
        let mut updated_size = size as u32;
        if blit != 0 {
            updated_size -= 1; // Blocking literal is stored elsewhere.
        }
        if embedded {
            updated_size -= 1;
            updated_size |= EMBEDDED;
        }
        if compactable {
            updated_size |= CLAUSE_SMALL;
            if id_long {
                updated_size |= ID_LONG;
            }
        }

        let marked_before = extend_marked(&self.witness, ewit);
        let st = self.ensure_extend_state();
        // Remember the index of the first size field.
        st.clause_data.push(0); // Will be updated in the end.
        let idx = (st.clause_data.len() - 1) as u64;
        // If we cannot flag since the clause is too large or the id is just too
        // long we push both parts.
        if !compactable || id_long {
            st.clause_data.push((id >> 32) as u32 as i32);
            st.clause_data.push(id as u32 as i32);
        } else {
            st.clause_data.push(id as u32 as i32);
        }
        for elit in other_lits {
            st.clause_data.push(elit);
        }
        // Update the size field.
        st.clause_data[idx as usize] = updated_size as i32;
        st.witness_data.push(WitnessEntry { ewit, blit, idx });

        if !marked_before {
            crate::LOG!("marking as witness {} (external)", ewit);
            extend_mark(&mut self.witness, ewit);
        }
        crate::LOG!(
            "pushing witness {} and blocking literal {} (external)",
            ewit,
            blit
        );
    }

    /// Push a clause on the extension stacks
    /// ('External::push_clause_on_extension (int, Clause *)').
    pub fn push_clause_on_extension(&mut self, iwit: i32, c: *mut Clause) {
        debug_assert!(iwit != 0);
        crate::LOG!(c, "pushing on witness data");

        let (id, lits) = unsafe { ((*c).id, (*c).lits().to_vec()) };
        let size = lits.len();
        self.stats.weakened += 1;
        self.stats.weakened_lengths += size as i64;

        let ewit = self.externalize(iwit);
        debug_assert!(ewit != 0);
        let elits: Vec<i32> = lits.iter().map(|&lit| self.externalize(lit)).collect();
        self.push_single_witness_record(id, ewit, &elits, true);
    }

    /// Push a clause given by its ID and its internal literals on the
    /// extension stacks ('External::push_clause_on_extension (int64_t,
    /// int, const vector<int> &)'). Rust has no overloads, hence the
    /// '_with_id' suffix.
    pub fn push_clause_on_extension_with_id(&mut self, id: i64, iwit: i32, c: &[i32]) {
        debug_assert!(iwit != 0);
        debug_assert!(id > 0);
        debug_assert!(!c.is_empty());

        self.stats.weakened += 1;
        self.stats.weakened_lengths += c.len() as i64;

        let ewit = self.externalize(iwit);
        debug_assert!(ewit != 0);
        let elits: Vec<i32> = c.iter().map(|&lit| self.externalize(lit)).collect();
        self.push_single_witness_record(id, ewit, &elits, true);
    }

    /// Push a binary clause on the extension stacks
    /// ('External::push_binary_clause_on_extension').
    pub fn push_binary_clause_on_extension(&mut self, id: i64, iwit: i32, other: i32) {
        crate::LOG!(
            "pushing on witness data binary clause[{}] {} {}",
            id,
            other,
            iwit
        );

        self.stats.weakened += 1;
        self.stats.weakened_lengths += 2;

        let ewit = self.externalize(iwit);
        debug_assert!(ewit != 0);
        let blit = self.externalize(other);

        let id_long = id > u32::MAX as i64;
        let marked_before = extend_marked(&self.witness, ewit);
        let st = self.ensure_extend_state();
        // Remember the index of the first size field.
        st.clause_data.push(0); // Will be updated in the end.
        let idx = (st.clause_data.len() - 1) as u64;

        if id_long {
            st.clause_data.push((id >> 32) as u32 as i32);
            st.clause_data.push(id as u32 as i32);
        } else {
            st.clause_data.push(id as u32 as i32);
        }

        // No literal will be pushed. Both literals are on witness_data.
        let mut updated_size: u32 = 0;
        updated_size |= EMBEDDED;
        updated_size |= CLAUSE_SMALL;
        if id_long {
            updated_size |= ID_LONG;
        }
        st.clause_data[idx as usize] = updated_size as i32;
        st.witness_data.push(WitnessEntry { ewit, blit, idx });

        if !marked_before {
            crate::LOG!("marking as witness {} (external)", ewit);
            extend_mark(&mut self.witness, ewit);
        }
        crate::LOG!(
            "pushing witness {} and blocking literal {} (external)",
            ewit,
            blit
        );
    }

    /*------------------------------------------------------------------------*/
    // Witness cube stacks. The procedure for creating a witness cube stack
    // is as follows: First, 'create_cube_stack' creates a cube stack for
    // the given witness cube. Then, one or more clauses are added by
    // repeatedly calling 'push_cube_clause'. Once all clauses have been
    // added, the cube stack is terminated by calling
    // 'terminate_cube_stack'.

    /// Create a witness cube stack ('External::create_cube_stack'); the
    /// cube literals are internal literals.
    pub fn create_cube_stack(&mut self, iwit_cube: &[i32]) {
        crate::LOG!(iwit_cube, "pushing to clause_data cube ");

        let ewits: Vec<i32> = iwit_cube
            .iter()
            .map(|&iwit| {
                let ewit = self.externalize(iwit);
                debug_assert!(ewit != 0);
                ewit
            })
            .collect();
        for &ewit in ewits.iter() {
            if !extend_marked(&self.witness, ewit) {
                extend_mark(&mut self.witness, ewit);
            }
        }

        let st = self.ensure_extend_state();
        let idx = st.clause_data.len() as u64;
        for ewit in ewits {
            st.clause_data.push(ewit);
        }
        st.clause_data.push(0); // End of witness cube.
        st.witness_data.push(WitnessEntry {
            ewit: 0,
            blit: 0,
            idx,
        });
    }

    /// Push a clause on the current witness cube stack
    /// ('External::push_cube_clause').
    pub fn push_cube_clause(&mut self, c: *mut Clause) {
        crate::LOG!(c, "pushing on witness data");

        let (id, lits) = unsafe { ((*c).id, (*c).lits().to_vec()) };
        let size = lits.len();

        self.stats.weakened += 1;
        // Note: 'stats.weakened_cube_cls' does not exist in the Rust
        // 'Stats' yet, so this counter is skipped.
        self.stats.weakened_lengths += size as i64;

        let elits: Vec<i32> = lits.iter().map(|&lit| self.externalize(lit)).collect();

        let compactable = size < (1usize << 29);
        let id_long = id > u32::MAX as i64;

        let st = self.ensure_extend_state();
        st.clause_data.push(0); // Will be updated in the end.
        let idx = st.clause_data.len() - 1;
        // If we cannot flag since the clause is too large or the id is just too
        // long we push both parts.
        if !compactable || id_long {
            st.clause_data.push((id >> 32) as u32 as i32);
            st.clause_data.push(id as u32 as i32);
        } else {
            st.clause_data.push(id as u32 as i32);
        }
        for elit in elits {
            st.clause_data.push(elit);
        }
        let mut updated_size = size as u32;
        if compactable {
            updated_size |= CLAUSE_SMALL;
            if id_long {
                updated_size |= ID_LONG;
            }
        }
        st.clause_data[idx] = updated_size as i32;
    }

    /// Terminate the current witness cube stack
    /// ('External::terminate_cube_stack').
    pub fn terminate_cube_stack(&mut self) {
        self.ensure_extend_state().clause_data.push(0);
    }

    /// Create a witness cube stack and push a single external clause on
    /// it ('External::create_cube_stack_and_push_external_clause'). All
    /// literals are already external.
    pub fn create_cube_stack_and_push_external_clause(
        &mut self,
        clause: &[i32],
        ewit_cube: &[i32],
        id: i64,
    ) {
        // First push the witness cube.
        for &elit in ewit_cube {
            debug_assert!(elit != i32::MIN && elit != 0);
            self.extend_ensure_external_var(elit.unsigned_abs() as usize);
        }
        for &elit in clause {
            debug_assert!(elit != i32::MIN);
            self.extend_ensure_external_var(elit.unsigned_abs() as usize);
        }
        for &ewit in ewit_cube {
            extend_mark(&mut self.witness, ewit);
        }

        let compactable = clause.len() < (1usize << 29);
        let id_long = id > u32::MAX as i64;

        let st = self.ensure_extend_state();
        let cube_idx = st.clause_data.len() as u64;
        for &elit in ewit_cube {
            st.clause_data.push(elit);
        }
        st.clause_data.push(0);

        // Then push the clause.
        st.clause_data.push(0); // Updated in the end.
        let first_size_field = st.clause_data.len() - 1;
        if !compactable || id_long {
            crate::LOG!("pushing long id {}", id);
            st.clause_data.push((id >> 32) as u32 as i32);
            st.clause_data.push(id as u32 as i32);
        } else {
            crate::LOG!("pushing compact id {}", id);
            st.clause_data.push(id as u32 as i32);
        }
        for &elit in clause {
            st.clause_data.push(elit);
        }
        // Finally we update the size fields accordingly.
        let mut updated_size = clause.len() as u32;
        if compactable {
            updated_size |= CLAUSE_SMALL;
            if id_long {
                updated_size |= ID_LONG;
            }
        }
        st.clause_data[first_size_field] = updated_size as i32;
        st.clause_data.push(0); // Witness cube stack terminator.
        st.witness_data.push(WitnessEntry {
            ewit: 0,
            blit: 0,
            idx: cube_idx,
        });
    }

    /// Push an external clause with a single external witness literal
    /// on the extension stacks ('External::push_external_clause_on_extension').
    pub fn push_external_clause_on_extension(&mut self, c: &[i32], w: &[i32], id: i64) {
        debug_assert!(id != 0);
        debug_assert!(w.len() == 1);
        let ewit = w[0];
        debug_assert!(ewit != i32::MIN && ewit != 0);

        self.extend_ensure_external_var(ewit.unsigned_abs() as usize);
        for &elit in c {
            debug_assert!(elit != i32::MIN);
            self.extend_ensure_external_var(elit.unsigned_abs() as usize);
        }
        // Note: the C++ version does not update the weakened statistics
        // here (this is used by the copy test).
        self.push_single_witness_record(id, ewit, c, false);
    }

    /// Push an external clause and its witness (a single literal or a
    /// witness cube) on the extension stacks
    /// ('External::push_external_clause_and_witness_on_extension').
    pub fn push_external_clause_and_witness_on_extension(
        &mut self,
        c: &[i32],
        w: &[i32],
        id: i64,
    ) {
        debug_assert!(id != 0);
        if w.len() == 1 {
            self.push_external_clause_on_extension(c, w, id);
        } else {
            self.create_cube_stack_and_push_external_clause(c, w, id);
        }
    }

    /*------------------------------------------------------------------------*/
    // Pre-3.1.0 streaming primitives on the flat 'extension' stack,
    // retained for compatibility with 'restore.rs'/'cover.rs'/
    // 'condition.rs' (see the header comment). The literals given to
    // 'push_clause_literal_on_extension_stack' and
    // 'push_witness_literal_on_extension_stack' are internal literals.

    /// Push a separator zero on the flat extension stack
    /// ('External::push_zero_on_extension_stack').
    pub fn push_zero_on_extension_stack(&mut self) {
        self.extension.push(0);
        crate::LOG!("pushing 0 on extension stack");
    }

    /// Push a clause ID (as high and low 32 bits) on the flat extension
    /// stack ('External::push_id_on_extension_stack'). Note: the
    /// pre-3.1.0 C++ code stored `(id << 32)` cast to 32 bits (i.e. zero
    /// for all IDs that fit into 32 bits, and wrong for larger ones);
    /// the correct high bits are stored here.
    pub fn push_id_on_extension_stack(&mut self, id: i64) {
        let higher_bits = (id >> 32) as u32 as i32;
        let lower_bits = id as u32 as i32;
        self.extension.push(higher_bits);
        self.extension.push(lower_bits);
        crate::LOG!(
            "pushing id {} = {} + {}",
            id,
            higher_bits,
            lower_bits
        );
    }

    /// Push an (internal) clause literal on the flat extension stack
    /// ('External::push_clause_literal_on_extension_stack').
    pub fn push_clause_literal_on_extension_stack(&mut self, ilit: i32) {
        debug_assert!(ilit != 0);
        let elit = self.extend_guarded_externalize(ilit);
        if elit == 0 {
            return;
        }
        let eidx = elit.unsigned_abs() as usize;
        let is_extension_var = eidx < self.ervars.len() && self.ervars[eidx];
        if is_extension_var {
            let idx = ilit.unsigned_abs() as usize;
            if idx <= self.max_var as usize && idx < self.ftab.len() {
                self.flags_mut(ilit).factored_but_on_reconstruction_stack = true;
            }
        }
        self.extension.push(elit);
        crate::LOG!(
            "pushing clause literal {} on extension stack (internal {})",
            elit,
            ilit
        );
    }

    /// Push an (internal) witness literal on the flat extension stack
    /// ('External::push_witness_literal_on_extension_stack').
    pub fn push_witness_literal_on_extension_stack(&mut self, ilit: i32) {
        debug_assert!(ilit != 0);
        let elit = self.extend_guarded_externalize(ilit);
        if elit == 0 {
            return;
        }
        self.extension.push(elit);
        crate::LOG!(
            "pushing witness literal {} on extension stack (internal {})",
            elit,
            ilit
        );
        if extend_marked(&self.witness, elit) {
            return;
        }
        crate::LOG!("marking witness {}", elit);
        extend_mark(&mut self.witness, elit);
    }

    /// Push a clause on the extension stacks (pre-3.1.0 name for
    /// 'push_clause_on_extension').
    pub fn push_clause_on_extension_stack(&mut self, c: *mut Clause, pivot: i32) {
        self.push_clause_on_extension(pivot, c);
    }

    /// Push a binary clause on the extension stacks (pre-3.1.0 name for
    /// 'push_binary_clause_on_extension').
    pub fn push_binary_clause_on_extension_stack(&mut self, id: i64, pivot: i32, other: i32) {
        self.push_binary_clause_on_extension(id, pivot, other);
    }

    /// Push an external clause and its witness on the extension stacks
    /// (pre-3.1.0 name for 'push_external_clause_and_witness_on_extension').
    pub fn push_external_clause_and_witness_on_extension_stack(
        &mut self,
        c: &[i32],
        w: &[i32],
        id: i64,
    ) {
        self.push_external_clause_and_witness_on_extension(c, w, id);
    }

    /*------------------------------------------------------------------------*/
    // The actual extension process. We traverse 'witness_data'
    // backward and extend the corresponding clauses.
    //
    // For each clause, we first check whether its witness is assigned.
    // If so, the clause is satisfied and we can skip examining its literals.
    // We also push a blocking literal for this purpose: we only examine
    // the clause's literals if neither the witness nor the blocking literal
    // is satisfied.
    // For a witness cube stack, we first check whether the witness cube
    // is satisfied. If so, we can skip all clauses on this stack.
    // Otherwise, we examine the clauses sequentially by traversing the
    // stack. Once we find a clause that is unsatisfied by the current
    // assignment, we assign the witness cube and can skip the remaining clauses
    // on this stack.

    /// Extend through one witness cube stack
    /// ('External::extend_cube_stack').
    pub fn extend_cube_stack(&mut self, ss_idx: u32, stats: &mut ExtendStats) {
        crate::LOG!("extending cube stack at index {}", ss_idx);

        let ext_max_var = self.ext_max_var;
        let mut flipped: i64 = 0;
        {
            let st = self.ensure_extend_state();
            let mut q = ss_idx as usize;

            // First check the cube for being satisfied. Also check if this
            // stack has been already scheduled for extension.
            let mut satisfied = true;
            while st.clause_data[q] != 0 {
                let ewit = st.clause_data[q];
                q += 1;
                // Some witness falsified or unassigned.
                if state_ival(st, ext_max_var, ewit) != ewit {
                    satisfied = false;
                    break;
                }
            }
            while st.clause_data[q] != 0 {
                q += 1;
            }

            if satisfied {
                crate::LOG!("witness cube already satisfied.");
                stats.extend_blocked += 1;
                return;
            }

            // The witness cube is not fully assigned. Therefore we need to
            // check for unsatisfied clauses.
            q += 1; // Skip the cube terminator.
            let mut assign_witness = false;
            debug_assert!(st.clause_data[q] != 0);
            while st.clause_data[q] != 0 {
                stats.clauses_read += 1;

                let (wit_embedded, id_long, other_lits_size) =
                    decode_size_field(st.clause_data[q]);
                debug_assert!(!wit_embedded);
                debug_assert!(other_lits_size != 0);

                q += if id_long { 3 } else { 2 }; // q points to the first literal.
                let end_of_lits = q + other_lits_size as usize;
                let mut satisfied = false;

                while q != end_of_lits {
                    let elit = st.clause_data[q];
                    if !satisfied && state_ival(st, ext_max_var, elit) == elit {
                        satisfied = true;
                    }
                    q += 1;
                }

                // Assign the cube.
                if !satisfied {
                    assign_witness = true;
                    break;
                }
            }

            if assign_witness {
                let mut q = ss_idx as usize;
                while st.clause_data[q] != 0 {
                    let ewit = st.clause_data[q];
                    q += 1;
                    if state_ival(st, ext_max_var, ewit) == ewit {
                        continue;
                    }
                    crate::LOG!("flipping witness literal {}", ewit);
                    debug_assert!(ewit != 0);
                    debug_assert!(ewit != i32::MIN);
                    let idx = ewit.unsigned_abs() as usize;
                    if idx >= st.vals.len() {
                        st.vals.resize(idx + 1, false);
                    }
                    st.vals[idx] = !st.vals[idx];
                    flipped += 1;
                    stats.flipped += 1;
                }
            }
        }
        self.stats.extended += flipped;
    }

    /// Extend the flat 'extension' stack backward (the pre-3.1.0
    /// 'External::extend' algorithm, retained for compatibility with
    /// 'restore.rs'/'cover.rs'/'condition.rs'; see the header comment).
    /// A flat record is: 0, witness literals, 0, id (hi/lo), 0, clause
    /// literals, terminated by the next record's leading zero (or by
    /// the end of the stack for the last record).
    fn extend_flat_extension(&mut self, stats: &mut ExtendStats) {
        if self.extension.is_empty() {
            return;
        }
        let mut flipped: i64 = 0;
        let mut i = self.extension.len(); // One past the last unread element.
        while i != 0 {
            // Read the clause literals backward up to the separator zero.
            let mut satisfied = false;
            loop {
                debug_assert!(i != 0);
                i -= 1;
                let lit = self.extension[i];
                if lit == 0 {
                    break;
                }
                if !satisfied && self.ext_ival(lit) == lit {
                    satisfied = true;
                }
            }
            // 'i' is at the separator before the clause; skip the ID
            // (low, high) and the separator before it.
            debug_assert!(i >= 3);
            i -= 3;
            // Read the witness literals backward up to the record's
            // leading zero, flipping the unsatisfied ones unless the
            // clause is already satisfied.
            loop {
                debug_assert!(i != 0);
                i -= 1;
                let lit = self.extension[i];
                if lit == 0 {
                    break;
                }
                if satisfied {
                    continue;
                }
                if self.ext_ival(lit) != lit {
                    crate::LOG!("flipping blocking literal {}", lit);
                    debug_assert!(lit != 0);
                    debug_assert!(lit != i32::MIN);
                    let idx = lit.unsigned_abs() as usize;
                    {
                        let st = self.ensure_extend_state();
                        if idx >= st.vals.len() {
                            st.vals.resize(idx + 1, false);
                        }
                        st.vals[idx] = !st.vals[idx];
                    }
                    flipped += 1;
                    stats.flipped += 1;
                }
            }
        }
        self.stats.extended += flipped;
    }

    /// Extend the current internal assignment to an external assignment
    /// using the extension stacks ('External::extend').
    pub fn extend(&mut self) {
        debug_assert!(!self.extended);
        // PROFILE_SCOPE (extend) omitted (profiling not ported).
        self.stats.extensions += 1;

        crate::PHASE!(
            "extend",
            self.stats.extensions,
            "mapping internal {} assignments to {} assignments",
            self.max_var,
            self.ext_max_var
        );

        let mut stats = ExtendStats::default();

        // Copy the internal assignment into an external one. The updates
        // are collected first so that no state borrow is held while
        // reading the internal assignment.
        let mut updates: Vec<(usize, bool)> = Vec::new();
        for i in 1..=self.ext_max_var {
            let ilit = if (i as usize) < self.e2i.len() {
                self.e2i[i as usize]
            } else {
                0
            };
            if ilit == 0 {
                continue;
            }
            updates.push((i as usize, self.val(ilit) > 0));
        }
        stats.updated = updates.len() as i64;
        {
            let st = self.ensure_extend_state();
            for (i, value) in updates {
                if i >= st.vals.len() {
                    st.vals.resize(i + 1, false);
                }
                st.vals[i] = value;
            }
        }

        // Traverse the new-format stacks backward.
        let mut p = self.ensure_extend_state().witness_data.len();
        while p != 0 {
            p -= 1;
            let entry = self.extend_state_ref().witness_data[p];
            let ewit = entry.ewit;
            let blit = entry.blit;
            let idx = entry.idx as usize;

            // ewit  ==> regular clause entry
            // !ewit ==> witness cube reference
            if ewit == 0 {
                // Cube stack reference.
                debug_assert!(blit == 0);
                self.extend_cube_stack(entry.idx as u32, &mut stats);
                continue;
            }
            // blit can be zero if a non-frozen unit clause was pushed.
            if (blit != 0 && self.ext_ival(blit) == blit) || self.ext_ival(ewit) == ewit {
                stats.extend_blocked += 1;
                continue;
            }

            // Start by decoding the first size field and scan the stored
            // literals backward for a satisfied one.
            let (satisfied, new_blit) = {
                let ext_max_var = self.ext_max_var;
                let st = self.ensure_extend_state();
                let (_wit_embedded, id_long, other_lits_size) =
                    decode_size_field(st.clause_data[idx]);
                let idl_pos = idx + if id_long { 2 } else { 1 };
                let mut cur_literal = idl_pos + other_lits_size as usize;

                let mut satisfied = false;
                let mut new_blit = 0;
                while cur_literal != idl_pos {
                    let elit = st.clause_data[cur_literal];
                    if !satisfied && state_ival(st, ext_max_var, elit) == elit {
                        new_blit = elit;
                        st.clause_data[cur_literal] = blit;
                        satisfied = true;
                    }
                    cur_literal -= 1;
                }
                (satisfied, new_blit)
            };

            if !satisfied {
                debug_assert!(self.ext_ival(ewit) != ewit);
                {
                    let st = self.ensure_extend_state();
                    let var = ewit.unsigned_abs() as usize;
                    if var >= st.vals.len() {
                        st.vals.resize(var + 1, false);
                    }
                    st.vals[var] = !st.vals[var];
                }
                self.stats.extended += 1;
                stats.flipped += 1;
            }
            if new_blit != 0 {
                crate::LOG!("updating blit from {} to {}", blit, new_blit);
                self.ensure_extend_state().witness_data[p].blit = new_blit;
            }
            stats.clauses_read += 1;
        }

        // Retained flat-format compatibility (see the header comment).
        self.extend_flat_extension(&mut stats);

        // The C++ version also accumulates 'stats.extend_blocked' and
        // 'stats.clauses_read' into the internal statistics; those
        // fields do not exist in the Rust 'Stats' yet.
        crate::PHASE!(
            "extend",
            self.stats.extensions,
            "extended through extension stack of size {}",
            stats.extension_size
        );
        crate::PHASE!(
            "extend",
            self.stats.extensions,
            "flipped {} literals during extension",
            stats.flipped
        );
        self.extended = true;
        crate::LOG!("extended");
    }

    /*------------------------------------------------------------------------*/

    /// Traverse one witness cube stack, calling 'it.witness' for every
    /// clause on it ('External::traverse_cube_stack'). Returns false if
    /// the iterator aborted during this stack.
    pub fn traverse_cube_stack(&mut self, it: &mut dyn WitnessIterator, ss_idx: u32) -> bool {
        if self.external == 0 {
            return true;
        }
        let st = self.extend_state_ref();
        let mut witness: Vec<i32> = Vec::new();
        let mut q = ss_idx as usize;

        // Read the witness cube and store it into 'witness'.
        while st.clause_data[q] != 0 {
            let ewit = st.clause_data[q];
            q += 1;
            witness.push(ewit);
        }

        q += 1; // Skip the cube terminating '0'.

        let mut clause: Vec<i32> = Vec::new();
        while st.clause_data[q] != 0 {
            let (wit_embedded, id_long, other_lits_size) =
                decode_size_field(st.clause_data[q]);

            debug_assert!(!wit_embedded);
            debug_assert!(other_lits_size != 0);

            let id = decode_id(&st.clause_data, q, id_long);
            debug_assert!(id != 0);

            q += if id_long { 3 } else { 2 }; // q points to the first literal of the clause.
            let end_of_lits = q + other_lits_size as usize;

            clause.clear();
            while q != end_of_lits {
                clause.push(st.clause_data[q]);
                q += 1;
            }

            if !it.witness(&clause, &witness, id) {
                return false;
            }
        }
        true
    }

    /// Traverse the flat 'extension' stack backward (pre-3.1.0
    /// 'External::traverse_witnesses_backward'; see the header comment).
    fn traverse_flat_backward(&mut self, it: &mut dyn WitnessIterator) -> bool {
        let mut clause: Vec<i32> = Vec::new();
        let mut witness: Vec<i32> = Vec::new();
        let mut i = self.extension.len(); // One past the last unread element.
        while i != 0 {
            clause.clear();
            loop {
                debug_assert!(i != 0);
                i -= 1;
                let lit = self.extension[i];
                if lit == 0 {
                    break;
                }
                clause.push(lit);
            }
            // 'i' is at the separator before the clause; the ID is at
            // 'i - 2' (high) and 'i - 1' (low). Decoded unsigned here;
            // the pre-3.1.0 code used signed casts.
            debug_assert!(i >= 2);
            let id = (((self.extension[i - 2] as u32) as u64) << 32
                | (self.extension[i - 1] as u32) as u64) as i64;
            i -= 3; // Skip ID (low, high) and the separator before it; 'i' is at that separator.
            witness.clear();
            loop {
                debug_assert!(i != 0);
                i -= 1;
                let lit = self.extension[i];
                if lit == 0 {
                    break;
                }
                witness.push(lit);
            }
            clause.reverse();
            witness.reverse();
            debug_assert!(id != 0);
            if !it.witness(&clause, &witness, id) {
                return false;
            }
        }
        true
    }

    /// Traverse the flat 'extension' stack forward (pre-3.1.0
    /// 'External::traverse_witnesses_forward'; see the header comment).
    fn traverse_flat_forward(&mut self, it: &mut dyn WitnessIterator) -> bool {
        let mut clause: Vec<i32> = Vec::new();
        let mut witness: Vec<i32> = Vec::new();
        let len = self.extension.len();
        let mut i = 0usize;
        while i < len {
            debug_assert!(self.extension[i] == 0);
            i += 1;
            witness.clear();
            while i < len && self.extension[i] != 0 {
                witness.push(self.extension[i]);
                i += 1;
            }
            debug_assert!(i < len);
            i += 1; // Skip the separator before the ID.
            debug_assert!(i + 1 < len);
            let id = (((self.extension[i] as u32) as u64) << 32
                | (self.extension[i + 1] as u32) as u64) as i64;
            i += 2;
            debug_assert!(i < len && self.extension[i] == 0);
            i += 1; // Skip the separator before the clause.
            clause.clear();
            while i < len && self.extension[i] != 0 {
                clause.push(self.extension[i]);
                i += 1;
            }
            debug_assert!(id != 0);
            if !it.witness(&clause, &witness, id) {
                return false;
            }
            // The clause is terminated by the next record's leading
            // zero (consumed at the top of the loop) or by the end of
            // the stack.
        }
        true
    }

    /// Traverse all weakened clauses backward, calling 'it.witness'
    /// for each ('External::traverse_witnesses_backward'). Note: as in
    /// the C++ version, an abort inside a witness cube stack only stops
    /// that stack, not the whole traversal.
    pub fn traverse_witnesses_backward(&mut self, it: &mut dyn WitnessIterator) -> bool {
        if self.unsat {
            return true;
        }

        // New-format stacks, backward.
        if self.external != 0 {
            let mut p = self.extend_state_ref().witness_data.len();
            while p != 0 {
                p -= 1;
                let entry = self.extend_state_ref().witness_data[p];
                let ewit = entry.ewit;
                let blit = entry.blit;
                let idx = entry.idx as usize;

                if ewit == 0 {
                    debug_assert!(blit == 0);
                    // The return value is ignored, as in the C++ version.
                    self.traverse_cube_stack(it, entry.idx as u32);
                    continue;
                }

                let (clause, witness, id) = {
                    let st = self.extend_state_ref();
                    let (wit_embedded, id_long, other_lits_size) =
                        decode_size_field(st.clause_data[idx]);
                    let id = decode_id(&st.clause_data, idx, id_long);
                    debug_assert!(id != 0);
                    let lit_start = idx + if id_long { 3 } else { 2 };
                    let end_of_lits = lit_start + other_lits_size as usize;

                    let mut clause: Vec<i32> = Vec::new();
                    if blit != 0 {
                        clause.push(blit);
                    }
                    let mut lit = lit_start;
                    while lit != end_of_lits {
                        clause.push(st.clause_data[lit]);
                        lit += 1;
                    }
                    if wit_embedded {
                        clause.push(ewit);
                    }
                    (clause, vec![ewit], id)
                };

                if !it.witness(&clause, &witness, id) {
                    return false;
                }
            }
        }

        // Retained flat-format compatibility (see the header comment).
        if !self.traverse_flat_backward(it) {
            return false;
        }
        true
    }

    /// Traverse all weakened clauses forward, calling 'it.witness' for
    /// each ('External::traverse_witnesses_forward'). Note: as in the
    /// C++ version, an abort inside a witness cube stack only stops
    /// that stack, not the whole traversal. The clause literal order
    /// differs from the backward traversal for embedded witnesses
    /// (here the witness comes right after the blocking literal), as
    /// in the C++ version.
    pub fn traverse_witnesses_forward(&mut self, it: &mut dyn WitnessIterator) -> bool {
        if self.unsat {
            return true;
        }

        // New-format stacks, forward.
        if self.external != 0 {
            let len = self.extend_state_ref().witness_data.len();
            for p in 0..len {
                let entry = self.extend_state_ref().witness_data[p];
                let ewit = entry.ewit;
                let blit = entry.blit;
                let idx = entry.idx as usize;

                if ewit == 0 {
                    debug_assert!(blit == 0);
                    // The return value is ignored, as in the C++ version.
                    self.traverse_cube_stack(it, entry.idx as u32);
                    continue;
                }

                let (clause, witness, id) = {
                    let st = self.extend_state_ref();
                    let (wit_embedded, id_long, other_lits_size) =
                        decode_size_field(st.clause_data[idx]);
                    let id = decode_id(&st.clause_data, idx, id_long);
                    debug_assert!(id != 0);
                    let lit_start = idx + if id_long { 3 } else { 2 };
                    let end_of_lits = lit_start + other_lits_size as usize;

                    let mut clause: Vec<i32> = Vec::new();
                    if blit != 0 {
                        clause.push(blit);
                    }
                    if wit_embedded {
                        clause.push(ewit);
                    }
                    let mut lit = lit_start;
                    while lit != end_of_lits {
                        clause.push(st.clause_data[lit]);
                        lit += 1;
                    }
                    (clause, vec![ewit], id)
                };

                if !it.witness(&clause, &witness, id) {
                    return false;
                }
            }
        }

        // Retained flat-format compatibility (see the header comment).
        if !self.traverse_flat_forward(it) {
            return false;
        }
        true
    }

    /*------------------------------------------------------------------------*/

    /// Conclude a satisfying call for the proof ('External::conclude_sat').
    pub fn conclude_sat(&mut self) {
        if self.proof == 0 || self.concluded {
            return;
        }
        self.concluded = true;
        if !self.extended {
            self.extend();
        }
        let mut model: Vec<i32> = Vec::new();
        for idx in 1..=self.ext_max_var {
            if (idx as usize) < self.ervars.len() && self.ervars[idx as usize] {
                continue;
            }
            let lit = self.ext_ival(idx);
            model.push(lit);
        }
        let proof = self.proof as *mut crate::proof::Proof;
        unsafe {
            (*proof).conclude_sat(&model);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::internal::Vals;
    use crate::flags::Flags;
    use crate::var::Var;

    /// Minimal 'Internal' setup with identity external/internal mapping
    /// of the variables 1..=max_var and no assignments.
    fn new_internal(max_var: i32) -> Internal {
        let mut internal = Internal::default();
        let nvars = (max_var + 1) as usize;
        internal.max_var = max_var;
        internal.ext_max_var = max_var;
        // As in the C++ version the 'vals' array is accessed with negative
        // indices as well, thus it is allocated with an offset into the
        // middle of the allocated block.
        internal.vals = Vals::new(nvars);
        internal.marks = vec![0i8; nvars];
        internal.ftab = vec![Flags::default(); nvars];
        for f in internal.ftab.iter_mut() {
            f.status = Flags::ACTIVE;
        }
        internal.vtab = vec![Var::default(); nvars];
        internal.i2e = (0..=max_var).collect();
        internal.e2i = (0..=max_var).collect();
        internal.ervars = vec![false; nvars];
        internal.opts.quiet = 1;
        internal
    }

    fn set_assign(internal: &mut Internal, lit: i32, value: bool) {
        internal.set_val(lit, if value { 1 } else { -1 });
    }

    fn make_clause(id: i64, literals: Vec<i32>) -> *mut Clause {
        Clause::new_alloc(id, false, 0, &literals)
    }

    #[derive(Default)]
    struct Collect {
        items: Vec<(Vec<i32>, Vec<i32>, i64)>,
        stop_at: Option<usize>,
    }

    impl WitnessIterator for Collect {
        fn witness(&mut self, clause: &[i32], witness: &[i32], id: i64) -> bool {
            self.items.push((clause.to_vec(), witness.to_vec(), id));
            match self.stop_at {
                Some(n) => self.items.len() < n,
                None => true,
            }
        }
    }

    fn collect() -> Collect {
        Collect::default()
    }

    #[test]
    fn extend_flips_witness_of_unsatisfied_clause() {
        let mut internal = new_internal(3);
        set_assign(&mut internal, 1, false);
        set_assign(&mut internal, 2, false);
        set_assign(&mut internal, 3, false);
        let c = make_clause(10, vec![1, 2, 3]);
        internal.push_clause_on_extension(1, c);
        assert_eq!(internal.stats.weakened, 1);
        assert_eq!(internal.stats.weakened_lengths, 3);
        assert!(extend_marked(&internal.witness, 1));

        internal.extend();
        assert!(internal.extended);
        assert_eq!(internal.ext_ival(1), 1);
        assert_eq!(internal.ext_ival(2), -2);
        assert_eq!(internal.ext_ival(3), -3);
        assert_eq!(internal.stats.extended, 1);
        assert_eq!(internal.stats.extensions, 1);
    }

    #[test]
    fn extend_satisfied_clause_updates_blit() {
        let mut internal = new_internal(3);
        set_assign(&mut internal, 1, false);
        set_assign(&mut internal, 2, false);
        set_assign(&mut internal, 3, true);
        let c = make_clause(10, vec![1, 2, 3]);
        internal.push_clause_on_extension(1, c);

        internal.extend();
        // The clause is satisfied by 3, so the witness is not flipped
        // and the satisfying literal replaces the blocking literal.
        assert_eq!(internal.ext_ival(1), -1);
        assert_eq!(internal.stats.extended, 0);
        assert_eq!(internal.ext_witness_data()[0].blit, 3);
        assert!(internal.ext_clause_data().contains(&2));
        assert!(!internal.ext_clause_data().contains(&3));
    }

    #[test]
    fn extend_blocked_by_blit_or_witness() {
        // Blocked by the blocking literal.
        let mut internal = new_internal(3);
        set_assign(&mut internal, 1, false);
        set_assign(&mut internal, 2, true);
        set_assign(&mut internal, 3, false);
        let c = make_clause(10, vec![1, 2, 3]);
        internal.push_clause_on_extension(1, c);
        internal.extend();
        assert_eq!(internal.ext_ival(1), -1);
        assert_eq!(internal.stats.extended, 0);

        // Blocked by the witness itself.
        let mut internal = new_internal(3);
        set_assign(&mut internal, 1, true);
        set_assign(&mut internal, 2, false);
        set_assign(&mut internal, 3, false);
        let c = make_clause(10, vec![1, 2, 3]);
        internal.push_clause_on_extension(1, c);
        internal.extend();
        assert_eq!(internal.ext_ival(1), 1);
        assert_eq!(internal.stats.extended, 0);
    }

    #[test]
    fn binary_clause_extension_and_traversal() {
        let mut internal = new_internal(3);
        set_assign(&mut internal, 1, false);
        set_assign(&mut internal, 2, false);
        set_assign(&mut internal, 3, false);
        internal.push_binary_clause_on_extension(7, 1, 2);
        let long_id = (1i64 << 33) + 5;
        internal.push_binary_clause_on_extension(long_id, -2, 3);

        let mut col = collect();
        assert!(internal.traverse_witnesses_forward(&mut col));
        assert_eq!(col.items.len(), 2);
        // Forward: blocking literal first, then the embedded witness.
        assert_eq!(col.items[0], (vec![2, 1], vec![1], 7));
        assert_eq!(col.items[1], (vec![3, -2], vec![-2], long_id));

        let mut col = collect();
        assert!(internal.traverse_witnesses_backward(&mut col));
        assert_eq!(col.items.len(), 2);
        assert_eq!(col.items[0], (vec![3, -2], vec![-2], long_id));
        assert_eq!(col.items[1], (vec![2, 1], vec![1], 7));

        internal.extend();
        assert_eq!(internal.ext_ival(1), 1);
        assert_eq!(internal.ext_ival(-2), -2);
        assert_eq!(internal.stats.extended, 1);
    }

    #[test]
    fn single_clause_traversal_order() {
        let mut internal = new_internal(3);
        internal.push_clause_on_extension_with_id(10, 1, &[1, 2, 3]);

        let mut col = collect();
        assert!(internal.traverse_witnesses_forward(&mut col));
        // Forward: [blit, embedded witness, other literals...].
        assert_eq!(col.items, vec![(vec![2, 1, 3], vec![1], 10)]);

        let mut col = collect();
        assert!(internal.traverse_witnesses_backward(&mut col));
        // Backward: [blit, other literals..., embedded witness].
        assert_eq!(col.items, vec![(vec![2, 3, 1], vec![1], 10)]);

        // Early abort.
        let mut col = Collect {
            stop_at: Some(1),
            ..collect()
        };
        internal.push_clause_on_extension_with_id(11, 2, &[2, 3, 1]);
        assert!(!internal.traverse_witnesses_forward(&mut col));
        assert_eq!(col.items.len(), 1);
    }

    #[test]
    fn cube_stack_extension_and_traversal() {
        let mut internal = new_internal(4);
        for lit in 1..=4 {
            set_assign(&mut internal, lit, false);
        }
        internal.create_cube_stack(&[1, 2]);
        internal.push_cube_clause(make_clause(20, vec![1, 3, 4]));
        internal.push_cube_clause(make_clause(21, vec![2, 3, 4]));
        internal.terminate_cube_stack();
        assert_eq!(internal.stats.weakened, 2);
        assert_eq!(internal.stats.weakened_lengths, 6);

        let mut col = collect();
        assert!(internal.traverse_witnesses_forward(&mut col));
        assert_eq!(
            col.items,
            vec![
                (vec![1, 3, 4], vec![1, 2], 20),
                (vec![2, 3, 4], vec![1, 2], 21),
            ]
        );

        internal.extend();
        // The first cube clause is unsatisfied, so the whole cube is
        // assigned.
        assert_eq!(internal.ext_ival(1), 1);
        assert_eq!(internal.ext_ival(2), 2);
        assert_eq!(internal.stats.extended, 2);
    }

    #[test]
    fn cube_stack_already_satisfied() {
        let mut internal = new_internal(4);
        set_assign(&mut internal, 1, true);
        set_assign(&mut internal, 2, true);
        set_assign(&mut internal, 3, false);
        set_assign(&mut internal, 4, false);
        internal.create_cube_stack(&[1, 2]);
        internal.push_cube_clause(make_clause(20, vec![1, 3, 4]));
        internal.terminate_cube_stack();

        internal.extend();
        assert_eq!(internal.stats.extended, 0);
        assert_eq!(internal.ext_ival(3), -3);
    }

    #[test]
    fn external_clause_and_witness() {
        let mut internal = new_internal(3);
        // Single witness.
        internal.push_external_clause_and_witness_on_extension(&[1, 2, 3], &[1], 99);
        let mut col = collect();
        assert!(internal.traverse_witnesses_forward(&mut col));
        assert_eq!(col.items, vec![(vec![2, 1, 3], vec![1], 99)]);

        // Witness cube.
        let mut internal = new_internal(3);
        internal.push_external_clause_and_witness_on_extension_stack(&[1, 2, 3], &[1, 2], 100);
        let mut col = collect();
        assert!(internal.traverse_witnesses_forward(&mut col));
        assert_eq!(col.items, vec![(vec![1, 2, 3], vec![1, 2], 100)]);

        // Extension through the single-witness external record.
        let mut internal = new_internal(3);
        for lit in 1..=3 {
            set_assign(&mut internal, lit, false);
        }
        internal.push_external_clause_on_extension(&[1, 2, 3], &[1], 99);
        internal.extend();
        assert_eq!(internal.ext_ival(1), 1);
    }

    #[test]
    fn flat_streaming_primitives() {
        let mut internal = new_internal(3);
        for lit in 1..=3 {
            set_assign(&mut internal, lit, false);
        }
        internal.push_zero_on_extension_stack();
        internal.push_witness_literal_on_extension_stack(1);
        internal.push_zero_on_extension_stack();
        internal.push_id_on_extension_stack(42);
        internal.push_zero_on_extension_stack();
        internal.push_clause_literal_on_extension_stack(1);
        internal.push_clause_literal_on_extension_stack(2);
        internal.push_clause_literal_on_extension_stack(3);
        assert_eq!(internal.extension, vec![0, 1, 0, 0, 42, 0, 1, 2, 3]);
        assert!(extend_marked(&internal.witness, 1));

        let mut col = collect();
        assert!(internal.traverse_witnesses_forward(&mut col));
        assert_eq!(col.items, vec![(vec![1, 2, 3], vec![1], 42)]);

        let mut col = collect();
        assert!(internal.traverse_witnesses_backward(&mut col));
        assert_eq!(col.items, vec![(vec![1, 2, 3], vec![1], 42)]);

        internal.extend();
        assert_eq!(internal.ext_ival(1), 1);
        assert_eq!(internal.stats.extended, 1);
    }

    #[test]
    fn old_named_wrappers_delegate_to_new_format() {
        let mut internal = new_internal(3);
        let c = make_clause(10, vec![1, 2, 3]);
        internal.push_clause_on_extension_stack(c, 1);
        internal.push_binary_clause_on_extension_stack(11, 2, 3);
        assert!(internal.extension.is_empty());

        let mut col = collect();
        assert!(internal.traverse_witnesses_forward(&mut col));
        assert_eq!(col.items.len(), 2);
        assert_eq!(col.items[0], (vec![2, 1, 3], vec![1], 10));
        assert_eq!(col.items[1], (vec![3, 2], vec![2], 11));
    }

    #[test]
    fn conclude_sat_without_and_with_proof() {
        // Without a proof object this is a no-op (and does not extend).
        let mut internal = new_internal(2);
        internal.conclude_sat();
        assert!(!internal.concluded);
        assert!(!internal.extended);

        // With a proof object the solver concludes and extends.
        let mut internal = new_internal(2);
        set_assign(&mut internal, 1, true);
        set_assign(&mut internal, 2, false);
        let proof = Box::into_raw(Box::new(crate::proof::Proof::new(
            &mut internal as *mut Internal,
        )));
        internal.proof = proof as usize;
        internal.conclude_sat();
        assert!(internal.concluded);
        assert!(internal.extended);
        assert_eq!(internal.ext_ival(1), 1);
        assert_eq!(internal.ext_ival(2), -2);
        // A second call is a no-op.
        internal.conclude_sat();
    }

    #[test]
    fn traverse_unsat_is_true() {
        let mut internal = new_internal(3);
        internal.push_clause_on_extension_with_id(10, 1, &[1, 2, 3]);
        internal.unsat = true;
        let mut col = collect();
        assert!(internal.traverse_witnesses_forward(&mut col));
        assert!(internal.traverse_witnesses_backward(&mut col));
        assert!(col.items.is_empty());
    }

}
