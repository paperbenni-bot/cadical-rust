// Ported from legacy/src/definition.cpp and legacy/src/elim.hpp
//
// This module extracts 'definitions' of a pivot literal with the 'citten'
// sub-solver (called 'kitten' in the Rust FFI bindings, see 'kitten.rs').
// Upstream post-3.1.0 'definition.cpp' uses only the clausal-core API
// ('citten_compute_clausal_core', 'citten_shrink_to_clausal_core',
// 'citten_traverse_core_ids', 'citten_traverse_core_clauses' and
// 'citten_trace_core'); it does not use the removed prime-implicant API.
//
// Deviation: the C++ 'Eliminator' owns the 'proof_clauses' vector used by
// the proof-extraction callbacks ('proof_clause' in 'elim.hpp').  The Rust
// 'Eliminator' ('elim.rs') has no such field, and this port is restricted
// to this file, so the vector is kept in the local 'DefinitionExtractor'
// state instead (it is only used within 'find_definition' and cleared by
// the callbacks, exactly as upstream).

use crate::clause::{Clause, ClauseRef};
use crate::elim::Eliminator;
use crate::gates::GateType;
use crate::internal::Internal;
use crate::kitten as kit;
use crate::proof::Proof;
use std::os::raw::{c_uint, c_void};

/// 'proof_clause' of 'legacy/src/elim.hpp', used to extract DRAT/LRAT
/// proofs for learnt clauses produced while proving that a one-sided
/// definition yields a failed literal (see the callbacks below).
#[derive(Clone, Default)]
struct DefinitionProofClause {
    id: i64,
    literals: Vec<i32>,
    /// 'cid': the 'citten' id of the clause (LRAT only).
    cid: u32,
    learned: bool,
    chain: Vec<i64>,
}

/// 'definition_extractor' of 'legacy/src/definition.cpp': the state passed
/// to the 'citten' callbacks.
struct DefinitionExtractor {
    eliminator: *mut Eliminator,
    internal: *mut Internal,
    clauses: [Vec<*mut Clause>; 2],
    #[allow(dead_code)]
    lit: i32,
    unit: i32,
    proof_clauses: Vec<DefinitionProofClause>,
}

/// Convert a signed internal literal to the unsigned 'citten'
/// representation ('lit2citten' in 'legacy/src/internal.hpp').
///
/// This is the same encoding 'citten.c' uses internally ('int2u'): the
/// variable index minus one, shifted left by one, with the sign in the
/// least significant bit.
fn lit2citten(lit: i32) -> u32 {
    debug_assert!(lit != 0);
    let idx = lit.unsigned_abs() - 1;
    (lit < 0) as u32 + 2u32 * idx
}

/// Convert an unsigned 'citten' literal back to a signed internal literal
/// ('citten2lit' in 'legacy/src/internal.hpp').
fn citten2lit(ulit: u32) -> i32 {
    let mut res = (ulit / 2) as i32 + 1;
    if ulit & 1 != 0 {
        res = -res;
    }
    res
}

/// The 'citten' instance held by 'Internal' ('Internal::citten' in C++).
fn citten(internal: &Internal) -> *mut kit::Kitten {
    internal.cittent as *mut kit::Kitten
}

/// Map a 'citten' clause id exported by 'find_definition' back to the
/// originating clause and its sign (1 for the clauses containing 'lit',
/// 2 for the clauses containing '-lit'), as in
/// 'traverse_definition_core' / 'traverse_one_sided_core_lemma_with_lrat'.
fn clause_for_id(extractor: &DefinitionExtractor, id: u32) -> (*mut Clause, u32) {
    let size_clauses0 = extractor.clauses[0].len();
    debug_assert!(size_clauses0 <= u32::MAX as usize);
    debug_assert!((id as usize) < size_clauses0 + extractor.clauses[1].len());
    if (id as usize) < size_clauses0 {
        (extractor.clauses[0][id as usize], 1)
    } else {
        let tmp = id as usize - size_clauses0;
        debug_assert!(tmp < extractor.clauses[1].len());
        (extractor.clauses[1][tmp], 2)
    }
}

/// Used to extract definitions from 'citten'
/// ('traverse_definition_core' in 'legacy/src/definition.cpp').
extern "C" fn traverse_definition_core(state: *mut c_void, id: c_uint) {
    let extractor = unsafe { &mut *(state as *mut DefinitionExtractor) };
    let eliminator = extractor.eliminator;
    debug_assert!(!eliminator.is_null());

    let (clause, sign) = clause_for_id(extractor, id);
    unsafe {
        (*clause).set_gate(true);
    }
    unsafe { (*eliminator).gates.push(clause) };
    crate::LOG!(clause, "extracted gate");
    unsafe {
        (*eliminator).definition_unit |= sign as i32;
    }
}

/// Extracts relevant learnt clauses from 'citten' for DRAT proofs
/// ('traverse_one_sided_core_lemma' in 'legacy/src/definition.cpp').
extern "C" fn traverse_one_sided_core_lemma(
    state: *mut c_void,
    learned: bool,
    size: usize,
    lits: *const c_uint,
) {
    if !learned {
        return;
    }
    let extractor = unsafe { &mut *(state as *mut DefinitionExtractor) };
    let internal = extractor.internal;
    debug_assert!(!internal.is_null());
    let unit = extractor.unit;

    if size != 0 {
        let mut pc = DefinitionProofClause::default();
        unsafe {
            (*internal).clause_id += 1;
            pc.id = (*internal).clause_id;
        }
        pc.literals.push(unit);
        for i in 0..size {
            // conversion from the unsigned 'citten' representation
            pc.literals.push(citten2lit(unsafe { *lits.add(i) }));
        }
        extractor.proof_clauses.push(pc.clone());
        debug_assert!(unsafe { (*internal).proof != 0 });
        let proof = unsafe { (*internal).proof } as *mut Proof;
        unsafe {
            (*proof).add_derived_clause_literals(pc.id, true, &pc.literals, &pc.chain);
        }
    } else {
        unsafe {
            (*internal).assign_unit(unit);
        }
        let proof_clauses = extractor.proof_clauses.clone();
        debug_assert!(unsafe { (*internal).proof != 0 });
        let proof = unsafe { (*internal).proof } as *mut Proof;
        for pc in proof_clauses.iter() {
            unsafe {
                (*proof).delete_clause(pc.id, true, &pc.literals);
            }
        }
        extractor.proof_clauses.clear();
    }
}

/// Extract LRAT proofs for relevant clauses
/// ('traverse_one_sided_core_lemma_with_lrat' in
/// 'legacy/src/definition.cpp').
#[allow(clippy::too_many_arguments)]
extern "C" fn traverse_one_sided_core_lemma_with_lrat(
    state: *mut c_void,
    cid: c_uint,
    id: c_uint,
    learned: bool,
    size: usize,
    lits: *const c_uint,
    chain_size: usize,
    chain: *const c_uint,
) {
    let extractor = unsafe { &mut *(state as *mut DefinitionExtractor) };
    let internal = extractor.internal;
    debug_assert!(!internal.is_null());
    let unit = extractor.unit;

    if !learned {
        // remember clauses for mapping to 'citten' internal ids
        debug_assert!(size != 0);
        debug_assert_eq!(chain_size, 0);
        let mut pc = DefinitionProofClause::default();
        pc.cid = cid;
        pc.learned = false;
        let (clause, _) = clause_for_id(extractor, id);
        // SAFETY: 'clause' is a live clause owned by the eliminator.
        pc.id = unsafe { ClauseRef::from_raw(clause) }.id();
        extractor.proof_clauses.push(pc);
    } else {
        // actually add to proof
        debug_assert!(chain_size != 0);
        if size != 0 {
            let mut pc = DefinitionProofClause::default();
            unsafe {
                (*internal).clause_id += 1;
                pc.id = (*internal).clause_id;
            }
            pc.cid = cid;
            pc.learned = true;
            pc.literals.push(unit);
            for i in 0..size {
                // conversion from the unsigned 'citten' representation
                pc.literals.push(citten2lit(unsafe { *lits.add(i) }));
            }
            // The antecedents are traversed in reverse order; map each
            // 'citten' id back to the (DRAT/LRAT) id assigned above.
            for i in (0..chain_size).rev() {
                let needed = unsafe { *chain.add(i) };
                let mut found: i64 = 0;
                for cpc in extractor.proof_clauses.iter() {
                    if cpc.cid == needed {
                        found = cpc.id;
                        break;
                    }
                }
                debug_assert!(found != 0);
                pc.chain.push(found);
            }
            extractor.proof_clauses.push(pc.clone());
            debug_assert!(unsafe { (*internal).proof != 0 });
            let proof = unsafe { (*internal).proof } as *mut Proof;
            unsafe {
                (*proof).add_derived_clause_literals(pc.id, true, &pc.literals, &pc.chain);
            }
        } else {
            // learn unit and finish proof
            debug_assert!(unsafe { (*internal).lrat_chain.is_empty() });
            for i in (0..chain_size).rev() {
                let needed = unsafe { *chain.add(i) };
                let mut found: i64 = 0;
                for cpc in extractor.proof_clauses.iter() {
                    if cpc.cid == needed {
                        found = cpc.id;
                        break;
                    }
                }
                debug_assert!(found != 0);
                unsafe {
                    (*internal).lrat_chain.push(found);
                }
            }
            unsafe {
                (*internal).assign_unit(unit);
            }
            debug_assert!(unsafe { (*internal).lrat_chain.is_empty() });
            let proof_clauses = extractor.proof_clauses.clone();
            debug_assert!(unsafe { (*internal).proof != 0 });
            let proof = unsafe { (*internal).proof } as *mut Proof;
            for pc in proof_clauses.iter() {
                if pc.learned {
                    unsafe {
                        (*proof).delete_clause(pc.id, true, &pc.literals);
                    }
                }
            }
            extractor.proof_clauses.clear();
        }
    }
}

impl Internal {
    // Code ported from kissat.  'Citten' (and kissat) use the unsigned
    // representation for literals whereas CaDiCaL uses the signed
    // representation.  Conversion is necessary for communication using
    // 'lit2citten' and 'citten2lit'.  This code is called in 'elim' and
    // 'citten' is initialized beforehand.  To avoid confusion all CaDiCaL
    // internal definitions with 'citten' are called 'citten'.
    //
    // Find a definition for the given pivot with the 'kitten' sub-solver
    // ('Internal::find_definition' in 'legacy/src/definition.cpp').
    pub fn find_definition(&mut self, eliminator: &mut Eliminator, lit: i32) {
        if self.opts.elimdef == 0 {
            return;
        }
        if self.unsat {
            return;
        }
        if self.val(lit) != 0 {
            return;
        }
        if !eliminator.gates.is_empty() {
            return;
        }
        debug_assert_eq!(self.val(lit), 0);
        debug_assert_eq!(self.level, 0);
        debug_assert!(self.cittent != 0);
        let citten = citten(self);

        let not_lit = -lit;
        let clauses0 = self.occs(lit).clone();
        let clauses1 = self.occs(not_lit).clone();
        let mut extractor = DefinitionExtractor {
            eliminator: eliminator as *mut Eliminator,
            internal: self as *mut Internal,
            clauses: [clauses0, clauses1],
            lit,
            unit: 0,
            proof_clauses: Vec::new(),
        };

        self.citten_clear_track_log_terminate();

        let mut exported: u32 = 0;
        for sign in 0..2u32 {
            let except = if sign != 0 {
                lit2citten(not_lit)
            } else {
                lit2citten(lit)
            };
            for &c in extractor.clauses[sign as usize].iter() {
                // To avoid copying the literals of 'c' in their unsigned
                // representation we instead implement the translation in
                // 'citten': the pivot literal itself is passed as the
                // 'except' literal and skipped there.
                // SAFETY: 'c' is a live clause in an occurrence list; only
                // its header and literals are read.
                let c_ref = unsafe { ClauseRef::from_raw(c) };
                if !c_ref.garbage() {
                    crate::LOG!(c, "adding to citten");
                    unsafe {
                        kit::kitten_clause_with_id_and_exception(
                            citten,
                            exported,
                            c_ref.size() as usize,
                            c_ref.lits_ptr(),
                            except,
                        );
                    }
                }
                exported += 1;
            }
        }

        self.stats.eliminate_def_check += 1;
        let limit = self.opts.elimdefticks as u64;
        unsafe {
            kit::kitten_set_ticks_limit(citten, limit);
        }
        let status = unsafe { kit::kitten_solve(citten) };

        // The C++ version uses 'goto ABORT' here (also when no clause was
        // exported at all); this is expressed with an 'abort' flag.
        let mut abort = exported == 0;
        if !abort && status == 20 {
            crate::LOG!("sub-solver result UNSAT shows definition exists");
            let mut learned: u64 = 0;
            let mut reduced =
                unsafe { kit::kitten_compute_clausal_core(citten, &mut learned) };
            crate::LOG!(
                "1st sub-solver core of size {} original clauses out of {}",
                reduced,
                exported
            );
            for i in 2..=self.opts.elimdefcores {
                let _ = i; // only used by the (compiled out) LOG! below
                unsafe {
                    kit::kitten_shrink_to_clausal_core(citten);
                    kit::kitten_shuffle_clauses(citten);
                    kit::kitten_set_ticks_limit(citten, 10u64.wrapping_mul(limit));
                }
                let tmp = unsafe { kit::kitten_solve(citten) };
                debug_assert!(tmp == 0 || tmp == 20);
                if tmp == 0 {
                    crate::LOG!("aborting core extraction");
                    abort = true;
                    break;
                }
                let previous = reduced;
                reduced = unsafe { kit::kitten_compute_clausal_core(citten, &mut learned) };
                crate::LOG!(
                    "{} sub-solver core of size {} original clauses out of {}",
                    i,
                    reduced,
                    exported
                );
                debug_assert!(reduced <= previous);
            }
            let _ = reduced;

            if !abort {
                self.stats.eliminate_def_success += 1;
                eliminator.gatetype = GateType::Def as i32;
                eliminator.definition_unit = 0;
                let state = &mut extractor as *mut DefinitionExtractor as *mut c_void;
                unsafe {
                    kit::kitten_traverse_core_ids(citten, state, traverse_definition_core);
                }
                debug_assert!(eliminator.definition_unit != 0);
                let mut unit = 0;
                if eliminator.definition_unit == 2 {
                    unit = not_lit;
                } else if eliminator.definition_unit == 1 {
                    unit = lit;
                }

                if unit != 0 {
                    self.stats.eliminate_def_unit += 1;
                    crate::VERBOSE!(
                        2,
                        "one sided core definition extraction yields failed literal"
                    );
                    if self.proof != 0 {
                        extractor.unit = unit;
                        let state = &mut extractor as *mut DefinitionExtractor as *mut c_void;
                        if self.lrat {
                            unsafe {
                                kit::kitten_trace_core(
                                    citten,
                                    state,
                                    traverse_one_sided_core_lemma_with_lrat,
                                );
                            }
                        } else {
                            unsafe {
                                kit::kitten_traverse_core_clauses(
                                    citten,
                                    state,
                                    traverse_one_sided_core_lemma,
                                );
                            }
                        }
                    } else {
                        self.assign_unit(unit);
                    }
                    self.elim_propagate(eliminator, unit);
                }
            }
        }

        if abort || status != 20 {
            crate::LOG!("sub-solver failed to show that definition exists");
        }
        self.stats.eliminate_def_ticks += unsafe { kit::kitten_current_ticks(citten) } as i64;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::internal::Vals;
    use crate::flags::Flags;
    use crate::var::Var;

    /// Minimal 'Internal' setup which is sufficient for testing definition
    /// extraction (no assignments, all variables active), with the
    /// 'citten' sub-solver initialized as 'elim' does it ('init_citten').
    fn new_internal(max_var: i32) -> Internal {
        let mut internal = Internal::default();
        let nvars = (max_var + 1) as usize;
        internal.max_var = max_var;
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
        internal.phases.saved = vec![0i8; nvars];
        internal.phases.best = vec![0i8; nvars];
        internal.phases.forced = vec![0i8; nvars];
        internal.phases.prev = vec![0i8; nvars];
        internal.phases.target = vec![0i8; nvars];
        internal.stats.vars_active = max_var as i64;
        internal.opts.quiet = 1;
        internal.opts.elimdef = 1;
        internal.opts.elimdefcores = 1;
        internal.opts.elimdefticks = 200000;
        internal.init_occs();
        internal.init_citten();
        assert!(internal.cittent != 0);
        internal
    }

    fn new_clause(literals: Vec<i32>, id: i64) -> *mut Clause {
        Clause::new_alloc(id, false, 0, &literals)
    }

    /// Add a clause to the occurrence lists of all its literals.
    fn add_clause(internal: &mut Internal, c: *mut Clause) {
        // SAFETY: 'c' is a live clause owned by the caller; only its
        // literals are read.
        for lit in unsafe { ClauseRef::from_raw(c) }.lits_iter() {
            internal.occs(lit).push(c);
        }
    }

    fn free_clauses(clauses: &[*mut Clause]) {
        for &c in clauses.iter() {
            unsafe { crate::clause::Clause::free_alloc(c) };
        }
    }

    #[test]
    fn test_find_definition() {
        let mut internal = new_internal(3);
        // Exercise the repeated core-shrink iterations as well.
        internal.opts.elimdefcores = 3;
        let mut eliminator = Eliminator::new(&mut internal as *mut Internal);

        // The pivot '1' is defined as the conjunction '2 /\ 3':
        //
        //   (-1  2)  (-1  3)  (1 -2 -3)
        //
        // Stripping the pivot from these clauses yields '(2)', '(3)' and
        // '(-2 -3)', which is unsatisfiable, so 'find_definition' must
        // extract all three clauses as a definition gate (two-sided core,
        // hence no failed literal is produced).
        let c1 = new_clause(vec![-1, 2], 1);
        let c2 = new_clause(vec![-1, 3], 2);
        let c3 = new_clause(vec![1, -2, -3], 3);
        add_clause(&mut internal, c1);
        add_clause(&mut internal, c2);
        add_clause(&mut internal, c3);

        internal.find_definition(&mut eliminator, 1);

        assert_eq!(internal.stats.eliminate_def_check, 1);
        assert_eq!(internal.stats.eliminate_def_success, 1);
        assert_eq!(internal.stats.eliminate_def_unit, 0);
        assert_eq!(eliminator.gatetype, GateType::Def as i32);
        assert_eq!(eliminator.definition_unit, 3);
        assert_eq!(eliminator.gates.len(), 3);
        for &c in [c1, c2, c3].iter() {
            assert!(unsafe { ClauseRef::from_raw(c) }.gate());
            assert!(eliminator.gates.contains(&c));
        }

        internal.reset_citten();
        free_clauses(&[c1, c2, c3]);
    }

    #[test]
    fn test_find_definition_disabled() {
        let mut internal = new_internal(3);
        let mut eliminator = Eliminator::new(&mut internal as *mut Internal);

        // The same formula as in 'test_find_definition', but with the
        // 'elimdef' option switched off 'find_definition' must be a no-op.
        internal.opts.elimdef = 0;
        let c1 = new_clause(vec![-1, 2], 1);
        let c2 = new_clause(vec![-1, 3], 2);
        let c3 = new_clause(vec![1, -2, -3], 3);
        add_clause(&mut internal, c1);
        add_clause(&mut internal, c2);
        add_clause(&mut internal, c3);

        internal.find_definition(&mut eliminator, 1);

        assert_eq!(internal.stats.eliminate_def_check, 0);
        assert_eq!(internal.stats.eliminate_def_success, 0);
        assert!(eliminator.gates.is_empty());
        assert_eq!(eliminator.definition_unit, 0);
        for &c in [c1, c2, c3].iter() {
            assert!(!unsafe { ClauseRef::from_raw(c) }.gate());
        }

        internal.reset_citten();
        free_clauses(&[c1, c2, c3]);
    }

    #[test]
    fn test_find_definition_no_definition() {
        let mut internal = new_internal(3);
        let mut eliminator = Eliminator::new(&mut internal as *mut Internal);

        // '(1 2)' and '(-1 3)' strip to '(2)' and '(3)', which is
        // satisfiable, so there is no definition of '1' and no gate must
        // be extracted (although the check still ran).
        let c1 = new_clause(vec![1, 2], 1);
        let c2 = new_clause(vec![-1, 3], 2);
        add_clause(&mut internal, c1);
        add_clause(&mut internal, c2);

        internal.find_definition(&mut eliminator, 1);

        assert_eq!(internal.stats.eliminate_def_check, 1);
        assert_eq!(internal.stats.eliminate_def_success, 0);
        assert!(eliminator.gates.is_empty());
        assert_eq!(eliminator.definition_unit, 0);
        for &c in [c1, c2].iter() {
            assert!(!unsafe { ClauseRef::from_raw(c) }.gate());
        }

        internal.reset_citten();
        free_clauses(&[c1, c2]);
    }
}
