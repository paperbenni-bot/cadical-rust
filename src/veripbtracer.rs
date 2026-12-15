// Ported from legacy/src/veripbtracer.cpp and legacy/src/veripbtracer.hpp
//
// Deviation: the upstream hash table of weakened clause ids (used
// only to test whether a deleted id was previously weakened) is
// replaced by a 'HashSet'; the observable proof output is
// unchanged.  VeriPB output is always textual in upstream.

use crate::internal::Internal;
use crate::tracer::{proof_message, proof_print_enabled, ProofOutput};
use std::collections::HashSet;

pub struct VeripbTracer {
    pub internal: *mut Internal,
    pub file: *mut ProofOutput,
    pub binary: bool,
    pub with_antecedents: bool,
    pub checked_deletions: bool,
    pub added: u64,
    pub deleted: u64,
    pub weakened_ids: HashSet<i64>,
    pub last_id: i64,
}

impl VeripbTracer {
    pub fn new(
        internal: *mut Internal,
        file: *mut ProofOutput,
        binary: bool,
        antecedents: bool,
        checked: bool,
    ) -> Self {
        VeripbTracer {
            internal,
            file,
            binary,
            with_antecedents: antecedents,
            checked_deletions: checked,
            added: 0,
            deleted: 0,
            weakened_ids: HashSet::new(),
            last_id: 0,
        }
    }

    pub fn connect_internal(&mut self, internal: *mut Internal) {
        self.internal = internal;
    }

    fn out(&mut self) -> Option<&mut ProofOutput> {
        if self.file.is_null() {
            None
        } else {
            unsafe { Some(&mut *self.file) }
        }
    }

    pub fn closed(&self) -> bool {
        self.file.is_null() || unsafe { (*self.file).closed() }
    }

    fn find_and_delete(&mut self, id: i64) -> bool {
        self.weakened_ids.remove(&id)
    }

    fn veripb_add_derived_clause_witness(
        &mut self,
        id: i64,
        redundant: bool,
        witness: i32,
        clause: &[i32],
    ) {
        let checked_deletions = self.checked_deletions;
        let out = match self.out() {
            Some(f) => f,
            None => return,
        };
        out.put_str("red ");
        for &lit in clause {
            out.put_str("1 ");
            if lit < 0 {
                out.put_byte(b'~');
            }
            out.put_byte(b'x');
            out.put_int(lit.unsigned_abs() as i32);
            out.put_byte(b' ');
        }
        out.put_str(">= 1 : ");
        out.put_byte(b'x');
        out.put_int(witness.unsigned_abs() as i32);
        out.put_str(" -> ");
        if witness < 0 {
            out.put_byte(b'0');
        } else {
            out.put_byte(b'1');
        }
        out.put_str(";\n");
        if !redundant && checked_deletions {
            out.put_str("core id ");
            out.put_i64(id);
            out.put_str(";\n");
        }
    }

    fn veripb_add_derived_clause_chain(
        &mut self,
        id: i64,
        redundant: bool,
        clause: &[i32],
        chain: &[i64],
    ) {
        let checked_deletions = self.checked_deletions;
        let out = match self.out() {
            Some(f) => f,
            None => return,
        };
        out.put_str("pol ");
        let mut first = true;
        for &cid in chain.iter().rev() {
            if first {
                first = false;
                out.put_i64(cid);
            } else {
                out.put_byte(b' ');
                out.put_i64(cid);
                out.put_str(" + s");
            }
        }
        out.put_str(";\n");
        out.put_str("e ");
        for &lit in clause {
            out.put_str("1 ");
            if lit < 0 {
                out.put_byte(b'~');
            }
            out.put_byte(b'x');
            out.put_int(lit.unsigned_abs() as i32);
            out.put_byte(b' ');
        }
        out.put_str(">= 1 : ");
        out.put_i64(id);
        out.put_str(";\n");
        if !redundant && checked_deletions {
            out.put_str("core id ");
            out.put_i64(id);
            out.put_str(";\n");
        }
    }

    fn veripb_add_derived_clause_plain(&mut self, id: i64, redundant: bool, clause: &[i32]) {
        let checked_deletions = self.checked_deletions;
        let out = match self.out() {
            Some(f) => f,
            None => return,
        };
        out.put_str("rup ");
        for &lit in clause {
            out.put_str("1 ");
            if lit < 0 {
                out.put_byte(b'~');
            }
            out.put_byte(b'x');
            out.put_int(lit.unsigned_abs() as i32);
            out.put_byte(b' ');
        }
        out.put_str(">= 1;\n");
        if !redundant && checked_deletions {
            out.put_str("core id ");
            out.put_i64(id);
            out.put_str(";\n");
        }
    }

    fn veripb_begin_proof(&mut self, reserved_ids: i64) {
        if let Some(f) = self.out() {
            f.put_str("pseudo-Boolean proof version 3.0\n");
            f.put_str("f ");
            f.put_i64(reserved_ids);
            f.put_str(";\n");
        }
    }

    fn veripb_delete_clause(&mut self, id: i64, redundant: bool) {
        if !redundant && self.checked_deletions && self.find_and_delete(id) {
            return;
        }
        let checked_deletions = self.checked_deletions;
        if let Some(f) = self.out() {
            if redundant || !checked_deletions {
                f.put_str("del id ");
            } else {
                f.put_str("delc ");
            }
            f.put_i64(id);
            f.put_str(";\n");
        }
    }

    fn veripb_report_status(&mut self, unsat: bool, conflict_id: i64) {
        if let Some(f) = self.out() {
            f.put_str("output NONE;\n");
            if unsat {
                f.put_str("conclusion UNSAT : ");
                f.put_i64(conflict_id);
                f.put_str(";\n");
            } else {
                f.put_str("conclusion NONE;\n");
            }
            f.put_str("end pseudo-Boolean proof;\n");
        }
    }

    fn veripb_strengthen(&mut self, id: i64) {
        if !self.checked_deletions {
            return;
        }
        if let Some(f) = self.out() {
            f.put_str("core id ");
            f.put_i64(id);
            f.put_str(";\n");
        }
    }

    pub fn begin_proof(&mut self, id: i64) {
        if self.closed() {
            return;
        }
        self.veripb_begin_proof(id);
    }

    pub fn add_original_clause(&mut self, _id: i64, _clause: &[i32], _restored: bool) {
        // VeriPB tracers do not trace original clauses (they are
        // part of the input formula / the 'f' header count).
    }

    pub fn add_derived_clause(
        &mut self,
        id: i64,
        redundant: bool,
        witness: i32,
        clause: &[i32],
        chain: &[i64],
    ) {
        if self.closed() {
            return;
        }
        if witness != 0 && clause.first().copied() == Some(witness) {
            self.veripb_add_derived_clause_witness(id, redundant, witness, clause);
        } else if self.with_antecedents && !chain.is_empty() {
            self.veripb_add_derived_clause_chain(id, redundant, clause, chain);
        } else if witness != 0 && !clause.is_empty() {
            // Upstream asserts 'witness == clause[0]'; without that
            // invariant the 'red' rule cannot be written faithfully.
            self.veripb_add_derived_clause_plain(id, redundant, clause);
        } else {
            self.veripb_add_derived_clause_plain(id, redundant, clause);
        }
        self.added += 1;
    }

    pub fn delete_clause(&mut self, id: i64, redundant: bool, _clause: &[i32]) {
        if self.closed() {
            return;
        }
        self.veripb_delete_clause(id, redundant);
        self.deleted += 1;
    }

    pub fn report_status(&mut self, status: i32, conflict_id: i64) {
        if self.closed() {
            return;
        }
        self.veripb_report_status(status == 20, conflict_id);
    }

    pub fn weaken_minus(&mut self, id: i64, _clause: &[i32]) {
        if !self.checked_deletions {
            return;
        }
        if self.closed() {
            return;
        }
        self.last_id = id;
        self.weakened_ids.insert(id);
    }

    pub fn strengthen(&mut self, id: i64) {
        if self.closed() {
            return;
        }
        self.veripb_strengthen(id);
    }

    fn print_statistics(&mut self) {
        let bytes = match self.out() {
            Some(f) => f.bytes(),
            None => 0,
        };
        let total = self.added + self.deleted;
        proof_message(
            self.internal,
            &format!(
                "VeriPB {} added clauses {:.2}%",
                self.added,
                crate::util::percent(self.added as f64, total as f64)
            ),
        );
        proof_message(
            self.internal,
            &format!(
                "VeriPB {} deleted clauses {:.2}%",
                self.deleted,
                crate::util::percent(self.deleted as f64, total as f64)
            ),
        );
        proof_message(
            self.internal,
            &format!(
                "VeriPB {} bytes ({:.2} MB)",
                bytes,
                bytes as f64 / ((1u64 << 20) as f64)
            ),
        );
    }

    pub fn close(&mut self, print: bool) {
        if self.closed() {
            return;
        }
        let print = proof_print_enabled(self.internal, print);
        let name = match self.out() {
            Some(f) => f.name().to_string(),
            None => String::new(),
        };
        if let Some(f) = self.out() {
            f.close();
        }
        if print {
            proof_message(
                self.internal,
                &format!("VeriPB proof file '{}' closed", name),
            );
            self.print_statistics();
        }
    }

    pub fn flush(&mut self, print: bool) {
        if self.closed() {
            return;
        }
        if let Some(f) = self.out() {
            f.flush();
        }
        let stdout = match self.out() {
            Some(f) => f.is_stdout(),
            None => false,
        };
        if !stdout && proof_print_enabled(self.internal, print) {
            let name = match self.out() {
                Some(f) => f.name().to_string(),
                None => String::new(),
            };
            proof_message(
                self.internal,
                &format!("VeriPB proof file '{}' flushed", name),
            );
            self.print_statistics();
        }
    }
}

impl Drop for VeripbTracer {
    fn drop(&mut self) {
        if !self.file.is_null() {
            unsafe {
                drop(Box::from_raw(self.file));
            }
            self.file = std::ptr::null_mut();
        }
    }
}
