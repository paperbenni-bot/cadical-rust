// Ported from legacy/src/lrattracer.cpp and legacy/src/lrattracer.hpp
//
// Deviation: 'report_status' for an UNSAT result emits the final
// empty-clause line ('<conflict_id> 0 0').  Upstream obtains this
// line from 'Proof::add_derived_empty_clause' at 'learn_empty_clause'
// time, but that call site is a TODO stub in 'analyze.rs' (outside
// the proof-tracing scope), and the LRAT chains built by conflict
// analysis are discarded there.  The emitted line therefore has an
// empty proof chain and is only structurally meaningful; learned
// clauses from conflict analysis are likewise not streamed (the
// 'new_learned_redundant_clause' proof call is a TODO in
// 'clause.rs').  See src/solver.rs for the remaining LRAT gaps.

use crate::internal::Internal;
use crate::tracer::{proof_message, proof_print_enabled, ProofOutput};

pub struct LratTracer {
    pub internal: *mut Internal,
    pub file: *mut ProofOutput,
    pub binary: bool,
    pub added: u64,
    pub deleted: u64,
    pub latest_id: i64,
    pub delete_ids: Vec<i64>,
}

impl LratTracer {
    pub fn new(internal: *mut Internal, file: *mut ProofOutput, binary: bool) -> Self {
        LratTracer {
            internal,
            file,
            binary,
            added: 0,
            deleted: 0,
            latest_id: 0,
            delete_ids: Vec::new(),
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

    fn put_binary_zero(&mut self) {
        if let Some(f) = self.out() {
            f.put_byte(0);
        }
    }

    fn put_binary_lit(&mut self, lit: i32) {
        assert!(lit != i32::MIN);
        let idx = lit.unsigned_abs();
        let mut x = 2u32 * idx + (lit < 0) as u32;
        loop {
            if x & !0x7fu32 == 0 {
                if let Some(f) = self.out() {
                    f.put_byte(x as u8);
                }
                break;
            }
            if let Some(f) = self.out() {
                f.put_byte(((x & 0x7f) | 0x80) as u8);
            }
            x >>= 7;
        }
    }

    fn put_binary_id(&mut self, id: i64) {
        let mut x = (id.unsigned_abs()) as u64;
        x = 2 * x + (id < 0) as u64;
        loop {
            if x & !0x7fu64 == 0 {
                if let Some(f) = self.out() {
                    f.put_byte(x as u8);
                }
                break;
            }
            if let Some(f) = self.out() {
                f.put_byte(((x & 0x7f) | 0x80) as u8);
            }
            x >>= 7;
        }
    }

    fn lrat_add_clause(&mut self, id: i64, clause: &[i32], chain: &[i64]) {
        if !self.delete_ids.is_empty() {
            let delete_ids = std::mem::take(&mut self.delete_ids);
            if self.binary {
                if let Some(f) = self.out() {
                    f.put_byte(b'd');
                }
                for did in &delete_ids {
                    self.put_binary_id(*did);
                }
                self.put_binary_zero();
            } else {
                let latest_id = self.latest_id;
                let out = match self.out() {
                    Some(f) => f,
                    None => return,
                };
                out.put_i64(latest_id);
                out.put_byte(b' ');
                out.put_str("d ");
                for did in &delete_ids {
                    out.put_i64(*did);
                    out.put_byte(b' ');
                }
                out.put_str("0\n");
            }
        }
        self.latest_id = id;
        if self.binary {
            if let Some(f) = self.out() {
                f.put_byte(b'a');
            }
            self.put_binary_id(id);
            for &lit in clause {
                self.put_binary_lit(lit);
            }
            self.put_binary_zero();
            for &c in chain {
                self.put_binary_id(c);
            }
            self.put_binary_zero();
        } else {
            let out = match self.out() {
                Some(f) => f,
                None => return,
            };
            out.put_i64(id);
            out.put_byte(b' ');
            for &lit in clause {
                out.put_int(lit);
                out.put_byte(b' ');
            }
            out.put_str("0 ");
            for &c in chain {
                out.put_i64(c);
                out.put_byte(b' ');
            }
            out.put_str("0\n");
        }
    }

    pub fn add_original_clause(&mut self, _id: i64, _clause: &[i32], _restored: bool) {
        // 'LratTracer' does not override 'add_original_clause':
        // original clauses are implicit in the LRAT checker.
    }

    pub fn add_derived_clause(&mut self, id: i64, clause: &[i32], chain: &[i64]) {
        if self.closed() {
            return;
        }
        self.lrat_add_clause(id, clause, chain);
        self.added += 1;
    }

    pub fn delete_clause(&mut self, id: i64, _clause: &[i32]) {
        if self.closed() {
            return;
        }
        self.delete_ids.push(id);
        self.deleted += 1;
    }

    pub fn begin_proof(&mut self, id: i64) {
        if self.closed() {
            return;
        }
        self.latest_id = id;
    }

    pub fn report_status(&mut self, status: i32, id: i64) {
        // Deviation (see header): emit the final empty clause,
        // unless it was already streamed with this id (as in the
        // units-conflict parse path, where the filtered empty
        // clause is added through 'add_derived_clause').
        if self.closed() || status != 20 {
            return;
        }
        let eid = if id != 0 {
            id
        } else if self.latest_id != 0 {
            self.latest_id + 1
        } else {
            return;
        };
        if eid == self.latest_id && self.added > 0 {
            return;
        }
        self.lrat_add_clause(eid, &[], &[]);
        self.added += 1;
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
                "LRAT {} added clauses {:.2}%",
                self.added,
                crate::util::percent(self.added as f64, total as f64)
            ),
        );
        proof_message(
            self.internal,
            &format!(
                "LRAT {} deleted clauses {:.2}%",
                self.deleted,
                crate::util::percent(self.deleted as f64, total as f64)
            ),
        );
        proof_message(
            self.internal,
            &format!(
                "LRAT {} bytes ({:.2} MB)",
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
                &format!("LRAT proof file '{}' closed", name),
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
                &format!("LRAT proof file '{}' flushed", name),
            );
            self.print_statistics();
        }
    }
}

impl Drop for LratTracer {
    fn drop(&mut self) {
        if !self.file.is_null() {
            unsafe {
                drop(Box::from_raw(self.file));
            }
            self.file = std::ptr::null_mut();
        }
    }
}
