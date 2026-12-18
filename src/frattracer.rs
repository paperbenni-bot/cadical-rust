// Ported from legacy/src/frattracer.cpp and legacy/src/frattracer.hpp

use crate::internal::Internal;
use crate::tracer::{proof_message, proof_print_enabled, ProofOutput};

pub struct FratTracer {
    /// Non-owning back-pointer to the solver state (see 'DratTracer').
    pub internal: *mut Internal,
    /// Non-owning view of 'owned_file', kept because 'checker.rs'
    /// flushes the carrier through this field.  Never free it here.
    pub file: *mut ProofOutput,
    /// Owned proof file (transferred in 'new', dropped with the tracer).
    owned_file: Option<Box<ProofOutput>>,
    pub binary: bool,
    pub with_antecedents: bool,
    pub added: u64,
    pub deleted: u64,
    pub finalized: u64,
    pub original: u64,
}

impl FratTracer {
    pub fn new(
        internal: *mut Internal,
        file: *mut ProofOutput,
        binary: bool,
        antecedents: bool,
    ) -> Self {
        // Take ownership of 'file' (see 'DratTracer::new').
        // SAFETY: the caller transfers a live 'Box<ProofOutput>'
        // allocation exactly once; null means no file.
        let mut owned_file = if file.is_null() {
            None
        } else {
            Some(unsafe { Box::from_raw(file) })
        };
        let file = owned_file
            .as_deref_mut()
            .map_or(std::ptr::null_mut(), |f| f as *mut ProofOutput);
        FratTracer {
            internal,
            file,
            owned_file,
            binary,
            with_antecedents: antecedents,
            added: 0,
            deleted: 0,
            finalized: 0,
            original: 0,
        }
    }

    pub fn connect_internal(&mut self, internal: *mut Internal) {
        self.internal = internal;
    }

    fn out(&mut self) -> Option<&mut ProofOutput> {
        self.owned_file.as_deref_mut()
    }

    pub fn closed(&self) -> bool {
        self.owned_file.as_ref().map_or(true, |f| f.closed())
    }

    fn put_binary_zero(&mut self) {
        if let Some(f) = self.out() {
            f.put_byte(0);
        }
    }

    fn put_binary_lit(&mut self, lit: i32) {
        debug_assert!(lit != i32::MIN);
        let mut x = 2u32 * lit.unsigned_abs() + (lit < 0) as u32;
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

    fn put_binary_id(&mut self, id: i64, can_be_negative: bool) {
        let mut x = id.unsigned_abs();
        if can_be_negative {
            x = 2 * x + (id < 0) as u64;
        }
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

    fn frat_add_original_clause(&mut self, id: i64, clause: &[i32]) {
        if self.binary {
            if let Some(f) = self.out() {
                f.put_byte(b'o');
            }
            self.put_binary_id(id, false);
            for &lit in clause {
                self.put_binary_lit(lit);
            }
            self.put_binary_zero();
        } else {
            let out = match self.out() {
                Some(f) => f,
                None => return,
            };
            out.put_str("o ");
            out.put_i64(id);
            out.put_str("  ");
            for &lit in clause {
                out.put_int(lit);
                out.put_byte(b' ');
            }
            out.put_str("0\n");
        }
    }

    fn frat_add_derived_clause_plain(&mut self, id: i64, clause: &[i32]) {
        if self.binary {
            if let Some(f) = self.out() {
                f.put_byte(b'a');
            }
            self.put_binary_id(id, false);
            for &lit in clause {
                self.put_binary_lit(lit);
            }
            self.put_binary_zero();
        } else {
            let out = match self.out() {
                Some(f) => f,
                None => return,
            };
            out.put_str("a ");
            out.put_i64(id);
            out.put_str("  ");
            for &lit in clause {
                out.put_int(lit);
                out.put_byte(b' ');
            }
            out.put_str("0\n");
        }
    }

    fn frat_add_derived_clause_chain(&mut self, id: i64, clause: &[i32], chain: &[i64]) {
        if self.binary {
            if let Some(f) = self.out() {
                f.put_byte(b'a');
            }
            self.put_binary_id(id, false);
            for &lit in clause {
                self.put_binary_lit(lit);
            }
            self.put_binary_zero();
            if let Some(f) = self.out() {
                f.put_byte(b'l');
            }
            for &c in chain {
                self.put_binary_id(c, true);
            }
            self.put_binary_zero();
        } else {
            let out = match self.out() {
                Some(f) => f,
                None => return,
            };
            out.put_str("a ");
            out.put_i64(id);
            out.put_str("  ");
            for &lit in clause {
                out.put_int(lit);
                out.put_byte(b' ');
            }
            out.put_str("0  l ");
            for &c in chain {
                out.put_i64(c);
                out.put_byte(b' ');
            }
            out.put_str("0\n");
        }
    }

    fn frat_delete_clause(&mut self, id: i64, clause: &[i32]) {
        if self.binary {
            if let Some(f) = self.out() {
                f.put_byte(b'd');
            }
            self.put_binary_id(id, false);
            for &lit in clause {
                self.put_binary_lit(lit);
            }
            self.put_binary_zero();
        } else {
            let out = match self.out() {
                Some(f) => f,
                None => return,
            };
            out.put_str("d ");
            out.put_i64(id);
            out.put_str("  ");
            for &lit in clause {
                out.put_int(lit);
                out.put_byte(b' ');
            }
            out.put_str("0\n");
        }
    }

    fn frat_finalize_clause(&mut self, id: i64, clause: &[i32]) {
        if self.binary {
            if let Some(f) = self.out() {
                f.put_byte(b'f');
            }
            self.put_binary_id(id, false);
            for &lit in clause {
                self.put_binary_lit(lit);
            }
            self.put_binary_zero();
        } else {
            let out = match self.out() {
                Some(f) => f,
                None => return,
            };
            out.put_str("f ");
            out.put_i64(id);
            out.put_str("  ");
            for &lit in clause {
                out.put_int(lit);
                out.put_byte(b' ');
            }
            out.put_str("0\n");
        }
    }

    pub fn add_original_clause(&mut self, id: i64, clause: &[i32], _restored: bool) {
        if self.closed() {
            return;
        }
        self.frat_add_original_clause(id, clause);
        self.original += 1;
    }

    pub fn add_derived_clause(&mut self, id: i64, clause: &[i32], chain: &[i64]) {
        if self.closed() {
            return;
        }
        if self.with_antecedents {
            self.frat_add_derived_clause_chain(id, clause, chain);
        } else {
            self.frat_add_derived_clause_plain(id, clause);
        }
        self.added += 1;
    }

    pub fn delete_clause(&mut self, id: i64, clause: &[i32]) {
        if self.closed() {
            return;
        }
        self.frat_delete_clause(id, clause);
        self.deleted += 1;
    }

    pub fn finalize_clause(&mut self, id: i64, clause: &[i32]) {
        if self.closed() {
            return;
        }
        self.frat_finalize_clause(id, clause);
        self.finalized += 1;
    }

    fn print_statistics(&mut self) {
        let bytes = match self.out() {
            Some(f) => f.bytes(),
            None => 0,
        };
        let total = self.original + self.added + self.deleted + self.finalized;
        let pct = |v: u64| crate::util::percent(v as f64, total as f64);
        proof_message(
            self.internal,
            &format!(
                "FRAT {} original clauses {:.2}%",
                self.original,
                pct(self.original)
            ),
        );
        proof_message(
            self.internal,
            &format!(
                "FRAT {} added clauses {:.2}%",
                self.added,
                pct(self.added)
            ),
        );
        proof_message(
            self.internal,
            &format!(
                "FRAT {} deleted clauses {:.2}%",
                self.deleted,
                pct(self.deleted)
            ),
        );
        proof_message(
            self.internal,
            &format!(
                "FRAT {} finalized clauses {:.2}%",
                self.finalized,
                pct(self.finalized)
            ),
        );
        proof_message(
            self.internal,
            &format!(
                "FRAT {} bytes ({:.2} MB)",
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
                &format!("FRAT proof file '{}' closed", name),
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
                &format!("FRAT proof file '{}' flushed", name),
            );
            self.print_statistics();
        }
    }
}
