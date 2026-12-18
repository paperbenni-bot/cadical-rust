// Ported from legacy/src/idruptracer.cpp and legacy/src/idruptracer.hpp
//
// Deviation: the upstream hash table of imported clauses (used only
// to find-and-delete a stored clause by id) is replaced by a
// 'HashMap'; the observable proof output is unchanged.

use crate::internal::Internal;
use crate::tracer::{proof_message, proof_print_enabled, ProofOutput};
use std::collections::HashMap;

pub struct IdrupTracer {
    /// Non-owning back-pointer to the solver state (see 'DratTracer').
    pub internal: *mut Internal,
    /// Owned proof file (transferred in 'new', dropped with the tracer).
    pub file: Option<Box<ProofOutput>>,
    pub binary: bool,
    pub piping: bool,
    pub added: u64,
    pub deleted: u64,
    pub weakened: u64,
    pub restore: u64,
    pub original: u64,
    pub solved: u64,
    pub stored: HashMap<i64, Vec<i32>>,
    pub imported_clause: Vec<i32>,
    pub last_id: i64,
    pub assumptions: Vec<i32>,
}

impl IdrupTracer {
    pub fn new(internal: *mut Internal, file: *mut ProofOutput, binary: bool) -> Self {
        // Take ownership of 'file' (see 'DratTracer::new').
        // SAFETY: the caller transfers a live 'Box<ProofOutput>'
        // allocation exactly once; null means no file.
        let file = if file.is_null() {
            None
        } else {
            Some(unsafe { Box::from_raw(file) })
        };
        let piping = file.as_ref().map_or(false, |f| f.is_stdout());
        IdrupTracer {
            internal,
            file,
            binary,
            piping,
            added: 0,
            deleted: 0,
            weakened: 0,
            restore: 0,
            original: 0,
            solved: 0,
            stored: HashMap::new(),
            imported_clause: Vec::new(),
            last_id: 0,
            assumptions: Vec::new(),
        }
    }

    pub fn connect_internal(&mut self, internal: *mut Internal) {
        self.internal = internal;
    }

    fn out(&mut self) -> Option<&mut ProofOutput> {
        self.file.as_deref_mut()
    }

    pub fn closed(&self) -> bool {
        self.file.as_ref().map_or(true, |f| f.closed())
    }

    fn flush_if_piping(&mut self) {
        if self.piping {
            if let Some(f) = self.out() {
                f.flush();
            }
        }
    }

    fn find_and_delete(&mut self, id: i64) -> bool {
        if let Some(clause) = self.stored.remove(&id) {
            self.imported_clause = clause;
            true
        } else {
            false
        }
    }

    fn insert(&mut self) {
        let clause = std::mem::take(&mut self.imported_clause);
        self.stored.insert(self.last_id, clause);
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

    fn write_lits_line(&mut self, tag: u8, clause: &[i32]) {
        if self.binary {
            if let Some(f) = self.out() {
                f.put_byte(tag);
            }
            for &lit in clause {
                self.put_binary_lit(lit);
            }
            self.put_binary_zero();
        } else {
            let out = match self.out() {
                Some(f) => f,
                None => return,
            };
            out.put_byte(tag);
            out.put_byte(b' ');
            for &lit in clause {
                out.put_int(lit);
                out.put_byte(b' ');
            }
            out.put_str("0\n");
        }
    }

    fn idrup_add_restored_clause(&mut self, clause: &[i32]) {
        self.write_lits_line(b'r', clause);
    }

    fn idrup_add_derived_clause(&mut self, clause: &[i32]) {
        self.write_lits_line(b'l', clause);
    }

    fn idrup_add_original_clause(&mut self, clause: &[i32]) {
        self.write_lits_line(b'i', clause);
    }

    fn idrup_delete_clause(&mut self, id: i64, clause: &[i32]) {
        if self.find_and_delete(id) {
            self.weakened += 1;
            if self.binary {
                if let Some(f) = self.out() {
                    f.put_byte(b'w');
                }
            } else if let Some(f) = self.out() {
                f.put_str("w ");
            }
        } else {
            self.deleted += 1;
            if self.binary {
                if let Some(f) = self.out() {
                    f.put_byte(b'd');
                }
            } else if let Some(f) = self.out() {
                f.put_str("d ");
            }
        }
        if self.binary {
            for &lit in clause {
                self.put_binary_lit(lit);
            }
            self.put_binary_zero();
        } else {
            let out = match self.out() {
                Some(f) => f,
                None => return,
            };
            for &lit in clause {
                out.put_int(lit);
                out.put_byte(b' ');
            }
            out.put_str("0\n");
        }
        self.imported_clause.clear();
    }

    fn idrup_conclude_and_delete(&mut self, conclusion: &[i64]) {
        let size = conclusion.len() as u64;
        if size > 1 {
            if self.binary {
                if let Some(f) = self.out() {
                    f.put_byte(b'U');
                }
                self.put_binary_id(size as i64, false);
            } else if let Some(f) = self.out() {
                f.put_str("U ");
                f.put_i64(size as i64);
                f.put_byte(b'\n');
            }
        }
        for &id in conclusion {
            if self.binary {
                if let Some(f) = self.out() {
                    f.put_byte(b'u');
                }
            } else if let Some(f) = self.out() {
                f.put_str("u ");
            }
            let _ = self.find_and_delete(id);
            let clause = std::mem::take(&mut self.imported_clause);
            for lit in clause {
                let not_elit = -lit;
                if self.binary {
                    self.put_binary_lit(not_elit);
                } else if let Some(f) = self.out() {
                    f.put_int(not_elit);
                    f.put_byte(b' ');
                }
            }
            if self.binary {
                self.put_binary_zero();
            } else if let Some(f) = self.out() {
                f.put_str("0\n");
            }
        }
        self.flush_if_piping();
    }

    pub fn add_derived_clause(&mut self, _id: i64, clause: &[i32], _chain: &[i64]) {
        if self.closed() {
            return;
        }
        debug_assert!(self.imported_clause.is_empty());
        self.idrup_add_derived_clause(clause);
        self.added += 1;
    }

    pub fn add_assumption_clause(&mut self, id: i64, clause: &[i32], _chain: &[i64]) {
        if self.closed() {
            return;
        }
        debug_assert!(self.imported_clause.is_empty());
        self.imported_clause = clause.to_vec();
        self.last_id = id;
        self.insert();
    }

    pub fn delete_clause(&mut self, id: i64, redundant: bool, clause: &[i32]) {
        if self.closed() {
            return;
        }
        debug_assert!(self.imported_clause.is_empty());
        let _ = redundant;
        self.idrup_delete_clause(id, clause);
    }

    pub fn weaken_minus(&mut self, id: i64, _clause: &[i32]) {
        if self.closed() {
            return;
        }
        debug_assert!(self.imported_clause.is_empty());
        self.last_id = id;
        self.insert();
        self.weakened += 1;
    }

    pub fn conclude_unsat(&mut self, conclusion: &[i64]) {
        if self.closed() {
            return;
        }
        debug_assert!(self.imported_clause.is_empty());
        self.idrup_conclude_and_delete(conclusion);
    }

    pub fn add_original_clause(&mut self, id: i64, clause: &[i32], restored: bool) {
        if self.closed() {
            return;
        }
        if !restored {
            self.idrup_add_original_clause(clause);
            self.original += 1;
            return;
        }
        if self.find_and_delete(id) {
            self.imported_clause.clear();
            return;
        }
        self.idrup_add_restored_clause(clause);
        self.restore += 1;
    }

    pub fn report_status(&mut self, status: i32, _id: i64) {
        if self.closed() {
            return;
        }
        if self.binary {
            if let Some(f) = self.out() {
                f.put_byte(b's');
            }
        } else if let Some(f) = self.out() {
            f.put_str("s ");
        }
        let word = if status == 10 {
            "SATISFIABLE"
        } else if status == 20 {
            "UNSATISFIABLE"
        } else {
            "UNKNOWN"
        };
        let binary = self.binary;
        if let Some(f) = self.out() {
            f.put_str(word);
            if !binary {
                f.put_byte(b'\n');
            }
        }
        self.flush_if_piping();
    }

    pub fn conclude_sat(&mut self, model: &[i32]) {
        if self.closed() {
            return;
        }
        self.write_lits_line(b'm', model);
        self.flush_if_piping();
    }

    pub fn conclude_unknown(&mut self, trail: &[i32]) {
        if self.closed() {
            return;
        }
        self.write_lits_line(b'e', trail);
        self.flush_if_piping();
    }

    pub fn solve_query(&mut self) {
        if self.closed() {
            return;
        }
        let assumptions = self.assumptions.clone();
        self.write_lits_line(b'q', &assumptions);
        self.solved += 1;
        self.flush_if_piping();
    }

    pub fn add_assumption(&mut self, lit: i32) {
        self.assumptions.push(lit);
    }

    pub fn reset_assumptions(&mut self) {
        self.assumptions.clear();
    }

    fn print_statistics(&mut self) {
        let bytes = match self.out() {
            Some(f) => f.bytes(),
            None => 0,
        };
        let total = self.added + self.deleted + self.weakened + self.restore + self.original;
        let pct = |v: u64| crate::util::percent(v as f64, total as f64);
        proof_message(
            self.internal,
            &format!(
                "IDRUP {} original clauses {:.2}%",
                self.original,
                pct(self.original)
            ),
        );
        proof_message(
            self.internal,
            &format!(
                "IDRUP {} learned clauses {:.2}%",
                self.added,
                pct(self.added)
            ),
        );
        proof_message(
            self.internal,
            &format!(
                "IDRUP {} deleted clauses {:.2}%",
                self.deleted,
                pct(self.deleted)
            ),
        );
        proof_message(
            self.internal,
            &format!(
                "IDRUP {} weakened clauses {:.2}%",
                self.weakened,
                pct(self.weakened)
            ),
        );
        proof_message(
            self.internal,
            &format!(
                "IDRUP {} restored clauses {:.2}%",
                self.restore,
                pct(self.restore)
            ),
        );
        proof_message(
            self.internal,
            &format!(
                "IDRUP {} queries {:.2}",
                self.solved,
                crate::util::relative(self.solved as f64, total as f64)
            ),
        );
        proof_message(
            self.internal,
            &format!(
                "IDRUP {} bytes ({:.2} MB)",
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
                &format!("IDRUP proof file '{}' closed", name),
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
                &format!("IDRUP proof file '{}' flushed", name),
            );
            self.print_statistics();
        }
    }
}
