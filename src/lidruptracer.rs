// Ported from legacy/src/lidruptracer.cpp and legacy/src/lidruptracer.hpp
//
// Deviation: the upstream hash table of imported clauses (used only
// to find-and-delete a stored clause/chain by id) is replaced by a
// 'HashMap'; the observable proof output is unchanged.  The nonce
// hash table of the C++ code is not observable in the output.
//
// Binary-id encoding fix: upstream 'put_binary_id' has the default
// 'can_be_negative = true' (legacy/src/lidruptracer.hpp), so every
// binary id (own ids, chain ids, batch ids, the 'U' count) is
// signed-varint encoded as '2*abs(id) + (id < 0)'.  This port
// previously passed 'false' at every call site (unsigned encoding,
// i.e. half the upstream value for positive ids); the text output
// was unaffected, which is why only a byte-level comparison with
// upstream binary output caught it.  All call sites now pass
// 'true', matching the upstream default.

use crate::internal::Internal;
use crate::tracer::{proof_message, proof_print_enabled, ProofOutput};
use std::collections::HashMap;

pub struct LidrupTracer {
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
    pub batched: u64,
    // Stored (clause, chain) by id, for 'find_and_delete'.
    pub stored: HashMap<i64, (Vec<i32>, Vec<i64>)>,
    pub imported_clause: Vec<i32>,
    pub imported_chain: Vec<i64>,
    pub last_id: i64,
    pub assumptions: Vec<i32>,
    pub batch_weaken: Vec<i64>,
    pub batch_delete: Vec<i64>,
    pub batch_restore: Vec<i64>,
}

impl LidrupTracer {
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
        LidrupTracer {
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
            batched: 0,
            stored: HashMap::new(),
            imported_clause: Vec::new(),
            imported_chain: Vec::new(),
            last_id: 0,
            assumptions: Vec::new(),
            batch_weaken: Vec::new(),
            batch_delete: Vec::new(),
            batch_restore: Vec::new(),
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
        if let Some((clause, chain)) = self.stored.remove(&id) {
            self.imported_clause = clause;
            self.imported_chain = chain;
            true
        } else {
            false
        }
    }

    fn insert(&mut self) {
        let clause = std::mem::take(&mut self.imported_clause);
        let chain = std::mem::take(&mut self.imported_chain);
        self.stored.insert(self.last_id, (clause, chain));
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

    fn lidrup_add_derived_clause(&mut self, id: i64, clause: &[i32], chain: &[i64]) {
        self.lidrup_batch_weaken_restore_and_delete();
        if self.binary {
            if let Some(f) = self.out() {
                f.put_byte(b'l');
            }
            self.put_binary_id(id, true);
            for &lit in clause {
                self.put_binary_lit(lit);
            }
            self.put_binary_zero();
            for &cid in chain {
                self.put_binary_id(cid, true);
            }
            self.put_binary_zero();
        } else {
            let out = match self.out() {
                Some(f) => f,
                None => return,
            };
            out.put_str("l ");
            out.put_i64(id);
            out.put_byte(b' ');
            for &lit in clause {
                out.put_int(lit);
                out.put_byte(b' ');
            }
            out.put_str("0 ");
            for &cid in chain {
                out.put_i64(cid);
                out.put_byte(b' ');
            }
            out.put_str("0\n");
        }
    }

    fn lidrup_add_original_clause(&mut self, id: i64, clause: &[i32]) {
        self.lidrup_batch_weaken_restore_and_delete();
        if self.binary {
            if let Some(f) = self.out() {
                f.put_byte(b'i');
            }
            self.put_binary_id(id, true);
            for &lit in clause {
                self.put_binary_lit(lit);
            }
            self.put_binary_zero();
        } else {
            let out = match self.out() {
                Some(f) => f,
                None => return,
            };
            out.put_str("i ");
            out.put_i64(id);
            out.put_byte(b' ');
            for &lit in clause {
                out.put_int(lit);
                out.put_byte(b' ');
            }
            out.put_str("0\n");
        }
    }

    fn lidrup_batch_weaken_restore_and_delete(&mut self) {
        debug_assert!(self.batch_weaken.is_empty() || self.batch_delete.is_empty());
        if !self.batch_weaken.is_empty() {
            let batch = std::mem::take(&mut self.batch_weaken);
            if self.binary {
                if let Some(f) = self.out() {
                    f.put_byte(b'w');
                }
                for id in &batch {
                    self.put_binary_id(*id, true);
                }
                self.put_binary_zero();
            } else {
                let out = match self.out() {
                    Some(f) => f,
                    None => return,
                };
                out.put_str("w ");
                for id in &batch {
                    out.put_i64(*id);
                    out.put_byte(b' ');
                }
                out.put_str("0\n");
            }
            self.batched += 1;
        }
        if !self.batch_delete.is_empty() {
            let batch = std::mem::take(&mut self.batch_delete);
            if self.binary {
                if let Some(f) = self.out() {
                    f.put_byte(b'd');
                }
                for id in &batch {
                    self.put_binary_id(*id, true);
                }
                self.put_binary_zero();
            } else {
                let out = match self.out() {
                    Some(f) => f,
                    None => return,
                };
                out.put_str("d ");
                for id in &batch {
                    out.put_i64(*id);
                    out.put_byte(b' ');
                }
                out.put_str("0\n");
            }
            self.batched += 1;
        }
        if !self.batch_restore.is_empty() {
            let batch = std::mem::take(&mut self.batch_restore);
            if self.binary {
                if let Some(f) = self.out() {
                    f.put_byte(b'r');
                }
                for id in &batch {
                    self.put_binary_id(*id, true);
                }
                self.put_binary_zero();
            } else {
                let out = match self.out() {
                    Some(f) => f,
                    None => return,
                };
                out.put_str("r ");
                for id in &batch {
                    out.put_i64(*id);
                    out.put_byte(b' ');
                }
                out.put_str("0\n");
            }
            self.batched += 1;
        }
    }

    fn lidrup_add_restored_clause(&mut self, id: i64) {
        if !self.batch_weaken.is_empty() || !self.batch_delete.is_empty() {
            self.lidrup_batch_weaken_restore_and_delete();
        }
        self.batch_restore.push(id);
    }

    fn lidrup_conclude_and_delete(&mut self, conclusion: &[i64]) {
        self.lidrup_batch_weaken_restore_and_delete();
        let size = conclusion.len() as i64;
        if size > 1 {
            if self.binary {
                if let Some(f) = self.out() {
                    f.put_byte(b'U');
                }
                self.put_binary_id(size, true);
            } else {
                if let Some(f) = self.out() {
                    f.put_str("U ");
                    f.put_i64(size);
                    f.put_byte(b'\n');
                }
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
            if !self.find_and_delete(id) {
                debug_assert!(self.imported_clause.is_empty());
                debug_assert_eq!(conclusion.len(), 1);
                if self.binary {
                    self.put_binary_zero();
                    self.put_binary_id(id, true);
                    self.put_binary_zero();
                } else if let Some(f) = self.out() {
                    f.put_str("0 ");
                    f.put_i64(id);
                    f.put_str(" 0\n");
                }
            } else {
                let clause = std::mem::take(&mut self.imported_clause);
                let chain = std::mem::take(&mut self.imported_chain);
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
                    for cid in &chain {
                        self.put_binary_id(*cid, true);
                    }
                    self.put_binary_zero();
                } else if let Some(f) = self.out() {
                    f.put_str("0 ");
                    for cid in &chain {
                        f.put_i64(*cid);
                        f.put_byte(b' ');
                    }
                    f.put_str("0\n");
                }
            }
        }
        self.flush_if_piping();
    }

    pub fn add_derived_clause(&mut self, id: i64, clause: &[i32], chain: &[i64]) {
        if self.closed() {
            return;
        }
        debug_assert!(self.imported_clause.is_empty());
        self.lidrup_add_derived_clause(id, clause, chain);
        self.added += 1;
    }

    pub fn add_assumption_clause(&mut self, id: i64, clause: &[i32], chain: &[i64]) {
        if self.closed() {
            return;
        }
        debug_assert!(self.imported_clause.is_empty());
        self.imported_clause = clause.to_vec();
        self.imported_chain = chain.to_vec();
        self.last_id = id;
        self.insert();
    }

    pub fn delete_clause(&mut self, id: i64, _clause: &[i32]) {
        if self.closed() {
            return;
        }
        debug_assert!(self.imported_clause.is_empty());
        if self.find_and_delete(id) {
            // Upstream asserts the imported clause is empty here
            // (the stored entry came from 'weaken_minus'); clear
            // defensively instead of asserting, since a stored
            // assumption clause may be non-empty.
            self.imported_clause.clear();
            self.imported_chain.clear();
            if !self.batch_delete.is_empty() || !self.batch_restore.is_empty() {
                self.lidrup_batch_weaken_restore_and_delete();
            }
            self.batch_weaken.push(id);
            self.weakened += 1;
        } else {
            if !self.batch_weaken.is_empty() || !self.batch_restore.is_empty() {
                self.lidrup_batch_weaken_restore_and_delete();
            }
            self.batch_delete.push(id);
            self.deleted += 1;
        }
    }

    pub fn weaken_minus(&mut self, id: i64, _clause: &[i32]) {
        if self.closed() {
            return;
        }
        debug_assert!(self.imported_clause.is_empty());
        self.last_id = id;
        self.insert();
    }

    pub fn conclude_unsat(&mut self, conclusion: &[i64]) {
        if self.closed() {
            return;
        }
        debug_assert!(self.imported_clause.is_empty());
        self.lidrup_conclude_and_delete(conclusion);
    }

    pub fn add_original_clause(&mut self, id: i64, clause: &[i32], restored: bool) {
        if self.closed() {
            return;
        }
        if !restored {
            self.lidrup_add_original_clause(id, clause);
            self.original += 1;
            return;
        }
        if self.find_and_delete(id) {
            return;
        }
        self.lidrup_add_restored_clause(id);
        self.restore += 1;
    }

    pub fn report_status(&mut self, status: i32, _id: i64) {
        if self.closed() {
            return;
        }
        self.lidrup_batch_weaken_restore_and_delete();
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
        self.lidrup_batch_weaken_restore_and_delete();
        if self.binary {
            if let Some(f) = self.out() {
                f.put_byte(b'm');
            }
            for &lit in model {
                self.put_binary_lit(lit);
            }
            self.put_binary_zero();
        } else {
            let out = match self.out() {
                Some(f) => f,
                None => return,
            };
            out.put_str("m ");
            for &lit in model {
                out.put_int(lit);
                out.put_byte(b' ');
            }
            out.put_str("0\n");
        }
        self.flush_if_piping();
    }

    pub fn conclude_unknown(&mut self, trail: &[i32]) {
        if self.closed() {
            return;
        }
        self.lidrup_batch_weaken_restore_and_delete();
        if self.binary {
            if let Some(f) = self.out() {
                f.put_byte(b'e');
            }
            for &lit in trail {
                self.put_binary_lit(lit);
            }
            self.put_binary_zero();
        } else {
            let out = match self.out() {
                Some(f) => f,
                None => return,
            };
            out.put_str("e ");
            for &lit in trail {
                out.put_int(lit);
                out.put_byte(b' ');
            }
            out.put_str("0\n");
        }
        self.flush_if_piping();
    }

    pub fn solve_query(&mut self) {
        if self.closed() {
            return;
        }
        self.lidrup_batch_weaken_restore_and_delete();
        if self.binary {
            if let Some(f) = self.out() {
                f.put_byte(b'q');
            }
            let assumptions = self.assumptions.clone();
            for lit in assumptions {
                self.put_binary_lit(lit);
            }
            self.put_binary_zero();
        } else {
            let assumptions = self.assumptions.clone();
            let out = match self.out() {
                Some(f) => f,
                None => return,
            };
            out.put_str("q ");
            for lit in assumptions {
                out.put_int(lit);
                out.put_byte(b' ');
            }
            out.put_str("0\n");
        }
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
                "LIDRUP {} original clauses {:.2}%",
                self.original,
                pct(self.original)
            ),
        );
        proof_message(
            self.internal,
            &format!(
                "LIDRUP {} learned clauses {:.2}%",
                self.added,
                pct(self.added)
            ),
        );
        proof_message(
            self.internal,
            &format!(
                "LIDRUP {} deleted clauses {:.2}%",
                self.deleted,
                pct(self.deleted)
            ),
        );
        proof_message(
            self.internal,
            &format!(
                "LIDRUP {} weakened clauses {:.2}%",
                self.weakened,
                pct(self.weakened)
            ),
        );
        proof_message(
            self.internal,
            &format!(
                "LIDRUP {} restored clauses {:.2}%",
                self.restore,
                pct(self.restore)
            ),
        );
        proof_message(
            self.internal,
            &format!(
                "LIDRUP {} batches of deletions, weaken and restores {:.2}",
                self.batched,
                crate::util::relative(
                    self.batched as f64,
                    (self.deleted + self.restore + self.weakened) as f64
                )
            ),
        );
        proof_message(
            self.internal,
            &format!(
                "LIDRUP {} queries {:.2}",
                self.solved,
                crate::util::relative(self.solved as f64, total as f64)
            ),
        );
        proof_message(
            self.internal,
            &format!(
                "LIDRUP {} bytes ({:.2} MB)",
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
                &format!("LIDRUP proof file '{}' closed", name),
            );
            self.print_statistics();
        }
    }

    pub fn flush(&mut self, print: bool) {
        if self.closed() {
            return;
        }
        self.lidrup_batch_weaken_restore_and_delete();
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
                &format!("LIDRUP proof file '{}' flushed", name),
            );
            self.print_statistics();
        }
    }
}

/*------------------------------------------------------------------------*/
// Regression test for the signed binary-id encoding (see the
// header note): upstream ids are signed varints, so id 1 encodes
// as 0x02, not 0x01.  The decoder below implements the upstream
// format independently of the encoder helpers.

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tracer::ProofOutput;

    fn read_varint(data: &[u8], pos: &mut usize) -> u64 {
        let mut result: u64 = 0;
        let mut shift = 0;
        loop {
            assert!(*pos < data.len(), "unterminated varint at {}", pos);
            let b = data[*pos];
            *pos += 1;
            result |= ((b & 0x7f) as u64) << shift;
            shift += 7;
            if b & 0x80 == 0 {
                return result;
            }
        }
    }

    fn signed(x: u64) -> i64 {
        let mag = (x >> 1) as i64;
        if x & 1 == 1 {
            -mag
        } else {
            mag
        }
    }

    fn signed_id(data: &[u8], pos: &mut usize) -> i64 {
        signed(read_varint(data, pos))
    }

    fn lits_until_zero(data: &[u8], pos: &mut usize) -> Vec<i32> {
        let mut out = Vec::new();
        loop {
            let x = read_varint(data, pos);
            if x == 0 {
                return out;
            }
            out.push(signed(x) as i32);
        }
    }

    fn ids_until_zero(data: &[u8], pos: &mut usize) -> Vec<i64> {
        let mut out = Vec::new();
        loop {
            let x = read_varint(data, pos);
            if x == 0 {
                return out;
            }
            out.push(signed(x));
        }
    }

    /// Decode the record kinds used in the test below.
    fn decode_lidrup_binary(data: &[u8]) -> Vec<(u8, i64, Vec<i32>, Vec<i64>)> {
        let mut pos = 0;
        let mut records = Vec::new();
        while pos < data.len() {
            let tag = data[pos];
            pos += 1;
            match tag {
                b'i' => {
                    let id = signed_id(data, &mut pos);
                    let clause = lits_until_zero(data, &mut pos);
                    records.push((tag, id, clause, Vec::new()));
                }
                b'l' => {
                    let id = signed_id(data, &mut pos);
                    let clause = lits_until_zero(data, &mut pos);
                    let chain = ids_until_zero(data, &mut pos);
                    records.push((tag, id, clause, chain));
                }
                b'd' | b'w' | b'r' => {
                    let ids = ids_until_zero(data, &mut pos);
                    records.push((tag, 0, Vec::new(), ids));
                }
                _ => panic!("bad LIDRUP binary tag {:#x} at {}", tag, pos - 1),
            }
        }
        records
    }

    #[test]
    fn binary_ids_are_signed_encoded() {
        let path = std::env::temp_dir().join(format!(
            "cadical_lidruptracer_test_{}.lidrupbin",
            std::process::id()
        ));
        let _ = std::fs::remove_file(&path);
        let file = Box::into_raw(
            Box::new(ProofOutput::new_path(path.to_str().unwrap()).unwrap()),
        );
        let mut tracer = LidrupTracer::new(std::ptr::null_mut(), file, true);
        tracer.add_original_clause(1, &[64], false);
        tracer.add_original_clause(2, &[-65], false);
        tracer.delete_clause(2, &[-65]);
        tracer.add_derived_clause(3, &[], &[1, -2]);
        tracer.close(false);
        drop(tracer);
        let bytes = std::fs::read(&path).unwrap();
        // Signed ids: 1 -> 0x02, 2 -> 0x04, 3 -> 0x06 (the bug this
        // guards against emitted the unsigned values 1, 2, 3).
        let expected: Vec<u8> = vec![
            b'i', 0x02, 0x80, 0x01, 0x00, b'i', 0x04, 0x83, 0x01, 0x00, b'd', 0x04, 0x00,
            b'l', 0x06, 0x00, 0x02, 0x05, 0x00,
        ];
        assert_eq!(bytes, expected);
        assert_eq!(
            decode_lidrup_binary(&bytes),
            vec![
                (b'i', 1, vec![64], Vec::new()),
                (b'i', 2, vec![-65], Vec::new()),
                (b'd', 0, Vec::new(), vec![2]),
                (b'l', 3, Vec::new(), vec![1, -2]),
            ]
        );
        let _ = std::fs::remove_file(&path);
    }
}
