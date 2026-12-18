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
    /// Non-owning back-pointer to the solver state (see 'DratTracer').
    pub internal: *mut Internal,
    /// Owned proof file (transferred in 'new', dropped with the tracer).
    pub file: Option<Box<ProofOutput>>,
    pub binary: bool,
    pub added: u64,
    pub deleted: u64,
    pub latest_id: i64,
    pub delete_ids: Vec<i64>,
}

impl LratTracer {
    pub fn new(internal: *mut Internal, file: *mut ProofOutput, binary: bool) -> Self {
        // Take ownership of 'file' (see 'DratTracer::new').
        // SAFETY: the caller transfers a live 'Box<ProofOutput>'
        // allocation exactly once; null means no file.
        let file = if file.is_null() {
            None
        } else {
            Some(unsafe { Box::from_raw(file) })
        };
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
        self.file.as_deref_mut()
    }

    pub fn closed(&self) -> bool {
        self.file.as_ref().map_or(true, |f| f.closed())
    }

    fn put_binary_zero(&mut self) {
        if let Some(f) = self.out() {
            f.put_byte(0);
        }
    }

    fn put_binary_lit(&mut self, lit: i32) {
        debug_assert!(lit != i32::MIN);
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

/*------------------------------------------------------------------------*/
// Binary-format regression tests.  The decoder below is written
// directly from the upstream encoding in legacy/src/lrattracer.cpp
// ('d' + signed-varint ids + 0; 'a' + signed-varint id + signed
// varint lits + 0 + signed varint chain ids + 0, where signed
// means '2*abs(v)+(v<0)'), not by reusing encoder helpers.

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tracer::ProofOutput;

    #[derive(Debug, PartialEq, Eq)]
    enum Record {
        Add(i64, Vec<i32>, Vec<i64>),
        Del(Vec<i64>),
    }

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

    /// Decode a whole binary LRAT proof; panics on any malformed
    /// byte, so returning implies the input was consumed exactly.
    fn decode_lrat_binary(data: &[u8]) -> Vec<Record> {
        let mut pos = 0;
        let mut records = Vec::new();
        while pos < data.len() {
            let tag = data[pos];
            pos += 1;
            match tag {
                b'd' => records.push(Record::Del(ids_until_zero(data, &mut pos))),
                b'a' => {
                    let id = signed_id(data, &mut pos);
                    let clause = lits_until_zero(data, &mut pos);
                    let chain = ids_until_zero(data, &mut pos);
                    records.push(Record::Add(id, clause, chain));
                }
                _ => panic!("bad LRAT binary tag {:#x} at {}", tag, pos - 1),
            }
        }
        records
    }

    fn proof_tmp_path(tag: &str) -> std::path::PathBuf {
        std::env::temp_dir().join(format!(
            "cadical_lrattracer_test_{}_{}.lratbin",
            tag,
            std::process::id()
        ))
    }

    #[test]
    fn binary_units_conflict_decodes_ids_chain_and_single_empty() {
        use crate::solver::Solver;
        let path = proof_tmp_path("units");
        let _ = std::fs::remove_file(&path);
        let mut solver = Solver::new();
        assert!(solver.set("binary", 1));
        assert!(solver.set("lrat", 1));
        assert!(solver.trace_proof(path.to_str().unwrap()));
        solver.clause(&[1]);
        solver.clause(&[-1]);
        assert_eq!(solver.solve(), 20);
        solver.close_proof_trace(false);
        let bytes = std::fs::read(&path).unwrap();
        let records = decode_lrat_binary(&bytes);
        // Structurally, and exactly as upstream emits for this
        // instance: one addition, id 3 (after originals 1,2),
        // empty clause, chain [1, 2].
        assert_eq!(records, vec![Record::Add(3, Vec::new(), vec![1, 2])]);
        let empty = records
            .iter()
            .filter(|r| matches!(r, Record::Add(_, c, _) if c.is_empty()))
            .count();
        assert_eq!(empty, 1);
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn binary_encoder_ids_chain_and_deletion_batch_decode() {
        let path = proof_tmp_path("direct");
        let _ = std::fs::remove_file(&path);
        let file = Box::into_raw(
            Box::new(ProofOutput::new_path(path.to_str().unwrap()).unwrap()),
        );
        let mut tracer = LratTracer::new(std::ptr::null_mut(), file, true);
        tracer.add_derived_clause(10, &[-1, 64], &[4, 5]);
        tracer.delete_clause(5, &[1]);
        tracer.add_derived_clause(11, &[2], &[10, -1]);
        tracer.add_derived_clause(16, &[], &[14, 15]);
        tracer.close(false);
        drop(tracer);
        let bytes = std::fs::read(&path).unwrap();
        assert_eq!(
            decode_lrat_binary(&bytes),
            vec![
                Record::Add(10, vec![-1, 64], vec![4, 5]),
                Record::Del(vec![5]),
                Record::Add(11, vec![2], vec![10, -1]),
                Record::Add(16, Vec::new(), vec![14, 15]),
            ]
        );
        // Spot-check the signed encoding of the first id/clause:
        // 'a', id 10 -> 20, lit -1 -> 3, lit 64 -> 128 (two bytes).
        assert_eq!(bytes[..5], [b'a', 20, 3, 0x80, 0x01]);
        let _ = std::fs::remove_file(&path);
    }
}
