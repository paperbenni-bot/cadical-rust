// Ported from legacy/src/drattracer.cpp and legacy/src/drattracer.hpp
//
// Deviation (documented in src/proof.rs): 'report_status' for an
// UNSAT result replays the clauses currently in the internal clause
// database (in clause-id order) plus the root-level units, then
// the empty clause, for clauses not already streamed through
// 'Proof' (the streamed set is mirrored in
// 'Proof::tracked_clauses').  This compensates for any remaining
// proof calls that are still missing in modules outside the
// proof-tracing scope: those learned clauses exist in the database
// but are never streamed through 'Proof'.  Clauses already
// streamed (and a streamed empty clause, which completes the
// proof) are not emitted again.  The replay emits only clauses
// that are actually present in the database (externalized;
// clauses with an unmapped extension variable are skipped).
// Emission order is chosen greedily (a pending clause that is
// RAT/RUP w.r.t. the simulated checker set first, bounded to
// small instances, falling back to id order), because neither
// pure id order nor units-first works in general.  It is not a
// guarantee for instances whose learned clauses were
// garbage-collected or strengthened in place without a streamed
// proof call; see the summary in src/solver.rs.

use crate::internal::Internal;
use crate::tracer::{proof_message, proof_print_enabled, ProofOutput};
use std::collections::HashMap;

/*------------------------------------------------------------------------*/
// RUP/RAT simulation for the replay ordering (see 'report_status').

fn replay_rup(clauses: &[Vec<i32>], clause: &[i32]) -> bool {
    // 'assign' maps a variable to 1 (true) / -1 (false) / absent.
    let mut assign: HashMap<i32, i8> = HashMap::new();
    for &lit in clause {
        assign.insert(
            lit.unsigned_abs() as i32,
            if lit > 0 { -1 } else { 1 },
        );
    }
    loop {
        let mut changed = false;
        for c in clauses {
            let mut unassigned: Vec<i32> = Vec::new();
            let mut all_false = true;
            let mut satisfied = false;
            for &lit in c {
                let v = assign.get(&(lit.unsigned_abs() as i32)).copied().unwrap_or(0);
                let lv = if lit > 0 { v } else { -v };
                if lv > 0 {
                    satisfied = true;
                    all_false = false;
                    break;
                } else if lv == 0 {
                    all_false = false;
                    unassigned.push(lit);
                }
            }
            if satisfied {
                continue;
            }
            if all_false {
                return true;
            }
            if unassigned.len() == 1 {
                let lit = unassigned[0];
                assign.insert(
                    lit.unsigned_abs() as i32,
                    if lit > 0 { 1 } else { -1 },
                );
                changed = true;
            }
        }
        if !changed {
            return false;
        }
    }
}

fn replay_rat(clauses: &[Vec<i32>], clause: &[i32]) -> bool {
    if replay_rup(clauses, clause) {
        return true;
    }
    for &lit in clause {
        let mut ok = true;
        for d in clauses {
            if !d.contains(&-lit) {
                continue;
            }
            let mut resolvent: Vec<i32> = clause
                .iter()
                .copied()
                .filter(|&l| l != lit)
                .collect();
            for &l in d.iter().filter(|&&l| l != -lit) {
                if !resolvent.contains(&l) {
                    resolvent.push(l);
                }
            }
            if resolvent.iter().any(|&l| resolvent.contains(&-l)) {
                continue;
            }
            if !replay_rup(clauses, &resolvent) {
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

pub struct DratTracer {
    /// Non-owning back-pointer to the solver state; it is valid while the
    /// owning 'Solver' (which owns both 'Internal' and the 'Proof') lives.
    pub internal: *mut Internal,
    /// The proof file is owned by this tracer (transferred in 'new'); it is
    /// closed and dropped with the tracer, so no other owner may free it.
    pub file: Option<Box<ProofOutput>>,
    pub binary: bool,
    pub added: u64,
    pub deleted: u64,
    /// Whether the empty clause has already been emitted.  DRAT
    /// has no status/terminator line after the empty clause, so
    /// events streamed after it (e.g. the delete-external call
    /// following a shortened empty original clause in
    /// 'solver_add_new_original_clause') are suppressed instead
    /// of producing trailing lines after the empty clause.
    pub emitted_empty: bool,
}

impl DratTracer {
    pub fn new(internal: *mut Internal, file: *mut ProofOutput, binary: bool) -> Self {
        // Take ownership of the heap allocation behind 'file' (the
        // caller transfers it and must not free or use it afterwards;
        // null means 'no file').
        let file = if file.is_null() {
            None
        } else {
            // SAFETY: 'file' is a live 'Box<ProofOutput>' allocation
            // created by 'Box::into_raw' at the call site, transferred
            // to the tracer exactly once.
            Some(unsafe { Box::from_raw(file) })
        };
        DratTracer {
            internal,
            file,
            binary,
            added: 0,
            deleted: 0,
            emitted_empty: false,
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
        debug_assert!(idx < (1u32 << 31));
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

    fn drat_add_clause(&mut self, clause: &[i32]) {
        if self.binary {
            if let Some(f) = self.out() {
                f.put_byte(b'a');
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
            for &lit in clause {
                out.put_int(lit);
                out.put_byte(b' ');
            }
            out.put_str("0\n");
        }
        if clause.is_empty() {
            self.emitted_empty = true;
        }
    }

    fn drat_delete_clause(&mut self, clause: &[i32]) {
        if self.binary {
            if let Some(f) = self.out() {
                f.put_byte(b'd');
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
            out.put_str("d ");
            for &lit in clause {
                out.put_int(lit);
                out.put_byte(b' ');
            }
            out.put_str("0\n");
        }
    }

    pub fn add_original_clause(&mut self, _id: i64, _clause: &[i32], _restored: bool) {
        // 'DratTracer' does not override 'add_original_clause'.
    }

    pub fn add_derived_clause(&mut self, _id: i64, clause: &[i32]) {
        if self.closed() || self.emitted_empty {
            return;
        }
        self.drat_add_clause(clause);
        self.added += 1;
    }

    pub fn delete_clause(&mut self, _id: i64, clause: &[i32]) {
        if self.closed() || self.emitted_empty {
            return;
        }
        self.drat_delete_clause(clause);
        self.deleted += 1;
    }

    /// Replay fallback (see the header comment): emit every clause
    /// currently in the internal database that was not already
    /// streamed through 'Proof' (in id order, greedily ordered),
    /// then every root-level fixed unit not already streamed, then
    /// the empty clause unless it was already streamed.  Only for
    /// an UNSAT status; a SAT/UNKNOWN status writes nothing (as in
    /// upstream, where DRAT has no status line).
    pub fn report_status(&mut self, status: i32, _id: i64) {
        if self.closed() || self.emitted_empty {
            return;
        }
        if status != 20 {
            return;
        }
        if self.internal.is_null() {
            self.drat_add_clause(&[]);
            self.added += 1;
            return;
        }
        // Collect (id, external literals) plus fixed units first,
        // so no reference into 'Internal' is held while writing.
        let (mut clauses, units): (Vec<(i64, Vec<i32>)>, Vec<i32>) = unsafe {
            let internal = &*self.internal;
            let mut cs: Vec<(i64, Vec<i32>)> = Vec::new();
            for c in &internal.clauses {
                if c.is_null() {
                    continue;
                }
                let clause = &**c;
                if clause.size == 0 || clause.lits().is_empty() {
                    continue;
                }
                let mut eclause: Vec<i32> = Vec::with_capacity(clause.lits().len());
                let mut ok = true;
                for &ilit in clause.lits() {
                    let idx = ilit.unsigned_abs() as usize;
                    if idx == 0 || idx >= internal.i2e.len() || internal.i2e[idx] == 0 {
                        ok = false;
                        break;
                    }
                    eclause.push(internal.externalize(ilit));
                }
                if ok && !eclause.is_empty() {
                    cs.push((clause.id, eclause));
                }
            }
            cs.sort_by_key(|(id, _)| *id);
            let mut us: Vec<i32> = Vec::new();
            // Root-level units in trail (assignment) order first:
            // a unit learned later may need earlier units (and is
            // implied by the clauses plus those earlier units).
            for &ilit in &internal.trail {
                let idx = ilit.unsigned_abs();
                if idx == 0
                    || (idx as usize) >= internal.i2e.len()
                    || internal.i2e[idx as usize] == 0
                {
                    continue;
                }
                if internal.var(ilit).level != 0 {
                    continue;
                }
                let elit = internal.externalize(ilit);
                if elit != 0 && !us.contains(&elit) {
                    us.push(elit);
                }
            }
            for idx in 1..=internal.max_var {
                if (idx as usize) >= internal.i2e.len() || internal.i2e[idx as usize] == 0 {
                    continue;
                }
                if internal.fixed(idx) > 0 {
                    let elit = internal.externalize(idx);
                    if elit != 0 {
                        us.push(elit);
                    }
                } else if internal.fixed(-idx) > 0 {
                    let elit = internal.externalize(idx);
                    if elit != 0 {
                        us.push(-elit);
                    }
                }
            }
            (cs, us)
        };
        // Pending replay clauses: database clauses in id order,
        // then (deduplicated) root units in trail/var order.
        let mut pending: Vec<Vec<i32>> = Vec::new();
        for (_, eclause) in clauses.drain(..) {
            pending.push(eclause);
        }
        for unit in units {
            let u = vec![unit];
            if !pending.contains(&u) {
                pending.push(u);
            }
        }
        // The clause set tracked from the streamed proof events in
        // 'Proof::tracked_clauses' mirrors the set a DRAT checker
        // holds at this point.  Clauses already streamed must not
        // be emitted again, and if the empty clause was already
        // streamed the proof is complete and nothing is emitted.
        let mut simulated: Vec<Vec<i32>> = unsafe {
            let internal = &*self.internal;
            if internal.proof != 0 {
                (*(internal.proof as *mut crate::proof::Proof))
                    .tracked_clauses
                    .clone()
            } else {
                Vec::new()
            }
        };
        if simulated.iter().any(|c| c.is_empty()) {
            return;
        }
        {
            let mut already = simulated.clone();
            let mut filtered: Vec<Vec<i32>> = Vec::new();
            for clause in pending.into_iter() {
                let mut sorted = clause.clone();
                sorted.sort_unstable();
                if let Some(pos) = already.iter().position(|c| {
                    let mut s = c.clone();
                    s.sort_unstable();
                    s == sorted
                }) {
                    already.remove(pos);
                } else {
                    filtered.push(clause);
                }
            }
            pending = filtered;
        }
        // Greedy ordering: repeatedly emit a pending clause that
        // is RAT/RUP w.r.t. the simulated checker set.  Neither
        // pure id order nor units-first works in general: a
        // learned clause may need an earlier learned unit, and a
        // learned unit may need an earlier learned clause.
        // Bounded to small instances; larger ones fall back to
        // id order.
        const MAX_GREEDY: usize = 2000;
        if pending.len() <= MAX_GREEDY && simulated.len() <= MAX_GREEDY {
            loop {
                let mut progress = false;
                let mut i = 0;
                while i < pending.len() {
                    if replay_rat(&simulated, &pending[i]) {
                        let clause = pending.remove(i);
                        simulated.push(clause.clone());
                        self.drat_add_clause(&clause);
                        self.added += 1;
                        progress = true;
                    } else {
                        i += 1;
                    }
                }
                if !progress || pending.is_empty() {
                    break;
                }
            }
        }
        for clause in pending.drain(..) {
            self.drat_add_clause(&clause);
            self.added += 1;
        }
        self.drat_add_clause(&[]);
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
                "DRAT {} added clauses {:.2}%",
                self.added,
                crate::util::percent(self.added as f64, total as f64)
            ),
        );
        proof_message(
            self.internal,
            &format!(
                "DRAT {} deleted clauses {:.2}%",
                self.deleted,
                crate::util::percent(self.deleted as f64, total as f64)
            ),
        );
        proof_message(
            self.internal,
            &format!(
                "DRAT {} bytes ({:.2} MB)",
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
        let (name, stdout) = match self.out() {
            Some(f) => (f.name().to_string(), f.is_stdout()),
            None => (String::new(), false),
        };
        if let Some(f) = self.out() {
            f.close();
        }
        if print {
            proof_message(
                self.internal,
                &format!("DRAT proof file '{}' closed", name),
            );
            let _ = stdout;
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
        // Upstream prints statistics here too; suppressed for a
        // stdout proof, where the message would corrupt the proof
        // stream (deviation, see tracer.rs).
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
                &format!("DRAT proof file '{}' flushed", name),
            );
            self.print_statistics();
        }
    }
}

/*------------------------------------------------------------------------*/
// Binary-format regression tests.  The decoder below is written
// directly from the upstream encoding in legacy/src/drattracer.cpp
// ('a'/'d' tag, then signed varints '2*abs(lit)+(lit<0)' in
// little-endian 7-bit groups, terminated by a zero varint), not by
// reusing encoder helpers, so an encoder change that is
// self-consistent but incompatible with the format is caught.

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

    fn signed(x: u64) -> i32 {
        let mag = (x >> 1) as i32;
        if x & 1 == 1 {
            -mag
        } else {
            mag
        }
    }

    fn lits_until_zero(data: &[u8], pos: &mut usize) -> Vec<i32> {
        let mut out = Vec::new();
        loop {
            let x = read_varint(data, pos);
            if x == 0 {
                return out;
            }
            out.push(signed(x));
        }
    }

    /// Decode a whole binary DRAT proof; panics on any malformed
    /// byte, so returning implies the input was consumed exactly.
    fn decode_drat_binary(data: &[u8]) -> Vec<(u8, Vec<i32>)> {
        let mut pos = 0;
        let mut records = Vec::new();
        while pos < data.len() {
            let tag = data[pos];
            pos += 1;
            assert!(
                tag == b'a' || tag == b'd',
                "bad DRAT binary tag {:#x} at {}",
                tag,
                pos - 1
            );
            records.push((tag, lits_until_zero(data, &mut pos)));
        }
        records
    }

    fn proof_tmp_path(tag: &str) -> std::path::PathBuf {
        std::env::temp_dir().join(format!(
            "cadical_drattracer_test_{}_{}.dratbin",
            tag,
            std::process::id()
        ))
    }

    #[test]
    fn binary_units_conflict_decodes_to_single_empty_clause() {
        use crate::solver::Solver;
        let path = proof_tmp_path("units");
        let _ = std::fs::remove_file(&path);
        let mut solver = Solver::new();
        assert!(solver.set("binary", 1));
        assert!(solver.trace_proof(path.to_str().unwrap()));
        solver.clause(&[1]);
        solver.clause(&[-1]);
        assert_eq!(solver.solve(), 20);
        solver.close_proof_trace(false);
        let bytes = std::fs::read(&path).unwrap();
        let records = decode_drat_binary(&bytes);
        let empty: Vec<_> = records.iter().filter(|(_, c)| c.is_empty()).collect();
        assert_eq!(empty.len(), 1, "records: {:?}", records);
        assert_eq!(
            records.last(),
            Some(&(b'a', Vec::new())),
            "empty clause must be last: {:?}",
            records
        );
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn binary_encoder_multibyte_lits_and_deletion_decode() {
        let path = proof_tmp_path("direct");
        let _ = std::fs::remove_file(&path);
        let file = Box::into_raw(
            Box::new(ProofOutput::new_path(path.to_str().unwrap()).unwrap()),
        );
        let mut tracer = DratTracer::new(std::ptr::null_mut(), file, true);
        tracer.add_derived_clause(10, &[-64, 65]);
        tracer.add_derived_clause(11, &[1000, -1001]);
        tracer.delete_clause(11, &[1000, -1001]);
        tracer.add_derived_clause(12, &[]);
        tracer.close(false);
        drop(tracer);
        let bytes = std::fs::read(&path).unwrap();
        // Exact upstream byte layout, incl. two-byte varints:
        // -64 -> 129, 65 -> 130, 1000 -> 2000, -1001 -> 2003.
        let expected: Vec<u8> = vec![
            b'a', 0x81, 0x01, 0x82, 0x01, 0x00, b'a', 0xd0, 0x0f, 0xd3, 0x0f, 0x00, b'd',
            0xd0, 0x0f, 0xd3, 0x0f, 0x00, b'a', 0x00,
        ];
        assert_eq!(bytes, expected);
        assert_eq!(
            decode_drat_binary(&bytes),
            vec![
                (b'a', vec![-64, 65]),
                (b'a', vec![1000, -1001]),
                (b'd', vec![1000, -1001]),
                (b'a', Vec::new()),
            ]
        );
        let _ = std::fs::remove_file(&path);
    }
}
