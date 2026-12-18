// Ported from legacy/src/deduplicate.cpp

use crate::clause::{Clause, ClauseRef};
use crate::internal::Internal;

/// Comparison used to order clauses for the duplicate detection below
/// ('deduplicate_flush_smaller' in C++).
///
/// The clauses are compared lexicographically over their (already sorted)
/// literals.  If one clause is a proper prefix of the other one then the
/// *longer* clause comes first (this is the opposite of the usual
/// lexicographic order and is required to make the subsumption check below
/// work).  If both clauses have exactly the same literals then irredundant
/// clauses come first and clauses are further ordered by increasing id.
///
/// The resulting order is a total order (clause ids are unique), thus the
/// result of the stable sort does not depend on the order in which the
/// clauses were stored before.
fn deduplicate_flush_smaller(a: *mut Clause, b: *mut Clause) -> std::cmp::Ordering {
    use std::cmp::Ordering;

    // SAFETY: 'a' and 'b' are live clauses from the clause vector; only
    // their headers and literals are read.
    let (a, b) = unsafe { (ClauseRef::from_raw(a), ClauseRef::from_raw(b)) };
    let asize = a.size() as usize;
    let bsize = b.size() as usize;
    let common = std::cmp::min(asize, bsize);

    for i in 0..common {
        let al = a.lit(i);
        let bl = b.lit(i);
        if al != bl {
            return if al < bl { Ordering::Less } else { Ordering::Greater };
        }
    }

    if asize != bsize {
        // The shorter clause is a prefix of the longer one and therefore the
        // longer clause has to come first.
        return if asize > bsize {
            Ordering::Less
        } else {
            Ordering::Greater
        };
    }

    let (aredundant, bredundant) = (a.redundant(), b.redundant());
    if aredundant != bredundant {
        // Irredundant clauses come first.
        return if aredundant {
            Ordering::Greater
        } else {
            Ordering::Less
        };
    }

    let (aid, bid) = (a.id(), b.id());
    if aid != bid {
        return if aid < bid {
            Ordering::Less
        } else {
            Ordering::Greater
        };
    }

    Ordering::Equal
}

impl Internal {
    /// Equivalent literal substitution in 'decompose' and shrinking in
    /// 'subsume' or 'vivify' might produce duplicated binary clauses.  They
    /// can not be found in 'subsume' nor 'vivify' since we explicitly do not
    /// consider binary clauses as candidates to be shrunken or subsumed.
    /// They are detected here by a simple scan of watch lists and then
    /// marked as garbage.  This is actually also quite fast.
    ///
    /// Further it might also be possible that two binary clauses can be
    /// resolved to produce a unit (we call it 'hyper unary resolution').  For
    /// example resolving the binary clauses '1 -2' and '1 2' produces the unit
    /// '1'.  This could be found by probing in 'probe' unless '-1' also
    /// occurs in a binary clause (add the clause '-1 2' to those two clauses)
    /// in which case '1' as well as '2' both occur positively as well as
    /// negatively and none of them nor their negation is considered as probe.
    pub fn mark_duplicated_binary_clauses_as_garbage(&mut self) {
        if self.opts.deduplicate == 0 {
            return;
        }
        if self.unsat {
            return;
        }
        if self.terminated_asynchronously() {
            return;
        }
        #[cfg(debug_assertions)]
        if !self.new_binary_since_dedup {
            return;
        }

        // START (deduplicate): time profiling is not ported yet.
        self.stats.deduplications += 1;

        debug_assert!(self.level == 0);
        debug_assert!(self.watching());

        // To save marked literals and unmark them later.
        let mut stack: Vec<i32> = Vec::new();

        let mut subsumed: i64 = 0;
        let mut units: i64 = 0;

        for idx in 1..=self.max_var {
            if self.unsat {
                break;
            }
            if !self.active(idx) {
                continue;
            }
            let mut unit: i32 = 0;

            for sign in [-1i32, 1i32] {
                if unit != 0 {
                    break;
                }

                let lit = sign * idx; // Consider all literals.

                debug_assert!(stack.is_empty());

                // We are removing references to garbage clauses.  Thus the
                // watch list is taken out of the watch table and processed
                // locally (which also avoids borrow conflicts with the
                // methods called below).
                let widx = self.vlit(lit);
                let mut ws = std::mem::take(&mut self.wtab[widx]);

                let end = ws.len();
                let mut j: usize = 0;
                let mut i: usize = 0;

                while unit == 0 && i != end {
                    let current = i;
                    let w = ws[i];
                    i += 1;
                    ws[j] = w;
                    j += 1;

                    if !w.binary() {
                        continue;
                    }
                    let other = w.blit;
                    let tmp = self.marked_lit(other);
                    let mut c = w.clause;

                    if tmp > 0 {
                        // Found duplicated binary clause.

                        if unsafe { ClauseRef::from_raw(c) }.garbage() {
                            j -= 1;
                            continue;
                        }
                        crate::LOG!(c, "found duplicated");

                        // The previous identical clause 'd' might be redundant
                        // and if the second clause 'c' is not (so
                        // irredundant), then we have to keep 'c' instead of
                        // 'd', thus we search for it and replace it.

                        if !unsafe { ClauseRef::from_raw(c) }.redundant() {
                            // Search for the previously seen identical binary
                            // clause in the already compacted part of the
                            // watch list.
                            let mut k: usize = 0;
                            let mut found: Option<(usize, *mut Clause)> = None;
                            while k < j {
                                let wk = ws[k];
                                if wk.binary() && wk.blit == other {
                                    let d = wk.clause;
                                    if !unsafe { ClauseRef::from_raw(d) }.garbage() {
                                        found = Some((k, d));
                                        break;
                                    }
                                }
                                k += 1;
                            }
                            if let Some((k, d)) = found {
                                debug_assert!(k != current);
                                c = d;
                                // Replace the previous watch by this one.
                                ws[k] = w;
                            }
                        }

                        crate::LOG!(c, "mark garbage duplicated");
                        self.stats.subsumed += 1;
                        self.stats.deduplicated += 1;
                        subsumed += 1;
                        self.mark_garbage(c);
                        j -= 1;
                    } else if tmp < 0 {
                        // Hyper unary resolution.

                        crate::LOG!(
                            "found {} {} and {} {} which produces unit {}",
                            lit,
                            -other,
                            lit,
                            other,
                            lit
                        );
                        unit = lit;
                        if self.lrat {
                            // Taken from fradical.
                            debug_assert!(self.lrat_chain.is_empty());
                            self.lrat_chain.push(unsafe { ClauseRef::from_raw(c) }.id());
                            // We've forgotten where the other binary clause
                            // is, so go find it again.
                            let mut k: usize = 0;
                            while k < j {
                                let wk = ws[k];
                                if wk.binary() && wk.blit == -other {
                                    self.lrat_chain.push(unsafe { ClauseRef::from_raw(wk.clause) }.id());
                                    break;
                                }
                                k += 1;
                            }
                        }
                        j = 0; // Flush 'ws'.
                        units += 1;
                    } else {
                        if unsafe { ClauseRef::from_raw(c) }.garbage() {
                            j -= 1;
                            continue;
                        }
                        self.mark_lit(other);
                        stack.push(other);
                    }
                }

                if j == 0 {
                    crate::util::erase_vector(&mut ws);
                } else if j != end {
                    ws.truncate(j); // Shrink watchers.
                }

                self.wtab[widx] = ws;

                for &other in stack.iter() {
                    self.unmark_lit(other);
                }

                stack.clear();
            }

            // Propagation potentially messes up the watches and thus we can
            // not propagate the unit immediately after finding it.  Instead we
            // break out of both loops and assign and propagate the unit here.

            if unit != 0 {
                self.stats.failed_literals += 1;
                self.stats.deduplicate_unary += 1;
                self.assign_unit(unit);
                // lrat_chain.clear ();   done in search_assign

                if !self.propagate() {
                    crate::LOG!("empty clause after propagating unit");
                    self.learn_empty_clause();
                }
            }
        }
        // STOP (deduplicate): time profiling is not ported yet.

        debug_assert!(self.new_binary_since_dedup || subsumed + units == 0);
        self.new_binary_since_dedup = false;
        let verbose = (self.opts.reportall == 0 && subsumed + units == 0) as i32;
        self.report('2', verbose);
    }

    /// We discovered in a bug report
    /// (https://github.com/arminbiere/cadical/issues/147) that some problems
    /// contain clauses several times.  This was handled properly before (as a
    /// side effect of vivifyflush), but the proper ticks scheduling limitation
    /// makes this impossible since 2.2.  Therefore, we have implemented this
    /// detection as a proper inprocessing technique that is off by default and
    /// run only once during preprocess quickly.  As we do not want to assume
    /// anything on the input clauses, we also remove the true/false literals.
    ///
    /// In essence, the code is simply taken from vivifyflush (without all the
    /// rest of the code around obviously).
    pub fn deduplicate_all_clauses(&mut self) {
        debug_assert!(self.level == 0);
        self.clear_watches();

        self.mark_satisfied_clauses_as_garbage();
        self.garbage_collection();

        // In order to do the inprocessing inplace, we remove the deleted
        // clauses, put the binary deleted clauses first.  Then we work on the
        // non-deleted clauses by sorting them and sorting the clause w.r.t
        // each other.
        //
        // Partition the clauses into non-garbage clauses (front) and garbage
        // clauses (back).  Every clause has to be kept exactly once, since
        // the garbage clauses are deleted below.
        let mut non_garbage: Vec<*mut Clause> = Vec::with_capacity(self.clauses.len());
        let mut garbage: Vec<*mut Clause> = Vec::with_capacity(self.clauses.len());
        for &c in self.clauses.iter() {
            if unsafe { ClauseRef::from_raw(c) }.garbage() {
                garbage.push(c);
            } else {
                non_garbage.push(c);
            }
        }
        let mid = non_garbage.len();
        non_garbage.extend(garbage);
        self.clauses = non_garbage;
        let n = self.clauses.len();

        // Sort the literals of all non-garbage clauses.
        for i in 0..mid {
            let c = self.clauses[i];
            // SAFETY: 'c' is a live non-garbage clause owned by the solver.
            let c_ref = unsafe { ClauseRef::from_raw(c) };
            let size = c_ref.size() as usize;
            let len = c_ref.size().max(0) as usize;
            let k = std::cmp::min(size, len);
            unsafe { (*c).lits_mut()[..k].sort_unstable() };
        }

        // Sort the non-garbage clauses ('stable_sort' in C++).
        self.clauses[..mid].sort_by(|&a, &b| deduplicate_flush_smaller(a, b));

        let mut j: usize = 0;
        let mut prev: *mut Clause = std::ptr::null_mut();
        let mut subsumed: i64 = 0;

        for i in 0..mid {
            let c = self.clauses[i];
            self.clauses[j] = c;
            j += 1;

            let csize = unsafe { ClauseRef::from_raw(c) }.size();
            let psize = if prev.is_null() {
                0
            } else {
                unsafe { ClauseRef::from_raw(prev) }.size()
            };

            if prev.is_null() || csize < psize {
                prev = c;
                continue;
            }

            // SAFETY: 'prev' is a live clause (checked non-null above).
            let prev_ref = unsafe { ClauseRef::from_raw(prev) };
            // Check whether the literals of 'prev' are a prefix of the
            // literals of 'c', in which case 'prev' subsumes 'c'.
            let mut k: usize = 0;
            while k < psize as usize {
                let pl = prev_ref.lit(k);
                let cl = unsafe { ClauseRef::from_raw(c) }.lit(k);
                if pl != cl {
                    break;
                }
                k += 1;
            }

            if k == psize as usize {
                crate::LOG!(c, "found subsumed");
                crate::LOG!(prev, "subsuming");
                debug_assert!(!unsafe { ClauseRef::from_raw(c) }.garbage());
                debug_assert!(!prev_ref.garbage());
                // Defensive code that upstream does not manage to
                // trigger with an assertion (identical clauses are
                // redundant/irredundant in the same way), kept for
                // faithfulness: an irredundant clause subsumed by a
                // redundant identical clause makes the latter
                // irredundant first ('make_irredundant' in C++).
                if !unsafe { ClauseRef::from_raw(c) }.redundant() && prev_ref.redundant() {
                    self.make_irredundant(prev);
                }
                self.mark_garbage(c);
                self.delete_clause(c);
                subsumed += 1;
                j -= 1;
            } else {
                prev = c;
            }
        }

        // Delete the remaining garbage clauses.
        for i in mid..n {
            let c = self.clauses[i];
            debug_assert!(unsafe { ClauseRef::from_raw(c) }.garbage());
            self.delete_clause(c);
        }

        self.clauses.truncate(j);

        self.stats.deduplicate_rounds += 1;
        crate::PHASE!(
            "deduplicate-all",
            self.stats.deduplicate_rounds,
            "flushed {} subsumed clauses out of {}",
            subsumed,
            self.clauses.len()
        );
        self.stats.subsumed += subsumed;
        self.stats.deduplicate_init += subsumed;
        self.check_clause_stats();
        self.connect_watches(false);
        let verbose = (self.opts.reportall == 0 && subsumed == 0) as i32;
        self.report('d', verbose);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::internal::Vals;
    use crate::flags::Flags;
    use crate::var::Var;

    /// Minimal 'Internal' setup sufficient for binary deduplication
    /// (no assignments, all variables active), following the helpers
    /// in the 'sweep' tests.
    fn new_internal(max_var: i32) -> Internal {
        let mut internal = Internal::default();
        let nvars = (max_var + 1) as usize;
        internal.max_var = max_var;
        internal.vals = Vals::new(nvars);
        internal.marks = vec![0i8; nvars];
        internal.ftab = vec![Flags::default(); nvars];
        internal.vtab = vec![Var::default(); nvars];
        internal.phases.saved = vec![-1i8; nvars];
        internal.phases.forced = vec![0i8; nvars];
        internal.phases.target = vec![0i8; nvars];
        internal.phases.best = vec![0i8; nvars];
        internal.phases.prev = vec![0i8; nvars];
        for f in internal.ftab.iter_mut() {
            f.status = Flags::ACTIVE;
        }
        internal.stats.vars_active = max_var as i64;
        internal.init_watches();
        internal.opts.quiet = 1;
        internal
    }

    fn add_clause(internal: &mut Internal, redundant: bool, literals: Vec<i32>) -> *mut Clause {
        internal.clause_id += 1;
        let id = internal.clause_id;
        let c = Clause::new_alloc(id, redundant, 0, &literals);
        // SAFETY: 'c' was just allocated by 'new_alloc'.
        let size = unsafe { ClauseRef::from_raw(c) }.size();
        internal.clauses.push(c);
        internal.stats.clauses_now_total += 1;
        internal.stats.clauses += 1;
        if redundant {
            internal.stats.clauses_now_red += 1;
            internal.stats.clauses_redundant += 1;
        } else {
            internal.stats.irredundant_literals += size as i64;
            internal.stats.clauses_now_irr += 1;
            internal.stats.clauses_irredundant += 1;
        }
        internal.watch_clause(c);
        c
    }

    #[test]
    fn test_mark_duplicated_binary_clauses_consumes_flag() {
        let mut internal = new_internal(2);
        let a = add_clause(&mut internal, true, vec![1, 2]);
        let b = add_clause(&mut internal, true, vec![1, 2]);
        assert!(internal.new_binary_since_dedup);
        internal.mark_duplicated_binary_clauses_as_garbage();
        // Exactly one of the duplicated binary clauses is garbage and
        // the flag is consumed for the next round.
        assert_eq!(
            (unsafe { ClauseRef::from_raw(a) }.garbage() as i32)
                + (unsafe { ClauseRef::from_raw(b) }.garbage() as i32),
            1
        );
        assert_eq!(internal.stats.deduplicated, 1);
        assert_eq!(internal.stats.deduplications, 1);
        assert!(!internal.new_binary_since_dedup);
        unsafe {
            crate::clause::Clause::free_alloc(a);
            crate::clause::Clause::free_alloc(b);
        }
    }

    #[cfg(debug_assertions)]
    #[test]
    fn test_mark_duplicated_binary_clauses_skips_without_new_binary() {
        let mut internal = new_internal(2);
        let a = add_clause(&mut internal, true, vec![1, 2]);
        let b = add_clause(&mut internal, true, vec![1, 2]);
        internal.new_binary_since_dedup = false;
        internal.mark_duplicated_binary_clauses_as_garbage();
        // Upstream ('#ifndef NDEBUG' in 'deduplicate.cpp') returns
        // early without counting a deduplication round.
        assert_eq!(internal.stats.deduplications, 0);
        assert!(!unsafe { ClauseRef::from_raw(a) }.garbage());
        assert!(!unsafe { ClauseRef::from_raw(b) }.garbage());
        assert!(!internal.new_binary_since_dedup);
        unsafe {
            crate::clause::Clause::free_alloc(a);
            crate::clause::Clause::free_alloc(b);
        }
    }
}
