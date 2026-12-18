// Ported from legacy/src/transred.cpp

use crate::clause::ClauseRef;
use crate::internal::Internal;

impl Internal {
    pub fn transred(&mut self) {
        if self.opts.transred == 0 {
            return;
        }
        if self.unsat {
            return;
        }
        // terminated_asynchronously ()
        if self.terminated_asynchronously() {
            return;
        }
        if self.stats.clauses_now_red == 0 && self.stats.clauses_now_irr == 0 {
            return;
        }

        // START_SIMPLIFIER (transred, TRANSRED);
        self.stats.transitive_rounds += 1;

        // limit
        let mut limit = self.stats.propagations_search;
        limit -= self.last.transred.propagations;
        limit = (limit as f64 * 1e-3 * self.opts.transredeffort as f64) as i64;
        if limit < self.opts.transredmineff as i64 {
            limit = self.opts.transredmineff as i64;
        }
        if limit > self.opts.transredmaxeff as i64 {
            limit = self.opts.transredmaxeff as i64;
        }

        crate::PHASE!(
            "transred",
            self.stats.transitive_rounds,
            "transitive reduction limit of {} propagations",
            limit
        );

        // Find first clause not checked for being transitive yet.
        let n = self.clauses.len();
        let mut i = 0usize;
        while i < n {
            let c = self.clauses[i];
            // SAFETY: 'c' is a live clause owned by the solver; these
            // accesses only read its header.
            let c_ref = unsafe { ClauseRef::from_raw(c) };
            let is_candidate =
                !c_ref.garbage() && c_ref.size() == 2 && !(c_ref.redundant() && c_ref.hyper());
            if !is_candidate {
                i += 1;
                continue;
            }
            let tr = c_ref.transred();
            if !tr {
                break;
            }
            i += 1;
        }

        // If all candidate clauses have been checked reschedule all.
        if i == n {
            crate::PHASE!(
                "transred",
                self.stats.transitive_rounds,
                "rescheduling all clauses since no clauses to check left"
            );
            for idx in 0..n {
                let c = self.clauses[idx];
                unsafe {
                    if (*c).transred() {
                        (*c).set_transred(false);
                    }
                }
            }
            i = 0;
        }

        // Move watches of binary clauses to the front. Thus we can stop iterating
        // watches as soon a long clause is found during watch traversal.
        self.sort_watches();

        let mut work: Vec<i32> = Vec::new();
        let mut propagations: i64 = 0;
        let mut units: i64 = 0;
        let mut removed: i64 = 0;

        while !self.unsat && i < n && propagations < limit {
            // terminated_asynchronously ()
            if self.terminated_asynchronously() {
                break;
            }
            let c = self.clauses[i];
            i += 1;

            // candidate checks
            // SAFETY: 'c' is a live clause owned by the solver; the
            // reads below only inspect its header and the single write
            // updates the 'transred' bit.
            let c_ref = unsafe { ClauseRef::from_raw(c) };
            if c_ref.garbage() {
                continue;
            }
            if c_ref.size() != 2 {
                continue;
            }
            if c_ref.redundant() && c_ref.hyper() {
                continue;
            }
            if c_ref.transred() {
                continue;
            }
            unsafe { (*c).set_transred(true) };

            crate::LOG!(c, "checking transitive reduction of");

            let src0 = -c_ref.lit(0);
            let dst0 = c_ref.lit(1);
            let mut src = src0;
            let mut dst = dst0;
            if self.val(src) != 0 || self.val(dst) != 0 {
                continue;
            }
            // compare watches
            let ws_src = self.watches(-src).len();
            let ws_dst = self.watches(dst).len();
            if ws_src < ws_dst {
                let tmp = dst;
                dst = -src;
                src = -tmp;
            }

            crate::LOG!("searching path from {} to {}", src, dst);

            let irredundant = !c_ref.redundant();

            work.clear();
            self.mark_lit(src);
            work.push(src);
            crate::LOG!("transred assign {}", src);

            let mut transitive = false;
            let mut failed = false;

            let mut j: usize = 0;

            // assert lrat_chain empty, mini_chain empty
            // (not strictly)
            let mut parents: Vec<i32> = Vec::new();

            while !transitive && !failed && j < work.len() {
                let lit = work[j];
                j += 1;
                debug_assert!(self.marked_lit(lit) > 0);
                crate::LOG!("transred propagating {}", lit);
                propagations += 1;
                // iterate watches (-lit)
                let mut k = 0usize;
                'watch: loop {
                    if transitive || failed {
                        break 'watch;
                    }
                    let ws_len = self.watches(-lit).len();
                    if k >= ws_len {
                        break 'watch;
                    }
                    let w = self.watches(-lit)[k];
                    k += 1;
                    if !w.binary() {
                        break 'watch;
                    }
                    let d = w.clause;
                    if d == c {
                        continue;
                    }
                    // SAFETY: 'd' is a live watched clause owned by the
                    // solver; the accesses below only read its header.
                    let d_ref = unsafe { ClauseRef::from_raw(d) };
                    if irredundant && d_ref.redundant() {
                        continue;
                    }
                    if d_ref.garbage() {
                        continue;
                    }
                    let other = w.blit;
                    if other == dst {
                        transitive = true;
                    } else {
                        let tmpm = self.marked_lit(other);
                        if tmpm > 0 {
                            continue;
                        } else if tmpm < 0 {
                            if self.lrat {
                                parents.push(lit);
                                self.mini_chain.push(d_ref.id());
                                work.push(other);
                            }
                            crate::LOG!("found both {} and {} reachable", -other, other);
                            failed = true;
                        } else {
                            if self.lrat {
                                parents.push(lit);
                                self.mini_chain.push(d_ref.id());
                            }
                            self.mark_lit(other);
                            work.push(other);
                            crate::LOG!("transred assign {}", other);
                        }
                    }
                }
            }

            let failed_lit = if work.is_empty() { 0 } else { work[work.len() - 1] };
            let mut next_pos = 0;
            let mut next_neg = 0;

            while !work.is_empty() {
                let lit = work.pop().unwrap();
                if self.lrat && failed && !work.is_empty() {
                    debug_assert!(!parents.is_empty() && !self.mini_chain.is_empty());
                    crate::LOG!(
                        "transred LRAT current lit {} next pos {} next neg {}",
                        lit,
                        next_pos,
                        next_neg
                    );
                    if lit == failed_lit || lit == next_pos {
                        self.lrat_chain.push(*self.mini_chain.last().unwrap());
                        next_pos = *parents.last().unwrap();
                    } else if lit == -failed_lit || lit == next_neg {
                        self.lrat_chain.push(*self.mini_chain.last().unwrap());
                        next_neg = *parents.last().unwrap();
                    }
                    parents.pop();
                    self.mini_chain.pop();
                }
                self.unmark_lit(lit);
            }
            self.mini_chain.clear();
            debug_assert!(self.mini_chain.is_empty());
            if self.lrat && failed {
                self.lrat_chain.reverse();
            }

            if transitive {
                removed += 1;
                self.stats.transitive_clauses += 1;
                crate::LOG!(c, "transitive redundant");
                self.mark_garbage(c);
            } else if failed {
                units += 1;
                crate::LOG!("found failed literal {} during transitive reduction", src);
                self.stats.failed_literals += 1;
                self.stats.transitive_units += 1;
                self.assign_unit(-src);
                if !self.propagate() {
                    crate::VERBOSE!(1, "propagating new unit results in conflict");
                    self.learn_empty_clause();
                }
            }
            self.lrat_chain.clear();
        }

        self.last.transred.propagations = self.stats.propagations_search;
        self.stats.propagations_transred += propagations;
        self.stats.propagations += propagations;
        work.clear();

        crate::PHASE!(
            "transred",
            self.stats.transitive_rounds,
            "removed {} transitive clauses, found {} units",
            removed,
            units
        );

        // STOP_SIMPLIFIER (transred, TRANSRED);
        self.report(
            't',
            if self.opts.reportall == 0 && (removed + units) == 0 {
                1
            } else {
                0
            },
        );
    }
}