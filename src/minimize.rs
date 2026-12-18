// Ported from legacy/src/minimize.cpp

use crate::internal::Internal;
use crate::var::Reason;

impl Internal {
    // Functions for learned clause minimization. We only have the recursive
    // version, which actually really is implemented recursively.  We also
    // played with a derecursified version, which however was more complex and
    // slower.  The trick to keep potential stack exhausting recursion under
    // guards is to explicitly limit the recursion depth.

    // Instead of signatures as in the original implementation in MiniSAT and
    // our corresponding paper, we use the 'poison' idea of Allen Van Gelder to
    // mark unsuccessful removal attempts, then Donald Knuth's idea to abort
    // minimization if only one literal was seen on the level and a new idea of
    // also aborting if the earliest seen literal was assigned afterwards.
    pub fn minimize_literal(&mut self, lit: i32, depth: i32) -> bool {
        crate::LOG!("attempt to minimize lit {} at depth {}", lit, depth);
        debug_assert!(self.val(lit) > 0);
        if self.var(lit).level == 0 || self.flags(lit).removable || self.flags(lit).keep {
            return true;
        }
        if self.var(lit).reason.is_unit()
            || self.flags(lit).poison
            || self.var(lit).level == self.level
        {
            return false;
        }
        let vlevel = self.var(lit).level;
        let vtrail = self.var(lit).trail;
        let l = self.control[vlevel as usize];
        if depth == 0 && l.seen.count < 2 {
            return false; // Don Knuth's idea
        }
        if vtrail <= l.seen.trail {
            return false; // new early abort
        }
        if depth > self.opts.minimizedepth {
            return false;
        }
        let mut res = true;
        debug_assert!(!self.var(lit).reason.is_unit());
        if self.opts.minimizeticks != 0 {
            if self.stable {
                self.stats.ticks_search_stable += 1;
            } else {
                self.stats.ticks_search_unstable += 1;
            }
            self.stats.ticks += 1;
        }
        let mut reason = self.var(lit).reason;
        if reason.is_external() {
            debug_assert!(self.opts.exteagerreasons == 0);
            let r = self.learn_external_reason_clause(lit, 0, true);
            self.var_mut(lit).reason = Reason::from_ptr(r);
            if r.is_null() {
                debug_assert!(self.var(lit).level == 0);
                return true;
            }
            reason = Reason::from_ptr(r);
        }
        debug_assert!(!reason.is_external());
        // Snapshot ptr+len instead of cloning: the recursive call
        // only sets removable/poison flags and pushes to 'minimized';
        // a nested literal's reason is a different clause (a clause
        // is the reason of exactly its one implied literal, 'lit',
        // which is skipped), and nothing here shrinks clauses.
        let (lits_ptr, lits_len) = match reason.clause() {
            Some(reason) => unsafe {
                let lits = (*reason.as_ptr()).lits();
                (lits.as_ptr(), lits.len())
            },
            // A decision's pseudo reason is empty upstream.
            None => (std::ptr::null(), 0),
        };
        for i in 0..lits_len {
            let other = unsafe { *lits_ptr.add(i) };
            if !res {
                break;
            }
            if other == lit {
                continue;
            }
            res = self.minimize_literal(-other, depth + 1);
        }
        if res {
            self.flags_mut(lit).removable = true;
        } else {
            self.flags_mut(lit).poison = true;
        }
        self.minimized.push(lit);
        res
    }

    // Sorting the clause before minimization with respect to the trail order
    // (literals with smaller trail height first) is necessary but natural and
    // might help to minimize the required recursion depth too.
    //
    // The 'minimize_trail_positive_rank' / 'minimize_trail_smaller' functors
    // of the C++ version are represented as '(rank, literal)' pairs.
    pub fn minimize_sort_clause(&mut self) {
        // Pair specialization (rank already in '.0').  Reuse the
        // 'sort_pairs' scratch buffer (see 'bump_variables' in
        // 'analyze.rs'): ranks are snapshotted from
        // 'self.clause'/'vtab' into the taken-out pairs, sorted
        // detached from 'self', written back to 'self.clause', and
        // the cleared buffer is restored (capacity retained).
        let mut pairs = std::mem::take(&mut self.sort_pairs);
        pairs.clear();
        for &lit in &self.clause {
            debug_assert!(self.val(lit) != 0);
            let trail = self.var(lit).trail;
            pairs.push((trail as u64, lit));
        }
        crate::radix::msort_pairs(self.opts.radixsortlim as usize, &mut pairs);
        for (i, &(_, l)) in pairs.iter().enumerate() {
            self.clause[i] = l;
        }
        pairs.clear();
        self.sort_pairs = pairs;
    }

    pub fn minimize_clause(&mut self) {
        // START (minimize): time profiling is not ported yet.
        crate::LOG!(self.clause, "minimizing first UIP clause");

        if self.external != 0 {
            // TODO: external->check_learned_clause (); // check 1st UIP learned clause first
        }
        self.minimize_sort_clause();

        debug_assert!(self.minimized.is_empty());
        debug_assert!(self.minimize_chain.is_empty());
        let end = self.clause.len();
        let mut j = 0usize;
        let mut stack: Vec<i32> = Vec::new();
        for i in 0..end {
            let lit = self.clause[i];
            if self.minimize_literal(-lit, 0) {
                if self.lrat {
                    debug_assert!(self.mini_chain.is_empty());
                    self.calculate_minimize_chain(-lit, &mut stack);
                    let mini_chain = std::mem::take(&mut self.mini_chain);
                    for p in mini_chain {
                        self.minimize_chain.push(p);
                    }
                    debug_assert!(self.mini_chain.is_empty());
                }
                self.stats.minimized += 1;
            } else {
                self.clause[j] = lit;
                j += 1;
                self.flags_mut(lit).keep = true;
            }
        }
        crate::LOG!("minimized {} literals", end - j);
        if j != end {
            self.clause.truncate(j);
        }
        self.clear_minimized_literals();
        for &p in self.minimize_chain.iter().rev() {
            self.lrat_chain.push(p);
        }
        self.minimize_chain.clear();
        // STOP (minimize): time profiling is not ported yet.
    }

    // go backwards in reason graph and add ids
    // mini_chain is in correct order so we have to add it to minimize_chain
    // and then reverse when we put it on lrat_chain
    //
    // We have to use the non-recursive as we cannot limit the depth like the
    // minimize version. Unlike the minimize version, we have to keep literals
    // on the stack in order to push its reason later.
    pub fn calculate_minimize_chain(&mut self, lit: i32, stack: &mut Vec<i32>) {
        debug_assert!(stack.is_empty());
        stack.push(self.vidx(lit));

        while !stack.is_empty() {
            let idx = *stack.last().unwrap();
            debug_assert!(idx != 0);
            stack.pop();
            if idx < 0 {
                if let Some(reason) = self.var(idx).reason.clause() {
                    let id = unsafe { (*reason.as_ptr()).id };
                    self.mini_chain.push(id);
                }
                continue;
            }
            debug_assert!(idx != 0);
            if self.flags(idx).keep || self.flags(idx).added || self.flags(idx).poison {
                continue;
            }
            if self.var(idx).level == 0 {
                if self.flags(idx).seen {
                    continue;
                }
                self.flags_mut(idx).seen = true;
                self.unit_analyzed.push(idx);
                let lit = if self.val(idx) > 0 { idx } else { -idx };
                let id = self.unit_id(lit);
                self.unit_chain.push(id);
                continue;
            }
            self.flags_mut(idx).added = true;
            let reason = self.var(idx).reason;
            debug_assert!(!reason.is_unit() && self.flags(idx).removable);
            let Some(reason_clause) = reason.clause() else {
                // Decision pseudo reason: empty upstream, nothing to walk.
                continue;
            };
            // Snapshot ptr+len instead of cloning: this loop only
            // pushes onto the external 'stack'; no clause is mutated
            // or shrunk while walking the reason graph (proof-
            // critical ids below are read from the clause itself).
            let (lits_ptr, lits_len) = unsafe {
                let lits = (*reason_clause.as_ptr()).lits();
                (lits.as_ptr(), lits.len())
            };
            crate::LOG!(
                reason.as_ptr(),
                "LRAT chain for lit {} at depth {} by going over",
                lit,
                stack.len()
            );
            stack.push(-idx);
            for i in 0..lits_len {
                let other = unsafe { *lits_ptr.add(i) };
                if other == idx {
                    continue;
                }
                stack.push(self.vidx(other));
            }
        }
        debug_assert!(stack.is_empty());
    }

    pub fn clear_minimized_literals(&mut self) {
        crate::LOG!("clearing {} minimized literals", self.minimized.len());
        // 'mem::take' instead of cloning (zero alloc, capacity
        // retained on put-back): the loops only clear flags and
        // push nothing onto 'minimized'.
        let mut minimized = std::mem::take(&mut self.minimized);
        for &lit in &minimized {
            let f = self.flags_mut(lit);
            f.poison = false;
            f.removable = false;
            f.shrinkable = false;
            f.added = false;
        }
        for i in 0..self.clause.len() {
            let lit = self.clause[i];
            debug_assert!(!self.flags(lit).shrinkable);
            let f = self.flags_mut(lit);
            f.keep = false;
            f.shrinkable = false;
            f.added = false;
        }
        minimized.clear();
        self.minimized = minimized;
    }
}
