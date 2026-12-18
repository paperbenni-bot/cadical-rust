// Ported from legacy/src/flip.cpp

use crate::internal::Internal;
use crate::watch::Watches;

impl Internal {
    pub fn flip(&mut self, lit: i32) -> bool {
        // Do not try to flip inactive literals except for unused variables.

        if !self.active(lit) && !self.flags(lit).unused() {
            return false;
        }

        // TODO: Unused case is not handled yet.

        // Need to reestablish proper watching invariants as if there are no
        // blocking literals as flipping in principle does not work with them.

        if self.propergated < self.trail.len() {
            self.propergate();
        }

        crate::LOG!("trying to flip {}", lit);

        let idx = self.vidx(lit);
        let original_value = self.val(idx);
        debug_assert!(original_value != 0);
        let lit = if original_value < 0 { -idx } else { idx };
        debug_assert!(self.val(lit) > 0);

        // Here we go over all the clauses in which 'lit' is watched by 'lit' and
        // check whether assigning 'lit' to false would break watching invariants
        // or even make the clause false.  We also try to find replacement
        // watches in case this fixes the watching invariant.

        let mut res = true;

        let widx = self.vlit(lit);
        let mut ws: Watches = std::mem::take(&mut self.wtab[widx]);
        let eow = ws.len();

        // We first go over binary watches/clauses first as this is cheaper and
        // has higher chance of failure and we can not use blocking literals.

        for w in ws.iter() {
            if !w.binary() {
                continue;
            }
            let b = self.val(w.blit);
            if b > 0 {
                continue;
            }
            debug_assert!(b < 0);
            res = false;
            break;
        }

        if res {
            let mut i = 0usize;
            let mut j = 0usize;
            while i != eow {
                let w = ws[i];
                ws[j] = w;
                i += 1;
                j += 1;

                if w.binary() {
                    continue;
                }

                let clause = w.clause;
                if unsafe { (*clause).garbage() } {
                    j -= 1;
                    continue;
                }

                let lits = unsafe { (*clause).lits_mut().as_mut_ptr() };

                let other = unsafe { *lits } ^ unsafe { *lits.add(1) } ^ lit;
                let u = self.val(other);
                if u > 0 {
                    continue;
                }

                let size = unsafe { (*clause).size } as usize;
                let middle = unsafe { (*clause).pos } as usize;
                let end = size;

                let mut k = middle;
                let mut r: i32 = 0;
                let mut v: i8 = -1;
                while k < end {
                    r = unsafe { *lits.add(k) };
                    v = self.val(r);
                    if v < 0 {
                        k += 1;
                    } else {
                        break;
                    }
                }
                if v < 0 {
                    k = 2;
                    debug_assert!((unsafe { (*clause).pos } as usize) <= size);
                    while k < middle {
                        r = unsafe { *lits.add(k) };
                        v = self.val(r);
                        if v < 0 {
                            k += 1;
                        } else {
                            break;
                        }
                    }
                }

                if v < 0 {
                    res = false;
                    // copy remaining tail
                    while i != eow {
                        ws[j] = ws[i];
                        j += 1;
                        i += 1;
                    }
                    break;
                }

                debug_assert!(v > 0);
                debug_assert!(2 <= k && k <= size);

                unsafe { (*clause).pos = k as i32; }
                unsafe {
                    *lits.add(0) = other;
                    *lits.add(1) = r;
                    *lits.add(k) = lit;
                }
                self.watch_literal(r, lit, clause);
                j -= 1;
            }

            if j != i && i <= eow {
                // i should be eow here normally
                while i != eow {
                    ws[j] = ws[i];
                    j += 1;
                    i += 1;
                }
                ws.truncate(j);
            }
        }

        self.wtab[widx] = ws;

        if res {
            let idx = self.vidx(lit);
            let original_value = self.val(idx);
            debug_assert!(original_value != 0);
            let lit = if original_value < 0 { -idx } else { idx };
            debug_assert!(self.val(lit) > 0);

            crate::LOG!("flipping value of {} = 1 to {} = -1", lit, lit);

            self.set_val(idx, -original_value);
            debug_assert!(self.val(-lit) > 0);
            debug_assert!(self.val(lit) < 0);

            let trail_idx = self.var(idx).trail as usize;
            debug_assert!(self.trail[trail_idx] == lit);
            self.trail[trail_idx] = -lit;

            if self.opts.ilb != 0 {
                if self.changed_val == 0 {
                    self.changed_val = lit;
                } else {
                    debug_assert!(self.val(self.changed_val) != 0);
                    if self.var(lit).level < self.var(self.changed_val).level {
                        self.changed_val = lit;
                    }
                }
            }
        } else {
            crate::LOG!("flipping value of {} failed", lit);
        }

        res
    }

    pub fn flippable(&mut self, lit: i32) -> bool {
        // Can not check inactive literals except for unused variables.

        if !self.active(lit) && !self.flags(lit).unused() {
            return false;
        }

        // TODO: Unused case is not handled yet

        // Need to reestablish proper watching invariants as if there are no
        // blocking literals as flipping in principle does not work with them.

        if self.propergated < self.trail.len() {
            self.propergate();
        }

        crate::LOG!("checking whether {} is flippable", lit);

        let idx = self.vidx(lit);
        let original_value = self.val(idx);
        debug_assert!(original_value != 0);
        let lit = if original_value < 0 { -idx } else { idx };
        debug_assert!(self.val(lit) > 0);

        // Here we go over all the clauses in which 'lit' is watched by 'lit' and
        // check whether assigning 'lit' to false would break watching invariants
        // or even make the clause false.

        let mut res = true;

        let widx = self.vlit(lit);
        let mut ws: Watches = std::mem::take(&mut self.wtab[widx]);
        let eow = ws.len();

        let mut i = 0usize;
        while i < eow {
            let w = ws[i];

            let b = self.val(w.blit);
            if b > 0 {
                i += 1;
                continue;
            }
            debug_assert!(b < 0);

            if w.binary() {
                res = false;
                break;
            }

            let clause = w.clause;
            if unsafe { (*clause).garbage() } {
                i += 1;
                continue;
            }

            let lits = unsafe { (*clause).lits_mut().as_mut_ptr() };

            let other = unsafe { *lits } ^ unsafe { *lits.add(1) } ^ lit;
            let u = self.val(other);
            if u > 0 {
                ws[i].blit = other;
                i += 1;
                continue;
            }

            let size = unsafe { (*clause).size } as usize;
            let middle = unsafe { (*clause).pos } as usize;
            let end = size;

            let mut k = middle;
            let mut r: i32 = 0;
            let mut v: i8 = -1;
            while k < end {
                r = unsafe { *lits.add(k) };
                v = self.val(r);
                if v < 0 {
                    k += 1;
                } else {
                    break;
                }
            }
            if v < 0 {
                k = 2;
                debug_assert!((unsafe { (*clause).pos } as usize) <= size);
                while k < middle {
                    r = unsafe { *lits.add(k) };
                    v = self.val(r);
                    if v < 0 {
                        k += 1;
                    } else {
                        break;
                    }
                }
            }

            if v < 0 {
                res = false;
                break;
            }

            debug_assert!(v > 0);
            debug_assert!(2 <= k && k <= size);

            unsafe { (*clause).pos = k as i32; }
            ws[i].blit = r;
            i += 1;
        }

        self.wtab[widx] = ws;

        if res {
            crate::LOG!("literal {} can be flipped", lit);
        } else {
            crate::LOG!("literal {} can not be flipped", lit);
        }

        res
    }
}
