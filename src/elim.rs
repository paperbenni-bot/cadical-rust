// Ported from legacy/src/elim.cpp and legacy/src/elim.hpp

use crate::clause::Clause;
use crate::heap::Heap;
use crate::internal::Internal;

/// The 'Eliminator' of 'elim.hpp' (shared by 'elim.cpp' and 'backward.cpp').
pub struct Eliminator {
    pub internal: *mut Internal,
    pub backward: Vec<*mut Clause>,
    pub gates: Vec<*mut Clause>,
    pub marked: Vec<i32>,
    pub definition_unit: i32,
    pub gatetype: i32,
    /// The schedule of the variables to eliminate ('ElimSchedule' in
    /// 'elim.hpp').
    ///
    /// This is a heap of the variables which are ordered by their elimination
    /// score (the 'elim_more' comparator of 'elim.cpp').  It is shared with
    /// the elimination code in 'elim.cpp' which updates the schedule whenever
    /// clauses are added or removed.
    pub schedule: Heap<Box<dyn Fn(u32, u32) -> bool>>,
}

/// The elimination score of a variable, which is used to order the variables
/// in the schedule of an elimination round ('compute_elim_score' and
/// 'elim_more' in 'elim.cpp').
///
/// The score is computed from the number of occurrences of the two literals of
/// the variable, which are stored in the 'noccs' table.  Since the number of
/// occurrences changes while an elimination round is running, the score is
/// always read from the current state of that table.
fn elim_score(internal: *mut Internal, lit: u32) -> f64 {
    unsafe {
        let vidx = lit as usize;
        if vidx > (*internal).max_var as usize {
            return 0.0;
        }
        let ntab = (*internal).ntab.as_ptr();
        if 2 * vidx + 1 >= (*internal).ntab.len() {
            return 0.0;
        }
        let pos = *ntab.add(2 * vidx) as f64;
        let neg = *ntab.add(2 * vidx + 1) as f64;
        if pos == 0.0 {
            return -neg;
        }
        if neg == 0.0 {
            return -pos;
        }
        let elimsum = (*internal).opts.elimsum as f64;
        let elimprod = (*internal).opts.elimprod as f64;
        let mut sum = 0.0;
        let mut prod = 0.0;
        if elimsum != 0.0 {
            sum = elimsum * (pos + neg);
        }
        if elimprod != 0.0 {
            prod = elimprod * (pos * neg);
        }
        prod + sum
    }
}

impl Eliminator {
    pub fn new(internal: *mut Internal) -> Self {
        // The comparator of the schedule is the 'elim_more' functor of
        // 'elim.cpp', which orders the variables by their elimination score.
        let ptr = internal;
        let less: Box<dyn Fn(u32, u32) -> bool> = Box::new(move |a: u32, b: u32| -> bool {
            let s = elim_score(ptr, a);
            let t = elim_score(ptr, b);
            if s > t {
                return true;
            }
            if s < t {
                return false;
            }
            a > b
        });
        let schedule = Heap::new(less);
        Eliminator {
            internal,
            backward: Vec::new(),
            gates: Vec::new(),
            marked: Vec::new(),
            definition_unit: 0,
            gatetype: 0,
            schedule,
        }
    }

    /// Enqueue a clause for backward reasoning ('enqueue' in 'backward.cpp').
    pub fn enqueue(&mut self, c: *mut Clause) {
        if c.is_null() {
            return;
        }
        unsafe {
            if (*c).enqueued {
                return;
            }
            (*c).enqueued = true;
        }
        crate::LOG!(c, "backward enqueue");
        self.backward.push(c);
    }

    /// Dequeue the next clause for backward reasoning ('dequeue' in
    /// 'backward.cpp').
    pub fn dequeue(&mut self) -> *mut Clause {
        if self.backward.is_empty() {
            return std::ptr::null_mut();
        }
        let res = self.backward.remove(0);
        assert!(!res.is_null());
        unsafe {
            assert!((*res).enqueued);
            (*res).enqueued = false;
        }
        crate::LOG!(res, "backward dequeue");
        res
    }
}

impl Drop for Eliminator {
    fn drop(&mut self) {
        while !self.backward.is_empty() {
            self.dequeue();
        }
    }
}

impl Internal {
    pub fn compute_elim_score(&mut self, _lit: u32) -> f64 {
        unimplemented!()
    }

    pub fn ineliminating(&mut self) -> bool {
        unimplemented!()
    }

    pub fn elim_update_added_clause(&mut self, _eliminator: &mut Eliminator, _c: *mut Clause) {
        unimplemented!()
    }

    pub fn elim_update_removed_lit(&mut self, _eliminator: &mut Eliminator, _lit: i32) {
        unimplemented!()
    }

    pub fn elim_update_removed_clause(
        &mut self,
        _eliminator: &mut Eliminator,
        _c: *mut Clause,
        _except: i32,
    ) {
        unimplemented!()
    }

    pub fn elim_propagate(&mut self, _eliminator: &mut Eliminator, _root: i32) {
        unimplemented!()
    }

    pub fn elim_on_the_fly_self_subsumption(
        &mut self,
        _eliminator: &mut Eliminator,
        _c: *mut Clause,
        _pivot: i32,
    ) {
        unimplemented!()
    }

    pub fn resolve_clauses(
        &mut self,
        _eliminator: &mut Eliminator,
        _c: *mut Clause,
        _pivot: i32,
        _d: *mut Clause,
        _propagate_eagerly: bool,
    ) -> bool {
        unimplemented!()
    }

    pub fn elim_resolvents_are_bounded(
        &mut self,
        _eliminator: &mut Eliminator,
        _pivot: i32,
    ) -> bool {
        unimplemented!()
    }

    pub fn elim_add_resolvents(&mut self, _eliminator: &mut Eliminator, _pivot: i32) {
        unimplemented!()
    }

    pub fn mark_eliminated_clauses_as_garbage(
        &mut self,
        _eliminator: &mut Eliminator,
        _pivot: i32,
        _deleted_binary_clause: &mut bool,
    ) {
        unimplemented!()
    }

    pub fn try_to_eliminate_variable(
        &mut self,
        _eliminator: &mut Eliminator,
        _pivot: i32,
        _deleted_binary_clause: &mut bool,
    ) {
        unimplemented!()
    }

    pub fn elim_round(
        &mut self,
        _completed: &mut bool,
        _deleted_binary_clause: &mut bool,
    ) -> i32 {
        unimplemented!()
    }

    pub fn increase_elimination_bound(&mut self) {
        unimplemented!()
    }

    pub fn init_citten(&mut self) {
        unimplemented!()
    }

    pub fn reset_citten(&mut self) {
        unimplemented!()
    }

    pub fn elim(&mut self, _update_limits: bool) {
        unimplemented!()
    }
}