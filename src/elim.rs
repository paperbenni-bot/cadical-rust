// Ported from legacy/src/elim.cpp and legacy/src/elim.hpp

use crate::clause::Clause;
use crate::internal::Internal;

/// The 'Eliminator' of 'elim.hpp' (shared by 'elim.cpp' and 'backward.cpp').
pub struct Eliminator {
    pub internal: *mut Internal,
    pub backward: Vec<*mut Clause>,
    pub gates: Vec<*mut Clause>,
    pub marked: Vec<i32>,
    pub definition_unit: i32,
    pub gatetype: i32,
}

impl Eliminator {
    pub fn new(internal: *mut Internal) -> Self {
        Eliminator {
            internal,
            backward: Vec::new(),
            gates: Vec::new(),
            marked: Vec::new(),
            definition_unit: 0,
            gatetype: 0,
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