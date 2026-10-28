// Ported from legacy/src/elimfast.cpp

use crate::clause::Clause;
use crate::elim::Eliminator;
use crate::internal::Internal;

impl Internal {
    pub fn flush_elimfast_occs(&mut self, _lit: i32) -> i64 {
        unimplemented!()
    }

    pub fn elimfast_resolvents_are_bounded(
        &mut self,
        _eliminator: &mut Eliminator,
        _pivot: i32,
    ) -> bool {
        unimplemented!()
    }

    pub fn elimfast_add_resolvents(&mut self, _eliminator: &mut Eliminator, _pivot: i32) {
        unimplemented!()
    }

    pub fn try_to_fasteliminate_variable(
        &mut self,
        _eliminator: &mut Eliminator,
        _pivot: i32,
        _deleted_binary_clause: &mut bool,
    ) {
        unimplemented!()
    }

    pub fn elimfast_round(
        &mut self,
        _completed: &mut bool,
        _deleted_binary_clause: &mut bool,
    ) -> i32 {
        unimplemented!()
    }

    pub fn elimfast(&mut self) {
        unimplemented!()
    }
}