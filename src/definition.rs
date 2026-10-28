// Ported from legacy/src/definition.cpp and legacy/src/elim.hpp

use crate::internal::Internal;

pub struct Eliminator {
    // Stub: full fields omitted.
}

impl Eliminator {
    pub fn new(_internal: *mut Internal) -> Self {
        Eliminator {}
    }
}

impl Internal {
    pub fn find_definition(&mut self, _elim: &mut Eliminator, _pivot: i32) {
        unimplemented!()
    }
}
