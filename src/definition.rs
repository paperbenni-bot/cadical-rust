// Ported from legacy/src/definition.cpp and legacy/src/elim.hpp

use crate::elim::Eliminator;
use crate::internal::Internal;

impl Internal {
    // Find a definition for the given pivot with the 'kitten' sub-solver.
    //
    // The extraction of the definition itself requires the 'kitten'
    // sub-solver and is not ported yet.  The trivial early exits of the C++
    // version are implemented here, so that the (disabled by default)
    // 'elimdef' option does not abort the solver.
    pub fn find_definition(&mut self, _eliminator: &mut Eliminator, pivot: i32) {
        if self.opts.elimdef == 0 {
            return;
        }
        if self.unsat {
            return;
        }
        if self.val(pivot) != 0 {
            return;
        }
        if !_eliminator.gates.is_empty() {
            return;
        }
        // TODO: the 'kitten' based definition extraction is not ported yet.
        unimplemented!("the 'kitten' based definition extraction is not ported yet")
    }
}
