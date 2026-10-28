// Ported from legacy/src/var.hpp

// Opaque clause pointer placeholder.
pub struct Clause;

#[derive(Clone, Copy, Default)]
pub struct Var {
    pub level: i32,
    pub trail: i32,
    pub reason: usize, // 0 means null
}
