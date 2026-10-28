// Ported from legacy/src/phases.hpp and phases.cpp

#[derive(Clone, Default)]
pub struct Phases {
    pub best: Vec<i8>,
    pub forced: Vec<i8>,
    pub prev: Vec<i8>,
    pub saved: Vec<i8>,
    pub target: Vec<i8>,
}