// Ported from legacy/src/reap.hpp and legacy/src/reap.cpp

#[derive(Clone, Default)]
pub struct Reap {
    pub num_elements: usize,
}

impl Reap {
    pub fn new() -> Self {
        Reap::default()
    }

    pub fn init(&mut self) {
        unimplemented!()
    }

    pub fn release(&mut self) {
        unimplemented!()
    }

    pub fn empty(&self) -> bool {
        self.num_elements == 0
    }

    pub fn size(&self) -> usize {
        self.num_elements
    }

    pub fn push(&mut self, _e: u32) {
        unimplemented!()
    }

    pub fn clear(&mut self) {
        unimplemented!()
    }

    pub fn pop(&mut self) -> u32 {
        unimplemented!()
    }
}