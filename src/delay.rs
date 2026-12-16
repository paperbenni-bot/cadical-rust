// Ported from legacy/src/delay.hpp

#![forbid(unsafe_code)]

#[derive(Clone, Copy, Default)]
pub struct Delay {
    pub count: u32,
    pub current: u32,
}

impl Delay {
    pub fn delay(&mut self) -> bool {
        if self.count != 0 {
            self.count -= 1;
            true
        } else {
            false
        }
    }

    pub fn bump_delay(&mut self) {
        if self.current < u32::MAX {
            self.current += 1;
        }
        self.count = self.current;
    }

    pub fn reduce_delay(&mut self) {
        if self.current == 0 {
            return;
        }
        self.current /= 2;
        self.count = self.current;
    }
}