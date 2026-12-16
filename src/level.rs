// Ported from legacy/src/level.hpp

#![forbid(unsafe_code)]

#[derive(Clone, Copy)]
pub struct LevelSeen {
    pub count: i32,
    pub trail: i32,
}

impl Default for LevelSeen {
    fn default() -> Self {
        LevelSeen {
            count: 0,
            trail: i32::MAX,
        }
    }
}

#[derive(Clone, Copy)]
pub struct Level {
    pub decision: i32,
    pub trail: i32,
    pub seen: LevelSeen,
}

impl Default for Level {
    fn default() -> Self {
        Level {
            decision: 0,
            trail: 0,
            seen: LevelSeen::default(),
        }
    }
}

impl Level {
    pub fn new(d: i32, t: i32) -> Self {
        let mut l = Level {
            decision: d,
            trail: t,
            seen: LevelSeen::default(),
        };
        l.reset();
        l
    }

    pub fn reset(&mut self) {
        self.seen.count = 0;
        self.seen.trail = i32::MAX;
    }
}
