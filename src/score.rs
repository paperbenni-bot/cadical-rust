// Ported from legacy/src/score.hpp and score.cpp

use crate::heap::Heap;

pub struct ScoreSmaller {
    pub internal: usize,
}

pub type ScoreSchedule = Heap<fn(u32, u32) -> bool>;

// Ported from legacy/src/score.cpp ('shuffle_scores'; the 'score_smaller'
// functor used by 'reuse_trail' is ported as 'score_smaller_internal' in
// restart.rs).
use crate::internal::Internal;
use crate::random::Random;

impl Internal {
    // Shuffle the EVSIDS heap.

    pub fn shuffle_scores(&mut self) {
        if self.opts.shuffle == 0 {
            return;
        }
        if self.opts.shufflescores == 0 {
            return;
        }
        assert_eq!(self.level, 0);
        self.stats.scores_shuffled += 1;
        crate::LOG!("shuffling scores");
        let mut shuffle: Vec<i32> = Vec::new();
        if self.opts.shufflerandom != 0 {
            self.scores.erase();
            for idx in (1..=self.max_var).rev() {
                shuffle.push(idx);
            }
            let mut random = Random::from_seed(self.opts.seed as u64); // global seed
            random.add(self.stats.scores_shuffled as u64); // different every time
            for i in 0..=(self.max_var - 2) {
                let j = random.pick_int(i, self.max_var - 1);
                shuffle.swap(i as usize, j as usize);
            }
        } else {
            while !self.scores.empty() {
                let idx = self.scores.front() as i32;
                self.scores.pop_front();
                shuffle.push(idx);
            }
        }
        self.score_inc = 0.0;
        for &idx in &shuffle {
            self.set_score(idx, self.score_inc);
            self.score_inc += 1.0;
            self.scores.push_back(idx as u32);
        }
    }
}
