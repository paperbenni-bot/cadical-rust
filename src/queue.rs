// Ported from legacy/src/queue.hpp

#![forbid(unsafe_code)]

#[derive(Clone, Copy, Default)]
pub struct Link {
    pub prev: i32,
    pub next: i32,
}

pub type Links = Vec<Link>;

#[derive(Clone, Copy)]
pub struct Queue {
    pub first: i32,
    pub last: i32,
    pub unassigned: i32,
    pub bumped: i64,
}

impl Default for Queue {
    fn default() -> Self {
        Queue {
            first: 0,
            last: 0,
            unassigned: 0,
            bumped: 0,
        }
    }
}

impl Queue {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn dequeue(&mut self, links: &mut Links, idx: i32) {
        let prev = links[idx as usize].prev;
        let next = links[idx as usize].next;
        if prev != 0 {
            links[prev as usize].next = next;
        } else {
            self.first = next;
        }
        if next != 0 {
            links[next as usize].prev = prev;
        } else {
            self.last = prev;
        }
    }

    pub fn enqueue(&mut self, links: &mut Links, idx: i32) {
        let last = self.last;
        if last != 0 {
            links[last as usize].next = idx;
        } else {
            self.first = idx;
        }
        links[idx as usize].prev = last;
        self.last = idx;
        links[idx as usize].next = 0;
    }

    pub fn bury(&mut self, links: &mut Links, idx: i32) {
        let first = self.first;
        if first != 0 {
            links[first as usize].prev = idx;
        } else {
            self.last = idx;
        }
        links[idx as usize].next = first;
        self.first = idx;
        links[idx as usize].prev = 0;
    }
}

// Ported from legacy/src/queue.cpp ('shuffle_queue').
use crate::internal::Internal;
use crate::random::Random;

impl Internal {
    // Shuffle the VMTF queue.

    pub fn shuffle_queue(&mut self) {
        if self.opts.shuffle == 0 {
            return;
        }
        if self.opts.shufflequeue == 0 {
            return;
        }
        self.stats.scores_shuffled += 1;
        crate::LOG!("shuffling queue");
        let mut shuffle: Vec<i32> = Vec::new();
        if self.opts.shufflerandom != 0 {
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
            let mut idx = self.queue.last;
            while idx != 0 {
                shuffle.push(idx);
                idx = self.links[idx as usize].prev;
            }
        }
        self.queue.first = 0;
        self.queue.last = 0;
        for &idx in &shuffle {
            self.queue.enqueue(&mut self.links, idx);
        }
        let mut bumped = self.queue.bumped;
        let mut idx = self.queue.last;
        while idx != 0 {
            self.btab[idx as usize] = bumped;
            bumped -= 1;
            idx = self.links[idx as usize].prev;
        }
        self.queue.unassigned = self.queue.last;
    }
}
