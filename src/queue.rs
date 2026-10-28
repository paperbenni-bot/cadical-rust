// Ported from legacy/src/queue.hpp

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
