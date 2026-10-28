// Ported from legacy/src/heap.hpp

pub const INVALID_HEAP_POSITION: u32 = u32::MAX;

pub struct Heap<F>
where
    F: Fn(u32, u32) -> bool,
{
    array: Vec<u32>,
    pos: Vec<u32>,
    less: F,
}

impl<F> Heap<F>
where
    F: Fn(u32, u32) -> bool,
{
    pub fn new(less: F) -> Self {
        Heap {
            array: Vec::new(),
            pos: Vec::new(),
            less,
        }
    }

    pub fn size(&self) -> usize {
        self.array.len()
    }

    pub fn empty(&self) -> bool {
        self.array.is_empty()
    }

    fn index_mut(&mut self, e: u32) -> &mut u32 {
        let ei = e as usize;
        if ei >= self.pos.len() {
            self.pos.resize(ei + 1, INVALID_HEAP_POSITION);
        }
        &mut self.pos[ei]
    }

    fn index(&self, e: u32) -> u32 {
        let ei = e as usize;
        if ei >= self.pos.len() {
            INVALID_HEAP_POSITION
        } else {
            self.pos[ei]
        }
    }

    pub fn contains(&self, e: u32) -> bool {
        self.index(e) != INVALID_HEAP_POSITION
    }

    fn has_parent(&mut self, e: u32) -> bool {
        *self.index_mut(e) > 0
    }

    fn has_left(&self, e: u32) -> bool {
        let i = self.index(e) as usize;
        2 * i + 1 < self.array.len()
    }

    fn has_right(&self, e: u32) -> bool {
        let i = self.index(e) as usize;
        2 * i + 2 < self.array.len()
    }

    fn parent(&self, e: u32) -> u32 {
        let i = self.index(e) as usize;
        self.array[(i - 1) / 2]
    }

    fn left(&self, e: u32) -> u32 {
        let i = self.index(e) as usize;
        self.array[2 * i + 1]
    }

    fn right(&self, e: u32) -> u32 {
        let i = self.index(e) as usize;
        self.array[2 * i + 2]
    }

    fn exchange(&mut self, a: u32, b: u32) {
        let ia = self.index(a) as usize;
        let ib = self.index(b) as usize;
        self.array.swap(ia, ib);
        // update pos
        let tmp = self.pos[a as usize];
        self.pos[a as usize] = self.pos[b as usize];
        self.pos[b as usize] = tmp;
    }

    fn up(&mut self, e: u32) {
        loop {
            if !self.has_parent(e) {
                break;
            }
            let p = self.parent(e);
            if (self.less)(p, e) {
                self.exchange(p, e);
            } else {
                break;
            }
        }
    }

    fn down(&mut self, e: u32) {
        loop {
            if !self.has_left(e) {
                break;
            }
            let mut c = self.left(e);
            if self.has_right(e) {
                let r = self.right(e);
                if (self.less)(c, r) {
                    c = r;
                }
            }
            if !(self.less)(e, c) {
                break;
            }
            self.exchange(e, c);
        }
    }

    pub fn push_back(&mut self, e: u32) {
        debug_assert!(!self.contains(e));
        let i = self.array.len();
        debug_assert!(i < INVALID_HEAP_POSITION as usize);
        self.array.push(e);
        *self.index_mut(e) = i as u32;
        self.up(e);
        self.down(e);
    }

    pub fn front(&self) -> u32 {
        debug_assert!(!self.empty());
        self.array[0]
    }

    pub fn pop_front(&mut self) -> u32 {
        debug_assert!(!self.empty());
        let res = self.array[0];
        let last = *self.array.last().unwrap();
        if self.size() > 1 {
            // exchange res and last
            let ires = self.index(res) as usize;
            let ilast = self.index(last) as usize;
            self.array.swap(ires, ilast);
            let tmp = self.pos[res as usize];
            self.pos[res as usize] = self.pos[last as usize];
            self.pos[last as usize] = tmp;
        }
        self.pos[res as usize] = INVALID_HEAP_POSITION;
        self.array.pop();
        if self.size() > 1 {
            self.down(last);
        }
        res
    }

    pub fn update(&mut self, e: u32) {
        debug_assert!(self.contains(e));
        self.up(e);
        self.down(e);
    }

    pub fn clear(&mut self) {
        self.array.clear();
        self.pos.clear();
    }

    pub fn erase(&mut self) {
        self.array.clear();
        self.pos.clear();
    }

    pub fn shrink(&mut self) {
        self.array.shrink_to_fit();
        self.pos.shrink_to_fit();
    }

    pub fn as_slice(&self) -> &[u32] {
        &self.array
    }
}
