// Ported from legacy/src/heap.hpp

#![forbid(unsafe_code)]

/// Less-than functor for heap elements ('C' template parameter of the
/// C++ 'heap' class in legacy/src/heap.hpp).  Mirroring the C++ design,
/// the comparator is a value stored inside the heap, so a functor that
/// needs solver state (like 'score_smaller' or 'elim_more') can capture
/// a pointer to 'Internal' instead of being restricted to a plain
/// function pointer.

pub trait Less {
    /// ('operator()' in C++): true iff 'a' is considered smaller than
    /// 'b', i.e. 'b' percolates above 'a' in the heap.
    fn less(&self, a: u32, b: u32) -> bool;
}

impl Less for fn(u32, u32) -> bool {
    #[inline]
    fn less(&self, a: u32, b: u32) -> bool {
        (*self)(a, b)
    }
}

impl Less for Box<dyn Fn(u32, u32) -> bool> {
    #[inline]
    fn less(&self, a: u32, b: u32) -> bool {
        (**self)(a, b)
    }
}

pub const INVALID_HEAP_POSITION: u32 = u32::MAX;

pub struct Heap<F>
where
    F: Less,
{
    array: Vec<u32>,
    pos: Vec<u32>,
    less: F,
}

impl<F> Heap<F>
where
    F: Less,
{
    pub fn new(less: F) -> Self {
        Heap {
            array: Vec::new(),
            pos: Vec::new(),
            less,
        }
    }

    /// Mutable access to the comparator.  Used by 'Internal''s
    /// 'DerefMut' implementation (internal.rs) to rebind the embedded
    /// 'ScoreSmaller' of the score heap to its owning 'Internal' from a
    /// '&mut self' context (see score.rs).
    #[inline]
    pub(crate) fn less_mut(&mut self) -> &mut F {
        &mut self.less
    }

    #[inline]
    pub fn size(&self) -> usize {
        self.array.len()
    }

    #[inline]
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

    #[inline]
    fn index(&self, e: u32) -> u32 {
        let ei = e as usize;
        if ei >= self.pos.len() {
            INVALID_HEAP_POSITION
        } else {
            self.pos[ei]
        }
    }

    #[inline]
    pub fn contains(&self, e: u32) -> bool {
        self.index(e) != INVALID_HEAP_POSITION
    }

    // Bubble the element at position 'i' up as far as necessary and
    // return its new position.  Index-based (the C++ 'up' recomputed
    // 'index (e)' at every level through 'has_parent'/'parent'/
    // 'exchange'): the element identity is held in a local and only
    // the two swapped 'pos' slots are patched per level.
    fn up(&mut self, mut i: usize) -> usize {
        let e = self.array[i];
        while i > 0 {
            let p = (i - 1) / 2;
            let parent = self.array[p];
            if !self.less.less(parent, e) {
                break;
            }
            self.array[i] = parent;
            self.array[p] = e;
            self.pos[parent as usize] = i as u32;
            self.pos[e as usize] = p as u32;
            i = p;
        }
        i
    }

    // Bubble the element at position 'i' down as far as necessary.
    // Index-based like 'up' above: 'pos' is only read once by the
    // caller and patched for the two swapped slots per level.
    fn down(&mut self, mut i: usize) {
        let e = self.array[i];
        let n = self.array.len();
        loop {
            let left = 2 * i + 1;
            if left >= n {
                break;
            }
            let mut c = left;
            let right = left + 1;
            if right < n && self.less.less(self.array[left], self.array[right]) {
                c = right;
            }
            let child = self.array[c];
            if !self.less.less(e, child) {
                break;
            }
            self.array[i] = child;
            self.array[c] = e;
            self.pos[child as usize] = i as u32;
            self.pos[e as usize] = c as u32;
            i = c;
        }
    }

    pub fn push_back(&mut self, e: u32) {
        debug_assert!(!self.contains(e));
        let i = self.array.len();
        debug_assert!(i < INVALID_HEAP_POSITION as usize);
        self.array.push(e);
        *self.index_mut(e) = i as u32;
        let i = self.up(i);
        self.down(i);
    }

    #[inline]
    pub fn front(&self) -> u32 {
        debug_assert!(!self.empty());
        self.array[0]
    }

    pub fn pop_front(&mut self) -> u32 {
        debug_assert!(!self.empty());
        let res = self.array[0];
        let last = self.array.pop().unwrap();
        self.pos[res as usize] = INVALID_HEAP_POSITION;
        if !self.array.is_empty() {
            // Move the former last element to the root.
            self.array[0] = last;
            self.pos[last as usize] = 0;
            self.down(0);
        }
        res
    }

    pub fn update(&mut self, e: u32) {
        debug_assert!(self.contains(e));
        let i = self.index(e) as usize;
        let i = self.up(i);
        self.down(i);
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

#[cfg(test)]
mod tests {
    use super::*;

    // A plain function-pointer comparator: the larger value wins (the
    // heap invariant is '!less(parent, child)', so 'front'/'pop_front'
    // yield the maximum).
    fn larger_first(a: u32, b: u32) -> bool {
        a < b
    }

    #[test]
    fn heap_pops_in_descending_order() {
        let mut heap = Heap::new(larger_first as fn(u32, u32) -> bool);
        for e in [3u32, 1, 4, 1, 5, 9, 2, 6] {
            if !heap.contains(e) {
                heap.push_back(e);
            }
        }
        assert_eq!(heap.front(), 9);
        let mut popped = Vec::new();
        while !heap.empty() {
            popped.push(heap.pop_front());
        }
        assert_eq!(popped, vec![9, 6, 5, 4, 3, 2, 1]);
    }

    #[test]
    fn heap_update_reorders() {
        // Boxed comparator over mutable scores, as used by the elim /
        // block / factor schedules: raising a score plus 'update'
        // percolates the element to the front.
        use std::cell::Cell;
        use std::rc::Rc;
        let scores = Rc::new([Cell::new(0i32), Cell::new(1), Cell::new(2)]);
        let less_scores = Rc::clone(&scores);
        let mut heap: Heap<Box<dyn Fn(u32, u32) -> bool>> = Heap::new(Box::new(
            move |a: u32, b: u32| less_scores[a as usize].get() < less_scores[b as usize].get(),
        ));
        heap.push_back(1);
        heap.push_back(2);
        assert_eq!(heap.front(), 2);
        scores[1].set(10);
        heap.update(1);
        assert_eq!(heap.pop_front(), 1);
        assert_eq!(heap.pop_front(), 2);
        assert!(heap.empty());
    }
}
