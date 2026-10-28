// Ported from legacy/src/shrink.cpp

use crate::internal::Internal;

impl Internal {
    pub fn reset_shrinkable(&mut self) {
        unimplemented!()
    }

    pub fn mark_shrinkable_as_removable(&mut self, _p0: i32, _p1: usize) {
        unimplemented!()
    }

    pub fn shrink_literal(&mut self, _p0: i32, _p1: i32, _p2: usize) -> i32 {
        unimplemented!()
    }

    pub fn shrunken_block_uip(&mut self, _p0: i32, _p1: i32, _p2: &mut *mut i32, _p3: &mut *mut i32, _p4: usize, _p5: i32) -> usize {
        unimplemented!()
    }

    pub fn shrunken_block_no_uip(&mut self, _p0: &*mut i32, _p1: &*mut i32, _p2: &mut usize, _p3: i32) {
        unimplemented!()
    }

    pub fn push_literals_of_block(&mut self, _p0: &*mut i32, _p1: &*mut i32, _p2: i32, _p3: usize) {
        unimplemented!()
    }

    pub fn shrink_next(&mut self, _p0: i32, _p1: &mut usize, _p2: &mut usize) -> usize {
        unimplemented!()
    }

    pub fn shrink_along_reason(&mut self, _p0: i32, _p1: i32, _p2: bool, _p3: &mut bool, _p4: usize) -> usize {
        unimplemented!()
    }

    pub fn shrink_block(&mut self, _p0: &mut *mut i32, _p1: &mut *mut i32, _p2: i32, _p3: &mut usize, _p4: &mut usize, _p5: i32, _p6: usize) -> usize {
        unimplemented!()
    }

    pub fn minimize_and_shrink_block(&mut self, _p0: &mut *mut i32, _p1: &mut usize, _p2: &mut usize, _p3: i32) -> *mut i32 {
        unimplemented!()
    }

    pub fn shrink_and_minimize_clause(&mut self) {
        unimplemented!()
    }

}
