// Ported from legacy/src/contract.cpp and legacy/src/contract.hpp

#![forbid(unsafe_code)]

pub fn require_solver_pointer_to_be_non_zero(
    _ptr: *const (),
    _function_name: *const i8,
    _file_name: *const i8,
) {
    // Stub: no-op in port.
}
