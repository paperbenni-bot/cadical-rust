// Stub port of legacy/src/ccadical.cpp (C API wrapper)
//
// NOTE (external-interface task): the 'Wrapper' of 'ccadical.cpp'
// forwards 'ccadical_set_terminate'/'ccadical_set_learn'/
// 'ccadical_set_learn2'/'ccadical_set_fixed_listener' to
// 'Solver::connect_terminator'/'connect_learner'/
// 'connect_fixed_listener' (or the disconnect methods for a null
// callback).  Those 'Solver' methods now exist in 'solver.rs', and
// the equivalent wiring is implemented for the IPASIR-2 layer in
// 'ipasir2.rs' ('ipasir2_set_terminate'/'ipasir2_set_export'/
// 'ipasir2_set_fixed').  The full 'ccadical_*' C API itself is not
// ported here (this file remains a stub): implementing it would be
// a separate task beyond the connect-method alignment.
