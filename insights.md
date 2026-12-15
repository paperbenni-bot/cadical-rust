# Porting insights

Notes from rewriting ~100k lines of C++ SAT solver in Rust. The
bugs were all ours; upstream's code was right throughout (each
finding below was confirmed against the C++ binary).

## Differential testing earns its keep

Three bugs survived a fully green unit-test suite and were caught by
upstream artefacts, not by our own tests:

1. **Watch-list truncation.** Our `propagate` had moved
   `ws.truncate(j)` outside the `if j != i` guard that legacy has.
   On a conflict break with `j == i < eow`, the remaining watches
   were deleted. Propagation then missed units, and the *lucky
   phases* could declare SAT with a falsified clause. Found by
   replaying mobical's regression traces (reg0048) — a 10-clause
   shrunk repro now lives in `solver.rs` as a regression test. The
   same pattern was replicated in five sibling propagators.
2. **Extension-stack pushes were TODO no-ops.** Elimination,
   blocked-clause elimination, decomposition and sweeping must push
   weakened clauses onto the extension stack so eliminated
   variables can later be reconstructed in models. We had left
   guarded TODOs there, and `Solver::new` never even allocated the
   external state — so models for simplified formulas were simply
   wrong. Found by mobical model checking (reg0052/0056/0058/0060).
3. **Arena drop crash.** After the copying GC runs, clause pointers
   in `solver.clauses` point into arena memory. `Solver::drop`
   `Box::from_raw`'d every one of them: correct verdict printed,
   then `free(): invalid pointer` and exit 134/139 instead of 20.
   Found by running the binary over `test/cnf` against the C++
   binary — 4 of 85 files crashed.

Moral: a solver that *mostly* works is indistinguishable from a
correct one until you check models, replays and return codes
end-to-end.

## Proofs are plumbing, not algorithms

The LRAT chain infrastructure existed from early on, yet generated
LRAT proofs were initially useless for non-trivial UNSAT: several
modules learned units/empty clauses without streaming them to
`Proof`, and clause-id allocation disagreed with the ids chains
referenced. The fix was adding the missing calls at exactly the
upstream sites (~30 places) plus id-allocation alignment — then
validating with an independent Python RUP/RAT checker. That checker
also caught a genuine encoder bug the text validation had missed:
LIDRUP binary ids must be *signed* varints; we emitted unsigned ids
at nine call sites. Binary proofs are otherwise byte-identical to
upstream's on small instances.

## Upstream moved mid-port (3.0.1 → 3.1.0)

Halfway through, we synced the reference from 3.0.1 to post-3.1.0
master. The delta was large: `kitten` renamed to `citten` (with the
prime-implicant API deleted), `external_propagate.cpp` renamed,
`walk_full_occs.cpp` deleted in favour of a new `ddfw` local search,
342 statistics counters flattened/renamed, a new `DECLARED` variable
status with deferred activation (`imports`), and 31 new options.
Porting against a moving target meant re-auditing every finished
module against the diff — the core search needed only small fixes,
but the stats restructure touched ~44 files mechanically.

## Congruence: simulation instead of surgery

Upstream congruence closure rewrites gate clauses in place and
builds LRAT chains from the surgery. Our port evaluates gates
semantically and *derives* its proof chains by regular-resolution
simulation over the gates' defining clauses, re-verifying each
chain before materialising it. It produces valid proofs in the same
format, learns the same units/equivalences on tested formulas, and
skips (never fakes) merges it cannot derive within its bounds. The
trade-off is mechanism, not soundness.

## Making C++ tests link against Rust

Upstream's API tests are C++ programs using `CaDiCaL::Solver`
directly. To run them against the Rust library we export the
Itanium-mangled ABI symbols from Rust (`#[export_name]`), storing
the ccadical handle inside the C++ object's own `internal` field
slot. 138 exports later, `test/api` passes 18/18 — the C++ test
suite cannot tell it is talking to Rust. The same trick would not
survive trickier ABI (virtuals, exceptions), but for a plain
handle-shaped class it is surprisingly effective.

## Forking in a test harness

Mobical forks a child per trace execution to enforce time/memory
limits — safe in the single-threaded upstream binary, flaky inside
Rust's multithreaded test harness: a forked child inherits locked
mutexes from sibling test threads and deadlocks. The fix is boring
and effective: run the suite with `--test-threads=1`. A related
gem: upstream's `Signal::reset_alarm` deliberately does *not*
cancel the alarm timer (it reinstalls the handler); our first port
reset to `SIG_DFL`, so a leftover `-t` alarm killed the whole test
process five seconds later.

## Differential testing the sub-solver

Citten is small enough to port exhaustively, and we did: same LCG,
same "no RNG advance when the range is a singleton" quirk, same
tick formula. 3,200+ randomized instances produce byte-identical
results to the C original — including core clause ids and LRAT
antecedent chains. The one divergence: the C code segfaults on
`shrink_to_clausal_core` after an assumption-UNSAT; the Rust port
handles it gracefully.
