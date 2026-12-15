# Architecture

The port mirrors upstream's structure file by file (`legacy/src/*.cpp`
↔ `src/*.rs`), so the C++ can be read side by side with the Rust.
A few structural adaptations were needed to make the C++ design work
in Rust idiomatically:

## One `Internal`, not `Solver` + `External`

Upstream splits into `Solver` (public facade), `External` (API
 bookkeeping: external↔internal literal mapping, extension stacks,
assumptions) and `Internal` (the solver proper). In the port the
`External` layer is merged into `Internal` — its fields (`e2i`/`i2e`
maps, `extension`, `witness`, `tainted`, …) live there, and the
`External` methods are private `solver_*` helpers in `solver.rs`.
The public surface is unchanged: `Solver` in `src/solver.rs` plus the
C APIs.

## Pointers where the C++ has pointers

Clauses in CaDiCaL are long-lived objects referenced from watch
lists, occurrence lists and reason pointers simultaneously, and the
garbage collector *moves* them. Rust references can't express that
aliasing, so — as in the C++ — clauses are raw pointers
(`*mut Clause`) to boxed allocations, and the arena GC copies them
into arena memory in place, updating every reference. This `unsafe`
is concentrated in `clause.rs`, `collect.rs` and the propagation
loops; everything else is safe Rust.

A corollary: dropping a `Solver` must know whether a clause lives in
the arena or in a `Box`. Getting that wrong produces the classic
`free(): invalid pointer` — we know, we shipped it briefly and fixed
it with a regression test.

## The citten sub-solver

Sweeping and definition extraction delegate to *citten*, a small
CDCL solver embedded in CaDiCaL. It was the last piece of C in the
build; it is now ported to Rust (`src/kitten.rs`, keeping the `kitten_*`
function names that callers use) with bit-identical RNG, tick
accounting and core-extraction semantics — verified against the C
original on 3,200+ randomized instances with zero mismatches.

## Proof pipeline

Clause learning in `analyze.rs` builds an LRAT resolution chain;
every module that creates, strengthens or deletes a clause streams
the corresponding event into `Proof`, which dispatches to one of six
tracers (DRAT, LRAT, FRAT, LIDRUP, IDRUP, VeriPB; text or binary).
Congruence closure derives its units/equivalences by regular
resolution simulation over gate defining clauses, re-verifying every
chain before materialising it — if a derivation exceeds its bounds
the merge is skipped rather than learned without a proof, so proofs
stay sound by construction.

Online checking (`--check` + `--checkproof`) feeds the same event
stream into ported `Checker`/`LratChecker` implementations.

## Library targets

`cargo build` produces both the `cadical` binary and
`libcadical.a` (staticlib). The static library exports:

- the `ccadical_*` C API,
- the legacy ipasir (v1) C API,
- the `ipasir2_*` C API (with its state-machine/error-code contract),
- the **C++ `CaDiCaL::Solver` ABI** — mangled symbols exported from
  Rust (`src/cppabi.rs`) delegating to the C API. This is what lets
  upstream's C++ test suite link and pass against the Rust library.

Both apps are one binary: invoked as `mobical` it runs the mobical
tester, otherwise the cadical CLI.

## Module map (highlights)

| Area | Rust modules |
|---|---|
| Core search | `propagate`, `decide`, `analyze`, `backtrack`, `restart`, `reduce`, `rephase`, `internal` (+ `solve`) |
| Simplification | `elim`, `elimfast`, `vivify`, `subsume`, `probe`, `decompose`, `cover`, `instantiate`, `block`, `condition`, `factor`, `congruence`, `sweep`, `deduplicate`, `ternary`, `transred` |
| Local search | `walk`, `walk` (ddfw), `warmup`, `lucky` |
| Proofs | `proof`, `tracer`, `drattracer`, `lrattracer`, `frattracer`, `lidruptracer`, `idruptracer`, `veripbtracer`, `checker`, `lratchecker` |
| APIs | `solver`, `ccadical`, `ipasir`, `ipasir2`, `cppabi`, `external_propagate`, `extend` |
| Apps | `cadical` (CLI), `mobical` (tester) |
