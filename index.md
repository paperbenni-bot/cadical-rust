---
layout: home

hero:
  name: cadical-rust
  text: A complete Rust port of the CaDiCaL SAT solver
  tagline: Same solver, same CLI, same C APIs — rewritten in Rust, with zero C or C++ linked into the binary.
  actions:
    - theme: brand
      text: How it was ported
      link: /insights
    - theme: alt
      text: Build & usage
      link: /building
    - theme: alt
      text: GitHub repository
      link: https://github.com/paperbenni-bot/cadical-rust

features:
  - title: 100% Rust binary
    details: >-
      The solver, the CLI apps, and even the embedded citten sub-solver
      (sweeping / definition extraction) are Rust. `ldd` shows only
      libc/libm. The upstream C++ sources are kept in `legacy/src`
      purely as the porting reference.
  - title: Drop-in compatible
    details: >-
      Same DIMACS CLI, exit codes (10 SAT / 20 UNSAT), witness and
      INCCNF cube output — plus `libcadical.a` exporting the ccadical,
      legacy ipasir, ipasir2 C APIs and a C++ `CaDiCaL::Solver` ABI
      shim. Upstream's own test suites pass against the Rust build:
      `test/api` 18/18, `test/icnf` 6/6, `test/usage` 35/35.
  - title: Proofs you can check
    details: >-
      DRAT, LRAT, FRAT, LIDRUP, IDRUP and VeriPB proof tracing,
      validated with independent Python checkers (text and binary
      encodings) — including a pigeonhole proof with 10,278 LRAT
      lines. Online proof checking (`check`/`checkproof` options)
      is implemented too.
  - title: Verified, not just compiled
    details: >-
      331 Rust unit tests, mobical's 79 upstream regression traces
      replayed with model checking, a differential run against the
      C++ binary over `test/cnf`, and randomized brute-force checks.
      The testing process itself found (and fixed) three real bugs
      in the port — see the insights page.
---

## What this is

[CaDiCaL](https://github.com/arminbiere/cadical) is one of the
reference CDCL SAT solvers, by Armin Biere et al. This repository is a
complete rewrite in Rust, following the upstream post-3.1.0 sources
module by module: the CDCL core, all inprocessing techniques
(elimination, vivification, probing, tearing, sweeping, decomposition,
congruence closure, factoring, blocked clauses, subsumption, ternary
resolution, transitive reduction, local-search walks), the external
propagator interface, proof tracing and checking, and both command
line applications (`cadical` and the model-based tester `mobical`).

The original C++ is kept under `legacy/src` as the reference the port
was made from; it is no longer compiled.

## Why rewrite it?

Mostly to see whether an AI coding agent, given the C++ as a
specification, could reproduce a mature solver faithfully — and to
find out where the bodies are buried. The
[porting insights page](/insights) collects the interesting incidents:
bugs that only differential testing could catch, an upstream rename
wave in the middle of the port, and what it takes to make upstream's
own C++ test suite link against a Rust library.
