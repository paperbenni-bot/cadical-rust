# Building & usage

## Get the source

```sh
git clone https://github.com/paperbenni-bot/cadical-rust.git
cd cadical-rust
```

> The clone includes the upstream C++ sources under `legacy/src`
> (reference only — they are not compiled) and the full port
> history. The upstream project itself lives at
> [github.com/arminbiere/cadical](https://github.com/arminbiere/cadical).

## Build

```sh
cargo build --release
# produces target/release/cadical and target/release/libcadical.a
```

No C/C++ toolchain is needed: the build is pure Rust (the legacy
C++ in `legacy/src` is reference-only and is not compiled).

## Run

```sh
./target/release/cadical parent.cnf          # DIMACS, stdin also works
./target/release/cadical --help              # byte-identical to upstream -h
./target/release/cadical -q sat.cnf          # witness printed as v lines
```

Exit codes follow upstream: `10` SAT, `20` UNSAT, `0` unknown.
Invoke the same binary under the name `mobical` to get the
model-based tester:

```sh
ln -s cadical mobical
./mobical --help
```

## Proofs

```sh
./target/release/cadical instance.cnf proof.out        # DRAT (binary by default)
./target/release/cadical --lrat=1 --binary=0 instance.cnf proof.lrat
./target/release/cadical --veripb=2 instance.cnf proof.veripb
./target/release/cadical --check=true --checkproof=2 instance.cnf   # online checking
```

Supported tracers: DRAT, LRAT, FRAT (1/2), LIDRUP, IDRUP, VeriPB
(1–4), text or binary. All were validated with independent
checkers during development.

## Library use

`cargo build` also produces `libcadical.a` (staticlib) exporting:

- the `ccadical_*` C API (`legacy/src/ccadical.h`),
- the legacy `ipasir_*` C API (`legacy/src/ipasir.h`),
- the `ipasir2_*` C API (`legacy/src/ipasir2.h`),
- the C++ `CaDiCaL::Solver` ABI (`legacy/src/cadical.hpp`) via a
  shim in `src/cppabi.rs`, so C++ programs written against upstream
  CaDiCaL link and run against the Rust library.

```c
#include "ccadical.h"
void *s = ccadical_init();
ccadical_add(s, 1); ccadical_add(s, 2); ccadical_add(s, 0);
int res = ccadical_solve(s);   // 10 = SAT
```

## Tests

```sh
./scripts/test-rust.sh            # full Rust suite (331 tests, serial)
cargo test                        # equivalent, but see the fork note below
```

Note: `./scripts/test-rust.sh` runs with `--test-threads=1` —
mobical's fork-based tests are unsafe in a multithreaded test
process (a forked child inherits locked mutexes).

Upstream suites (`test/api`, `test/icnf`, `test/usage`,
`test/trace`) pass against the Rust binary/staticlib; see the
repository history for the exact scratch-build setup used to run
them.
