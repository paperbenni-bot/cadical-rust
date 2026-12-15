#!/bin/sh
# Run the Rust unit tests of the port.
#
# The crate now has a library target (src/lib.rs, with src/main.rs as a
# thin binary over it), so plain 'cargo test' runs the full suite
# (library and binary test harnesses) in place; no temporary
# main.rs-to-lib.rs conversion is needed.  The 'kitten' sub-solver is
# ported to Rust (src/kitten.rs), so no C/C++ compilation is needed.
#
# 'CADICAL_ROOT' is preserved/set to the repository root for the
# mobical tests, which locate regression traces under
# '$CADICAL_ROOT/test/trace/'.  Extra arguments are passed through to
# 'cargo test' (e.g. './scripts/test-rust.sh --lib <name-filter>').
set -e

ROOT=$(cd "$(dirname "$0")/.." && pwd)
cd "$ROOT"

# NOTE: '--test-threads=1' is required: mobical's fork-based execution
# tests fork() from the test process, which is only safe when no other
# test threads are running (a forked child inherits locked mutexes).
CADICAL_ROOT="${CADICAL_ROOT:-$ROOT}" cargo test "$@" -- --test-threads=1
