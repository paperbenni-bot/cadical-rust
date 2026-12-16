#!/bin/sh
# Dynamic-verification helper for the Rust CaDiCaL port.
#
# Runs the unit-test suite (or the fuzz targets) under the dynamic
# checkers that actually work in this environment:
#
#   asan   AddressSanitizer + LeakSanitizer on the lib test suite
#   tsan   ThreadSanitizer on the opt-in parallel walk portfolio
#   miri   Miri (undefined-behaviour interpreter) on a pure-logic subset
#   fuzz   ASan+libFuzzer on the two fuzz targets
#   ubsan  not supported by rustc (prints an explanation, exits 2)
#
# Usage:
#   scripts/sanitize.sh asan  [cargo-test-filter...]
#   scripts/sanitize.sh tsan  [test-filter]        (default: walk_parallel)
#   scripts/sanitize.sh miri  [test-filter]        (default: radix)
#   scripts/sanitize.sh fuzz  [seconds]            (default: 60 per target)
#   scripts/sanitize.sh ubsan
#
# All build artifacts, fuzz corpora and artifacts live under $SAN_ROOT
# (default /tmp/opencode/san); nothing is written into the repository.
#
# Environment knobs:
#   SAN_ROOT          output/target root          (default /tmp/opencode/san)
#   SAN_TARGET        rustc target triple         (default x86_64-unknown-linux-gnu)
#   SAN_DETECT_LEAKS  1/0 for ASan leak checking  (default 1)
#   SAN_SKIP_KNOWN    1/0 skip the tests that trip known ASan artifacts
#                                                (default 1)
#
# Known ASan artifacts (not solver bugs):
#  * subsume::tests::* - the test helper `new_internal` (src/subsume.rs)
#    stores the unshifted allocation base in `Internal::vals`, while
#    `Internal::val` expects the `base + vsize` shifted pointer used by
#    `resize_var_tables`; val(-lit) therefore reads before the
#    allocation (ASan: heap-buffer-overflow). Test-only, src/** unfixed
#    here by request.
#  * test_fork_space_limit_reports_memout needs
#    ASAN_OPTIONS=allocator_may_return_null=1 (set below), because the
#    test deliberately exhausts RLIMIT_AS and expects malloc to fail.
#  * LeakSanitizer at exit reports only test-scaffolding leaks: each
#    test-helper `Internal` allocates `vals`/`ExtendState`/clauses
#    directly and never frees them (production `Solver::drop` does free
#    them). Use SAN_DETECT_LEAKS=0 for a clean exit status.
set -eu

ROOT=$(cd "$(dirname "$0")/.." && pwd)
cd "$ROOT"

MODE=${1:-}
[ $# -gt 0 ] && shift

SAN_ROOT=${SAN_ROOT:-/tmp/opencode/san}
TARGET=${SAN_TARGET:-x86_64-unknown-linux-gnu}
mkdir -p "$SAN_ROOT"

# llvm-symbolizer is needed for readable ASan/TSan reports; Ubuntu ships
# it under a versioned name.
SYMBOLIZER=$(command -v llvm-symbolizer || command -v llvm-symbolizer-18 || true)

case "$MODE" in
  asan)
    SKIPS=""
    if [ "${SAN_SKIP_KNOWN:-1}" = 1 ]; then
      SKIPS="--skip subsume::tests::"
    fi
    CARGO_TARGET_DIR="$SAN_ROOT/target-asan" \
    RUSTFLAGS="-Zsanitizer=address" \
    RUSTC_BOOTSTRAP=1 \
    ASAN_OPTIONS="detect_leaks=${SAN_DETECT_LEAKS:-1}:allocator_may_return_null=1" \
    ASAN_SYMBOLIZER_PATH="${SYMBOLIZER:-}" \
      cargo test --lib --target "$TARGET" "$@" -- --test-threads=1 $SKIPS
    ;;
  tsan)
    # Prebuilt std is not TSan-instrumented, so rustc refuses the ABI
    # mix; allow it explicitly. The only race TSan reports in practice
    # is inside std's test-harness mpmc channel (false positive).
    FILTER=${1:-walk_parallel}
    CARGO_TARGET_DIR="$SAN_ROOT/target-tsan" \
    RUSTFLAGS="-Zsanitizer=thread -Cunsafe-allow-abi-mismatch=sanitizer" \
    RUSTC_BOOTSTRAP=1 \
    TSAN_OPTIONS="halt_on_error=0" \
      cargo test --lib --target "$TARGET" "$FILTER" -- --test-threads=1
    ;;
  miri)
    # Needs: rustup toolchain install nightly --component miri --component rust-src
    if ! cargo +nightly miri --version >/dev/null 2>&1; then
      echo "miri not available; install with:" >&2
      echo "  rustup toolchain install nightly --component miri --component rust-src" >&2
      exit 2
    fi
    # Miri rejects getrusage(), so tests touching solver statistics
    # cannot run; pure-logic modules (e.g. radix) do.
    FILTER=${1:-radix}
    CARGO_TARGET_DIR="$SAN_ROOT/target-miri" \
    MIRIFLAGS="-Zmiri-disable-isolation" \
      cargo +nightly miri test --lib "$FILTER"
    ;;
  fuzz)
    SECS=${1:-60}
    RUSTC_BOOTSTRAP=1 CARGO_TARGET_DIR="$SAN_ROOT/target-fuzz" cargo fuzz build
    BIN="$SAN_ROOT/target-fuzz/$TARGET/release"
    mkdir -p "$SAN_ROOT/fuzz-artifacts"
    for t in fuzz_parse_solve fuzz_api_sequence; do
      corpus="$SAN_ROOT/corpus-$t"
      mkdir -p "$corpus"
      cp -rn "fuzz/corpus/$t/." "$corpus/" 2>/dev/null || true
      echo "== $t (${SECS}s) =="
      LSAN_OPTIONS=detect_leaks=0 ASAN_OPTIONS=abort_on_error=0 \
        "$BIN/$t" -max_total_time="$SECS" -print_final_stats=1 \
        -artifact_prefix="$SAN_ROOT/fuzz-artifacts/" "$corpus"
    done
    ;;
  ubsan)
    # rustc has no UndefinedBehaviorSanitizer: -Zsanitizer accepts
    # address, cfi, dataflow, hwaddress, kcfi, kernel-address,
    # kernel-hwaddress, leak, memory, memtag, safestack,
    # shadow-call-stack, thread, realtime - but not `undefined`.
    echo "UBSan is not supported by rustc (there is no -Zsanitizer=undefined)." >&2
    echo "Use 'miri' for UB checking of the subset it can run, or 'asan'." >&2
    exit 2
    ;;
  *)
    sed -n '2,13p' "$0" >&2
    exit 2
    ;;
esac
