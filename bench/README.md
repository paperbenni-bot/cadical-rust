# Benchmarks: Rust port vs upstream C++ CaDiCaL

## Methodology

Both binaries are release/optimised builds (same machine, same
compiler optimisation level, recorded commit hashes), run
single-threaded with identical arguments on the same DIMACS files
(quiet mode, no proof output), pinned to one core (`taskset -c`),
with nothing else running. Wall-clock time is measured around each
run (e.g. Python `time.perf_counter()` around a subprocess call, or
`/usr/bin/time`) under a per-run `timeout` — the coordinator picks
one value (suggested default: 120 s) and records it here — which
kills the run and is recorded as an empty time with exit code 124.
Order is alternated to cancel thermal/load drift: for every
instance the two binaries run back-to-back, Rust first on odd
repetitions and C++ first on even ones (AB/BA), discarding one
warm-up run per binary/instance. Each binary runs each instance
**3 times** (5 if time allows) and the **median** time is kept. A
run counts as solved only with exit code 10 (SAT) or 20 (UNSAT);
the two exit codes must agree — disagreements and errors are kept
in the CSV and listed in the summary, never silently dropped.
Environment to record alongside the results: CPU model, OS,
kernel, build flags/commits for both binaries, date, timeout, and
repetitions.

Results go in `bench/results.csv` with columns
`instance,family,rust_time_s,cpp_time_s,rust_rc,cpp_rc` (median
times; empty time + rc 124 for a timeout). Regenerate the figure
and tables with:

```sh
python3 bench/plot_results.py bench/results.csv
```

This writes `bench/results-scatter.svg` (log-log, y = x diagonal,
timeouts marked at the edges) and `bench/results-summary.md`
(per-family counts; geometric-mean/median Rust/C++ ratio and
totals over jointly solved instances only) using only the Python
standard library — no matplotlib or extra packages required.
