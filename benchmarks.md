# Benchmarks: Rust port vs upstream C++

The Rust port is validated against upstream CaDiCaL 3.1.0 as an
oracle — same DIMACS files must produce the same verdicts (10 SAT /
20 UNSAT). This page tracks how *fast* it is relative to the C++,
before and after the performance hill-climbing passes described in
the [porting insights](/insights).

## Methodology

- Both binaries are release builds (`cargo build --release` vs
  upstream `./configure && make`, `-O3 -DNDEBUG`), version 3.1.0 on
  both sides, invoked with `-q` and otherwise default options.
- Machine: AMD EPYC-Rome (KVM guest, 32 cores). Runs are strictly
  sequential (one instance at a time), alternating binary order per
  attempt; the minimum time is kept (3 attempts when the first
  attempt solves in < 2 s on both, otherwise 1). Timeout is 60 s
  for the baseline run below.
- Instances for the baseline: all 85 files in `test/cnf/` plus
  pigeonhole PHP(n+1, n) for n = 4..14.
- Raw data is committed in the repository (see “Data” below) and
  the plots are generated with `bench/plot_results.py`
  (stdlib-only SVG).

## Before optimization (baseline)

Measured at commit `3d450798`, before the hill-climbing batches
(heap comparator fix, accessor inlining, GC steal-on-copy, clone
elimination, radix optimization).

**Verdicts agree on every instance**: 91/96 solved by both, exit
codes identical (57 SAT, 34 UNSAT), 0 mismatches. The 5 remaining
pigeonholes (n ≥ 10) timed out on *both* binaries at 60 s.

The headline ratio needs care: most `test/cnf` files solve in
~4–8 ms, where a ~4 ms process-startup/timer floor quantizes both
timers and makes the overall geomean meaningless (0.926). On
instances where C++ needs ≥ 0.1 s (n = 5), the Rust port was
**2.02× slower** (geomean; median 2.23×, range 1.00–3.34×), and
totals on solved runs were 23.9 s (Rust) vs 8.8 s (C++).

![Baseline scatter plot: Rust time vs C++ time per instance](/benchmarks/baseline-scatter.svg)

Points above the diagonal are instances where Rust is slower.
Triangles on the top/right edges are timeouts (PHP n ≥ 10, both
binaries). The cluster along the bottom-left is the startup-noise
floor on trivial instances.

### Slowest instances (baseline)

| Instance | Rust | C++ | Ratio |
|---|---:|---:|---:|
| php10_9.cnf | 15.597 s | 4.673 s | 3.34× |
| php9_8.cnf | 1.116 s | 0.465 s | 2.40× |
| prime4294967297.cnf | 6.075 s | 2.719 s | 2.23× |
| prime65537.cnf | 0.214 s | 0.114 s | 1.88× |
| php8_7.cnf | 0.114 s | 0.064 s | 1.78× |

### Per-family summary (baseline)

| Family | Instances | Solved both | Geomean | Median | Max slowdown | Total Rust | Total C++ |
|---|---:|---:|---:|---:|---:|---:|---:|
| test/cnf | 85 | 85 | 0.900 | 1.000 | 2.234× | 7.019 s | 3.591 s |
| pigeonhole | 11 | 6 | 1.387 | 1.391 | 3.338× | 16.855 s | 5.234 s |

## After optimization

_A re-benchmark over the slow subset plus generated suites
(phase-transition random 3-SAT, graph coloring, Tseitin grids,
adders) is in progress; results will be added here as an
“after” section with the same methodology, followed by updated
plots. Spot checks during the optimization already show e.g.
php9_8 improving from 1.116 s to 0.548 s and prime65537 from
0.214 s to 0.117 s, with verdicts unchanged._

## Data

- Baseline raw timings: `bench/results-baseline-testcnf-php.csv`
  in the repository (96 rows; per-attempt data was discarded
  after summarisation).
- Plot/summary generator: `bench/plot_results.py`
  (`python3 bench/plot_results.py <results.csv>`), methodology
  notes in `bench/README.md`.
