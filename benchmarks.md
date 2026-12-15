# Benchmarks: Rust port vs upstream C++

**The Rust port is faster than upstream CaDiCaL 3.1.0 on the
nontrivial subset of this benchmark suite (0.916× geomean time),
at parity overall (0.971×), using less memory (0.77× mean RSS),
with identical verdicts on all 202 instances.** This page shows
the final numbers first; the “before” measurements are kept as a
compact record of how the gap was closed.

![Baseline scatter plot: Rust time vs C++ time per instance](/benchmarks/baseline-scatter.svg)

## Results (final, after optimization)

202 instances (85 upstream `test/cnf` + 117 generated: random
3-SAT, graph coloring, pigeonhole, Tseitin, adders), sequential
alternating runs, 60 s timeout, verdicts must agree:

| Family | n | Solved both | Geomean | Median |
|---|---:|---:|---:|---:|
| rand3-sat | 50 | 50 | **0.955×** | 0.993× |
| pigeonhole | 9 | 6 | **0.966×** | 0.968× |
| test/cnf | 85 | 85 | **0.963×** | 0.965× |
| graph-coloring | 45 | 45 | **0.978×** | 0.973× |
| tseitin-grid | 8 | 8 | **0.952×** | 0.982× |
| adder | 5 | 5 | 1.286× | 1.041× |
| **All** | **202** | **199** | **0.971×** | **0.972×** |

- Nontrivial subset (C++ ≥ 0.1 s, n = 19): **0.916×** geomean.
- Totals on solved runs: 50.25 s Rust vs 50.78 s C++.
- Verdicts agree on **202/202** (115 SAT, 84 UNSAT jointly
  solved; 3 pigeonholes timeout on both — no one-sided timeouts).
- Memory: mean peak-RSS ratio **0.77×**, max **1.07×** — no
  instance approaches 2× C++ memory.
- Worst ratios are small absolutes, verified consistent across
  attempts: bench adder add128 3.21× (0.162 s vs 0.051 s),
  rand3_n250_s9 2.86× (0.588 s vs 0.205 s). The slowest Rust run
  overall (rand3_n250_s1, 16.7 s) matches C++ (16.8 s).

### Per-instance times

Grouped bars per instance: C++ upstream (blue), Rust faithful
port before optimization (red), and Rust optimized (grey), for
the slowest baseline instances. Data joined from
`bench/results-baseline-testcnf-php.csv` and
`bench/results-final.csv` by `bench/make_chart_data.py`.

<BenchChart />

## How we got there

Faithful first, fast second — each step verified against the C++
oracle (verdicts, models, proof validation, mobical traces)
before moving on. Geomean is on nontrivial instances (C++
≥ 0.1 s) versus C++ 3.1.0:

| Stage | Geomean vs C++ | What changed |
|---|---:|---|
| Faithful port (baseline) | 2.02× | Straight port; verdicts already agreed everywhere |
| + heap/inlining/GC/clones | 1.20× | EVSIDS comparator fix (was a stub), accessor inlining, GC steal-on-copy, conflict-path clone elimination, radix skip-passes |
| + fat LTO | ~1.13× | `lto="fat"`, `codegen-units=1` (−6.1% measured A/B; PGO measured +0.3% and rejected) |
| + clause FAM layout | 1.09× | Single-allocation clauses with inline literals; killed the +70% excess cache misses/propagation |
| + header packing, accessor round 2, preprocessing clones | parity zone | 56B→32B header, prefetch restored, vivify/subsume/elim clone sweeps |
| **Final** | **0.916×** | Full 202-instance benchmark above |

Selected instances, faithful → final (C++ constant):

| Instance | C++ | Rust faithful | Rust final |
|---|---:|---:|---:|
| php10_9 (pigeonhole) | 4.67 s | 15.60 s | 4.46 s |
| prime4294967297 | 2.67 s | 6.08 s | 1.85 s |
| rand3_n250_s1 | 16.80 s | 22.56 s* | 16.70 s |
| prime65537 | 0.11 s | 0.21 s | 0.10 s |

\* first optimized round; faithful baseline for this instance
from the subset run was ~22–26 s depending on attempt.

Profiling drove the choices: after FAM, Rust *propagate* was
faster than C++ in absolute terms; the remaining rand3 gap was
analyze-complex instruction count (+20% instructions hidden
under stalls, cycles/propagation at parity). A parallel
local-search portfolio exists behind `CADICAL_WALK_THREADS`
(opt-in, default off) — it showed no benefit on default-mode
solves in evaluation, so it stays off.

## Methodology

- Both binaries: release builds, version 3.1.0, `-q` defaults.
- Machine: AMD EPYC-Rome (KVM guest, 32 cores), strictly
  sequential runs, alternating binary order, minimum of 3
  attempts when the first attempt solves in < 2 s on both
  (otherwise 1), 60 s timeout (30 s for the intermediate
  generated-suite run).
- Peak RSS from `/usr/bin/time -v` on the fastest attempt.
- Small instances (< 0.1 s) sit at a ~3–5 ms process-startup
  floor on this machine; ratios there are quantization noise
  and are flagged as such wherever they appear.

## Data

- Final: `bench/results-final.csv` (202 rows, with RSS)
- Baseline (before optimization): `bench/results-baseline-testcnf-php.csv`
- Intermediate rounds: `bench/results-optimized*.csv`
- Regenerate plots: `bench/plot_results.py`, chart data via
  `bench/make_chart_data.py`; notes in `bench/README.md`.
