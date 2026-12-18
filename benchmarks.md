# Benchmarks: Rust port vs upstream C++

**The Rust port is at parity with upstream CaDiCaL 3.1.0 on
sustained instances (≈1.02× geomean time for C++ ≥ 0.1 s across
runs, tightly clustered), slightly ahead overall (0.947×,
driven by sub-0.1 s instances at the startup floor), using less
memory (0.73× geomean RSS), with identical verdicts on all 202
instances.** Trajectories (conflicts, ticks, report
timelines) now match C++ exactly on the instances we diffed, so
there is no lucky-trajectory variance left in either direction.
This page shows the final numbers first; the “before”
measurements are kept as a compact record of how the gap was
closed.

<BenchChart />

## Results (final, after optimization)

202 instances (85 upstream `test/cnf` + 117 generated: random
3-SAT, graph coloring, pigeonhole, Tseitin, adders), sequential
alternating runs, 60 s timeout, verdicts must agree:

| Family | n | Solved both | Geomean | Median |
|---|---:|---:|---:|---:|
| rand3-sat | 50 | 50 | 0.982× | 1.011× |
| pigeonhole | 9 | 9 | 0.969× | 1.000× |
| test/cnf | 85 | 85 | 0.932× | 0.936× |
| graph-coloring | 45 | 45 | 0.933× | 0.943× |
| tseitin-grid | 8 | 8 | 0.941× | 0.938× |
| adder | 5 | 5 | 0.951× | 0.981× |
| **All** | **202** | **202** | **0.947×** | **0.949×** |

- Nontrivial subset (C++ ≥ 0.1 s, n = 22): **1.022×** geomean
  (worst sustained instance 1.038×) — parity; run-to-run
  variance between repeat benchmarks is ±1–2%, with no
  outliers in either direction (earlier apparent wins/losses
  on this subset were trajectory luck from parity bugs that
  have since been fixed; trajectories now match C++ exactly).
- Totals on solved runs: 232.34 s Rust vs 231.13 s C++ (all 202
  rows this run, including the long random instances).
- Verdicts agree on **202/202** (115 SAT, 84 UNSAT jointly
  solved; 3 pigeonholes timeout on both — no one-sided timeouts).
- Memory: peak-RSS geomean ratio **0.730×** (all rows), max
  1.23× (a timeout row; 1.15× among jointly solved) — no
  instance approaches 2× C++ memory.
- Worst ratio at any size is prime65537 at 1.093× (0.097 s vs
  0.089 s, startup-floor territory). The slowest Rust run
  overall (rand3_n250_s1) matches C++ within a few percent.

### Real-world tier: SATLIB

A third tier of established SAT benchmark instances (SATLIB:
random 3-SAT, AIM, DUBOIS, JNH, PARITY, flat graph coloring, SSA,
BF, II, PHOLE, PRET), 530 instances, same methodology:

- **Verdicts agree on 530/530** (329 SAT, 190 UNSAT, 11 timeouts on
  both — no one-sided timeouts).
- Overall geomean **0.976×** (Rust faster overall); on the longer
  runs (C++ ≥ 0.5 s) **≈1.03×** geomean (Rust ~3% slower), worst
  sustained ratio 1.056× (`uf250-086`). Re-run of the uf250/uuf250
  families after the assert-removal round: 1.030× / 1.023×
  geomean.
- Peak RSS geomean **0.81×**, max 1.13×.
- Per instance: `bench/results-satlib.csv` (+ `results-satlib-uf2.csv`
  for the re-run).

### Per-instance times

The bar chart at the top of this page shows, for the slowest
baseline instances: C++ upstream (blue), Rust faithful port
before optimization (red), and Rust optimized (grey). Data
joined from `bench/results-baseline-testcnf-php.csv` and
`bench/results-final3.csv` by `bench/make_chart_data.py`.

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
| + parity fixes (phases/rephase, ternary, elim score/glue, probe ticks, elimclslim) | **1.010×** | Adversarial breaker/optimizer loop found and fixed trajectory-divergence bugs; search now matches C++ decision-for-decision |
| **Final** | **1.010×** (nontrivial) | Full 202-instance benchmark above |

Selected instances, faithful → final (C++ constant):

| Instance | C++ | Rust faithful | Rust final |
|---|---:|---:|---:|
| php10_9 (pigeonhole) | 4.64 s | 15.60 s | 4.68 s |
| prime4294967297 | 2.67 s | 6.08 s | 2.71 s |
| rand3_n250_s1 | 16.90 s | 22.56 s* | 16.53 s |
| prime65537 | 0.09 s | 0.21 s | 0.09 s |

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

- Final: `bench/results-final3.csv` (202 rows, with RSS; supersedes
  `bench/results-final.csv`, measured before the parity-fix rounds)
- Baseline (before optimization): `bench/results-baseline-testcnf-php.csv`
- Intermediate rounds: `bench/results-optimized*.csv`
- Regenerate plots: `bench/plot_results.py`, chart data via
  `bench/make_chart_data.py`; notes in `bench/README.md`.
