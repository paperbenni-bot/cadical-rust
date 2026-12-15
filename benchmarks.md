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

### Per-instance times

Grouped bars per instance: C++ upstream (blue), Rust faithful port
before optimization (red), and Rust optimized (grey), for the
slowest baseline instances. Data: `bench/results-baseline-*.csv`
vs `bench/results-final.csv`, joined by `bench/make_chart_data.py`.

<BenchChart />

### Per-family summary (baseline)

| Family | Instances | Solved both | Geomean | Median | Max slowdown | Total Rust | Total C++ |
|---|---:|---:|---:|---:|---:|---:|---:|
| test/cnf | 85 | 85 | 0.900 | 1.000 | 2.234× | 7.019 s | 3.591 s |
| pigeonhole | 11 | 6 | 1.387 | 1.391 | 3.338× | 16.855 s | 5.234 s |

## After optimization

After the hill-climbing batches (EVSIDS heap comparator fix,
hot-accessor inlining, GC steal-on-copy, clause byte accounting,
conflict-path clone elimination, radix skip-passes), the same
instances were re-benchmarked (30 s timeout, same alternating
protocol), plus generated suites: phase-transition random 3-SAT
(n = 200/250), graph coloring, Tseitin grids and adders.
Pigeonhole names differ between suites by one: baseline
`php10_9` (10 pigeons, 9 holes) is `php9.cnf` in the generated
suite — the chart canonicalizes to `php{holes}`.

**Verdicts again agree everywhere** (88 jointly solved, 0
mismatches; both timeout on PHP n ≥ 10 at 30 s). On the
nontrivial subset (C++ ≥ 0.1 s, n = 22) Rust improved from
**2.02× slower** geomean to **1.20×** (median 1.35×):

| Instance | C++ | Rust faithful | Rust optimized | Ratio before | Ratio after |
|---|---:|---:|---:|---:|---:|
| php10_9 / php9 | 4.673 s | 15.597 s | 5.574 s | 3.34× | 1.19× |
| prime4294967297 | 2.719 s | 6.075 s | 2.418 s | 2.23× | 0.91× |
| php9_8 / php8 | 0.465 s | 1.116 s | 0.565 s | 2.40× | 1.22× |
| prime65537 | 0.114 s | 0.214 s | 0.164 s | 1.88× | 1.44× |
| php8_7 / php7 | 0.064 s | 0.114 s | 0.064 s | 1.78× | 1.00× |

Per-family optimized geomeans (jointly solved): random 3-SAT
1.22× (n=20, the sensitive subset), pigeonhole 1.22×, test/cnf
slow subset 1.27×, graph coloring 1.06× and Tseitin 1.13×
(both mostly at the ~3 ms startup floor). prime4294967297 is
now *faster* than C++ in this run (single attempt, treat with
care). Raw data: `bench/results-optimized.csv`; the bar chart
above is regenerated from it by `bench/make_chart_data.py`.

### Second optimization round

A further round (fat LTO, propagate raw-pointer watch loop,
sort-scratch reuse, preprocessing clone elimination, congruence
custom hash tables) was re-benchmarked on the slow subset plus
the hardest random instances. Verdicts again agree everywhere
(0 mismatches). On the nontrivial subset (C++ ≥ 0.1 s, n = 8)
the geomean improved from 1.220× to **1.059×** vs C++; the
second round alone is a 1.13× geomean speedup over the first
optimized build, with the largest instances consistently
~1.15× faster (php10_9: 5.574 s → 4.822 s, ratio vs C++ now
1.03×; rand3_n250_s1: 25.961 s → 22.555 s, ratio 1.35×).
prime4294967297 improved further to 0.81× of C++ time.
Remaining outliers: the generated adder add128 (3.34×, small
absolute times) and rand3_n250_s1/s6 (~1.35×). Raw data:
`bench/results-optimized2.csv`; the chart above uses it.

### Third round: clause layout

Profiling showed the remaining rand3 gap was memory-layout:
Rust executed +18–20% more instructions and +46–70% more cache
misses per propagation than C++, with a quarter of samples
stalled loading literals from their separately allocated
buffer. Replacing `Box<Clause>` + `Vec<i32>` literals with a
C++-style flexible-array clause (one allocation, literals inline
behind the header) closed most of it: on the same subset,
geomean vs C++ improved from 1.231× to **1.091×**, rand3_n250_s1
from 22.555 s to 17.146 s (now within 2% of C++), and
prime4294967297 to 0.74× of C++ time. Verdicts again agree
everywhere; LRAT proofs still validate (checked with the C
`lrat-trim` on php10_9). Raw data:
`bench/results-optimized3.csv`.

## Final full benchmark

All 202 instances (85 `test/cnf` + 117 generated: random 3-SAT,
graph coloring, pigeonhole, Tseitin, adders), 60 s timeout,
peak RSS via `/usr/bin/time -v`:

- **Verdicts agree on all 202** (115 SAT, 84 UNSAT jointly
  solved; 3 pigeonholes timeout on both — no one-sided timeouts).
- **Geomean Rust/C++ = 0.971×** (199 jointly solved); on the
  nontrivial subset (C++ ≥ 0.1 s, n = 19) it is **0.916×** —
  the Rust port is ~8% faster there. Per family geomeans:
  rand3-sat 0.955×, pigeonhole 0.966×, test/cnf 0.963×,
  graph-coloring 0.978×, tseitin 0.952×, adder 1.286× (tiny
  absolutes). Totals: 50.25 s Rust vs 50.78 s C++.
- **Memory:** mean RSS ratio 0.77×, max 1.07× — no instance
  uses anywhere near 2× C++ memory (worst absolute: 17.3 MB
  Rust vs 17.8 MB C++ on rand3_n250_s1).
- **No pathological slowdowns:** worst ratios are on sub-second
  instances (bench adder add128 3.21× = 0.162 s vs 0.051 s;
  rand3_n250_s9 2.86× = 0.588 s vs 0.205 s, both verified
  consistent across attempts). The slowest jointly-solved Rust
  run is rand3_n250_s1 at 16.7 s vs C++ 16.8 s.

Against the faithful baseline on the 85 overlapping `test/cnf`
instances, Rust improved by a 1.117× geomean (2.17× on the
≥ 0.1 s subset; aggregate 7.019 s → 2.528 s).

Raw data: `bench/results-final.csv`.

## Data

- Baseline raw timings: `bench/results-baseline-testcnf-php.csv`
  in the repository (96 rows; per-attempt data was discarded
  after summarisation).
- Plot/summary generator: `bench/plot_results.py`
  (`python3 bench/plot_results.py <results.csv>`), methodology
  notes in `bench/README.md`.
