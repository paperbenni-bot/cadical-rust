# Benchmark summary

Source: `results-baseline-testcnf-php.csv` · 96 instances · 2 families. Each point/row is one instance (median of repetitions; see `bench/README.md`).

Ratio = Rust time / C++ time on instances solved by both solvers (ratio > 1 means the Rust port was slower). Timeouts are excluded from ratios but counted below. Totals sum solved runs only, unless stated otherwise.

## Overall

| Metric | Value |
|---|---|
| Instances | 96 |
| Solved by both | 91 (94.8%) |
| Rust timeouts (all) | 5 |
| C++ timeouts (all) | 5 |
| Exit-code disagreements (10 vs 20) | 0 |
| Geometric-mean ratio (jointly solved) | 0.926 |
| Median ratio (jointly solved) | 1.000 |
| Max slowdown (max Rust/C++) | 3.338× (php10_9.cnf) |
| Max speedup (max C++/Rust) | 2.000× (empty.cnf) |
| Total Rust time (solved runs) | 23.874 s |
| Total C++ time (solved runs) | 8.825 s |
| Total Rust time (jointly solved only) | 23.874 s |
| Total C++ time (jointly solved only) | 8.825 s |
| Total recorded Rust time (all numeric times) | 23.874 s |
| Total recorded C++ time (all numeric times) | 8.825 s |

## Per family — counts

| Family | Instances | Solved both | Rust timeout only | C++ timeout only | Both timeout | Other / failed |
|---|---:|---:|---:|---:|---:|---:|
| php | 11 | 6 | 0 | 0 | 5 | 0 |
| testcnf | 85 | 85 | 0 | 0 | 0 | 0 |
| **All** | **96** | **91** | **0** | **0** | **5** | **0** |

## Per family — ratios and totals (Rust/C++)

| Family | Jointly solved | Geomean | Median | Max slowdown | Max speedup | Total Rust (s) | Total C++ (s) |
|---|---:|---:|---:|---|---|---:|---:|
| php | 6 | 1.387 | 1.391 | 3.338× (php10_9.cnf) | 2.000× (php5_4.cnf) | 16.855 | 5.234 |
| testcnf | 85 | 0.900 | 1.000 | 2.234× (prime4294967297.cnf) | 2.000× (empty.cnf) | 7.019 | 3.591 |
| **All** | **91** | **0.926** | **1.000** | **3.338** | **2.000** | **23.874** | **8.825** |

## Timeouts, failures and disagreements

| Instance | Family | Outcome | Rust | C++ |
|---|---|---|---|---|
| php11_10.cnf | php | Both timeout | timeout | timeout |
| php12_11.cnf | php | Both timeout | timeout | timeout |
| php13_12.cnf | php | Both timeout | timeout | timeout |
| php14_13.cnf | php | Both timeout | timeout | timeout |
| php15_14.cnf | php | Both timeout | timeout | timeout |

Notes: “Other / failed” covers runs that finished with an error exit code or an unusable time and did not time out. Max speedup < 1 means even the fastest instance for the Rust port was still slower than C++. See `bench/results-scatter.svg` for the plot.
