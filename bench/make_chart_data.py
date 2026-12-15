#!/usr/bin/env python3
"""Build .vitepress/theme/bench-data.json for the benchmarks page chart.

Usage:
  python3 bench/make_chart_data.py [baseline.csv] [optimized.csv]

baseline.csv  : results CSV (instance,family,rust_time_s,cpp_time_s,...)
                default bench/results-baseline-testcnf-php.csv
optimized.csv : same shape for the post-optimization Rust times
                (rust_time_s column); omit -> Rust-optimized series is
                null/greyed (pending) everywhere.

Instances are selected as those with C++ time >= 0.03 s in the baseline
(non-trivial), sorted by C++ time descending.
"""

import csv
import json
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
baseline = sys.argv[1] if len(sys.argv) > 1 else os.path.join(ROOT, "bench", "results-baseline-testcnf-php.csv")
optimized = sys.argv[2] if len(sys.argv) > 2 else None
out = os.path.join(ROOT, ".vitepress", "theme", "bench-data.json")

def canon(name):
    # Baseline pigeonholes are php{pigeons}_{holes}.cnf; the generated
    # suite names them php{holes}.cnf. Canonical key: php{holes}.
    import re
    m = re.match(r"php\d+_(\d+)\.cnf$", name)
    if m:
        return f"php{m.group(1)}.cnf"
    return name

def read_times(path, col):
    rows = {}
    with open(path, newline="") as f:
        for row in csv.DictReader(f):
            v = row.get(col, "")
            try:
                t = float(v) if v not in ("", None) else None
            except ValueError:
                t = None
            key = canon(row["instance"])
            # Prefer the repo testcnf row when family duplicates exist
            # (bench adders share basenames with repo add64/add128).
            if key in rows and row.get("family") != "testcnf":
                continue
            rows[key] = t
    return rows

cpp = read_times(baseline, "cpp_time_s")
faithful = read_times(baseline, "rust_time_s")
opt = read_times(optimized, "rust_time_s") if optimized else {}

selected = [n for n, t in cpp.items() if t is not None and t >= 0.03]
selected.sort(key=lambda n: -cpp[n])

data = {
    "title": "C++ vs Rust (faithful) vs Rust (optimized)",
    "instances": selected,
    "cpp": [cpp[n] for n in selected],
    "rustFaithful": [faithful.get(n) for n in selected],
    "rustOptimized": [opt.get(n) for n in selected],
}
with open(out, "w") as f:
    json.dump(data, f, indent=2)
print(f"wrote {out}: {len(selected)} instances, "
      f"{sum(1 for v in data['rustOptimized'] if v is not None)} optimized values")
