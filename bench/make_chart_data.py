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
    # Instance columns may be absolute paths (final.csv) or basenames.
    import re
    name = os.path.basename(name)
    m = re.match(r"php\d+_(\d+)\.cnf$", name)
    if m:
        return f"php{m.group(1)}.cnf"
    return name

def read_times(path, col):
    """Return {(canon_instance, family): time} plus {canon_instance: (family, time)}."""
    byfamily = {}
    byname = {}
    with open(path, newline="") as f:
        for row in csv.DictReader(f):
            v = row.get(col, "")
            try:
                t = float(v) if v not in ("", None) else None
            except ValueError:
                t = None
            key = canon(row["instance"])
            fam = row.get("family", "")
            byfamily[(key, fam)] = t
            # Prefer the repo testcnf row when family duplicates exist
            # (bench adders share basenames with repo add64/add128).
            if key not in byname or fam == "testcnf":
                byname[key] = (fam, t)
    return byfamily, byname

def lookup(byfamily, byname, key, baseline_family):
    if (key, baseline_family) in byfamily:
        return byfamily[(key, baseline_family)]
    # Pigeonhole family renamed php -> pigeonhole between suites.
    if baseline_family == "php" and (key, "pigeonhole") in byfamily:
        return byfamily[(key, "pigeonhole")]
    # Do not fall back across families for testcnf instances: the bench
    # adder add128.cnf is a different formula than repo add128.cnf.
    return None

cpp_fam, cpp = read_times(baseline, "cpp_time_s")
faithful_fam, faithful = read_times(baseline, "rust_time_s")
opt_fam, opt_any = read_times(optimized, "rust_time_s") if optimized else ({}, {})

# Baseline instance -> family (for family-aware optimized lookup).
base_family = {}
with open(baseline, newline="") as f:
    for row in csv.DictReader(f):
        base_family[canon(row["instance"])] = row.get("family", "")

selected = [n for n, (fam, t) in cpp.items() if t is not None and t >= 0.03]
selected.sort(key=lambda n: -cpp[n][1])

data = {
    "title": "C++ vs Rust (faithful) vs Rust (optimized)",
    "instances": selected,
    "cpp": [cpp[n][1] for n in selected],
    "rustFaithful": [faithful.get(n, (None, None))[1] for n in selected],
    "rustOptimized": [lookup(opt_fam, opt_any, n, base_family.get(n, "")) for n in selected],
}
with open(out, "w") as f:
    json.dump(data, f, indent=2)
print(f"wrote {out}: {len(selected)} instances, "
      f"{sum(1 for v in data['rustOptimized'] if v is not None)} optimized values")
