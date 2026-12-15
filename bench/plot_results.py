#!/usr/bin/env python3
"""Plot Rust-port vs C++ CaDiCaL benchmark results.

Reads a CSV with columns

    instance,family,rust_time_s,cpp_time_s,rust_rc,cpp_rc

(times in seconds; empty, ``timeout`` or non-finite means the run did
not finish -- typically a timeout; ``*_rc`` are exit codes) and writes

  * ``results-scatter.svg`` -- log-log scatter, x = C++ time,
    y = Rust time, with the y = x diagonal, one colour per family and
    timeouts marked at the chart edges (triangles / corner crosses,
    with instance names when there are few), and
  * ``results-summary.md``  -- per-family counts, geometric-mean and
    median Rust/C++ ratios on jointly solved instances, max
    slowdown/speedup, and total times.

Definitions
-----------
* solved: a positive recorded time and an exit code in {0, 10, 20}
  (10 = SAT, 20 = UNSAT for CaDiCaL; 0 is accepted for harnesses that
  report plain success), or no exit code recorded at all.
* timeout: empty/``timeout``/non-finite time, or exit code 124
  (``timeout(1)``) / 137 / 143 / -9 / -15 (killed), unless the exit
  code is 1 (hard error).
* ratio = rust_time / cpp_time on instances solved by both (>1 means
  the Rust port was slower).  Max slowdown is the largest ratio;
  max speedup is 1 / smallest ratio.
* totals sum solved runs only (a timeout contributes no recorded
  time); the summary also lists totals over all recorded times.

Exit-code disagreements between the two solvers (10 vs 20) are
counted and listed, but the instance still counts as solved by both.

Only the Python standard library is used -- matplotlib was checked
and is not installed in this environment
(``python3 -c "import matplotlib"`` fails), so the SVG is generated
by hand.  The script therefore runs anywhere python3 does.

Usage
-----
    python3 bench/plot_results.py [INPUT.csv] [--svg PATH]
                                  [--summary PATH] [--title TEXT]

Defaults: INPUT is ``bench/results.csv`` next to this script;
outputs are ``bench/results-scatter.svg`` and
``bench/results-summary.md`` next to this script, wherever the
script is invoked from.
"""

from __future__ import annotations

import argparse
import csv
import math
import statistics
import sys
from dataclasses import dataclass
from pathlib import Path, PurePosixPath
from xml.sax.saxutils import escape, quoteattr

SCRIPT_DIR = Path(__file__).resolve().parent
DEFAULT_INPUT = SCRIPT_DIR / "results.csv"
DEFAULT_SVG = SCRIPT_DIR / "results-scatter.svg"
DEFAULT_SUMMARY = SCRIPT_DIR / "results-summary.md"
DEFAULT_TITLE = "Rust port vs C++ CaDiCaL — runtime per instance"

REQUIRED_COLUMNS = ("instance", "family", "rust_time_s", "cpp_time_s",
                    "rust_rc", "cpp_rc")
TIMEOUT_TOKENS = {"", "timeout", "timed-out", "timed_out", "t/o",
                  "inf", "+inf", "-inf", "infinity", "nan", "null",
                  "none", "-", "na", "n/a"}
TIMEOUT_RCS = {124, 137, 143, -9, -15}
SOLVED_RCS = {0, 10, 20}
ERROR_RC = 1

# Colour-blind-friendly palette (Okabe-Ito based), cycled if needed.
PALETTE = ["#0072B2", "#D55E00", "#009E73", "#CC79A7", "#56B4E9",
           "#E69F00", "#882255", "#44AA99", "#332288", "#117733",
           "#DDCC77", "#999999"]


@dataclass
class Row:
    instance: str
    family: str
    rust_time: float | None
    cpp_time: float | None
    rust_rc: int | None
    cpp_rc: int | None
    rust_timeout: bool
    cpp_timeout: bool
    rust_solved: bool
    cpp_solved: bool

    @property
    def category(self) -> str:
        if self.rust_timeout and self.cpp_timeout:
            return "both_timeout"
        if self.rust_timeout:
            return "rust_timeout_only"
        if self.cpp_timeout:
            return "cpp_timeout_only"
        if self.rust_solved and self.cpp_solved:
            return "solved_both"
        return "other"

    @property
    def ratio(self) -> float | None:
        if self.rust_solved and self.cpp_solved and self.cpp_time:
            return self.rust_time / self.cpp_time
        return None

    @property
    def rc_disagreement(self) -> bool:
        return (self.rust_rc in (10, 20) and self.cpp_rc in (10, 20)
                and self.rust_rc != self.cpp_rc)


def parse_time(raw: str | None) -> float | None:
    """Return the time in seconds, or None for empty/timeout/invalid."""
    if raw is None:
        return None
    text = str(raw).strip()
    if text.lower() in TIMEOUT_TOKENS:
        return None
    try:
        value = float(text)
    except ValueError:
        return None
    return value if math.isfinite(value) else None


def parse_rc(raw: str | None) -> int | None:
    if raw is None:
        return None
    text = str(raw).strip()
    if not text:
        return None
    try:
        return int(text)
    except ValueError:
        try:
            return int(float(text))
        except ValueError:
            return None


def _is_timeout(time: float | None, rc: int | None) -> bool:
    if rc == ERROR_RC:
        return False
    if rc in TIMEOUT_RCS:
        return True
    # Empty/non-finite time with no hard error means the run never
    # finished within the limit (that is how timeouts are recorded).
    return time is None


def _is_solved(time: float | None, rc: int | None, timeout: bool) -> bool:
    return (not timeout and time is not None and time > 0
            and (rc is None or rc in SOLVED_RCS))


def read_rows(path: Path) -> list[Row]:
    rows: list[Row] = []
    with open(path, newline="", encoding="utf-8-sig") as handle:
        reader = csv.DictReader(handle)
        if reader.fieldnames is None:
            raise ValueError(f"{path}: empty CSV (no header row)")
        colmap = {str(name).strip().lower(): name
                  for name in reader.fieldnames if name is not None}
        missing = [c for c in REQUIRED_COLUMNS if c not in colmap]
        if missing:
            raise ValueError(
                f"{path}: missing column(s): {', '.join(missing)} "
                f"(need: {', '.join(REQUIRED_COLUMNS)})")

        def cell(raw: dict, column: str) -> str:
            value = raw.get(colmap[column])
            return "" if value is None else str(value).strip()

        for lineno, raw in enumerate(reader, start=2):
            if raw is None or all(
                    v is None or str(v).strip() == ""
                    for v in raw.values()):
                continue  # tolerate blank lines
            instance = cell(raw, "instance") or f"row-{lineno}"
            family = cell(raw, "family") or "(unknown)"
            rust_time = parse_time(cell(raw, "rust_time_s"))
            cpp_time = parse_time(cell(raw, "cpp_time_s"))
            rust_rc = parse_rc(cell(raw, "rust_rc"))
            cpp_rc = parse_rc(cell(raw, "cpp_rc"))
            rust_timeout = _is_timeout(rust_time, rust_rc)
            cpp_timeout = _is_timeout(cpp_time, cpp_rc)
            rows.append(Row(
                instance=instance, family=family,
                rust_time=rust_time, cpp_time=cpp_time,
                rust_rc=rust_rc, cpp_rc=cpp_rc,
                rust_timeout=rust_timeout, cpp_timeout=cpp_timeout,
                rust_solved=_is_solved(rust_time, rust_rc, rust_timeout),
                cpp_solved=_is_solved(cpp_time, cpp_rc, cpp_timeout),
            ))
    if not rows:
        raise ValueError(f"{path}: no data rows")
    return rows


# ---------------------------------------------------------------- summary

def summarise(rows: list[Row]) -> dict:
    ratios = [r.ratio for r in rows if r.ratio is not None]
    both = [r for r in rows if r.category == "solved_both"]
    geomean = (math.exp(sum(math.log(x) for x in ratios) / len(ratios))
               if ratios else None)
    slowest = max(both, key=lambda r: r.ratio) if ratios else None
    fastest = min(both, key=lambda r: r.ratio) if ratios else None
    return {
        "n": len(rows),
        "solved_both": len(both),
        "rust_timeout_only": sum(
            r.category == "rust_timeout_only" for r in rows),
        "cpp_timeout_only": sum(
            r.category == "cpp_timeout_only" for r in rows),
        "both_timeout": sum(
            r.category == "both_timeout" for r in rows),
        "other": sum(r.category == "other" for r in rows),
        "rust_timeouts": sum(r.rust_timeout for r in rows),
        "cpp_timeouts": sum(r.cpp_timeout for r in rows),
        "disagreements": [r for r in rows if r.rc_disagreement],
        "geomean": geomean,
        "median": statistics.median(ratios) if ratios else None,
        "max_ratio": slowest.ratio if slowest else None,
        "max_ratio_instance": slowest.instance if slowest else None,
        "min_ratio": fastest.ratio if fastest else None,
        "min_ratio_instance": fastest.instance if fastest else None,
        "max_speedup": (1.0 / fastest.ratio
                        if fastest and fastest.ratio else None),
        "rust_total_solved": sum(r.rust_time for r in rows
                                 if r.rust_solved),
        "cpp_total_solved": sum(r.cpp_time for r in rows
                                if r.cpp_solved),
        "rust_total_both": sum(r.rust_time for r in both),
        "cpp_total_both": sum(r.cpp_time for r in both),
        "rust_total_recorded": sum(r.rust_time for r in rows
                                    if r.rust_time is not None),
        "cpp_total_recorded": sum(r.cpp_time for r in rows
                                   if r.cpp_time is not None),
    }


def fmt_ratio(value: float | None) -> str:
    return "—" if value is None else f"{value:.3f}"


def fmt_s(value: float) -> str:
    text = f"{value:,.3f}"
    return text.rstrip("0").rstrip(".") if "." in text else text


def md_escape(text: str) -> str:
    return str(text).replace("|", "\\|").replace("\n", " ").strip()


def short_instance(name: str, limit: int = 34) -> str:
    base = PurePosixPath(name.replace("\\", "/")).name or name
    return base if len(base) <= limit else base[:limit - 1] + "…"


def render_summary(rows: list[Row], source_name: str) -> str:
    overall = summarise(rows)
    families = sorted({r.family for r in rows})
    per_family = {fam: summarise([r for r in rows if r.family == fam])
                  for fam in families}
    n_both_pct = (100.0 * overall["solved_both"] / overall["n"]
                  if overall["n"] else 0.0)

    lines = [
        "# Benchmark summary",
        "",
        f"Source: `{md_escape(source_name)}` · {overall['n']} instances · "
        f"{len(families)} families. Each point/row is one instance "
        "(median of repetitions; see `bench/README.md`).",
        "",
        "Ratio = Rust time / C++ time on instances solved by both "
        "solvers (ratio > 1 means the Rust port was slower). "
        "Timeouts are excluded from ratios but counted below. "
        "Totals sum solved runs only, unless stated otherwise.",
        "",
        "## Overall",
        "",
        "| Metric | Value |",
        "|---|---|",
        f"| Instances | {overall['n']} |",
        f"| Solved by both | {overall['solved_both']} "
        f"({n_both_pct:.1f}%) |",
        f"| Rust timeouts (all) | {overall['rust_timeouts']} |",
        f"| C++ timeouts (all) | {overall['cpp_timeouts']} |",
        f"| Exit-code disagreements (10 vs 20) | "
        f"{len(overall['disagreements'])} |",
        f"| Geometric-mean ratio (jointly solved) | "
        f"{fmt_ratio(overall['geomean'])} |",
        f"| Median ratio (jointly solved) | "
        f"{fmt_ratio(overall['median'])} |",
        f"| Max slowdown (max Rust/C++) | "
        f"{fmt_ratio(overall['max_ratio'])}× "
        f"({md_escape(overall['max_ratio_instance'] or '—')}) |",
        f"| Max speedup (max C++/Rust) | "
        f"{fmt_ratio(overall['max_speedup'])}× "
        f"({md_escape(overall['min_ratio_instance'] or '—')}) |",
        f"| Total Rust time (solved runs) | "
        f"{fmt_s(overall['rust_total_solved'])} s |",
        f"| Total C++ time (solved runs) | "
        f"{fmt_s(overall['cpp_total_solved'])} s |",
        f"| Total Rust time (jointly solved only) | "
        f"{fmt_s(overall['rust_total_both'])} s |",
        f"| Total C++ time (jointly solved only) | "
        f"{fmt_s(overall['cpp_total_both'])} s |",
        f"| Total recorded Rust time (all numeric times) | "
        f"{fmt_s(overall['rust_total_recorded'])} s |",
        f"| Total recorded C++ time (all numeric times) | "
        f"{fmt_s(overall['cpp_total_recorded'])} s |",
        "",
        "## Per family — counts",
        "",
        "| Family | Instances | Solved both | Rust timeout only | "
        "C++ timeout only | Both timeout | Other / failed |",
        "|---|---:|---:|---:|---:|---:|---:|",
    ]
    for fam in families:
        s = per_family[fam]
        lines.append(
            f"| {md_escape(fam)} | {s['n']} | {s['solved_both']} | "
            f"{s['rust_timeout_only']} | {s['cpp_timeout_only']} | "
            f"{s['both_timeout']} | {s['other']} |")
    lines += [
        f"| **All** | **{overall['n']}** | **{overall['solved_both']}** | "
        f"**{overall['rust_timeout_only']}** | "
        f"**{overall['cpp_timeout_only']}** | **{overall['both_timeout']}** | "
        f"**{overall['other']}** |",
        "",
        "## Per family — ratios and totals (Rust/C++)",
        "",
        "| Family | Jointly solved | Geomean | Median | "
        "Max slowdown | Max speedup | Total Rust (s) | Total C++ (s) |",
        "|---|---:|---:|---:|---|---|---:|---:|",
    ]
    for fam in families:
        s = per_family[fam]
        lines.append(
            f"| {md_escape(fam)} | {s['solved_both']} | "
            f"{fmt_ratio(s['geomean'])} | {fmt_ratio(s['median'])} | "
            f"{fmt_ratio(s['max_ratio'])}× "
            f"({md_escape(s['max_ratio_instance'] or '—')}) | "
            f"{fmt_ratio(s['max_speedup'])}× "
            f"({md_escape(s['min_ratio_instance'] or '—')}) | "
            f"{fmt_s(s['rust_total_solved'])} | "
            f"{fmt_s(s['cpp_total_solved'])} |")
    lines.append(
        f"| **All** | **{overall['solved_both']}** | "
        f"**{fmt_ratio(overall['geomean'])}** | "
        f"**{fmt_ratio(overall['median'])}** | "
        f"**{fmt_ratio(overall['max_ratio'])}** | "
        f"**{fmt_ratio(overall['max_speedup'])}** | "
        f"**{fmt_s(overall['rust_total_solved'])}** | "
        f"**{fmt_s(overall['cpp_total_solved'])}** |")

    outcome_labels = {
        "rust_timeout_only": "Rust timeout",
        "cpp_timeout_only": "C++ timeout",
        "both_timeout": "Both timeout",
        "other": "Other / failed (error exit or invalid time)",
    }
    lines += ["", "## Timeouts, failures and disagreements", ""]
    flagged = [r for r in rows if r.category != "solved_both"]
    if flagged:
        lines += [
            "| Instance | Family | Outcome | Rust | C++ |",
            "|---|---|---|---|---|",
        ]
        for r in flagged:
            rust = ("timeout" if r.rust_timeout
                    else f"{fmt_s(r.rust_time)} s (rc {r.rust_rc})"
                    if r.rust_time is not None else "—")
            cpp = ("timeout" if r.cpp_timeout
                   else f"{fmt_s(r.cpp_time)} s (rc {r.cpp_rc})"
                   if r.cpp_time is not None else "—")
            lines.append(
                f"| {md_escape(r.instance)} | {md_escape(r.family)} | "
                f"{outcome_labels[r.category]} | {md_escape(rust)} | "
                f"{md_escape(cpp)} |")
    else:
        lines.append("No timeouts or failures.")
    if overall["disagreements"]:
        lines += ["",
                  "Exit-code disagreements (one solver reported SAT=10, "
                  "the other UNSAT=20) — investigate before publishing:"]
        lines += [f"- `{md_escape(r.instance)}` ({md_escape(r.family)}): "
                  f"Rust rc {r.rust_rc}, C++ rc {r.cpp_rc}, "
                  f"ratio {fmt_ratio(r.ratio)}"
                  for r in overall["disagreements"]]
    lines += [
        "",
        "Notes: “Other / failed” covers runs that finished with an "
        "error exit code or an unusable time and did not time out. "
        "Max speedup < 1 means even the fastest instance for the Rust "
        "port was still slower than C++. "
        "See `bench/results-scatter.svg` for the plot.",
        "",
    ]
    return "\n".join(lines)


# --------------------------------------------------------------------- SVG

def nice_bounds(values: list[float]) -> tuple[int, int]:
    if not values:
        return -2, 1  # 0.01 s .. 10 s placeholder axes
    lo_exp = math.floor(math.log10(min(values)) + 1e-9)
    hi_exp = math.ceil(math.log10(max(values)) - 1e-9)
    if hi_exp <= lo_exp:
        hi_exp = lo_exp + 1
    return lo_exp, hi_exp


def fmt_tick(exp: int) -> str:
    return f"{10 ** exp:g}"


def render_svg(rows: list[Row], title: str, source_name: str) -> str:
    overall = summarise(rows)
    counts = {fam: sum(r.family == fam for r in rows)
              for fam in {r.family for r in rows}}
    legend_families = sorted(counts, key=lambda f: (-counts[f], f))
    colour = {fam: PALETTE[i % len(PALETTE)]
              for i, fam in enumerate(legend_families)}

    solved_times = [t for r in rows
                    for t, ok in ((r.rust_time, r.rust_solved),
                                  (r.cpp_time, r.cpp_solved))
                    if ok and t is not None and t > 0]
    lo_exp, hi_exp = nice_bounds(solved_times)
    lo, hi = 10.0 ** lo_exp, 10.0 ** hi_exp
    span = float(hi_exp - lo_exp)

    width, height = 1000, 680
    left, top, plot_w, plot_h = 95, 62, 675, 498
    right, bottom = left + plot_w, top + plot_h
    legend_x = right + 22
    timeout_rows = [r for r in rows if r.category != "solved_both"]
    label_timeouts = len(timeout_rows) <= 20

    def xpix(v: float) -> float:
        return left + (math.log10(v) - lo_exp) / span * plot_w

    def ypix(v: float) -> float:
        return bottom - (math.log10(v) - lo_exp) / span * plot_h

    e = escape
    out: list[str] = [
        '<?xml version="1.0" encoding="UTF-8"?>',
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" '
        f'height="{height}" viewBox="0 0 {width} {height}" '
        f'role="img" aria-label={quoteattr(title)}>',
        f"<title>{e(title)}</title>",
        f"<desc>Log-log scatter of Rust port time versus C++ CaDiCaL "
        f"time for {len(rows)} instances from {e(source_name)}. "
        f"Points on the dashed diagonal took equally long. "
        f"Edge triangles and corner crosses are timeouts "
        f"({overall['rust_timeouts']} Rust, "
        f"{overall['cpp_timeouts']} C++), annotated with instance "
        f"names when a title/hover is not enough.</desc>",
        "<style>"
        "text{font-family:system-ui,-apple-system,'Segoe UI',sans-serif;"
        "fill:#111827}"
        ".note{font-size:11px;fill:#6b7280}"
        ".tick{font-size:12px;fill:#374151}"
        ".axis{font-size:14px;font-weight:600}"
        ".legend{font-size:13px}"
        ".tlabel{font-size:10px;fill:#374151}"
        "</style>",
        f'<rect x="0" y="0" width="{width}" height="{height}" '
        f'fill="#ffffff"/>',
        f'<text x="{left + plot_w / 2:.1f}" y="34" text-anchor="middle" '
        f'font-size="20" font-weight="650">{e(title)}</text>',
        # clip everything data to the plot rectangle
        "<defs><clipPath id=\"plot-clip\">"
        f'<rect x="{left}" y="{top}" width="{plot_w}" height="{plot_h}"/>'
        "</clipPath></defs>",
        # gridlines at each decade
    ]
    for exp in range(lo_exp, hi_exp + 1):
        x = xpix(10.0 ** exp)
        out.append(
            f'<line x1="{x:.1f}" y1="{top}" x2="{x:.1f}" y2="{bottom}" '
            f'stroke="#e5e7eb" stroke-width="1"/>')
        y = ypix(10.0 ** exp)
        out.append(
            f'<line x1="{left}" y1="{y:.1f}" x2="{right}" y2="{y:.1f}" '
            f'stroke="#e5e7eb" stroke-width="1"/>')
        out.append(
            f'<text class="tick" x="{x:.1f}" y="{bottom + 22}" '
            f'text-anchor="middle">{fmt_tick(exp)}</text>')
        out.append(
            f'<text class="tick" x="{left - 10}" y="{y + 4:.1f}" '
            f'text-anchor="end">{fmt_tick(exp)}</text>')
    # minor ticks (2x..9x within each decade)
    for exp in range(lo_exp, hi_exp):
        for m in range(2, 10):
            v = m * 10.0 ** exp
            out.append(
                f'<line x1="{xpix(v):.1f}" y1="{bottom}" '
                f'x2="{xpix(v):.1f}" y2="{bottom + 5}" stroke="#9ca3af"/>')
            out.append(
                f'<line x1="{left - 5}" y1="{ypix(v):.1f}" '
                f'x2="{left}" y2="{ypix(v):.1f}" stroke="#9ca3af"/>')

    out.append('<g clip-path="url(#plot-clip)">')
    # factor-2 reference lines: y = 2x (rust 2x slower), y = x/2
    for (x1, y1, x2, y2) in [(lo, 2 * lo, hi / 2, hi),
                             (2 * lo, lo, hi, hi / 2)]:
        out.append(
            f'<line x1="{xpix(x1):.1f}" y1="{ypix(y1):.1f}" '
            f'x2="{xpix(x2):.1f}" y2="{ypix(y2):.1f}" '
            f'stroke="#9ca3af" stroke-width="1" stroke-dasharray="2,4"/>')
    # y = x diagonal
    out.append(
        f'<line x1="{left}" y1="{bottom}" x2="{right}" y2="{top}" '
        f'stroke="#374151" stroke-width="1.6" stroke-dasharray="7,4"/>')
    angle = -math.degrees(math.atan2(plot_h, plot_w))
    lx, ly = left + 0.24 * plot_w, bottom - 0.24 * plot_h
    out.append(
        f'<text font-size="12" fill="#374151" '
        f'transform="rotate({angle:.1f} {lx:.1f} {ly:.1f})" '
        f'x="{lx + 4:.1f}" y="{ly - 7:.1f}">y = x — equal time</text>')

    def tip(r: Row, extra: str = "") -> str:
        bits = [r.instance, f"family: {r.family}"]
        bits.append("Rust: " + ("TIMEOUT" if r.rust_timeout else
                                f"{r.rust_time} s (rc {r.rust_rc})"))
        bits.append("C++: " + ("TIMEOUT" if r.cpp_timeout else
                               f"{r.cpp_time} s (rc {r.cpp_rc})"))
        if r.ratio is not None:
            bits.append(f"ratio Rust/C++: {r.ratio:.3f}")
        if extra:
            bits.append(extra)
        return e(" · ".join(bits))

    def top_triangle(x: float, fill: str, t: str) -> str:
        return (f'<polygon points="{x:.1f},{top + 1} {x - 8:.1f},'
                f'{top + 16:.1f} {x + 8:.1f},{top + 16:.1f}" '
                f'fill="{fill}" stroke="#111827" stroke-width="1">'
                f"<title>{t}</title></polygon>")

    def right_triangle(y: float, fill: str, t: str) -> str:
        return (f'<polygon points="{right - 1},{y:.1f} '
                f'{right - 16:.1f},{y - 8:.1f} {right - 16:.1f},'
                f'{y + 8:.1f}" fill="{fill}" stroke="#111827" '
                f'stroke-width="1"><title>{t}</title></polygon>')

    def corner_cross(idx: int, t: str) -> str:
        cx, cy = right - 14, top + 14 + 16 * idx
        return (f'<path d="M {cx - 6} {cy - 6} L {cx + 6} {cy + 6} '
                f'M {cx + 6} {cy - 6} L {cx - 6} {cy + 6}" '
                f'stroke="#111827" stroke-width="2.2" fill="none">'
                f"<title>{t}</title></path>")

    # solved-by-both points, one colour per family
    for r in rows:
        if r.category == "solved_both":
            out.append(
                f'<circle cx="{xpix(r.cpp_time):.1f}" '
                f'cy="{ypix(r.rust_time):.1f}" r="5" '
                f'fill="{colour[r.family]}" fill-opacity="0.85" '
                f'stroke="#ffffff" stroke-width="0.8">'
                f"<title>{tip(r)}</title></circle>")

    # timeouts / failures at the edges (their true time is off-chart)
    corner_idx = 0
    for r in timeout_rows:
        t = tip(r)
        label = short_instance(r.instance)
        if r.category == "rust_timeout_only" and r.cpp_time \
                and r.cpp_time > 0:
            x = xpix(min(max(r.cpp_time, lo), hi))
            out.append(top_triangle(x, colour[r.family],
                                    t + " — Rust TIMEOUT"))
            if label_timeouts:
                out.append(
                    f'<text class="tlabel" x="{x + 10:.1f}" '
                    f'y="{top + 26}" text-anchor="start">{e(label)}</text>')
        elif r.category == "cpp_timeout_only" and r.rust_time \
                and r.rust_time > 0:
            y = ypix(min(max(r.rust_time, lo), hi))
            out.append(right_triangle(y, colour[r.family],
                                      t + " — C++ TIMEOUT"))
            if label_timeouts:
                out.append(
                    f'<text class="tlabel" x="{right - 20}" '
                    f'y="{y - 11:.1f}" text-anchor="end">{e(label)}</text>')
        elif r.category == "both_timeout":
            out.append(corner_cross(corner_idx, t + " — BOTH TIMEOUT"))
            if label_timeouts:
                out.append(
                    f'<text class="tlabel" x="{right - 24}" '
                    f'y="{top + 18 + 16 * corner_idx}" '
                    f'text-anchor="end">{e(label)}</text>')
            corner_idx += 1
        elif r.category == "other":
            if r.rust_time and r.cpp_time \
                    and r.rust_time > 0 and r.cpp_time > 0:
                out.append(
                    f'<circle cx="{xpix(r.cpp_time):.1f}" '
                    f'cy="{ypix(r.rust_time):.1f}" r="5.5" fill="none" '
                    f'stroke="#6b7280" stroke-width="1.8">'
                    f"<title>{t} — did not solve cleanly</title></circle>")
            elif r.cpp_time and r.cpp_time > 0:
                out.append(top_triangle(xpix(r.cpp_time), "#d1d5db",
                                        t + " — no clean Rust solve"))
            elif r.rust_time and r.rust_time > 0:
                out.append(right_triangle(ypix(r.rust_time), "#d1d5db",
                                          t + " — no clean C++ solve"))
            else:
                out.append(corner_cross(corner_idx,
                                        t + " — no recorded time"))
                corner_idx += 1
        else:  # one-sided timeout without a usable counterpart time
            out.append(corner_cross(corner_idx, t))
            corner_idx += 1
    out.append("</g>")

    # axes frame + labels (frame drawn over clipped data)
    out.append(
        f'<rect x="{left}" y="{top}" width="{plot_w}" height="{plot_h}" '
        f'fill="none" stroke="#9ca3af" stroke-width="1.2"/>')
    out.append(
        f'<text class="axis" x="{left + plot_w / 2:.1f}" '
        f'y="{height - 28}" text-anchor="middle">'
        f"C++ CaDiCaL time (s, log scale) →</text>")
    out.append(
        f'<text class="axis" transform="rotate(-90 26 '
        f'{top + plot_h / 2:.1f})" x="26" '
        f'y="{top + plot_h / 2:.1f}" text-anchor="middle" '
        f'dominant-baseline="middle">'
        f"Rust port time (s, log scale) →</text>")

    # legend: families, then marker meanings
    ly = top + 6
    out.append(f'<text x="{legend_x}" y="{ly}" font-size="14" '
               f'font-weight="650">Family</text>')
    ly += 22
    for fam in legend_families:
        out.append(
            f'<circle cx="{legend_x + 6}" cy="{ly - 4}" r="5" '
            f'fill="{colour[fam]}" stroke="#111827" stroke-width="0.6"/>')
        out.append(
            f'<text class="legend" x="{legend_x + 18}" y="{ly}">'
            f"{e(fam)} ({counts[fam]})</text>")
        ly += 21
    ly += 10
    out.append(f'<text x="{legend_x}" y="{ly}" font-size="14" '
               f'font-weight="650">Markers</text>')
    ly += 24

    def marker_row(shape: str, text: str) -> None:
        nonlocal ly
        out.append(shape)
        out.append(f'<text class="legend" x="{legend_x + 30}" y="{ly}">'
                   f"{e(text)}</text>")
        ly += 24

    marker_row(
        f'<line x1="{legend_x}" y1="{ly - 4}" x2="{legend_x + 24}" '
        f'y2="{ly - 4}" stroke="#374151" stroke-width="1.6" '
        f'stroke-dasharray="6,3"/>', "y = x (equal time)")
    marker_row(
        f'<polygon points="{legend_x + 12},{ly - 14} {legend_x + 4},'
        f'{ly + 1} {legend_x + 20},{ly + 1}" fill="#9ca3af" '
        f'stroke="#111827" stroke-width="1"/>',
        "Rust timeout (top ▲)")
    marker_row(
        f'<polygon points="{legend_x + 24},{ly - 4} {legend_x + 9},'
        f'{ly - 12} {legend_x + 9},{ly + 4}" fill="#9ca3af" '
        f'stroke="#111827" stroke-width="1"/>',
        "C++ timeout (right ▶)")
    marker_row(
        f'<path d="M {legend_x} {ly - 10} L {legend_x + 12} {ly + 2} '
        f'M {legend_x + 12} {ly - 10} L {legend_x} {ly + 2}" '
        f'stroke="#111827" stroke-width="2.2" fill="none"/>',
        "Both timeout (corner ✕)")
    marker_row(
        f'<circle cx="{legend_x + 6}" cy="{ly - 4}" r="5" fill="none" '
        f'stroke="#6b7280" stroke-width="1.8"/>',
        "Error / no clean solve")

    out.append(
        f'<text class="note" x="{left}" y="{height - 80}">'
        f"Each point: one instance, jointly solved. Edge triangles / "
        f"corner ✕: timeout — that solver did not finish within the limit,</text>")
    out.append(
        f'<text class="note" x="{left}" y="{height - 66}">'
        f"so its true time is off-chart. Hover over a marker for the "
        f"instance name and both times.</text>")
    out.append("</svg>")
    return "\n".join(out) + "\n"


# ---------------------------------------------------------------------- main

def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Plot Rust-vs-C++ benchmark results (CSV -> SVG + "
                    "markdown summary). Stdlib only; no matplotlib needed.")
    parser.add_argument("input", nargs="?", type=Path, default=None,
                        help=f"results CSV (default: {DEFAULT_INPUT})")
    parser.add_argument("--svg", type=Path, default=DEFAULT_SVG,
                        help=f"scatter SVG output (default: {DEFAULT_SVG})")
    parser.add_argument("--summary", type=Path, default=DEFAULT_SUMMARY,
                        help=f"summary markdown output "
                             f"(default: {DEFAULT_SUMMARY})")
    parser.add_argument("--title", default=DEFAULT_TITLE,
                        help=f"plot title (default: {DEFAULT_TITLE!r})")
    args = parser.parse_args(argv)

    input_path: Path = args.input or DEFAULT_INPUT
    try:
        rows = read_rows(input_path)
    except (OSError, ValueError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2

    svg_text = render_svg(rows, args.title, input_path.name)
    summary_text = render_summary(rows, input_path.name)
    try:
        for path, text in ((args.svg, svg_text),
                           (args.summary, summary_text)):
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")
    except OSError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2

    s = summarise(rows)
    print(f"read {s['n']} instances from {input_path}")
    print(f"solved by both: {s['solved_both']} · "
          f"Rust timeouts: {s['rust_timeouts']} · "
          f"C++ timeouts: {s['cpp_timeouts']} · other: {s['other']}")
    print(f"geomean Rust/C++ (jointly solved): {fmt_ratio(s['geomean'])}")
    print(f"wrote {args.svg}")
    print(f"wrote {args.summary}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
