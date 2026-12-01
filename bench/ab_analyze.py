#!/usr/bin/env python3
"""Summarise an interleaved A/B run (bench/ab.py output).
Usage: ab_analyze.py <ab.json> [baseline-label]

For every configuration: per-metric medians, totals per mode, and ratios to the
baseline. XS (the old Ltac-style xsimp) is untouched by Yolo changes and serves
as a control for machine drift."""
import json, statistics, sys

d = json.load(open(sys.argv[1]))
base = sys.argv[2] if len(sys.argv) > 2 else next(iter(d))
T1 = ["linearInterp_spec", "bilinearInterp_spec", "incr_spec", "add_pointer_spec",
      "findIdx_spec", "findIdx_spec'", "array_exists_spec"]
NS = [f"cancel{n}" for n in range(100, 900, 100)]


def med(lbl, k):
    v = d[lbl].get(k)
    return None if v is None else v["median"]


def total(lbl, keys):
    vals = [med(lbl, k) for k in keys]
    return None if any(v is None for v in vals) else sum(vals)


rows = [
    ("Table 1 XS  xsimp (control)", [f"{t}|XS|xsimp_ms" for t in T1]),
    ("Table 1 YO  xsimp", [f"{t}|YO|xsimp_ms" for t in T1]),
    ("Table 1 PR  xsimp", [f"{t}|PR|xsimp_ms" for t in T1]),
    ("Table 1 PR  decl (incl. kernel)", [f"{t}|PR|decl_ms" for t in T1]),
    ("cancel  YO  tactic", [f"{c}|YO|tactic_ms" for c in NS]),
    ("cancel  PR  tactic", [f"{c}|PR|tactic_ms" for c in NS]),
    ("cancel  PR  decl (incl. kernel)", [f"{c}|PR|decl_ms" for c in NS]),
]
labels = list(d)
print(f"{'metric (sum of medians, ms)':34s}" + "".join(f"{l:>14s}" for l in labels))
for name, keys in rows:
    tb = total(base, keys)
    cells = []
    for l in labels:
        t = total(l, keys)
        cells.append("–" if t is None else (f"{t:.0f}" if l == base or not tb else f"{t:.0f} ({t / tb:.2f}×)"))
    print(f"{name:34s}" + "".join(f"{c:>14s}" for c in cells))

print("\nPer-N PR tactic time (ms):")
print(f"{'N':>5s}" + "".join(f"{l:>10s}" for l in labels))
for n in range(100, 900, 100):
    print(f"{n:5d}" + "".join(f"{(med(l, f'cancel{n}|PR|tactic_ms') or 0):10.0f}" for l in labels))
print("\nPer-N PR decl time incl. kernel (ms):")
for n in range(100, 900, 100):
    print(f"{n:5d}" + "".join(f"{(med(l, f'cancel{n}|PR|decl_ms') or 0):10.0f}" for l in labels))
