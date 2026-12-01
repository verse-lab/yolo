#!/usr/bin/env python3
"""Render benchmark results (bench/results/*.json) as markdown tables.
Usage: report.py [results-dir]"""
import json, sys
from pathlib import Path

D = Path(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).parent / "results")
T1 = ["linearInterp_spec", "bilinearInterp_spec", "incr_spec", "add_pointer_spec",
      "findIdx_spec", "findIdx_spec'", "array_exists_spec"]
PAPER = {"linearInterp_spec": (2205, 190, 483), "bilinearInterp_spec": (9283, 517, 912),
         "incr_spec": (163, 24, 87), "add_pointer_spec": (325, 54, 164), "findIdx_spec": (1700, 147, 1240),
         "findIdx_spec'": (102, 16, 77), "array_exists_spec": (2528, 256, 900)}
NS = range(100, 900, 100)


def med(d, k):
    v = d.get(k)
    return None if v is None else (v["median"] if isinstance(v, dict) else v)


def fmt(x):
    return "–" if x is None else f"{x:.0f}"


def table1(name, d):
    out = [f"### Table 1 — {name} (median ms of `xsimp'` time)", "",
           "| goal | XS | YO | PR | XS/(YO+PR) | paper XS/YO/PR |", "|---|---:|---:|---:|---:|---|"]
    rs = []
    for t in T1:
        xs, yo, pr = (med(d, f"{t}|{m}|xsimp_ms") for m in ("XS", "YO", "PR"))
        r = xs / (yo + pr) if None not in (xs, yo, pr) and yo + pr else None
        if r: rs.append(r)
        out.append(f"| {t} | {fmt(xs)} | {fmt(yo)} | {fmt(pr)} | {'' if r is None else f'{r:.2f}'} | "
                   f"{'/'.join(map(str, PAPER[t]))} |")
    if rs: out.append(f"| **average** | | | | **{sum(rs)/len(rs):.2f}** | 2.46 |")
    return "\n".join(out)


def cancel(name, d):
    out = [f"### Synthetic cancellation — {name} (median ms)", "",
           "| N | YO tactic | PR tactic | PR decl (incl. kernel) |", "|---:|---:|---:|---:|"]
    for n in NS:
        out.append(f"| {n} | {fmt(med(d, f'cancel{n}|YO|tactic_ms'))} | {fmt(med(d, f'cancel{n}|PR|tactic_ms'))}"
                   f" | {fmt(med(d, f'cancel{n}|PR|decl_ms'))} |")
    return "\n".join(out)


def load(p):
    return json.loads(p.read_text())


parts = []
for ver in ("v426", "v436"):
    if (D / f"{ver}_table1.json").exists():
        parts.append(table1(ver, load(D / f"{ver}_table1.json")))
    if (D / f"{ver}_cancel.json").exists():
        parts.append(cancel(ver, load(D / f"{ver}_cancel.json")))
for ab in sorted(D.glob("ab*.json")):
    for label, d in load(ab).items():
        parts.append(table1(f"{ab.stem}:{label}", d))
        parts.append(cancel(f"{ab.stem}:{label}", d))
print("\n\n".join(parts))
