#!/usr/bin/env python3
"""Run generated benchmark files and collect timings.

Usage: run.py <project-root> <reps> <stem> [<stem> ...] [--out results.json]

Each stem is `bench/gen/<stem>.lean` (+ `.json` line map from gen.py).
Every file is run `reps` times in a fresh `lake env lean --json` process; we
record every metric per (bench, mode) and report the median.
"""
import json, re, statistics, subprocess, sys, time
from pathlib import Path

NUM = re.compile(r"(?:Last execution time: (\d+) ms|time: (\d+)\s*ms)")


def run_once(root: Path, stem: str):
    f = root / "bench" / "gen" / f"{stem}.lean"
    meta = json.loads((root / "bench" / "gen" / f"{stem}.json").read_text())
    bylines = {m["line"]: m for m in meta}
    t0 = time.monotonic()
    p = subprocess.run(["lake", "env", "lean", "--json", str(f)], cwd=root,
                       capture_output=True, text=True)
    wall = time.monotonic() - t0
    res, errors = {}, []
    for raw in p.stdout.splitlines():
        try:
            msg = json.loads(raw)
        except json.JSONDecodeError:
            continue
        ln = msg.get("pos", {}).get("line")
        if msg.get("severity") == "error":
            errors.append(f"{ln}: {msg.get('data', '')[:300]}")
        m = bylines.get(ln)
        if m is None:
            continue
        mm = NUM.search(msg.get("data", ""))
        if mm:
            val = int(mm.group(1) or mm.group(2))
            res[(m["bench"], m["mode"], m["metric"])] = val
    return res, errors, wall, p.returncode


def main():
    root = Path(sys.argv[1]).resolve()
    reps = int(sys.argv[2])
    rest = sys.argv[3:]
    out = root / "bench" / "results.json"
    if "--out" in rest:
        k = rest.index("--out"); out = Path(rest[k + 1]); rest = rest[:k] + rest[k + 2:]
    allres = {}
    for stem in rest:
        for r in range(reps):
            res, errs, wall, rc = run_once(root, stem)
            print(f"[{stem} rep {r+1}/{reps}] wall={wall:.1f}s rc={rc} metrics={len(res)} errors={len(errs)}",
                  flush=True)
            for e in errs[:5]:
                print("   ERR", e, flush=True)
            for k, v in res.items():
                allres.setdefault("|".join(k), []).append(v)
    summary = {k: dict(median=statistics.median(v), min=min(v), max=max(v), n=len(v), samples=v)
               for k, v in sorted(allres.items())}
    out.write_text(json.dumps(summary, indent=1))
    for k, s in summary.items():
        print(f"{k:55s} median={s['median']:>8} min={s['min']:>8} max={s['max']:>8} n={s['n']}")


if __name__ == "__main__":
    main()
