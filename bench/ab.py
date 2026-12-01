#!/usr/bin/env python3
"""Interleaved A/B benchmark: for each repetition, run every configuration once
(in a rotating order), so that machine drift affects all configurations equally.

Usage: ab.py [--gen "<gen.py args>"] <reps> <out.json> <label>=<root>:<gendir>[:<opt>=<v>,...] ...
(default gen.py args: Table 1 + cancellation N=100..800)
Each configuration's files are generated with gen.py into <root>/bench/<gendir>."""
import json, statistics, subprocess, sys, time
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import run as R

argv = sys.argv[1:]
genargs = ["--cancel", "100,200,300,400,500,600,700,800"]
if argv[0] == "--gen":
    genargs = argv[1].split(); argv = argv[2:]
reps = int(argv[0]); out = Path(argv[1])
configs = []
for spec in argv[2:]:
    label, rest = spec.split("=", 1)
    parts = rest.split(":")
    root, gendir = Path(parts[0]).resolve(), parts[1]
    opts = parts[2].split(",") if len(parts) > 2 and parts[2] else []
    args = ["python3", str(HERE / "gen.py"), str(root), "--outdir", gendir] + genargs
    for o in opts: args += ["--opt", o]
    stems = subprocess.run(args, capture_output=True, text=True, check=True).stdout.split()
    configs.append((label, root, gendir, stems))

def run_stem(root, gendir, stem):
    f = root / "bench" / gendir / f"{stem}.lean"
    meta = json.loads((root / "bench" / gendir / f"{stem}.json").read_text())
    by = {m["line"]: m for m in meta}
    p = subprocess.run(["lake", "env", "lean", "--json", str(f)], cwd=root, capture_output=True, text=True)
    res, errs = {}, 0
    for raw in p.stdout.splitlines():
        try: msg = json.loads(raw)
        except json.JSONDecodeError: continue
        if msg.get("severity") == "error": errs += 1
        m = by.get(msg.get("pos", {}).get("line"))
        mm = m and R.NUM.search(msg.get("data", ""))
        if mm: res[(m["bench"], m["mode"], m["metric"])] = int(mm.group(1) or mm.group(2))
    return res, errs

data = {}
for r in range(reps):
    order = configs[r % len(configs):] + configs[:r % len(configs)]
    for label, root, gendir, stems in order:
        t0 = time.monotonic(); nerr = 0
        for stem in stems:
            res, e = run_stem(root, gendir, stem); nerr += e
            for k, v in res.items(): data.setdefault(label, {}).setdefault("|".join(k), []).append(v)
        print(f"rep {r+1}/{reps} {label}: {time.monotonic()-t0:.0f}s errors={nerr}", flush=True)
        out.write_text(json.dumps({l: {k: dict(median=statistics.median(v), samples=v) for k, v in d.items()}
                                   for l, d in data.items()}, indent=1))
