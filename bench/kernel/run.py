#!/usr/bin/env python3
"""Kernel-cost experiment (SPLean/Experiments/KernelCost.lean).
For each variant and N, generates `sep [H..] ==> sep [H..]`, checks it with the
profiler (kernel = "type checking") and measures the proof-term size (tree / DAG).
Usage: python3 bench/kernel/run.py [N ...]   (from the repository root)"""
import random, re, subprocess, sys, json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]; OUT = ROOT / "bench" / "kernel" / "gen"
OUT.mkdir(parents=True, exist_ok=True)
NS = [int(a) for a in sys.argv[1:]] or [100, 200, 400, 800]
VARIANTS = {"A_split": ("kc_split", True), "A0_aligned": ("kc_aligned", False),
            "B_let": ("kc_let", False), "C_reflection": ("kc_refl", True),
            "C_reflection_aligned": ("kc_refl", False), "D_tree": ("kc_tree", True)}

def goal(n, shuffle):
    rng = random.Random(2026 + n)
    lhs = list(range(1, n + 1)); rhs = list(range(1, n + 1))
    rng.shuffle(lhs)
    if shuffle: rng.shuffle(rhs)
    else: rhs = lhs[:]
    return lhs, rhs

def source(n, tac, shuffle, as_def):
    lhs, rhs = goal(n, shuffle)
    hs = " ".join(f"H{i}" for i in range(1, n + 1))
    L = " :: ".join(f"H{i}" for i in lhs) + " :: []"; R = " :: ".join(f"H{i}" for i in rhs) + " :: []"
    kw = "noncomputable def" if as_def else "theorem"
    s = f"""import SPLean.Experiments.KernelCost
open KernelCost
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

{kw} t ({hs} : hProp) : sep ({L}) ==> sep ({R}) := by {tac}
"""
    if as_def:
        s += """
open Lean in
#eval show MetaM Unit from do
  let some ci := (← getEnv).find? `t | throwError "missing"
  let v ← instantiateMVars ci.value!
  IO.println s!"SIZE tree={v.sizeWithoutSharing} dag={← v.numObjs}"
"""
    return s

def lean(path):
    return subprocess.run(["lake", "env", "lean", "-Dprofiler=true", "-Dprofiler.threshold=1", str(path)],
                          cwd=ROOT, capture_output=True, text=True).stdout

ONLY = [v for v in VARIANTS if v in __import__("os").environ.get("ONLY", ",".join(VARIANTS)).split(",")]
res = json.loads((ROOT / "bench" / "results" / "kernel_cost.json").read_text()) if (ROOT / "bench" / "results" / "kernel_cost.json").exists() else {}
for name, (tac, shuffle) in ((k, VARIANTS[k]) for k in ONLY):
    for n in NS:
        f = OUT / f"{name}_{n}.lean"; f.write_text(source(n, tac, shuffle, False))
        out = lean(f)
        err = [l for l in out.splitlines() if "error" in l]
        m = re.search(r"type checking took ([\d.]+)(m?s)", out)
        kernel = None if not m else float(m.group(1)) / (1000 if m.group(2) == "ms" else 1)
        g = OUT / f"{name}_{n}_size.lean"; g.write_text(source(n, tac, shuffle, True))
        sz = re.search(r"SIZE tree=(\d+) dag=(\d+)", lean(g))
        res[f"{name}|{n}"] = dict(kernel_s=kernel, tree=int(sz.group(1)) if sz else None,
                                 dag=int(sz.group(2)) if sz else None, errors=err[:2])
        print(f"{name:13s} N={n:4d} kernel={kernel} s  tree={res[f'{name}|{n}']['tree']}  "
              f"dag={res[f'{name}|{n}']['dag']}  {'ERR ' + err[0][:120] if err else ''}", flush=True)
(ROOT / "bench" / "results" / "kernel_cost.json").write_text(json.dumps(res, indent=1))
