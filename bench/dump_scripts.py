#!/usr/bin/env python3
"""Append an #eval that prints all recorded Yolo scripts to generated YO-only files,
run them, and write a normalised dump (for comparing implementations).
Usage: dump_scripts.py <project-root> <out.txt> <stem>...   (files from gen.py --modes YO)"""
import json, re, subprocess, sys
from pathlib import Path
DUMP_NEW = '''
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let m ← yoloTraceRef.get
  let keys := m.toList.map (·.1) |>.toArray.qsort (·.toString < ·.toString)
  for k in keys do
    for (s, i) in (m.getD k #[]).zipIdx do
      for (t, j) in s.zipIdx do
        let stx ← Lean.Elab.Command.liftTermElabM t.toSyntax
        Lean.logInfo m!"SCRIPT {k} {i} {j}: {stx}"
'''
DUMP = '''
#eval show Lean.Elab.Command.CommandElabM Unit from do
  let m ← tacticScriptRef.get
  let keys := m.toList.map (·.1) |>.toArray.qsort (·.toString < ·.toString)
  for k in keys do
    for (s, i) in (m.getD k #[]).zipIdx do
      for (t, j) in s.zipIdx do
        Lean.logInfo m!"SCRIPT {k} {i} {j}: {t}"
'''
root = Path(sys.argv[1]).resolve(); out = Path(sys.argv[2]); lines = []
core = root / "SPLean" / "Extra" / "Yolo" / "Core.lean"
if core.exists() and "yoloTraceRef" in core.read_text(): DUMP = DUMP_NEW
gendir = "gen"
args = sys.argv[3:]
if args and args[0] == "--gendir": gendir = args[1]; args = args[2:]
for stem in args:
    f = root / "bench" / gendir / f"{stem}.lean"
    src = f.read_text()
    if "SCRIPT {k}" not in src:
        f.write_text(src + "\n" + DUMP)
    p = subprocess.run(["lake", "env", "lean", "--json", str(f)], cwd=root, capture_output=True, text=True)
    for raw in p.stdout.splitlines():
        try: msg = json.loads(raw)
        except json.JSONDecodeError: continue
        d = msg.get("data", "")
        if d.startswith("SCRIPT"):
            lines.append(re.sub(r"\s+", " ", d))
        elif msg.get("severity") == "error":
            lines.append(f"ERROR {stem}:{msg['pos']['line']}: {d[:200]}")
out.write_text("\n".join(lines) + "\n")
print(f"{len(lines)} lines -> {out}")
