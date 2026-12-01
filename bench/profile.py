#!/usr/bin/env python3
"""Per-step profile of proof reconstruction.
Usage: profile.py <root> <outdir> <stem>... [-- gen.py args]
Generates YO+PR copies with `hsimp.prProfile`, appends `#yolo_prof`, runs each
file and prints the accumulated time per reconstruction step kind."""
import json, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
root = Path(sys.argv[1]).resolve(); outdir = sys.argv[2]
rest = sys.argv[3:]
genargs = []
if "--" in rest:
    k = rest.index("--"); genargs = rest[k + 1:]; rest = rest[:k]
subprocess.run(["python3", str(HERE / "gen.py"), str(root), "--outdir", outdir, "--modes", "YO,PR",
                "--opt", "hsimp.prProfile=true"] + genargs, check=True, capture_output=True)
for stem in rest:
    f = root / "bench" / outdir / f"{stem}.lean"
    src = f.read_text()
    if "#yolo_prof" not in src:
        f.write_text(src + "\n#yolo_prof\n")
    p = subprocess.run(["lake", "env", "lean", "--json", str(f)], cwd=root, capture_output=True, text=True)
    for raw in p.stdout.splitlines():
        try: msg = json.loads(raw)
        except json.JSONDecodeError: continue
        if msg.get("data", "").startswith("YOLOPROF"):
            print(f"== {stem}\n" + msg["data"].split("\n", 1)[1])
        elif msg.get("severity") == "error":
            print(f"ERROR {stem}:{msg['pos']['line']}: {msg['data'][:200]}")
