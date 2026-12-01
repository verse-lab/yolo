#!/usr/bin/env python3
"""Generate batch-runnable Yolo benchmark files.

Proof reconstruction (PR) replays tactic scripts that the unverified Yolo pass
recorded in a process-global `IO.Ref` keyed by declaration name.  In the editor
this works because the language server keeps the ref alive while you flip
`hsimp.yolo`; in batch mode we emulate it: every benchmark theorem is emitted
three times, in namespaces

    B_XS  -- hsimp.verify = true                    (old CFML-style xsimp)
    B_YO  -- hsimp.verify = false, hsimp.yolo = true  (Yolo, unverified)
    B_PR  -- hsimp.verify = false, hsimp.yolo = false (proof reconstruction)

and between the B_YO and B_PR copies an `#eval` copies the recorded scripts
from `...B_YO...` keys to the matching `...B_PR...` keys.

A sidecar JSON maps source lines of the generated file to (theorem, mode,
metric) so `run.py` can attribute Lean's info messages.

Usage: gen.py <project-root> [--modes XS,YO,PR] [--cancel 100,200,...]
"""
import json, random, re, sys
from pathlib import Path

TABLE1 = {  # file -> benchmark theorems (Table 1 of the paper)
    "SPLean/Experiments/BiLinInterp.lean": ["linearInterp_spec", "bilinearInterp_spec"],
    "SPLean/Experiments/Misc.lean": ["incr_spec", "add_pointer_spec", "findIdx_spec", "findIdx_spec'"],
    "SPLean/Experiments/array_findi.lean": ["array_exists_spec"],
}

SISYPHUS = {  # ports of https://github.com/verse-lab/sisyphus/tree/master/benchmarks
    "SPLean/Experiments/Sisyphus/ArrayExists.lean": ["array_exists_spec"],
    "SPLean/Experiments/Sisyphus/ArrayFoldi.lean": ["array_foldi_spec"],
    "SPLean/Experiments/Sisyphus/ArrayIsSorted.lean": ["array_is_sorted_spec"],
    "SPLean/Experiments/Sisyphus/FindMapi.lean": ["find_mapi_spec"],
    "SPLean/Experiments/Sisyphus/MakeRevList.lean": ["make_rev_list_spec"],
    "SPLean/Experiments/Sisyphus/SllOfArray.lean": ["sll_of_array_spec"],
    "SPLean/Experiments/Sisyphus/SllPartition.lean": ["sll_partition_spec"],
    "SPLean/Experiments/Sisyphus/StackFilter.lean": ["stack_filter_spec"],
    "SPLean/Experiments/Sisyphus/ArrayOfRevList.lean": ["array_of_rev_list_spec"],
    "SPLean/Experiments/Sisyphus/ArrayPartition.lean": ["array_partition_spec"],
    "SPLean/Experiments/Sisyphus/StackReverse.lean": ["stack_reverse_spec"],
    "SPLean/Experiments/Sisyphus/SeqToArray.lean": ["seq_to_array_spec"],
    "SPLean/Experiments/Sisyphus/TreeToArray.lean": ["tree_to_array_spec"],
}

MODE_OPTS = {
    "XS": ("true", "false"),
    "YO": ("false", "true"),
    "PR": ("false", "false"),
}

# Column-0 tokens that start a new top-level command (end a theorem block).
CMD = re.compile(r"^(lemma|theorem|def|lang_def|lang_def'|#|set_option|namespace|end|section|@\[|include|"
                 r"variable|macro|syntax|elab|open|noncomputable|abbrev|instance|structure|/-|import|"
                 r"attribute|private|omit|example|register|initialize|class|inductive)")

COPY_SCRIPTS = """#eval show IO Unit from do
  let m ← SCRIPTREF.get
  let mut m' := m
  for (k, v) in m.toList do
    let k' := Lean.Name.fromComponents (k.components.map fun c => if c == `B_YO then `B_PR else c)
    if k' != k then
      m' := m'.insert k' v
      currentPositionInTacticScriptRef.modify (·.insert k' 0)
  SCRIPTREF.set m'
"""


def script_ref(root: Path) -> str:
    """The global store of recorded certificates in this tree."""
    core = root / "SPLean" / "Extra" / "Yolo" / "Core.lean"
    return "yoloTraceRef" if core.exists() and "yoloTraceRef" in core.read_text() else "tacticScriptRef"


def find_block(lines, name):
    """Return (start, end) line indices [start, end) of theorem `name`,
    including directly preceding `@[..]`, `set_option .. in`, `include .. in`, `#time` lines."""
    pat = re.compile(r"^(lemma|theorem)\s+" + re.escape(name) + r"(\s|$)")
    hits = [i for i, l in enumerate(lines) if pat.match(l)]
    assert len(hits) == 1, (name, hits)
    s = hits[0]
    while s > 0 and re.match(r"^(@\[|set_option .* in\s*$|include .* in\s*$|#time\s*$)", lines[s - 1]):
        s -= 1
    e = hits[0] + 1
    while e < len(lines) and not (lines[e] and not lines[e][0].isspace() and CMD.match(lines[e])
                                  and not lines[e].startswith("--")):
        e += 1
    # do not swallow trailing prefix lines that belong to the next command
    while e > hits[0] + 1 and re.match(r"^(@\[|set_option .* in\s*$|include .* in\s*$|#time\s*$)", lines[e - 1]):
        e -= 1
    return s, e


def emit_copies(block, name, modes, out, meta, label, ref="tacticScriptRef"):
    """Append the mode copies of `block` to `out` (list of lines), recording metadata."""
    body = [x for l in block for x in l.split("\n") if x.strip() != "#time"]
    for mode in modes:
        if mode == "PR":
            out.extend(COPY_SCRIPTS.replace("SCRIPTREF", ref).rstrip("\n").split("\n"))
        v, y = MODE_OPTS[mode]
        out.append(f"namespace B_{mode}")
        out.append(f"set_option hsimp.verify {v} in")
        out.append(f"set_option hsimp.yolo {y} in")
        time_line = len(out) + 1  # 1-based line of the `#time` token
        out.append("#time")
        base = len(out)
        for k, l in enumerate(body):
            ln = base + k + 1
            st = l.strip()
            if st.startswith("get_xsimp_time"):
                meta.append(dict(line=ln, bench=label, mode=mode, metric="xsimp_ms"))
            elif st.startswith("end_time!"):
                meta.append(dict(line=ln, bench=label, mode=mode, metric="tactic_ms"))
        meta.append(dict(line=time_line, bench=label, mode=mode, metric="decl_ms"))
        out.extend(body)
        out.append(f"end B_{mode}")
        out.append("")


def add_opts(lines, opts):
    """Insert `set_option` lines after the last import."""
    k = max(i for i, l in enumerate(lines) if l.startswith("import ")) + 1
    # `#time` must cover the proof: elaborate theorem bodies synchronously
    sync = ["set_option Elab.async false"]
    return lines[:k] + sync + [f"set_option {o} {v}" for o, v in opts] + lines[k:]


def gen_table1(root: Path, outdir: Path, modes, opts=(), table=None, prefix="T1_"):
    files = []
    for rel, names in (table or TABLE1).items():
        lines = add_opts((root / rel).read_text().split("\n"), opts)
        blocks = sorted(((find_block(lines, n), n) for n in names), key=lambda t: t[0][0])
        out, meta, cur = [], [], 0
        for (s, e), n in blocks:
            out.extend(lines[cur:s])
            emit_copies(lines[s:e], n, modes, out, meta, n, script_ref(root))
            cur = e
        out.extend(lines[cur:])
        stem = prefix + Path(rel).stem
        (outdir / f"{stem}.lean").write_text("\n".join(out))
        (outdir / f"{stem}.json").write_text(json.dumps(meta, indent=1))
        files.append(stem)
    return files


CANCEL_HEADER = """import SPLean.Theories.WP1
import SPLean.Theories.Lang

open Theories
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
"""


def gen_cancel(outdir: Path, ns, modes, seed=2026, opts=(), ref="tacticScriptRef"):
    files = []
    for n in ns:
        rng = random.Random(seed + n)
        lhs = list(range(1, n + 1)); rhs = list(range(1, n + 1))
        rng.shuffle(lhs); rng.shuffle(rhs)
        binders = " ".join(f"H{i}" for i in range(1, n + 1))

        def stars(xs):
            rows = [" ∗ ".join(f"H{i}" for i in xs[k:k + 10]) for k in range(0, len(xs), 10)]
            return " ∗\n  ".join(rows)
        thm = [f"theorem q{n} ({binders} : hProp) :",
               "  " + stars(lhs), "  ==>", "  " + stars(rhs) + " := by",
               "  start_prove_with_nwo", "  start_time!", "  xsimp'", "  end_time!"]
        out = add_opts(CANCEL_HEADER.split("\n"), opts)
        meta = []
        emit_copies(thm, f"q{n}", modes, out, meta, f"cancel{n}", ref)
        stem = f"C_{n}"
        (outdir / f"{stem}.lean").write_text("\n".join(out))
        (outdir / f"{stem}.json").write_text(json.dumps(meta, indent=1))
        files.append(stem)
    return files


def main():
    root = Path(sys.argv[1]).resolve()
    args = sys.argv[2:]
    modes = ["XS", "YO", "PR"]
    cancel = []
    cancel_modes = ["YO", "PR"]
    t1 = True
    sis = False
    opts = []
    outname = "gen"
    i = 0
    while i < len(args):
        if args[i] == "--modes": modes = args[i + 1].split(","); i += 2
        elif args[i] == "--cancel": cancel = [int(x) for x in args[i + 1].split(",") if x]; i += 2
        elif args[i] == "--cancel-modes": cancel_modes = args[i + 1].split(","); i += 2
        elif args[i] == "--no-table1": t1 = False; i += 1
        elif args[i] == "--sisyphus": sis = True; i += 1
        elif args[i] == "--opt": opts.append(tuple(args[i + 1].split("=", 1))); i += 2
        elif args[i] == "--outdir": outname = args[i + 1]; i += 2
        else: raise SystemExit(f"unknown arg {args[i]}")
    outdir = root / "bench" / outname
    outdir.mkdir(parents=True, exist_ok=True)
    files = ((gen_table1(root, outdir, modes, opts) if t1 else []) +
             (gen_table1(root, outdir, modes, opts, SISYPHUS, "S_") if sis else []) +
             gen_cancel(outdir, cancel, cancel_modes, opts=opts, ref=script_ref(root)))
    print("\n".join(files))


if __name__ == "__main__":
    main()
