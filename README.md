# Yolo: Simplifier

Lean **v4.36.0**, Mathlib **v4.36.0**. `lean-ssr` has no upstream release for this
version; a ported copy is vendored in `vendor/lean-ssr`.

## Building SPLean

```
lake exe cache get; lake build
```

## Running Experiments

All experiments are located in `SPLean/Experiments`.
Yolo is implemented in `SPLean/Extra/Yolo/` (`NWO.lean` re-exports it):

| file | contents |
|---|---|
| `Core.lean` | operator tags (Data Types à la Carte), `hprop`, state, `Expr ⇄ hprop`, equality, `Eval` |
| `Operators.lean` | simplification behaviour of the standard operators |
| `Reconstruction.lean` | list-based soundness lemmas used for proof reconstruction |
| `FastReplay.lean`, `SymReplay.lean` | `apply_script` (proof reconstruction), incl. the `SymM` replay |
| `SymSupport.lean` | `SymM` integration (hash-consing, lifting into `TacticM`) |
| `Main.lean` | main loop, `hMain`, options |

- To run the old automation (foundational, Ltac-style `xsimp`):

    ```
    set_option hsimp.verify true
    set_option hsimp.yolo true
    ```

- To run the new automation, first execute the fast untrusted automation phase:

    ```
    set_option hsimp.verify false
    set_option hsimp.yolo true
    ```

- Then, run proof reconstruction:

    ```
    set_option hsimp.verify false
    set_option hsimp.yolo false
    ```

Additional options:

- `hsimp.prMode` — proof reconstruction: `1` (default) builds the proof terms
  directly in `SymM` (structural `sep_norm`, split-form lemmas, hash-consed literal
  lists; other steps fall back to tactics), `0` replays the recorded certificate as
  tactics (as in the ITP'26 paper).
- `hsimp.eqMode` — equality checks in the unverified phase: `1` (default) structural
  fast path, `2` `SymM` (hash-consed, pointer equality), `0` `isDefEq` (as in the
  paper). All modes record identical certificates. Mode 1 is 2.4× faster than mode 0
  on large heaps; mode 2 is ~7% slower than mode 1 (`bench/results/eqmode.json`).
- Ablation switches for `prMode = 1`: `hsimp.prLemma` (`0` split form, `1` original
  index lemmas built as direct terms, `2` split form over `List.append`),
  `hsimp.prShare` (hash-consing, off by default: no measurable benefit), `hsimp.prSepNorm` (structural `sep_norm`).
- `hsimp.prProfile` + `#yolo_prof`: time per reconstruction step kind.

To view the time spent on simplification automation, hover your cursor over `get_xsimp_time` to see the recorded duration.

## Benchmarks (`bench/`)

Proof reconstruction replays scripts recorded (in a process-global reference) by the
unverified phase; in the editor this works across re-elaborations. For batch runs,
`bench/gen.py` emits every benchmark theorem three times (`B_XS`: old xsimp, `B_YO`:
Yolo unverified, `B_PR`: proof reconstruction) and hands the recorded scripts from
the `B_YO` to the `B_PR` copy.

```
bench/bench.sh <root> <out-prefix> [t1-reps] [cancel-reps] [Ns] [--opt hsimp.prMode=1 ...]
bench/ab.py <reps> <out.json> label=<root>:<gendir>[:opt=v,...] ...   # interleaved A/B
bench/report.py                                                        # markdown tables
```

- Table 1 of the paper: `SPLean/Experiments/{BiLinInterp,Misc,array_findi}.lean`
- synthetic cancellation `∗ᵢHᵢ ⊢ ∗ᵢHᵢ` (both sides shuffled): generated, N = 100…800
- Sisyphus ports (`--sisyphus`): `SPLean/Experiments/Sisyphus/`

## Sisyphus benchmarks

Ports of https://github.com/verse-lab/sisyphus/tree/master/benchmarks to SPLean live
in `SPLean/Experiments/Sisyphus/` (`Common.lean`: shared lemmas; `Sll.lean`:
heap-allocated singly linked lists). Higher-order combinators (`until_upto`,
`array_iteri`, `List.fold_left`) are rendered as `for`/`while` loops; options are
encoded as values (`none ↦ ()`).
