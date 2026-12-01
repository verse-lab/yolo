/-
`NWO` ("new xsimp") is the historical name of the Yolo implementation.
It now lives in `SPLean/Extra/Yolo/`:

* `Core.lean`           – operator tags, `hprop`, state, `Expr ⇄ hprop`, equality, `Eval`
* `Reconstruction.lean` – list-based soundness lemmas and script replay (`apply_script`)
* `Operators.lean`      – simplification behaviour of the standard operators
* `Main.lean`           – main loop, `hMain`, options
-/
import SPLean.Extra.Yolo.Main
