import Lake
open Lake DSL

package splean where
  -- Settings applied to both builds and interactive editing
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩ -- pretty-prints `fun a ↦ b`
  ]

  -- add any additional package configuration options here

-- require batteries from
--    git "https://github.com/leanprover-community/batteries" @ "v4.25.0"
require mathlib from
    git "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"
-- require loogle from git "https://github.com/nomeata/loogle.git" @ "master"
-- lean-ssr has no upstream v4.36 release; vendored and ported in ./vendor/lean-ssr
require ssreflect from "vendor" / "lean-ssr"

@[default_target]
lean_lib SPLean {
  --precompileModules := true
}
