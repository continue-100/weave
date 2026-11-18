import Lake
open Lake DSL

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.35.0"

package «mwac» where
  version := v!"0.1.0"

@[default_target]
lean_lib «MWAC» where
  roots := #[`MWAC]

@[default_target]
lean_lib «Weave» where
  roots := #[`Weave]
