import Lake
open Lake DSL

package «SeparableBounds» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`pp.unicode.fun, true⟩
  ]

require verso from git
  "https://github.com/leanprover/verso" @ "v4.31.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.31.0"

@[default_target]
lean_lib «SeparableBounds» where
