import Lake
open Lake DSL

package «drt_coding_invariants» where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.14.0"

@[default_target]
lean_lib «DRT_W2_Theorems» where
  roots := #[`DRT_W2_Theorems]
