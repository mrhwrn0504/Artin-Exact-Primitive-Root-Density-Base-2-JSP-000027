import Lake
open Lake DSL

package artinFormalVerification

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

@[default_target] lean_lib ArtinFormalVerification

lean_lib OAI where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target] lean_lib ArtinTwo

@[default_target] lean_lib ArtinAllBases
