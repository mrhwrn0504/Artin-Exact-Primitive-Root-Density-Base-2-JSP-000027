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

lean_lib ArtinTools where
  srcDir := "../scripts"
  globs := #[Glob.submodules `ArtinTools]

lean_exe audit_lean_sources where
  srcDir := "../scripts"
  root := `audit_lean_sources

lean_exe build_proofs where
  srcDir := "../scripts"
  root := `build_proofs

lean_exe replay_local where
  srcDir := "../scripts"
  root := `replay_local
