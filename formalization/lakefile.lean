import Lake
open Lake DSL

package artinFormalVerification

require mathlib from "./mathlib_src"

lean_lib ArtinFormalVerification

lean_lib OAI where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target] lean_lib ArtinTwo

lean_lib ArtinAllBases
