import Lake
open Lake DSL

package neumann_tensor_power_polya where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"

@[default_target] lean_lib NeumannTensorPowerPolya
