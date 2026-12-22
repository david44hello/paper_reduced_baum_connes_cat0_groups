-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Definitions
public import BaumConnesCAT0.WordSpace
public import BaumConnesCAT0.SpacesDefs

/-!
# Convolution growth, geometric actions, and the cited partitions

These are the notions in the statement of Theorem 2.5. `λ(f)` is the left regular convolution operator on
`ℓ²(Γ)`, and `C_w(R)` is the supremum of its norm over all `f` that are supported in the ball of radius `R` and
have `ℓ²`-norm one.

The definitions that the compared theorems need stand in `Definitions.lean`.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace BaumConnesCAT0

section regular
variable {Γ : Type*} [Group Γ]

@[simp] theorem translate_apply (g : Γ) (ξ : EllTwo Γ) (x : Γ) : translate g ξ x = ξ (g⁻¹ * x) := rfl

end regular

end BaumConnesCAT0
