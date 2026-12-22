-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Definitions

/-!
# The classes `C_MH` and `C_ODH` (Definition 2.2)

`ℓ²(W)` for a finite set `W` is Euclidean space with coordinates in `W`. An entrywise nonnegative
operator on it is a matrix `T : Matrix W W ℝ` with `0 ≤ T y x`, and `‖T‖` is its operator norm for the
Euclidean norm (the scoped instance `Matrix.Norms.L2Operator` of Mathlib). For a real matrix this is also
the operator norm on complex `ℓ²(W)`, see `norm_map_ofReal` in `Operator.lean`.

The definitions are stated for pseudometric spaces `X`. Every metric space is one.

The definitions that the compared theorems need stand in `Definitions.lean`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace BaumConnesCAT0

/-- A family of spaces that belongs uniformly to `C_MH` (Definition 2.2 (3)). -/
def UniformMH {ι : Type*} (P : ι → Type*) [∀ i, PseudoMetricSpace (P i)] : Prop :=
  ∀ β C₁ : ℝ, 1 ≤ β → 1 ≤ C₁ →
    ∃ C₂ D₀ R₀ : ℝ, 0 < C₂ ∧ 1 ≤ D₀ ∧ 16 ≤ R₀ ∧ ∀ i, MHBound (P i) β C₁ C₂ D₀ R₀

end BaumConnesCAT0
