-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Defs

/-!
# Growth of the scale functions

`D(R) = (log log R)^{1/4}` tends to infinity, and `R / (log R)²` does too, so that the loss
`exp (C R / (log R)²)` finally exceeds every constant.
-/

@[expose] public section

open Filter Topology

namespace BaumConnesCAT0

theorem scaleD_nonneg {R : ℝ} (hR : 16 ≤ R) : 0 ≤ scaleD R := by
  refine Real.rpow_nonneg (Real.log_nonneg ?_) _
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

theorem tendsto_scaleD : Tendsto scaleD atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)

/-- From some radius on, `D(R)` exceeds a given constant. -/
theorem exists_le_scaleD (M : ℝ) : ∃ R₀ : ℝ, 16 ≤ R₀ ∧ ∀ R, R₀ ≤ R → M ≤ scaleD R := by
  obtain ⟨R₁, h⟩ := (tendsto_scaleD.eventually_ge_atTop M).exists_forall_of_atTop
  exact ⟨max 16 R₁, le_max_left _ _, fun R hR => h R ((le_max_right _ _).trans hR)⟩

/-- The exponent `R / (log R)²`. -/
theorem lossExp_nonneg {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) : 0 ≤ C * R / Real.log R ^ 2 := by positivity

theorem tendsto_lossExp : Tendsto (fun R : ℝ => R / Real.log R ^ 2) atTop atTop := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  simp only [one_mul, add_zero] at h
  have h2 : Tendsto (fun R : ℝ => Real.log R ^ 2 / R) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨h, ?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
    have := Real.log_pos hR
    exact Set.mem_Ioi.2 (by positivity)
  refine (h2.inv_tendsto_nhdsGT_zero).congr fun R => ?_
  simp

/-- From some radius on, `exp (R / (log R)²)` exceeds a given constant. -/
theorem exists_le_exp_loss (M : ℝ) :
    ∃ R₀ : ℝ, 16 ≤ R₀ ∧ ∀ R, R₀ ≤ R → M ≤ Real.exp (1 * R / Real.log R ^ 2) := by
  obtain ⟨R₁, h⟩ := ((Real.tendsto_exp_atTop.comp tendsto_lossExp).eventually_ge_atTop M).exists_forall_of_atTop
  refine ⟨max 16 R₁, le_max_left _ _, fun R hR => ?_⟩
  rw [one_mul]
  exact h R ((le_max_right _ _).trans hR)

end BaumConnesCAT0
