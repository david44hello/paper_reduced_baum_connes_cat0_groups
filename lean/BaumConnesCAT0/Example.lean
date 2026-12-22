-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Partition
public import BaumConnesCAT0.Products

/-!
# The hypotheses hold together: Euclidean spaces

The real line belongs to `C_MH`, so by Lemma 2.3 to `C_ODH`, and by Theorem 4.1 every Euclidean space does.
These spaces are unbounded in positive dimension. For `β > 1` the interval for `Δ` in Definition 2.2 is
nonempty for all large `R`, so the definition is not empty there.
-/

@[expose] public section

open Filter

namespace BaumConnesCAT0

theorem memODH_real : MemODH ℝ := lem_2_3 memMH_real

/-- The Euclidean plane, as a product of two lines. -/
theorem memODH_plane : MemODH (WithLp 2 (ℝ × ℝ)) := thm_4_1 memODH_real memODH_real

/-- Euclidean space of any dimension. -/
theorem memODH_euclideanSpace (n : ℕ) : MemODH (EuclideanSpace ℝ (Fin n)) :=
  thm_4_1_finite fun _ => memODH_real

theorem euclideanSpace_unbounded (n : ℕ) :
    ¬ Bornology.IsBounded (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
  NormedSpace.unbounded_univ ℝ _

/-- For `β > 1`, `C₁ ≥ 1` and `D₀ ≥ 1`, the interval `[D₀ D(R) R, C₁ R^β]` for `Δ` is nonempty for all large `R`. -/
theorem range_nonempty {β C₁ : ℝ} (hβ : 1 < β) (hC₁ : 1 ≤ C₁) {D₀ : ℝ} (hD₀ : 1 ≤ D₀) :
    ∀ᶠ R in atTop, D₀ * scaleD R * R ≤ C₁ * R ^ β := by
  have hlittle := (isLittleO_log_rpow_atTop (sub_pos.2 hβ)).bound (inv_pos.2 (zero_lt_one.trans_le hD₀))
  have hlog := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1
  filter_upwards [hlittle, hlog, eventually_ge_atTop (16 : ℝ)] with R h1 h2 h3
  have hR0 : 0 < R := by linarith
  have h2' : 1 ≤ Real.log (Real.log R) := h2
  have hlogpos : 0 < Real.log R := Real.log_pos (by linarith)
  have h4 : scaleD R ≤ Real.log R := by
    calc scaleD R ≤ Real.log (Real.log R) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h2' (by norm_num)
      _ = Real.log (Real.log R) := Real.rpow_one _
      _ ≤ Real.log R := (Real.log_le_sub_one_of_pos hlogpos).trans (by linarith)
  rw [Real.norm_of_nonneg hlogpos.le, Real.norm_of_nonneg (Real.rpow_nonneg hR0.le _)] at h1
  have h5 : D₀ * Real.log R ≤ R ^ (β - 1) := by
    have h6 := mul_le_mul_of_nonneg_left h1 (zero_le_one.trans hD₀)
    rwa [← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul] at h6
  have h7 : R ^ β = R ^ (β - 1) * R := by
    rw [← Real.rpow_add_one hR0.ne']; congr 1; ring
  calc D₀ * scaleD R * R ≤ R ^ (β - 1) * R := by
        refine mul_le_mul_of_nonneg_right (le_trans ?_ h5) hR0.le
        exact mul_le_mul_of_nonneg_left h4 (zero_le_one.trans hD₀)
    _ = R ^ β := h7.symm
    _ ≤ C₁ * R ^ β := le_mul_of_one_le_left (Real.rpow_nonneg hR0.le _) hC₁

end BaumConnesCAT0
