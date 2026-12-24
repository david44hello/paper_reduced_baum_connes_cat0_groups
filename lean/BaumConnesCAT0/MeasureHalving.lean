-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Halving

/-!
# Lemma 2.3: `C_MH ⊆ C_ODH`

The Perron weight of `T` is pushed forward to the image of `W` in `X`. The light set that measure-halving
gives there is pulled back, and its `3R`-neighbourhood in `W` keeps the norm of `T`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace BaumConnesCAT0

variable {X : Type*} [PseudoMetricSpace X] {β C₁ C₂ D₀ R₀ : ℝ}

/-- Lemma 2.3 for given constants, once `D(R) ≥ 72`. -/
theorem MHBound.odhBound (hX : MHBound X β C₁ C₂ D₀ R₀) (hC₂ : 0 ≤ C₂) (hD₀ : 1 ≤ D₀) {R₁ : ℝ}
    (h16 : 16 ≤ R₁) (hR₁ : R₀ ≤ R₁) (hD : ∀ R, R₁ ≤ R → 72 ≤ scaleD R) (Ccard : ℝ) :
    ODHBound X β C₁ Ccard C₂ D₀ R₁ := by
  classical
  intro R hR Δ hΔ hΔ' W _ _ _ _ _ ψ hψ hdiam T hT hprop
  have hR16 : 16 ≤ R := h16.trans hR
  have hR0 : 0 ≤ R := by linarith
  -- the diameter bound leaves room for `6 R`
  have hroom : 72 * R ≤ Δ := by
    have h1 : 72 * R ≤ D₀ * scaleD R * R := by
      have h2 := hD R hR
      have h3 : 1 * 72 ≤ D₀ * scaleD R := mul_le_mul hD₀ h2 (by norm_num) (by linarith)
      exact mul_le_mul_of_nonneg_right (by linarith) hR0
    linarith
  obtain ⟨π, hπ0, hπ1, hπ⟩ := exists_perron_weight hR0 T hT hprop
  set Y : Finset X := Finset.univ.image ψ with hY
  set ρ : X → ℝ := fun y => ∑ x with ψ x = y, π x with hρ
  have hpush : ∀ A : Finset X, A ⊆ Y → ∑ y ∈ A, ρ y = ∑ x with ψ x ∈ A, π x := by
    intro A _
    simp only [hρ, Finset.sum_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => by simp
  have hYsum : ∑ y ∈ Y, ρ y = 1 := by
    rw [hpush Y subset_rfl, ← hπ1]
    congr 1
    ext x; simp [hY]
  have hYcoe : (Y : Set X) = Set.range ψ := by simp [hY]
  obtain ⟨Y', hY'Y, hpos, hd, hlight⟩ := hX R (hR₁.trans hR) Δ hΔ hΔ' Y (Finset.univ_nonempty.image ψ)
    (by rwa [hYcoe]) ρ (fun y _ => Finset.sum_nonneg fun x _ => hπ0 x) hYsum
  obtain ⟨Z, hZ⟩ : ∃ Z : Set W, ∀ x, x ∈ Z ↔ ψ x ∈ Y' := ⟨{x | ψ x ∈ Y'}, fun _ => Iff.rfl⟩
  have hZsum : mass Finset.univ π Z = ∑ y ∈ Y', ρ y := by
    rw [hpush Y' hY'Y, mass_eq_filter]
    exact Finset.sum_congr (Finset.filter_congr fun x _ => hZ x) fun _ _ => rfl
  rw [← hZsum] at hpos hlight
  set M := Real.exp (C₂ * R / Real.log R ^ 2) with hM
  have hnear : mass Finset.univ π (near (2 * R) Z) ≤ M * mass Finset.univ π Z := by
    refine le_trans ?_ hlight
    rw [hpush _ (Finset.filter_subset _ _), mass_eq_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => hπ0 x
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨z, hz, hxz⟩ := hx
    refine ⟨by simp [hY], ?_⟩
    rw [← near_eq_cthickening (by linarith) Y'.finite_toSet]
    exact ⟨ψ z, (hZ z).1 hz, (hψ.dist_le_mul x z).trans (by simpa using hxz)⟩
  have hnorm := hπ Z M hpos hnear
  have hZne : Z.Nonempty := nonempty_of_mass_pos hpos
  refine ⟨near (3 * R) Z, hZne.mono (subset_near (by linarith) Z), ?_, ?_⟩
  · refine Metric.diam_le_of_forall_dist_le (by linarith) ?_
    rintro _ ⟨a, ⟨z, hz, haz⟩, rfl⟩ _ ⟨b, ⟨z', hz', hbz⟩, rfl⟩
    have h1 : dist (ψ z) (ψ z') ≤ Δ / 4 :=
      (Metric.dist_le_diam_of_mem Y'.finite_toSet.isBounded ((hZ z).1 hz) ((hZ z').1 hz')).trans hd
    have h2 : dist (ψ a) (ψ z) ≤ 3 * R := (hψ.dist_le_mul a z).trans (by simpa using haz)
    have h3 : dist (ψ b) (ψ z') ≤ 3 * R := (hψ.dist_le_mul b z').trans (by simpa using hbz)
    have h4 := dist_triangle4_right (ψ a) (ψ b) (ψ z) (ψ z')
    linarith
  · have hloss := lossExp_nonneg hC₂ hR0
    have hsqrt : √M ≤ M := by
      rw [Real.sqrt_le_left (Real.exp_pos _).le]
      have : 1 ≤ M := Real.one_le_exp hloss
      nlinarith
    calc Real.exp (-(C₂ * R / Real.log R ^ 2)) * ‖T‖
        ≤ Real.exp (-(C₂ * R / Real.log R ^ 2)) * (M * ‖compress (near (3 * R) Z) T‖) := by
          refine mul_le_mul_of_nonneg_left (hnorm.trans ?_) (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_right hsqrt (norm_nonneg _)
      _ = ‖compress (near (3 * R) Z) T‖ := by
          rw [← mul_assoc, hM, ← Real.exp_add]; simp

/-- **Lemma 2.3 for uniform families.** -/
theorem UniformMH.uniformODH {ι : Type*} {P : ι → Type*} [∀ i, PseudoMetricSpace (P i)]
    (h : UniformMH P) : UniformODH P := by
  intro β C₁ Ccard hβ hC₁ _
  obtain ⟨C₂, D₀, R₀, hC₂, hD₀, _, hP⟩ := h β C₁ hβ hC₁
  obtain ⟨R₁, hR₁, hD⟩ := exists_le_scaleD 72
  exact ⟨C₂, D₀, max R₀ R₁, hC₂, hD₀, hR₁.trans (le_max_right _ _), fun i =>
    (hP i).odhBound hC₂.le hD₀ (hR₁.trans (le_max_right _ _)) (le_max_left _ _)
      (fun R hR => hD R ((le_max_right _ _).trans hR)) Ccard⟩

/-- **Lemma 2.3.** Every space in `C_MH` belongs to `C_ODH`. -/
theorem lem_2_3 {X : Type*} [PseudoMetricSpace X] (h : MemMH X) : MemODH X :=
  (UniformMH.uniformODH (P := fun _ : Unit => X)
    (fun β C₁ hβ hC₁ => by simpa using h β C₁ hβ hC₁)).mem ()

end BaumConnesCAT0
