-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Recursion

/-!
# Finite families and unions of families are uniform
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace BaumConnesCAT0

/-- The bound survives larger constants. -/
theorem ODHBound.mono {X : Type*} [PseudoMetricSpace X] {β C₁ Ccard C₂ D₀ R₀ C₂' D₀' R₀' : ℝ}
    (h : ODHBound X β C₁ Ccard C₂ D₀ R₀) (h16 : 16 ≤ R₀) (hC : C₂ ≤ C₂') (hD : D₀ ≤ D₀') (hR : R₀ ≤ R₀') :
    ODHBound X β C₁ Ccard C₂' D₀' R₀' := by
  intro R hR' Δ hΔ hΔ' W _ _ _ _ hcard ψ hψ hdiam T hT hprop
  have hR16 : 16 ≤ R := h16.trans (hR.trans hR')
  have h1 : D₀ * scaleD R * R ≤ Δ := by
    refine le_trans ?_ hΔ
    have := scaleD_nonneg hR16
    gcongr
  obtain ⟨W', hne, hd, hn⟩ := h R (hR.trans hR') Δ h1 hΔ' W hcard ψ hψ hdiam T hT hprop
  refine ⟨W', hne, hd, le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)) hn⟩
  have : C₂ * R / Real.log R ^ 2 ≤ C₂' * R / Real.log R ^ 2 := by gcongr
  linarith

/-- Finitely many members of `C_ODH` form a uniform family. -/
theorem uniformODH_of_finite {ι : Type*} [Finite ι] {P : ι → Type*} [∀ i, PseudoMetricSpace (P i)]
    (h : ∀ i, MemODH (P i)) : UniformODH P := by
  classical
  have _ := Fintype.ofFinite ι
  intro β C₁ Ccard hβ hC₁ hCc
  choose c d r hc hd hr hP using fun i => h i β C₁ Ccard hβ hC₁ hCc
  have hle : ∀ (f : ι → ℝ), (∀ i, 0 ≤ f i) → ∀ i, f i ≤ ∑ j, f j := fun f hf i =>
    Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)
  have hc0 : ∀ i, 0 ≤ c i := fun i => (hc i).le
  have hd0 : ∀ i, 0 ≤ d i := fun i => zero_le_one.trans (hd i)
  have hr0 : ∀ i, 0 ≤ r i := fun i => by linarith [hr i]
  refine ⟨1 + ∑ i, c i, 1 + ∑ i, d i, 16 + ∑ i, r i, ?_, ?_, ?_, fun i =>
    (hP i).mono (hr i) (by linarith [hle c hc0 i]) (by linarith [hle d hd0 i]) (by linarith [hle r hr0 i])⟩
  · linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hc0 i]
  · linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hd0 i]
  · linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hr0 i]

/-- A family that is indexed through a uniform family is uniform. -/
theorem UniformODH.comp {ι κ : Type*} {P : κ → Type*} [∀ k, PseudoMetricSpace (P k)] (h : UniformODH P)
    (e : ι → κ) : UniformODH fun i => P (e i) := by
  intro β C₁ Ccard hβ hC₁ hCc
  obtain ⟨c, d, r, hc, hd, hr, hP⟩ := h β C₁ Ccard hβ hC₁ hCc
  exact ⟨c, d, r, hc, hd, hr, fun i => hP (e i)⟩

/-- Isometric copies of members of a uniform family form a uniform family. -/
theorem UniformODH.of_isometry {ι κ : Type*} {P : κ → Type*} [∀ k, PseudoMetricSpace (P k)] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] (h : UniformODH P)
    (hX : ∀ i, ∃ (k : κ) (f : X i → P k), Isometry f) : UniformODH X := by
  intro β C₁ Ccard hβ hC₁ hCc
  obtain ⟨c, d, r, hc, hd, hr, hP⟩ := h β C₁ Ccard hβ hC₁ hCc
  refine ⟨c, d, r, hc, hd, hr, fun i => ?_⟩
  obtain ⟨k, f, hf⟩ := hX i
  exact (hP k).of_isometry hf

/-- The members of either of two uniform families form a uniform family: every `X i` is an isometric copy of
a member of `P` or of `Q`. -/
theorem UniformODH.union {ι κ μ : Type*} {P : κ → Type*} [∀ k, PseudoMetricSpace (P k)] {Q : μ → Type*}
    [∀ k, PseudoMetricSpace (Q k)] {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)] (hP : UniformODH P)
    (hQ : UniformODH Q)
    (hX : ∀ i, (∃ (k : κ) (f : X i → P k), Isometry f) ∨ ∃ (k : μ) (f : X i → Q k), Isometry f) :
    UniformODH X := by
  intro β C₁ Ccard hβ hC₁ hCc
  obtain ⟨c, d, r, hc, hd, hr, hP⟩ := hP β C₁ Ccard hβ hC₁ hCc
  obtain ⟨c', d', r', hc', hd', hr', hQ⟩ := hQ β C₁ Ccard hβ hC₁ hCc
  refine ⟨max c c', max d d', max r r', hc.trans_le (le_max_left _ _), hd.trans (le_max_left _ _),
    hr.trans (le_max_left _ _), fun i => ?_⟩
  rcases hX i with ⟨k, f, hf⟩ | ⟨k, f, hf⟩
  · exact ((hP k).of_isometry hf).mono hr (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)
  · exact ((hQ k).of_isometry hf).mono hr' (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)

end BaumConnesCAT0
