-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Operator
public import BaumConnesCAT0.Scale

/-!
# Using operator diameter-halving

`ODHBound.step` applies the definition to a subset of a finite space in any universe, and `ODHBound.iterate`
applies it several times. `uniformODH_of_dist_le` is the last sentence of Definition 2.2 (3).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace BaumConnesCAT0

variable {X : Type*} [PseudoMetricSpace X] {β C₁ Ccard C₂ D₀ R₀ : ℝ}

/-- One application of the definition to a nonempty subset `S` of `W`. -/
theorem ODHBound.step (hX : ODHBound X β C₁ Ccard C₂ D₀ R₀) {R Δ : ℝ} (hR : R₀ ≤ R)
    (hΔ : D₀ * scaleD R * R ≤ Δ) (hΔ' : Δ ≤ C₁ * R ^ β)
    {W : Type*} [Fintype W] [DecidableEq W] [PseudoMetricSpace W]
    (hcard : (Fintype.card W : ℝ) ≤ Real.exp (Ccard * R ^ β))
    {ψ : W → X} (hψ : LipschitzWith 1 ψ) {T : Matrix W W ℝ} (hT : ∀ y x, 0 ≤ T y x)
    (hprop : ∀ y x, R < dist y x → T y x = 0) {S : Set W} (hS : S.Nonempty)
    (hdiam : Metric.diam (ψ '' S) ≤ Δ) :
    ∃ S' ⊆ S, S'.Nonempty ∧ Metric.diam (ψ '' S') ≤ Δ / 3 ∧
      Real.exp (-(C₂ * R / Real.log R ^ 2)) * ‖compress S T‖ ≤ ‖compress S' T‖ := by
  classical
  let V : Type := Shrink.{0} S
  let e : V ≃ S := (equivShrink.{0} S).symm
  let f : V → W := fun v => (e v : W)
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hrange : Set.range f = S := by
    ext w; constructor
    · rintro ⟨v, rfl⟩; exact (e v).2
    · intro hw; exact ⟨e.symm ⟨w, hw⟩, by simp [f]⟩
  let _ : Fintype V := Fintype.ofFinite V
  have _ : Nonempty V := ⟨e.symm ⟨hS.some, hS.some_mem⟩⟩
  let _ : PseudoMetricSpace V := PseudoMetricSpace.induced f inferInstance
  have hfd : ∀ v v' : V, dist v v' = dist (f v) (f v') := fun _ _ => rfl
  have hcardV : (Fintype.card V : ℝ) ≤ Real.exp (Ccard * R ^ β) := by
    refine le_trans ?_ hcard
    exact_mod_cast Fintype.card_le_of_injective f hf
  have hψf : LipschitzWith 1 (ψ ∘ f) := by
    refine LipschitzWith.mk_one fun v v' => ?_
    simpa [hfd] using hψ.dist_le_mul (f v) (f v')
  have hdiamV : Metric.diam (Set.range (ψ ∘ f)) ≤ Δ := by rwa [Set.range_comp, hrange]
  obtain ⟨V', hne, hd, hn⟩ := hX R hR Δ hΔ hΔ' V hcardV (ψ ∘ f) hψf hdiamV (T.submatrix f f)
    (fun y x => hT _ _) (fun y x h => hprop _ _ h)
  refine ⟨f '' V', ?_, hne.image f, ?_, ?_⟩
  · rw [← hrange]; exact Set.image_subset_range _ _
  · rwa [← Set.image_comp]
  · rwa [norm_submatrix hf, hrange, norm_compress_submatrix hf] at hn

/-- Several applications of the definition: after `N` steps the diameter is at most `η`, if `η` is at least
`D₀ D(R) R` and at least `Δ / 3^N`. -/
theorem ODHBound.iterate (hX : ODHBound X β C₁ Ccard C₂ D₀ R₀) (hC : 0 ≤ C₂) {R : ℝ} (hR : R₀ ≤ R)
    (hR0 : 0 ≤ R) {W : Type*} [Fintype W] [DecidableEq W] [PseudoMetricSpace W]
    (hcard : (Fintype.card W : ℝ) ≤ Real.exp (Ccard * R ^ β))
    {ψ : W → X} (hψ : LipschitzWith 1 ψ) {T : Matrix W W ℝ} (hT : ∀ y x, 0 ≤ T y x)
    (hprop : ∀ y x, R < dist y x → T y x = 0) {η : ℝ} (hη : D₀ * scaleD R * R ≤ η) (N : ℕ) :
    ∀ {Δ : ℝ}, Δ ≤ C₁ * R ^ β → Δ / 3 ^ N ≤ η → ∀ {S : Set W}, S.Nonempty →
      Metric.diam (ψ '' S) ≤ Δ →
      ∃ S' ⊆ S, S'.Nonempty ∧ Metric.diam (ψ '' S') ≤ η ∧
        Real.exp (-(N * (C₂ * R / Real.log R ^ 2))) * ‖compress S T‖ ≤ ‖compress S' T‖ := by
  have hloss := lossExp_nonneg hC hR0
  induction N with
  | zero =>
    intro Δ _ hN S hS hd
    exact ⟨S, subset_rfl, hS, hd.trans (by simpa using hN), by simp⟩
  | succ N ih =>
    intro Δ hΔ hN S hS hd
    by_cases hle : Δ ≤ η
    · refine ⟨S, subset_rfl, hS, hd.trans hle, ?_⟩
      refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
      have : 0 ≤ ((N + 1 : ℕ) : ℝ) * (C₂ * R / Real.log R ^ 2) := by positivity
      linarith
    · have hΔ0 : 0 ≤ Δ := Metric.diam_nonneg.trans hd
      obtain ⟨S₁, hS₁, hne₁, hd₁, hn₁⟩ :=
        hX.step hR (hη.trans (not_le.1 hle).le) hΔ hcard hψ hT hprop hS hd
      obtain ⟨S₂, hS₂, hne₂, hd₂, hn₂⟩ := ih (Δ := Δ / 3) (by linarith)
        (by rw [div_div, ← pow_succ']; exact hN) hne₁ hd₁
      refine ⟨S₂, hS₂.trans hS₁, hne₂, hd₂, le_trans ?_ hn₂⟩
      calc _ = Real.exp (-(N * (C₂ * R / Real.log R ^ 2))) *
              (Real.exp (-(C₂ * R / Real.log R ^ 2)) * ‖compress S T‖) := by
            rw [← mul_assoc, ← Real.exp_add]
            congr 2; push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hn₁ (Real.exp_pos _).le

/-- Membership in `C_ODH` for one space is uniform membership of the family with that one member. -/
theorem uniformODH_const_iff {ι : Type*} [Nonempty ι] : UniformODH (fun _ : ι => X) ↔ MemODH X := by
  simp [UniformODH, MemODH]

theorem UniformODH.mem {ι : Type*} {P : ι → Type*} [∀ i, PseudoMetricSpace (P i)] (h : UniformODH P)
    (i : ι) : MemODH (P i) := by
  intro β C₁ Ccard hβ hC₁ hCc
  obtain ⟨C₂, D₀, R₀, h1, h2, h3, h4⟩ := h β C₁ Ccard hβ hC₁ hCc
  exact ⟨C₂, D₀, R₀, h1, h2, h3, h4 i⟩

/-- **Definition 2.2 (3), last sentence.** Spaces of uniformly bounded diameter belong uniformly to
`C_ODH`. -/
theorem uniformODH_of_dist_le {ι : Type*} {P : ι → Type*} [∀ i, PseudoMetricSpace (P i)] (Δ₀ : ℝ)
    (h : ∀ i (x y : P i), dist x y ≤ Δ₀) : UniformODH P := by
  intro β C₁ Ccard _ _ _
  obtain ⟨R₀, hR₀, hD⟩ := exists_le_scaleD (3 * |Δ₀|)
  refine ⟨1, 1, R₀, one_pos, le_rfl, hR₀, fun i R hR Δ hΔ _ W _ _ _ _ _ ψ _ _ T _ _ => ?_⟩
  have hR16 : 16 ≤ R := hR₀.trans hR
  have h1 : |Δ₀| ≤ Δ / 3 := by
    have h2 := hD R hR
    have h3 : 3 * |Δ₀| * 1 ≤ scaleD R * R :=
      mul_le_mul h2 (by linarith) zero_le_one (scaleD_nonneg hR16)
    linarith
  refine ⟨Set.univ, Set.univ_nonempty, ?_, ?_⟩
  · refine Metric.diam_le_of_forall_dist_le ((abs_nonneg _).trans h1) ?_
    rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩
    exact (h i _ _).trans ((le_abs_self _).trans h1)
  · rw [compress_univ]
    refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
    have := lossExp_nonneg zero_le_one (by linarith : (0 : ℝ) ≤ R)
    linarith

end BaumConnesCAT0
