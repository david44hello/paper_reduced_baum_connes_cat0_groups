-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Halving

/-!
# Theorem 4.1: finite metric products

`WithLp 2 (X₁ × X₂)` is the product with the metric `√(d₁² + d₂²)`, and `PiLp 2 X` is the same for a
finite family.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator ENNReal

namespace BaumConnesCAT0

theorem dist_prod_sq {X₁ X₂ : Type*} [PseudoMetricSpace X₁] [PseudoMetricSpace X₂]
    (x y : WithLp 2 (X₁ × X₂)) : dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by
  rw [WithLp.prod_dist_eq_add (by norm_num) x y]
  have h0 : 0 ≤ dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by positivity
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt h0]

theorem dist_pi_sq {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)]
    (x y : PiLp 2 X) : dist x y ^ 2 = ∑ i, dist (x i) (y i) ^ 2 := by
  rw [PiLp.dist_eq_sum (by norm_num) x y]
  have h0 : 0 ≤ ∑ i, dist (x i) (y i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt h0]

/-- **Theorem 4.1, two factors.** If `X₁` and `X₂` belong to `C_ODH`, so does their product with the `ℓ²`
product metric. -/
theorem thm_4_1 {X₁ X₂ : Type*} [PseudoMetricSpace X₁] [PseudoMetricSpace X₂]
    (h₁ : MemODH X₁) (h₂ : MemODH X₂) : MemODH (WithLp 2 (X₁ × X₂)) := by
  intro β C₁ Ccard hβ hC₁ hCc
  obtain ⟨c₁, d₁, r₁, hc₁, hd₁, hr₁, hX₁⟩ := h₁ β C₁ Ccard hβ hC₁ hCc
  obtain ⟨c₂, d₂, r₂, hc₂, hd₂, hr₂, hX₂⟩ := h₂ β C₁ Ccard hβ hC₁ hCc
  refine ⟨2 * (c₁ + c₂), 5 * max d₁ d₂, max r₁ r₂, by positivity,
    by linarith [le_max_left d₁ d₂], hr₁.trans (le_max_left _ _), ?_⟩
  intro R hR Δ hΔ hΔ' W _ _ _ _ hcard ψ hψ hdiam T hT hprop
  have hR₁ : r₁ ≤ R := (le_max_left _ _).trans hR
  have hR₂ : r₂ ≤ R := (le_max_right _ _).trans hR
  have hR16 : 16 ≤ R := hr₁.trans hR₁
  have hR0 : 0 ≤ R := by linarith
  have hDR : 0 ≤ scaleD R * R := mul_nonneg (scaleD_nonneg hR16) hR0
  have hη₁ : d₁ * scaleD R * R ≤ Δ / 5 := by
    have := mul_le_mul_of_nonneg_right (le_max_left d₁ d₂) hDR
    linarith
  have hη₂ : d₂ * scaleD R * R ≤ Δ / 5 := by
    have := mul_le_mul_of_nonneg_right (le_max_right d₁ d₂) hDR
    linarith
  have hΔ0 : 0 ≤ Δ := Metric.diam_nonneg.trans hdiam
  -- the coordinates of `ψ`
  have hfst : ∀ x y : WithLp 2 (X₁ × X₂), dist x.fst y.fst ≤ dist x y := fun x y => by
    refine abs_le_of_sq_le_sq' ?_ dist_nonneg |>.2
    rw [dist_prod_sq]; linarith [sq_nonneg (dist x.snd y.snd)]
  have hsnd : ∀ x y : WithLp 2 (X₁ × X₂), dist x.snd y.snd ≤ dist x y := fun x y => by
    refine abs_le_of_sq_le_sq' ?_ dist_nonneg |>.2
    rw [dist_prod_sq]; linarith [sq_nonneg (dist x.fst y.fst)]
  have hbdd : Bornology.IsBounded (Set.range ψ) := (Set.finite_range ψ).isBounded
  have hψ₁ : LipschitzWith 1 fun w => (ψ w).fst := LipschitzWith.mk_one fun a b =>
    (hfst _ _).trans (by simpa using hψ.dist_le_mul a b)
  have hψ₂ : LipschitzWith 1 fun w => (ψ w).snd := LipschitzWith.mk_one fun a b =>
    (hsnd _ _).trans (by simpa using hψ.dist_le_mul a b)
  have hle : ∀ a b, dist (ψ a) (ψ b) ≤ Δ := fun a b =>
    (Metric.dist_le_diam_of_mem hbdd ⟨a, rfl⟩ ⟨b, rfl⟩).trans hdiam
  -- at most two steps in each factor
  obtain ⟨S₁, _, hne₁, hdm₁, hn₁⟩ := hX₁.iterate hc₁.le hR₁ hR0 hcard hψ₁ hT hprop hη₁ 2 hΔ'
    (by linarith) Set.univ_nonempty
    (Metric.diam_le_of_forall_dist_le hΔ0 (by
      rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩; exact (hfst _ _).trans (hle a b)))
  obtain ⟨S₂, hS₂, hne₂, hdm₂, hn₂⟩ := hX₂.iterate hc₂.le hR₂ hR0 hcard hψ₂ hT hprop hη₂ 2 hΔ'
    (by linarith) hne₁
    (Metric.diam_le_of_forall_dist_le hΔ0 (by
      rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩; exact (hsnd _ _).trans (hle a b)))
  refine ⟨S₂, hne₂, ?_, ?_⟩
  · refine Metric.diam_le_of_forall_dist_le (by linarith) ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have h1 : dist (ψ a).fst (ψ b).fst ≤ Δ / 5 :=
      (Metric.dist_le_diam_of_mem (Set.toFinite _).isBounded
        (Set.mem_image_of_mem _ (hS₂ ha)) (Set.mem_image_of_mem _ (hS₂ hb))).trans hdm₁
    have h2 : dist (ψ a).snd (ψ b).snd ≤ Δ / 5 :=
      (Metric.dist_le_diam_of_mem (Set.toFinite _).isBounded
        (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb)).trans hdm₂
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    rw [dist_prod_sq]
    have h3 := pow_le_pow_left₀ dist_nonneg h1 2
    have h4 := pow_le_pow_left₀ dist_nonneg h2 2
    nlinarith
  · rw [compress_univ] at hn₁
    calc Real.exp (-(2 * (c₁ + c₂) * R / Real.log R ^ 2)) * ‖T‖
        = Real.exp (-((2 : ℕ) * (c₂ * R / Real.log R ^ 2))) *
          (Real.exp (-((2 : ℕ) * (c₁ * R / Real.log R ^ 2))) * ‖T‖) := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hn₁ (Real.exp_pos _).le).trans hn₂

/-- **Theorem 4.1, finitely many factors.** A finite metric product `X₁ × ... × X_k` of spaces in `C_ODH`,
with the `ℓ²` product metric, belongs to `C_ODH`. -/
theorem thm_4_1_finite {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)]
    (h : ∀ i, MemODH (X i)) : MemODH (PiLp 2 X) := by
  classical
  intro β C₁ Ccard hβ hC₁ hCc
  choose c d r hc hd hr hX using fun i => h i β C₁ Ccard hβ hC₁ hCc
  set k : ℕ := Fintype.card ι with hk
  have hdsum : ∀ i, d i ≤ 1 + ∑ j, d j := fun i => by
    have := Finset.single_le_sum (f := d) (fun j _ => zero_le_one.trans (hd j)) (Finset.mem_univ i)
    linarith
  have hrsum : ∀ i, r i ≤ 16 + ∑ j, r j := fun i => by
    have := Finset.single_le_sum (f := r) (fun j _ => by linarith [hr j]) (Finset.mem_univ i)
    linarith
  have hc0 : 0 ≤ ∑ j, c j := Finset.sum_nonneg fun j _ => (hc j).le
  have hd0 : 0 ≤ ∑ j, d j := Finset.sum_nonneg fun j _ => zero_le_one.trans (hd j)
  have hr0 : 0 ≤ ∑ j, r j := Finset.sum_nonneg fun j _ => by linarith [hr j]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine ⟨1 + (k + 1 : ℕ) * ∑ j, c j, 3 * (k + 1) * (1 + ∑ j, d j), 16 + ∑ j, r j, by positivity,
    by nlinarith, by linarith, ?_⟩
  intro R hR Δ hΔ hΔ' W _ _ _ _ hcard ψ hψ hdiam T hT hprop
  have hR16 : 16 ≤ R := by linarith
  have hR0 : 0 ≤ R := by linarith
  have hDR : 0 ≤ scaleD R * R := mul_nonneg (scaleD_nonneg hR16) hR0
  have hΔ0 : 0 ≤ Δ := Metric.diam_nonneg.trans hdiam
  set η : ℝ := Δ / (3 * (k + 1)) with hηdef
  have hη0 : 0 ≤ η := by positivity
  have hηk : (k + 1) * η = Δ / 3 := by rw [hηdef]; field_simp
  have hη : ∀ i, d i * scaleD R * R ≤ η := fun i => by
    rw [hηdef, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right (hdsum i) hDR
    nlinarith
  have hpow : Δ / 3 ^ (k + 1) ≤ η := by
    rw [hηdef]
    refine div_le_div_of_nonneg_left hΔ0 (by positivity) ?_
    have h1 : k + 1 ≤ 3 ^ k := Nat.lt_pow_self (by norm_num)
    have h2 : ((k : ℝ) + 1) ≤ 3 ^ k := by exact_mod_cast h1
    rw [pow_succ']; linarith
  have hcoord : ∀ (x y : PiLp 2 X) i, dist (x i) (y i) ≤ dist x y := fun x y i => by
    refine abs_le_of_sq_le_sq' ?_ dist_nonneg |>.2
    rw [dist_pi_sq]
    exact Finset.single_le_sum (f := fun i => dist (x i) (y i) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  have hψi : ∀ i, LipschitzWith 1 fun w => ψ w i := fun i => LipschitzWith.mk_one fun a b =>
    (hcoord _ _ i).trans (by simpa using hψ.dist_le_mul a b)
  have hle : ∀ a b, dist (ψ a) (ψ b) ≤ Δ := fun a b =>
    (Metric.dist_le_diam_of_mem (Set.finite_range ψ).isBounded ⟨a, rfl⟩ ⟨b, rfl⟩).trans hdiam
  -- shrink one coordinate after the other
  have key : ∀ s : Finset ι, ∃ S : Set W, S.Nonempty ∧
      (∀ i ∈ s, ∀ a ∈ S, ∀ b ∈ S, dist (ψ a i) (ψ b i) ≤ η) ∧
      Real.exp (-(((k + 1 : ℕ) * ∑ i ∈ s, c i) * R / Real.log R ^ 2)) * ‖T‖ ≤ ‖compress S T‖ := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨Set.univ, Set.univ_nonempty, by simp, by simp⟩
    | insert i s hi ih =>
      obtain ⟨S, hne, hsmall, hn⟩ := ih
      obtain ⟨S', hS', hne', hd', hn'⟩ := (hX i).iterate (hc i).le ((hrsum i).trans hR) hR0 hcard
        (hψi i) hT hprop (hη i) (k + 1) hΔ' hpow hne
        (Metric.diam_le_of_forall_dist_le hΔ0 (by
          rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩; exact (hcoord _ _ i).trans (hle a b)))
      refine ⟨S', hne', ?_, ?_⟩
      · intro j hj a ha b hb
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact (Metric.dist_le_diam_of_mem (Set.toFinite _).isBounded
            (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb)).trans hd'
        · exact hsmall j hj a (hS' ha) b (hS' hb)
      · refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le).trans hn')
        rw [Finset.sum_insert hi, ← mul_assoc, ← Real.exp_add]
        congr 2; ring
  obtain ⟨S, hne, hsmall, hn⟩ := key Finset.univ
  refine ⟨S, hne, ?_, ?_⟩
  · refine Metric.diam_le_of_forall_dist_le (by linarith) ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [← hηk]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [dist_pi_sq]
    calc ∑ i, dist (ψ a i) (ψ b i) ^ 2 ≤ ∑ _i : ι, η ^ 2 := Finset.sum_le_sum fun i _ =>
          pow_le_pow_left₀ dist_nonneg (hsmall i (Finset.mem_univ i) a ha b hb) 2
      _ = k * η ^ 2 := by simp [hk]
      _ ≤ ((k + 1) * η) ^ 2 := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  · refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)) hn
    have h1 : 0 ≤ R / Real.log R ^ 2 := by positivity
    have h2 : (1 + (k + 1 : ℕ) * ∑ j, c j) * R / Real.log R ^ 2 =
        R / Real.log R ^ 2 + ((k + 1 : ℕ) * ∑ j, c j) * R / Real.log R ^ 2 := by ring
    rw [h2]; linarith

end BaumConnesCAT0
