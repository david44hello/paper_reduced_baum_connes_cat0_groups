-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Paths

/-!
# Lemma 2.1: polynomial localization

The partitions of Peteranderl and Stadler cut a nearly extremal vector of `λ(f)` into pieces of polynomial
diameter, one of which still sees half of the norm.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Matrix

namespace BaumConnesCAT0

namespace PolyLocalAux
variable {Γ : Type*} [Group Γ]

theorem leftReg_apply (f : Γ →₀ ℂ) (ξ : EllTwo Γ) (y : Γ) :
    leftReg f ξ y = ∑ g ∈ f.support, f g * ξ (g⁻¹ * y) := by
  rw [leftReg, Finsupp.sum, _root_.sum_apply, lp.coeFn_sum, Finset.sum_apply]
  rfl

/-- The convolution is dominated by the sum of the absolute values over any large enough finite set. -/
theorem norm_leftReg_apply_le {f : Γ →₀ ℂ} (hf : IsNonneg f) (ξ : EllTwo Γ) (y : Γ) (S : Finset Γ)
    (hS : ∀ g ∈ f.support, g⁻¹ * y ∈ S) :
    ‖leftReg f ξ y‖ ≤ ∑ x ∈ S, (f (y * x⁻¹)).re * ‖ξ x‖ := by
  classical
  have hnorm : ∀ g, ‖f g‖ = (f g).re := fun g => by
    have h1 : f g = ((f g).re : ℂ) := Complex.ext (by simp) (by simp [(hf g).2])
    rw [h1, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re, abs_of_nonneg (hf g).1]
  rw [leftReg_apply]
  calc ‖∑ g ∈ f.support, f g * ξ (g⁻¹ * y)‖ ≤ ∑ g ∈ f.support, (f g).re * ‖ξ (g⁻¹ * y)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => ?_)
        rw [norm_mul, hnorm]
    _ = ∑ x ∈ f.support.image fun g => g⁻¹ * y, (f (y * x⁻¹)).re * ‖ξ x‖ := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun g _ => ?_
          rw [_root_.mul_inv_rev, inv_inv, mul_inv_cancel_left]
        · intro g _ g' _ h
          exact inv_injective (mul_right_cancel h)
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
          mul_nonneg (hf _).1 (norm_nonneg _)
        intro x hx
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hx
        exact hS g hg

/-- A bound for all finite pieces of the matrix on nonnegative vectors bounds the norm of `λ(f)`. -/
theorem norm_leftReg_le {f : Γ →₀ ℂ} (hf : IsNonneg f) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (S Y : Finset Γ) (u : Γ → ℝ), (∀ x, 0 ≤ u x) →
      ∑ y ∈ Y, (∑ x ∈ S, (f (y * x⁻¹)).re * u x) ^ 2 ≤ c ^ 2 * ∑ x ∈ S, u x ^ 2) : ‖leftReg f‖ ≤ c := by
  classical
  have h2 : 0 < (2 : ENNReal).toReal := by norm_num
  have h2' : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by norm_num
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun ξ => ?_
  refine lp.norm_le_of_forall_sum_le h2 (mul_nonneg hc (norm_nonneg _)) fun Y => ?_
  have h3 := lp.sum_rpow_le_norm_rpow h2 ξ
  simp only [h2', Real.rpow_natCast] at h3 ⊢
  set S : Finset Γ := (f.support ×ˢ Y).image fun p => p.1⁻¹ * p.2 with hSdef
  calc ∑ y ∈ Y, ‖leftReg f ξ y‖ ^ 2 ≤ ∑ y ∈ Y, (∑ x ∈ S, (f (y * x⁻¹)).re * ‖ξ x‖) ^ 2 := by
        refine Finset.sum_le_sum fun y hy => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        refine norm_leftReg_apply_le hf ξ y S fun g hg => ?_
        exact Finset.mem_image.2 ⟨(g, y), Finset.mem_product.2 ⟨hg, hy⟩, rfl⟩
    _ ≤ c ^ 2 * ∑ x ∈ S, ‖ξ x‖ ^ 2 := h S Y (fun x => ‖ξ x‖) fun x => norm_nonneg _
    _ ≤ c ^ 2 * ‖ξ‖ ^ 2 := mul_le_mul_of_nonneg_left (h3 S) (sq_nonneg c)
    _ = (c * ‖ξ‖) ^ 2 := (mul_pow _ _ _).symm

omit [Group Γ] in
/-- Cutting a nonnegative vector by a partition that is almost constant on its support. -/
theorem sum_sq_partition {n : ℕ} (S : Finset Γ) (v : Fin n → Γ → ℝ) (a : Γ → ℝ) (ha : ∀ x ∈ S, 0 ≤ a x)
    (hv : ∀ x ∈ S, ∀ y ∈ S, a x ≠ 0 → a y ≠ 0 → 7 / 8 ≤ ∑ i, v i x * v i y) :
    7 / 8 * (∑ x ∈ S, a x) ^ 2 ≤ ∑ i, (∑ x ∈ S, a x * v i x) ^ 2 := by
  have h1 : ∑ i, (∑ x ∈ S, a x * v i x) ^ 2 = ∑ x ∈ S, ∑ y ∈ S, a x * a y * ∑ i, v i x * v i y := by
    simp_rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => by ring
  rw [h1, sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  by_cases hax : a x = 0
  · simp [hax]
  by_cases hay : a y = 0
  · simp [hay]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (hv x hx y hy hax hay) (mul_nonneg (ha x hx) (ha y hy))

/-- The compression to `W` sees all vectors that live in `W` and whose image is only read off in `W`. -/
theorem sum_sq_le_convMat (f : Γ →₀ ℂ) (W : Finset Γ) [DecidableEq W] (u : Γ → ℝ) :
    ∑ y ∈ W, (∑ x ∈ W, (f (y * x⁻¹)).re * u x) ^ 2 ≤ ‖convMat f W‖ ^ 2 * ∑ x ∈ W, u x ^ 2 := by
  have h := sum_sq_mulVec_le (convMat f W) fun x => u x
  rw [← Finset.sum_coe_sort W, ← Finset.sum_coe_sort W fun x => u x ^ 2]
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_coe_sort W]
  rfl

/-- The constant `C₁`. -/
theorem exists_const {K α : ℝ} (hα : 0 < α) (s₀ M : ℝ) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ 2 * s₀ ≤ C₁ ∧ 4 * M ≤ C₁ ∧ K * (C₁ / 2) ^ (-α) * (4 * M ^ 2) ≤ 1 / 4 := by
  have h1 : Filter.Tendsto (fun t : ℝ => K * (t / 2) ^ (-α) * (4 * M ^ 2)) Filter.atTop (nhds 0) := by
    have h2 := (tendsto_rpow_neg_atTop hα).comp (Filter.tendsto_id.atTop_div_const (zero_lt_two' ℝ))
    simpa using (h2.const_mul K).mul_const (4 * M ^ 2)
  obtain ⟨t, h2, h3, h4, h5⟩ := ((h1.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)).and
    ((Filter.eventually_ge_atTop 1).and ((Filter.eventually_ge_atTop (2 * s₀)).and
      (Filter.eventually_ge_atTop (4 * M))))).exists
  exact ⟨t, h3, h4, h5, h2⟩

/-- At the scale `s = C₁ R^β / 2` with `β α = 2` the squared oscillation over a distance `2 M R` is small. -/
theorem scale_bound {K α C₁ M R : ℝ} (hα : 0 < α) (hC : 0 < C₁) (hR : 1 ≤ R)
    (h : K * (C₁ / 2) ^ (-α) * (4 * M ^ 2) ≤ 1 / 4) :
    K * (C₁ * R ^ (2 / α) / 2) ^ (-α) * (2 * M * R) ^ 2 ≤ 1 / 4 := by
  have hR0 : 0 < R := by linarith
  have h1 : (C₁ * R ^ (2 / α) / 2) ^ (-α) = (C₁ / 2) ^ (-α) * (R ^ 2)⁻¹ := by
    rw [show C₁ * R ^ (2 / α) / 2 = C₁ / 2 * R ^ (2 / α) by ring,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hR0.le,
      show 2 / α * -α = -((2 : ℕ) : ℝ) by push_cast; field_simp, Real.rpow_neg hR0.le, Real.rpow_natCast]
  rw [h1]
  refine le_trans (le_of_eq ?_) h
  field_simp
  ring

end PolyLocalAux

open PolyLocalAux

/-- **Lemma 2.1.** The constant `M` compares the orbit length with the word length. -/
theorem exists_localization {Γ ι X : Type*} [Group Γ] (P : Group.Generators Γ ι) [MetricSpace X]
    [MulAction Γ X] (hiso : ∀ (g : Γ) (x y : X), dist (g • x) (g • y) = dist x y) (o : X) {M : ℝ} (hM : 1 ≤ M)
    (hlip : ∀ g : Γ, dist o (g • o) ≤ M * P.wordLength g) (hPS : HasPolynomialPartitions X) :
    ∃ β C₁ : ℝ, 1 ≤ β ∧ 1 ≤ C₁ ∧ ∀ R : ℝ, 1 ≤ R → ∀ f : Γ →₀ ℂ, IsNonneg f →
      (∀ g ∈ f.support, (P.wordLength g : ℝ) ≤ R) → ∃ (W : Finset Γ) (_ : DecidableEq W), W.Nonempty ∧
        (∀ x ∈ W, ∀ y ∈ W, dist (x⁻¹ • o) (y⁻¹ • o) ≤ C₁ * R ^ β) ∧ ‖leftReg f‖ / 2 ≤ ‖convMat f W‖ := by
  classical
  obtain ⟨K, s₀, α, hK, hs₀, hα, hα1, hpart⟩ := hPS
  obtain ⟨C₁, hC1, hCs, hCM, hCK⟩ := exists_const (K := K) hα s₀ M
  have hβ : 1 ≤ 2 / α := by rw [le_div_iff₀ hα]; linarith
  refine ⟨2 / α, C₁, hβ, hC1, fun R hR f hf hsupp => ?_⟩
  have hR0 : 0 < R := by linarith
  have hRβ : R ≤ R ^ (2 / α) := by simpa using Real.rpow_le_rpow_of_exponent_le hR hβ
  have hRβ1 : 1 ≤ R ^ (2 / α) := hR.trans hRβ
  rcases (norm_nonneg (leftReg f)).eq_or_lt with h0 | hpos
  · refine ⟨{1}, Classical.decEq _, Finset.singleton_nonempty _, ?_, ?_⟩
    · intro x hx y hy
      rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy, dist_self]
      positivity
    · rw [← h0, zero_div]; exact norm_nonneg _
  set N := ‖leftReg f‖ with hN
  -- an almost extremal nonnegative vector with finite support
  obtain ⟨S, Y, u, hu, hlt⟩ : ∃ (S Y : Finset Γ) (u : Γ → ℝ), (∀ x, 0 ≤ u x) ∧
      (7 / 8 * N) ^ 2 * ∑ x ∈ S, u x ^ 2 < ∑ y ∈ Y, (∑ x ∈ S, (f (y * x⁻¹)).re * u x) ^ 2 := by
    by_contra hcon
    push Not at hcon
    have := norm_leftReg_le hf (by positivity : 0 ≤ 7 / 8 * N) hcon
    linarith
  have hSne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hlt
  set s := C₁ * R ^ (2 / α) / 2 with hs
  have hs₀s : s₀ ≤ s := by
    have : C₁ * 1 ≤ C₁ * R ^ (2 / α) := by gcongr
    rw [hs]; linarith
  obtain ⟨n, v, hv0, hv1, hvd, hvL⟩ := hpart (S.image fun x => x⁻¹ • o) (hSne.image _) s hs₀s
  have hmem : ∀ x ∈ S, x⁻¹ • o ∈ S.image fun x => x⁻¹ • o := fun x hx => Finset.mem_image_of_mem _ hx
  -- one step of `f` moves the orbit point by at most `M R`
  have hstep : ∀ x y : Γ, f (y * x⁻¹) ≠ 0 → dist (x⁻¹ • o) (y⁻¹ • o) ≤ M * R := by
    intro x y hxy
    rw [← hiso y, smul_smul, smul_inv_smul, dist_comm]
    refine (hlip _).trans ?_
    have := hsupp _ (Finsupp.mem_support_iff.2 hxy)
    gcongr
  -- the partition is almost constant on neighbours
  have hnear : ∀ y, ∀ x ∈ S, ∀ x' ∈ S, f (y * x⁻¹) ≠ 0 → f (y * x'⁻¹) ≠ 0 →
      7 / 8 ≤ ∑ i, v i (x⁻¹ • o) * v i (x'⁻¹ • o) := by
    intro y x hx x' hx' h1 h2
    have hd : dist (x⁻¹ • o) (x'⁻¹ • o) ≤ 2 * M * R := by
      have := dist_triangle_right (x⁻¹ • o) (x'⁻¹ • o) (y⁻¹ • o)
      linarith [hstep x y h1, hstep x' y h2]
    have h3 := hvL _ (hmem x hx) _ (hmem x' hx')
    have hs0 : 0 < s := by linarith
    have h4 : K * s ^ (-α) * dist (x⁻¹ • o) (x'⁻¹ • o) ^ 2 ≤ K * s ^ (-α) * (2 * M * R) ^ 2 := by
      gcongr
    have h5 := scale_bound hα (by linarith : 0 < C₁) hR hCK
    have h6 : ∑ i, (v i (x⁻¹ • o) - v i (x'⁻¹ • o)) ^ 2 =
        ∑ i, v i (x⁻¹ • o) ^ 2 + ∑ i, v i (x'⁻¹ • o) ^ 2 - 2 * ∑ i, v i (x⁻¹ • o) * v i (x'⁻¹ • o) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hv1 _ (hmem x hx), hv1 _ (hmem x' hx')] at h6
    linarith
  -- some piece still sees much of the norm
  obtain ⟨i, -, hi⟩ : ∃ i ∈ (Finset.univ : Finset (Fin n)),
      7 / 8 * (7 / 8 * N) ^ 2 * ∑ x ∈ S, (v i (x⁻¹ • o) * u x) ^ 2 <
        ∑ y ∈ Y, (∑ x ∈ S, (f (y * x⁻¹)).re * u x * v i (x⁻¹ • o)) ^ 2 := by
    refine Finset.exists_lt_of_sum_lt ?_
    have h1 : ∑ i, ∑ x ∈ S, (v i (x⁻¹ • o) * u x) ^ 2 = ∑ x ∈ S, u x ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp_rw [mul_pow]
      rw [← Finset.sum_mul, hv1 _ (hmem x hx), one_mul]
    rw [← Finset.mul_sum, h1, Finset.sum_comm, mul_assoc]
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_left hlt (by norm_num : (0 : ℝ) < 7 / 8)) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    refine sum_sq_partition S (fun i x => v i (x⁻¹ • o)) (fun x => (f (y * x⁻¹)).re * u x)
      (fun x _ => mul_nonneg (hf _).1 (hu x)) fun x hx x' hx' h2 h3 => ?_
    refine hnear y x hx x' hx' ?_ ?_
    · rintro h4; simp [h4] at h2
    · rintro h4; simp [h4] at h3
  -- the set
  set S' : Finset Γ := S.filter fun x => 0 < v i (x⁻¹ • o) with hS'
  set Y' : Finset Γ := Y.filter fun y => ∃ x ∈ S', f (y * x⁻¹) ≠ 0 with hY'
  set W : Finset Γ := S' ∪ Y' with hW
  -- the piece, extended by zero
  set w : Γ → ℝ := fun x => if x ∈ S' then v i (x⁻¹ • o) * u x else 0 with hw
  have hvz : ∀ x ∈ S, x ∉ S' → v i (x⁻¹ • o) = 0 := by
    intro x hx hx'
    refine le_antisymm (not_lt.1 fun h => hx' ?_) (hv0 i _ (hmem x hx))
    exact Finset.mem_filter.2 ⟨hx, h⟩
  have hS'S : S' ⊆ S := Finset.filter_subset _ _
  have hS'W : S' ⊆ W := Finset.subset_union_left
  have hY'W : Y' ⊆ W := Finset.subset_union_right
  have hsum : ∀ y, ∑ x ∈ S, (f (y * x⁻¹)).re * u x * v i (x⁻¹ • o) = ∑ x ∈ W, (f (y * x⁻¹)).re * w x := by
    intro y
    rw [← Finset.sum_subset hS'S fun x hx hx' => by rw [hvz x hx hx', mul_zero],
      ← Finset.sum_subset hS'W fun x _ hx' => by rw [hw]; simp [hx']]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [hw, ite_eq_left hx]
    ring
  have hsq : ∑ x ∈ S, (v i (x⁻¹ • o) * u x) ^ 2 = ∑ x ∈ W, w x ^ 2 := by
    rw [← Finset.sum_subset hS'S fun x hx hx' => by rw [hvz x hx hx', zero_mul, sq, zero_mul],
      ← Finset.sum_subset hS'W fun x _ hx' => by rw [hw]; simp [hx']]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [hw, ite_eq_left hx]
  have hYW : ∑ y ∈ Y, (∑ x ∈ S, (f (y * x⁻¹)).re * u x * v i (x⁻¹ • o)) ^ 2 ≤
      ∑ y ∈ W, (∑ x ∈ W, (f (y * x⁻¹)).re * w x) ^ 2 := by
    simp_rw [hsum]
    rw [← Finset.sum_subset (Finset.filter_subset _ _ : Y' ⊆ Y)]
    · exact Finset.sum_le_sum_of_subset_of_nonneg hY'W fun _ _ _ => sq_nonneg _
    · intro y hy hy'
      have h1 : ∑ x ∈ W, (f (y * x⁻¹)).re * w x = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hx : x ∈ S'
        · have h2 : f (y * x⁻¹) = 0 := by
            by_contra h3
            exact hy' (Finset.mem_filter.2 ⟨hy, x, hx, h3⟩)
          simp [h2]
        · simp [hw, hx]
      rw [h1, sq, zero_mul]
  rw [hsq] at hi
  have hWn := hi.trans_le (hYW.trans (sum_sq_le_convMat f W w))
  have hsq0 : 0 ≤ ∑ x ∈ W, w x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨W, inferInstance, ?_, ?_, ?_⟩
  · rw [Finset.nonempty_iff_ne_empty]
    intro hWe
    rw [hWe] at hWn
    simp at hWn
  · -- every point of `W` is close to a point of `S'`
    have hclose : ∀ y ∈ W, ∃ x ∈ S', dist (x⁻¹ • o) (y⁻¹ • o) ≤ M * R := by
      intro y hy
      rcases Finset.mem_union.1 hy with h | h
      · exact ⟨y, h, by rw [dist_self]; positivity⟩
      · obtain ⟨-, x, hx, hxy⟩ := Finset.mem_filter.1 h
        exact ⟨x, hx, hstep x y hxy⟩
    intro y hy y' hy'
    obtain ⟨x, hx, hxy⟩ := hclose y hy
    obtain ⟨x', hx', hxy'⟩ := hclose y' hy'
    have h1 : dist (x⁻¹ • o) (x'⁻¹ • o) ≤ s :=
      hvd i _ (hmem x (hS'S hx)) _ (hmem x' (hS'S hx')) (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hx').2
    have h2 := dist_triangle4 (y⁻¹ • o) (x⁻¹ • o) (x'⁻¹ • o) (y'⁻¹ • o)
    rw [dist_comm (y⁻¹ • o) (x⁻¹ • o)] at h2
    have h3 : 4 * M * R ≤ C₁ * R ^ (2 / α) := by gcongr
    rw [hs] at h1
    linarith
  · have h1 : 7 / 8 * (7 / 8 * N) ^ 2 < ‖convMat f W‖ ^ 2 := lt_of_mul_lt_mul_right hWn hsq0
    refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
    nlinarith [sq_nonneg N]

end BaumConnesCAT0
