-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.TraceEstimate
public import BaumConnesCAT0.PolyLocal
public import BaumConnesCAT0.Orbits

/-!
# The logarithmic-depth recursion of Theorem 2.5
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Matrix Filter

namespace BaumConnesCAT0

namespace DecayCoreAux

/-! ### The choice of `J` -/

theorem two_pow_ceil_le {u : ℝ} (hu : 0 ≤ u) : (2 : ℝ) ^ (⌈u⌉₊ + 1) ≤ 4 * Real.exp u := by
  have h1 : (⌈u⌉₊ : ℝ) ≤ u + 1 := (Nat.ceil_lt_add_one hu).le
  have h2 : (2 : ℝ) ^ ⌈u⌉₊ = Real.exp (⌈u⌉₊ * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log two_pos]
  have hl0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h3 : (⌈u⌉₊ : ℝ) * Real.log 2 ≤ u + Real.log 2 := by nlinarith
  rw [pow_succ, h2]
  have h4 := Real.exp_le_exp.2 h3
  rw [Real.exp_add, Real.exp_log two_pos] at h4
  linarith

/-- For `t ≥ 16` the power `t^(3/4)` is at most `t / 2`. -/
theorem rpow_three_quarters_le {t : ℝ} (ht : 16 ≤ t) : t ^ (3 / 4 : ℝ) ≤ t / 2 := by
  have h0 : 0 < t := by linarith
  have h1 : t ^ (3 / 4 : ℝ) * t ^ (1 / 4 : ℝ) = t := by
    rw [← Real.rpow_add h0]; norm_num
  have h2 : (2 : ℝ) ≤ t ^ (1 / 4 : ℝ) := by
    have h3 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]; norm_num
    rw [← h3]
    exact Real.rpow_le_rpow (by norm_num) ht (by norm_num)
  have h4 : 0 < t ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos h0 _
  nlinarith

theorem rpow_div_sqrt_ceil_le {t : ℝ} (ht : 0 < t) :
    t ^ (1 / 4 : ℝ) / √(⌈t ^ (3 / 4 : ℝ)⌉₊ : ℝ) ≤ t ^ (-(1 / 8) : ℝ) := by
  have h1 : t ^ (3 / 8 : ℝ) ≤ √(⌈t ^ (3 / 4 : ℝ)⌉₊ : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
    norm_num
  have h2 : 0 < t ^ (3 / 8 : ℝ) := Real.rpow_pos_of_pos ht _
  rw [div_le_iff₀ (h2.trans_le h1)]
  calc t ^ (1 / 4 : ℝ) = t ^ (-(1 / 8) : ℝ) * t ^ (3 / 8 : ℝ) := by
        rw [← Real.rpow_add ht]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht.le _)

/-- Step 6: with `J = ⌈(log log R)^(3/4)⌉` all terms of the trace estimate are small compared with `R`. -/
theorem exists_level {A₁ A₂ A₃ ε : ℝ} (hA₁ : 0 ≤ A₁) (hA₃ : 0 ≤ A₃) (hε : 0 < ε) :
    ∃ R₀ : ℝ, ∀ R, R₀ ≤ R → ∃ J : ℕ, 1 ≤ J ∧
      A₁ * (scaleD R * R) / √J + A₂ + 2 ^ (J + 1) * (1 + A₃ * R / Real.log R) ≤ ε * R := by
  have hε3 : 0 < ε / 3 := by positivity
  have hloglog : Tendsto (fun R : ℝ => Real.log (Real.log R)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have e1 : ∀ᶠ t : ℝ in atTop, A₁ * t ^ (-(1 / 8) : ℝ) < ε / 3 := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).const_mul A₁
    rw [mul_zero] at h
    exact h.eventually_lt_const hε3
  have e2 : ∀ᶠ t : ℝ in atTop, (1 + A₃) * 4 * Real.exp (-(t / 2)) < ε / 3 := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_div_const (two_pos : (0 : ℝ) < 2))).const_mul ((1 + A₃) * 4)
    rw [mul_zero] at h
    exact h.eventually_lt_const hε3
  have e3 : ∀ᶠ R : ℝ in atTop, A₂ ≤ ε / 3 * R :=
    (tendsto_id.const_mul_atTop hε3).eventually_ge_atTop A₂
  obtain ⟨R₀, h⟩ := (((hloglog.eventually e1).and (hloglog.eventually e2)).and
    ((hloglog.eventually_ge_atTop 16).and (e3.and
      ((Real.tendsto_log_atTop.eventually_ge_atTop 1).and (eventually_ge_atTop 1))))).exists_forall_of_atTop
  refine ⟨R₀, fun R hR => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩ := h R hR
  set t := Real.log (Real.log R) with ht
  have ht0 : 0 < t := by linarith
  have hR0 : 0 < R := by linarith
  have hL0 : 0 < Real.log R := by linarith
  have hu : 0 < t ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos ht0 _
  refine ⟨⌈t ^ (3 / 4 : ℝ)⌉₊, Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hu).ne', ?_⟩
  set J := ⌈t ^ (3 / 4 : ℝ)⌉₊ with hJ
  have g1 : A₁ * (scaleD R * R) / √J ≤ ε / 3 * R := by
    have h7 : scaleD R / √J ≤ t ^ (-(1 / 8) : ℝ) := rpow_div_sqrt_ceil_le ht0
    calc A₁ * (scaleD R * R) / √J = A₁ * (scaleD R / √J) * R := by ring
      _ ≤ A₁ * t ^ (-(1 / 8) : ℝ) * R := by gcongr
      _ ≤ ε / 3 * R := by gcongr
  have g3 : 2 ^ (J + 1) * (1 + A₃ * R / Real.log R) ≤ ε / 3 * R := by
    have h8 : (2 : ℝ) ^ (J + 1) ≤ 4 * Real.exp (t / 2) :=
      (two_pow_ceil_le hu.le).trans (by gcongr; exact rpow_three_quarters_le h3)
    have h9 : 1 + A₃ * R / Real.log R ≤ (1 + A₃) * R / Real.log R := by
      have h10 : 1 ≤ R / Real.log R := by
        rw [le_div_iff₀ hL0]; linarith [Real.log_le_sub_one_of_pos hR0]
      calc 1 + A₃ * R / Real.log R ≤ R / Real.log R + A₃ * R / Real.log R := by linarith
        _ = _ := by ring
    have h11 : Real.log R = Real.exp t := (Real.exp_log hL0).symm
    have h12 : Real.exp (t / 2) / Real.exp t = Real.exp (-(t / 2)) := by
      rw [← Real.exp_sub]; congr 1; ring
    have h13 : 0 ≤ 1 + A₃ * R / Real.log R := by positivity
    calc _ ≤ 4 * Real.exp (t / 2) * ((1 + A₃) * R / Real.log R) := by gcongr
      _ = (1 + A₃) * 4 * (Real.exp (t / 2) / Real.exp t) * R := by rw [h11]; ring
      _ = (1 + A₃) * 4 * Real.exp (-(t / 2)) * R := by rw [h12]
      _ ≤ _ := by gcongr
  linarith

/-! ### The orbit pseudometric -/

section orbit
variable {Γ ι X : Type*} [Group Γ] {P : Group.Generators Γ ι} [MetricSpace X] [MulAction Γ X]

theorem dist_inv_smul (hiso : ∀ (g : Γ) (x y : X), dist (g • x) (g • y) = dist x y) (o : X) (x y : Γ) :
    dist (y⁻¹ • o) (x⁻¹ • o) = dist o ((y * x⁻¹) • o) := by
  rw [← hiso y, smul_inv_smul, mul_smul]

/-- Step 1: sets of bounded diameter in the orbit pseudometric have at most exponentially many points. -/
theorem card_le (hiso : ∀ (g : Γ) (x y : X), dist (g • x) (g • y) = dist x y) (o : X) {a b : ℝ} (ha : 0 ≤ a)
    (hw : ∀ g : Γ, (P.wordLength g : ℝ) ≤ a * dist o (g • o) + b) {γ : ℝ} (hγ : 0 < γ)
    (hsum : ∀ F : Finset Γ, ∑ g ∈ F, Real.exp (-(γ * (P.wordLength g + 1))) ≤ 1) (W : Finset Γ) {ρ : ℝ}
    (hW : ∀ x ∈ W, ∀ y ∈ W, dist (x⁻¹ • o) (y⁻¹ • o) ≤ ρ) :
    (W.card : ℝ) ≤ Real.exp (γ * (a * ρ + b + 1)) := by
  classical
  rcases W.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simpa using (Real.exp_pos _).le
  · rw [← Finset.card_image_of_injective W (mul_left_injective x₀⁻¹)]
    refine card_le_exp hγ hsum _ fun g hg => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hg
    refine (hw _).trans ?_
    change a * dist o ((x * x₀⁻¹) • o) + b ≤ _
    rw [← dist_inv_smul hiso]
    have := hW x hx x₀ hx₀
    gcongr

/-- Step 4: a nonempty part of `W` of diameter at most `η` is translated to a finite set whose orbit points lie in
the ball of radius `η` around `o`, and the norm stays the same. -/
theorem exists_translate (hiso : ∀ (g : Γ) (x y : X), dist (g • x) (g • y) = dist x y) (o : X) (f : Γ →₀ ℂ)
    (W : Finset Γ) [DecidableEq W] {S : Set W} (hS : S.Nonempty) {η : ℝ}
    (hη : ∀ x ∈ S, ∀ y ∈ S, dist ((x : Γ)⁻¹ • o) ((y : Γ)⁻¹ • o) ≤ η) :
    ∃ (W₁ : Finset Γ) (_ : DecidableEq W₁), (∀ x ∈ W₁, dist o (x⁻¹ • o) ≤ η) ∧
      ‖convMat f W₁‖ = ‖compress S (convMat f W)‖ := by
  classical
  obtain ⟨x₀, hx₀⟩ := hS
  let W₁ : Finset Γ := (Finset.univ.filter fun x : W => x ∈ S).image fun x : W => (x : Γ) * (x₀ : Γ)⁻¹
  have hmem : ∀ w : Γ, w ∈ W₁ ↔ ∃ x ∈ S, (x : Γ) * (x₀ : Γ)⁻¹ = w := fun w => by simp [W₁]
  have hback : ∀ w : W₁, ∃ x ∈ S, (x : Γ) = (w : Γ) * (x₀ : Γ) := fun w => by
    obtain ⟨x, hx, hxw⟩ := (hmem w).1 w.2
    exact ⟨x, hx, by rw [← hxw]; group⟩
  choose φ hφS hφ using hback
  have hφi : Function.Injective φ := fun w w' h => by
    have h1 := hφ w
    rw [h, hφ w'] at h1
    exact Subtype.ext (mul_right_cancel h1).symm
  have hrange : Set.range φ = S := by
    ext x; constructor
    · rintro ⟨w, rfl⟩; exact hφS w
    · intro hx
      refine ⟨⟨(x : Γ) * (x₀ : Γ)⁻¹, (hmem _).2 ⟨x, hx, rfl⟩⟩, Subtype.ext ?_⟩
      rw [hφ]; group
  refine ⟨W₁, inferInstance, fun w hw => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := (hmem w).1 hw
    have h1 := hη x₀ hx₀ x hx
    rw [dist_inv_smul hiso] at h1
    rwa [_root_.mul_inv_rev, inv_inv]
  · have h1 : convMat f W₁ = (convMat f W).submatrix φ φ := by
      ext y x
      simp only [convMat, Matrix.submatrix_apply, hφ]
      congr 2; group
    rw [h1, norm_submatrix hφi, hrange]

/-- The number of steps of the recursion. -/
theorem exists_steps {β C₁ : ℝ} (hβ : 0 ≤ β) (hC₁ : 1 ≤ C₁) {R : ℝ} (hR : 1 ≤ R) (hlog : 1 ≤ Real.log R) :
    ∃ N : ℕ, C₁ * R ^ β / 3 ^ N ≤ 1 ∧ (N : ℝ) ≤ (β + Real.log C₁ + 1) * Real.log R := by
  have hR0 : 0 < R := by linarith
  have hC0 : 0 < C₁ := by linarith
  have hpos : 0 < C₁ * R ^ β := mul_pos hC0 (Real.rpow_pos_of_pos hR0 _)
  have hlogC : 0 ≤ Real.log C₁ := Real.log_nonneg hC₁
  have hval : Real.log (C₁ * R ^ β) = Real.log C₁ + β * Real.log R := by
    rw [Real.log_mul hC0.ne' (Real.rpow_pos_of_pos hR0 _).ne', Real.log_rpow hR0]
  have h0 : 0 ≤ Real.log (C₁ * R ^ β) := by rw [hval]; positivity
  refine ⟨⌈Real.log (C₁ * R ^ β)⌉₊, ?_, ?_⟩
  · rw [div_le_one (by positivity)]
    calc C₁ * R ^ β = Real.exp (Real.log (C₁ * R ^ β)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp (⌈Real.log (C₁ * R ^ β)⌉₊ : ℝ) := Real.exp_le_exp.2 (Nat.le_ceil _)
      _ = Real.exp 1 ^ ⌈Real.log (C₁ * R ^ β)⌉₊ := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ 3 ^ ⌈Real.log (C₁ * R ^ β)⌉₊ := by gcongr; linarith [Real.exp_one_lt_d9]
  · refine (Nat.ceil_lt_add_one h0).le.trans ?_
    rw [hval]
    nlinarith

/-- Steps 2 to 4: the recursion replaces `W` by a set of radius `D₀ D(R) R` around `o`. -/
theorem exists_small (hiso : ∀ (g : Γ) (x y : X), dist (g • x) (g • y) = dist x y) (o : X) {β C₁ Cc C₂ D₀ r₀ : ℝ}
    (hβ : 0 ≤ β) (hC₁ : 1 ≤ C₁) (hC₂ : 0 ≤ C₂) (hD₀ : 1 ≤ D₀) (hX : ODHBound X β C₁ Cc C₂ D₀ r₀) {R : ℝ}
    (hR : r₀ ≤ R) (hR1 : 1 ≤ R) (hlog : 1 ≤ Real.log R) (hD : 1 ≤ scaleD R) (f : Γ →₀ ℂ) (hf : IsNonneg f)
    (hfR : ∀ g ∈ f.support, dist o (g • o) ≤ R) (W : Finset Γ) [DecidableEq W] (hWne : W.Nonempty)
    (hcard : (W.card : ℝ) ≤ Real.exp (Cc * R ^ β))
    (hW : ∀ x ∈ W, ∀ y ∈ W, dist (x⁻¹ • o) (y⁻¹ • o) ≤ C₁ * R ^ β) :
    ∃ (W₁ : Finset Γ) (_ : DecidableEq W₁), (∀ x ∈ W₁, dist o (x⁻¹ • o) ≤ D₀ * scaleD R * R) ∧
      Real.exp (-(C₂ * (β + Real.log C₁ + 1) * R / Real.log R)) * ‖convMat f W‖ ≤ ‖convMat f W₁‖ := by
  have hR0 : 0 < R := by linarith
  have hL0 : 0 < Real.log R := by linarith
  let ψ : W → X := fun x => (x : Γ)⁻¹ • o
  let _ : PseudoMetricSpace W :=PseudoMetricSpace.induced ψ inferInstance
  have hd : ∀ x y : W, dist x y = dist (ψ x) (ψ y) := fun _ _ => rfl
  have hψ : LipschitzWith 1 ψ := LipschitzWith.mk_one fun x y => (hd x y).ge
  obtain ⟨N, hN, hNle⟩ := exists_steps hβ hC₁ hR1 hlog
  have hη : 1 ≤ D₀ * scaleD R * R := by
    have h1 : 1 ≤ D₀ * scaleD R := one_le_mul_of_one_le_of_one_le hD₀ hD
    exact one_le_mul_of_one_le_of_one_le h1 hR1
  have hprop : ∀ y x : W, R < dist y x → convMat f W y x = 0 := fun y x hyx => by
    have h1 : f ((y : Γ) * (x : Γ)⁻¹) = 0 := by
      by_contra hne
      have h2 := hfR _ (Finsupp.mem_support_iff.2 hne)
      rw [← dist_inv_smul hiso] at h2
      exact absurd hyx (not_lt.2 h2)
    simp [convMat, h1]
  have hne : (Set.univ : Set W).Nonempty := ⟨⟨hWne.choose, hWne.choose_spec⟩, trivial⟩
  have hdiam : Metric.diam (ψ '' Set.univ) ≤ C₁ * R ^ β := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
    rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩
    exact hW x x.2 y y.2
  obtain ⟨S, -, hSne, hSd, hSn⟩ := hX.iterate hC₂ hR hR0.le (by simpa using hcard) hψ
    (T := convMat f W) (fun y x => (hf _).1) hprop le_rfl N le_rfl (hN.trans hη) hne hdiam
  have hSη : ∀ x ∈ S, ∀ y ∈ S, dist ((x : Γ)⁻¹ • o) ((y : Γ)⁻¹ • o) ≤ D₀ * scaleD R * R := fun x hx y hy =>
    (Metric.dist_le_diam_of_mem (Set.toFinite _).isBounded (Set.mem_image_of_mem ψ hx)
      (Set.mem_image_of_mem ψ hy)).trans hSd
  obtain ⟨W₁, hdec, hW₁, hn⟩ := exists_translate hiso o f W hSne hSη
  refine ⟨W₁, hdec, hW₁, ?_⟩
  rw [hn]
  rw [compress_univ] at hSn
  refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ?_)) (norm_nonneg _)) hSn
  calc (N : ℝ) * (C₂ * R / Real.log R ^ 2)
      ≤ (β + Real.log C₁ + 1) * Real.log R * (C₂ * R / Real.log R ^ 2) := by gcongr
    _ = _ := by field_simp

end orbit

end DecayCoreAux

open DecayCoreAux

/-- For a geometric action on a `CAT(0)` space in `C_ODH` the norms `‖λ(f)‖` of all `f ≥ 0` of norm one that are
supported in the ball of radius `R` grow subexponentially, uniformly in `f`. -/
theorem decay_core {Γ ι X : Type*} [Group Γ] [Finite ι] (P : Group.Generators Γ ι) [MetricSpace X]
    [ProperSpace X] [MulAction Γ X] (hX : IsCAT0 X) (hact : IsGeometricAction Γ X) (hODH : MemODH X)
    (hPS : HasPolynomialPartitions X) (ε : ℝ) (hε : 0 < ε) :
    ∃ R₀ : ℝ, ∀ R, R₀ ≤ R → ∀ f : Γ →₀ ℂ, IsNonneg f → ∑ g ∈ f.support, ‖f g‖ ^ 2 = 1 →
      (∀ g ∈ f.support, (P.wordLength g : ℝ) ≤ R) → Real.log ‖leftReg f‖ ≤ ε * R := by
  classical
  have hiso := hact.isometric
  obtain ⟨o⟩ := hact.nonempty
  obtain ⟨M, a, b, b₀, hM, ha, hb, hb₀, hlip, hw, r, hr⟩ := exists_orbit_constants P hX hact o
  obtain ⟨mid, hmid, hmidΓ⟩ := exists_midpointMap (Γ := Γ) hX hiso
  obtain ⟨γ, hγ, hsum⟩ := exists_growth_rate P
  obtain ⟨β, C₁, hβ, hC₁, hloc⟩ := exists_localization P hiso o hM hlip hPS
  have hM0 : 0 < M := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hC₁0 : 0 ≤ C₁ := by linarith
  have hCc : 1 ≤ γ * (a * C₁ + b + 1) + 1 := by
    have : 0 ≤ γ * (a * C₁ + b + 1) := by positivity
    linarith
  obtain ⟨C₂, D₀, r₀, hC₂, hD₀, hr₀, hbound⟩ := hODH β C₁ _ hβ hC₁ hCc
  have hC₃ : 0 ≤ C₂ * (β + Real.log C₁ + 1) := by
    have := Real.log_nonneg hC₁
    positivity
  obtain ⟨r₁, hr₁⟩ := exists_level (A₁ := 8 * γ * a * D₀) (A₂ := γ * (2 * a * b₀ + b + 1)) (by positivity) hC₃
    (div_pos hε hM0)
  obtain ⟨r₂, -, hr₂⟩ := exists_le_scaleD 1
  refine ⟨max 16 (max r₀ (max r₁ r₂)), fun R hR f hf hf1 hfR => ?_⟩
  have hR16 : 16 ≤ R := (le_max_left _ _).trans hR
  have hRR' : R ≤ M * R := le_mul_of_one_le_left (by linarith) hM
  have hmax : max r₀ (max r₁ r₂) ≤ M * R := ((le_max_right _ _).trans hR).trans hRR'
  set R' := M * R with hR'
  have hRr₀ : r₀ ≤ R' := (le_max_left _ _).trans hmax
  have hRr₁ : r₁ ≤ R' := ((le_max_left _ _).trans (le_max_right _ _)).trans hmax
  have hRr₂ : r₂ ≤ R' := ((le_max_right _ _).trans (le_max_right _ _)).trans hmax
  have hR'16 : 16 ≤ R' := hR16.trans hRR'
  have hR'1 : 1 ≤ R' := by linarith
  have hlog : 1 ≤ Real.log R' := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hD := hr₂ R' hRr₂
  -- localization
  obtain ⟨W, hdec, hWne, hWd, hWn⟩ := hloc R (by linarith) f hf hfR
  have hWd' : ∀ x ∈ W, ∀ y ∈ W, dist (x⁻¹ • o) (y⁻¹ • o) ≤ C₁ * R' ^ β := fun x hx y hy =>
    (hWd x hx y hy).trans (by gcongr)
  have hpow : 1 ≤ R' ^ β := Real.one_le_rpow hR'1 (by linarith)
  have hcard : (W.card : ℝ) ≤ Real.exp ((γ * (a * C₁ + b + 1) + 1) * R' ^ β) := by
    refine (DecayCoreAux.card_le hiso o ha0 hw hγ hsum W hWd').trans (Real.exp_le_exp.2 ?_)
    have h1 : a * (C₁ * R' ^ β) + b + 1 ≤ (a * C₁ + b + 1) * R' ^ β := by nlinarith
    calc γ * (a * (C₁ * R' ^ β) + b + 1) ≤ γ * ((a * C₁ + b + 1) * R' ^ β) := by gcongr
      _ ≤ _ := by nlinarith
  have hfR' : ∀ g ∈ f.support, dist o (g • o) ≤ R' := fun g hg =>
    (hlip g).trans (by rw [hR']; gcongr; exact hfR g hg)
  -- recursion
  obtain ⟨W₁, hdec₁, hW₁, hn₁⟩ := exists_small hiso o (by linarith) hC₁ hC₂.le hD₀ hbound hRr₀ hR'1 hlog hD f hf
    hfR' W hWne hcard hWd'
  -- trace estimate
  obtain ⟨J, hJ, hlevel⟩ := hr₁ R' hRr₁
  set E := C₂ * (β + Real.log C₁ + 1) * R' / Real.log R' with hE
  have hE0 : 0 ≤ E := by positivity
  have hc : 0 < 1 / 2 * Real.exp (-E) := by positivity
  have hc1 : 1 / 2 * Real.exp (-E) ≤ 1 := by
    have : Real.exp (-E) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  have hcW : 1 / 2 * Real.exp (-E) * ‖leftReg f‖ ≤ ‖convMat f W₁‖ := by
    refine le_trans ?_ hn₁
    calc _ = Real.exp (-E) * (‖leftReg f‖ / 2) := by ring
      _ ≤ _ := by gcongr
  have hB : 0 ≤ D₀ * scaleD R' * R' := by positivity
  have htrace := trace_estimate P hiso hmid hmidΓ o ha0 hb hb₀ hw hr hγ hsum f hf hf1 W₁ hB hW₁ hc hc1 hcW hJ
  have hlogc : Real.log (1 / (1 / 2 * Real.exp (-E))) ≤ 1 + E := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, one_div,
      Real.log_inv]
    linarith [Real.log_two_lt_d9]
  calc Real.log ‖leftReg f‖ ≤ _ := htrace
    _ ≤ γ * (8 * a * (D₀ * scaleD R' * R') / √J + 2 * a * b₀ + b + 1) + 2 ^ (J + 1) * (1 + E) := by gcongr
    _ = 8 * γ * a * D₀ * (scaleD R' * R') / √J + γ * (2 * a * b₀ + b + 1) + 2 ^ (J + 1) * (1 + E) := by ring
    _ ≤ ε / M * R' := hlevel
    _ = ε * R := by rw [hR']; field_simp

end BaumConnesCAT0
