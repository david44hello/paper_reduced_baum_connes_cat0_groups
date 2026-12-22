-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Paths
public import BaumConnesCAT0.PolyLocal
public import BaumConnesCAT0.TraceEstimate

/-!
# From nonnegative functions to the convolution growth
-/

@[expose] public section

open Filter Topology

namespace BaumConnesCAT0

namespace DecayEndAux

variable {Γ : Type*} [Group Γ]

/-- The function `|f|`. -/
noncomputable def absFun (f : Γ →₀ ℂ) : Γ →₀ ℂ := f.mapRange (fun z => ((‖z‖ : ℝ) : ℂ)) (by simp)

omit [Group Γ] in
theorem absFun_apply (f : Γ →₀ ℂ) (g : Γ) : absFun f g = ((‖f g‖ : ℝ) : ℂ) := by simp [absFun]

omit [Group Γ] in
theorem absFun_support (f : Γ →₀ ℂ) : (absFun f).support = f.support := by
  ext g
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, absFun_apply]
  simp

omit [Group Γ] in
theorem absFun_nonneg (f : Γ →₀ ℂ) : IsNonneg (absFun f) := fun g => by
  rw [absFun_apply]
  exact ⟨by rw [Complex.ofReal_re]; exact norm_nonneg _, Complex.ofReal_im _⟩

omit [Group Γ] in
theorem absFun_norm (f : Γ →₀ ℂ) (g : Γ) : ‖absFun f g‖ = ‖f g‖ := by
  rw [absFun_apply, Complex.norm_real, norm_norm]

omit [Group Γ] in
/-- The vector `|ξ|` of `ℓ²(Γ)`. -/
theorem exists_abs (ξ : EllTwo Γ) : ∃ ζ : EllTwo Γ, (∀ x, ζ x = ((‖ξ x‖ : ℝ) : ℂ)) ∧ ‖ζ‖ = ‖ξ‖ := by
  have h2 : 0 < (2 : ENNReal).toReal := by norm_num
  have hn : ∀ x, ‖((‖ξ x‖ : ℝ) : ℂ)‖ = ‖ξ x‖ := fun x => by rw [Complex.norm_real, norm_norm]
  have hmem : Memℓp (fun x => ((‖ξ x‖ : ℝ) : ℂ)) 2 := by
    refine (memℓp_gen_iff h2).2 ?_
    simp_rw [hn]
    exact (memℓp_gen_iff h2).1 (lp.memℓp ξ)
  refine ⟨⟨fun x => ((‖ξ x‖ : ℝ) : ℂ), hmem⟩, fun x => rfl, ?_⟩
  rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
  congr 1
  exact tsum_congr fun x => by rw [← hn x]

/-- `‖λ(f)‖ ≤ ‖λ(|f|)‖`. -/
theorem norm_leftReg_le_abs (f : Γ →₀ ℂ) : ‖leftReg f‖ ≤ ‖leftReg (absFun f)‖ := by
  classical
  have h2 : 0 < (2 : ENNReal).toReal := by norm_num
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ξ => ?_
  obtain ⟨ζ, hζ, hζn⟩ := exists_abs ξ
  have hpt : ∀ y, ‖leftReg f ξ y‖ ≤ ‖leftReg (absFun f) ζ y‖ := fun y => by
    have h1 : leftReg (absFun f) ζ y = ((∑ g ∈ f.support, ‖f g‖ * ‖ξ (g⁻¹ * y)‖ : ℝ) : ℂ) := by
      rw [PolyLocalAux.leftReg_apply, absFun_support, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun g _ => by rw [absFun_apply, hζ, Complex.ofReal_mul]
    rw [h1, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun g _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      PolyLocalAux.leftReg_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => (norm_mul _ _).le)
  rw [← hζn]
  refine le_trans ?_ (ContinuousLinearMap.le_opNorm (leftReg (absFun f)) ζ)
  refine lp.norm_le_of_forall_sum_le h2 (norm_nonneg _) fun Y => ?_
  refine le_trans (Finset.sum_le_sum fun y _ => ?_) (lp.sum_rpow_le_norm_rpow h2 (leftReg (absFun f) ζ) Y)
  exact Real.rpow_le_rpow (norm_nonneg _) (hpt y) h2.le

/-- The defining set of `C_w(R)` contains a number that is at least one. -/
theorem exists_mem_growthSet {ι : Type*} (P : Group.Generators Γ ι) {R : ℝ} (hR : 0 ≤ R) :
    ∃ t ∈ growthSet P R, 1 ≤ t := by
  classical
  have hs : (Finsupp.single (1 : Γ) (1 : ℂ)).support = {1} := Finsupp.support_single _ one_ne_zero
  have h1 : ∑ g ∈ (Finsupp.single (1 : Γ) (1 : ℂ)).support, ‖Finsupp.single (1 : Γ) (1 : ℂ) g‖ ^ 2 = 1 := by
    rw [hs, Finset.sum_singleton]; simp
  refine ⟨_, ⟨Finsupp.single 1 1, fun g hg => ?_, h1, rfl⟩, TraceEstimateAux.one_le_norm_leftReg _ h1⟩
  rw [hs, Finset.mem_singleton] at hg
  rw [hg, P.wordLength_one]
  simpa using hR

end DecayEndAux

open DecayEndAux in
/-- A subexponential bound for the norms `‖λ(f)‖` of nonnegative `f` of norm one gives zero decay rate, because
`‖λ(f)‖ ≤ ‖λ(|f|)‖`. -/
theorem zeroDecay_of_nonneg {Γ ι : Type*} [Group Γ] [Finite ι] (P : Group.Generators Γ ι)
    (h : ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, ∀ R, R₀ ≤ R → ∀ f : Γ →₀ ℂ, IsNonneg f →
      ∑ g ∈ f.support, ‖f g‖ ^ 2 = 1 → (∀ g ∈ f.support, (P.wordLength g : ℝ) ≤ R) →
        Real.log ‖leftReg f‖ ≤ ε * R) : ZeroDecay P := by
  classical
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨R₀, hR₀⟩ := h (ε / 2) (by positivity)
  refine ⟨max R₀ 1, fun R hR => ?_⟩
  have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
  have hRp : 0 < R := by linarith
  have hub : ∀ t ∈ growthSet P R, t ≤ Real.exp (ε / 2 * R) := by
    rintro t ⟨f, hsupp, hnorm, rfl⟩
    have h1 : ∑ g ∈ (absFun f).support, ‖absFun f g‖ ^ 2 = 1 := by
      rw [absFun_support, ← hnorm]
      exact Finset.sum_congr rfl fun g _ => by rw [absFun_norm]
    have h2 := hR₀ R ((le_max_left _ _).trans hR) (absFun f) (absFun_nonneg f) h1
      fun g hg => hsupp g (absFun_support f ▸ hg)
    have h3 : 0 < ‖leftReg (absFun f)‖ :=
      zero_lt_one.trans_le (TraceEstimateAux.one_le_norm_leftReg _ h1)
    exact (norm_leftReg_le_abs f).trans ((Real.log_le_iff_le_exp h3).1 h2)
  obtain ⟨t, ht, ht1⟩ := exists_mem_growthSet P hRp.le
  have hlow : 1 ≤ convGrowth P R := ht1.trans (le_csSup ⟨_, hub⟩ ht)
  have hupp : convGrowth P R ≤ Real.exp (ε / 2 * R) := csSup_le ⟨t, ht⟩ hub
  have h4 : 0 ≤ Real.log (convGrowth P R) := Real.log_nonneg hlow
  have h5 : Real.log (convGrowth P R) ≤ ε / 2 * R := (Real.log_le_iff_le_exp (by linarith)).2 hupp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg h4 hRp.le), div_lt_iff₀ hRp]
  nlinarith

end BaumConnesCAT0
