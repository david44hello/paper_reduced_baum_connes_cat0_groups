-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.PolyLocal
public import BaumConnesCAT0.Growth
public import BaumConnesCAT0.DecayEnd

/-!
# Zero decay passes to groups that map to `Γ` with a small kernel

For a homomorphism `φ : E → Γ` and `f ≥ 0` on `E` let `F(q)` be the sum of `f` over the fibre of `q`. Then
`‖λ_E(f)‖ ≤ ‖λ_Γ(F)‖`, by the triangle inequality on every fibre, and `‖F‖₂² ≤ |ker φ ∩ B_E(2R)| ‖f‖₂²` for `f`
supported in the ball of radius `R` (Ma, Tiwari and Yu, Proposition 6.3, upper bound). The map `φ` need not be
surjective, so subgroups and extensions are both covered.
-/

@[expose] public section

open Filter Topology

namespace BaumConnesCAT0

namespace DecayHomAux

variable {E Γ : Type*} [Group E] [Group Γ]

/-- The triangle inequality in `ℓ²(Y)` for finite sums. -/
theorem minkowski {α β : Type*} (G : Finset α) (Y : Finset β) (a : α → ℝ) (ha : ∀ g ∈ G, 0 ≤ a g)
    (v : α → β → ℝ) : ∑ y ∈ Y, (∑ g ∈ G, a g * v g y) ^ 2 ≤ (∑ g ∈ G, a g * √(∑ y ∈ Y, v g y ^ 2)) ^ 2 := by
  classical
  let w : α → EuclideanSpace ℝ Y := fun g => WithLp.toLp 2 fun y => v g y
  have hw : ∀ g, ‖w g‖ = √(∑ y ∈ Y, v g y ^ 2) := fun g => by
    rw [EuclideanSpace.norm_eq, ← Finset.sum_coe_sort Y fun y => v g y ^ 2]
    simp [w]
  have h1 : ‖∑ g ∈ G, a g • w g‖ ≤ ∑ g ∈ G, a g * √(∑ y ∈ Y, v g y ^ 2) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g hg => ?_)
    rw [norm_smul, hw, Real.norm_eq_abs, abs_of_nonneg (ha g hg)]
  have h2 : ‖∑ g ∈ G, a g • w g‖ ^ 2 = ∑ y ∈ Y, (∑ g ∈ G, a g * v g y) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_coe_sort Y fun y => (∑ g ∈ G, a g * v g y) ^ 2]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [w]
  rw [← h2]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- The vector of the fibre norms, as an element of `ℓ²(Γ)`. -/
theorem exists_fibre_vector [DecidableEq Γ] (φ : E →* Γ) (S : Finset E) (u : E → ℝ) :
    ∃ ζ : EllTwo Γ, (∀ p, ζ p = ((√(∑ x ∈ S with φ x = p, u x ^ 2) : ℝ) : ℂ)) ∧ ‖ζ‖ ^ 2 = ∑ x ∈ S, u x ^ 2 := by
  classical
  let η : Γ → ℂ := fun p => ((√(∑ x ∈ S with φ x = p, u x ^ 2) : ℝ) : ℂ)
  have h0 : ∀ p, p ∉ S.image φ → η p = 0 := fun p hp => by
    have : S.filter (fun x => φ x = p) = ∅ := Finset.filter_eq_empty_iff.2 fun x hx h =>
      hp (Finset.mem_image.2 ⟨x, hx, h⟩)
    simp [η, this]
  refine ⟨∑ p ∈ S.image φ, lp.single 2 p (η p), fun p => ?_, ?_⟩
  · rw [lp.coeFn_sum, Finset.sum_apply]
    by_cases hp : p ∈ S.image φ
    · rw [Finset.sum_eq_single p]
      · simp [η]
      · intro q _ hq; simp [lp.single_apply, hq.symm]
      · exact fun h => absurd hp h
    · rw [Finset.sum_eq_zero]
      · exact (h0 p hp).symm
      · intro q hq
        have : p ≠ q := fun h => hp (h ▸ hq)
        simp [lp.single_apply, this]
  · have h2 : 0 < (2 : ENNReal).toReal := by norm_num
    have h2' : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by norm_num
    have h3 := lp.norm_sum_single (p := 2) h2 η (S.image φ)
    simp only [h2', Real.rpow_natCast] at h3
    rw [h3, ← Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image φ) (g := φ)
      fun x hx => Finset.mem_image_of_mem φ hx]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [η, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

omit [Group E] in
theorem norm_eq_re {f : E →₀ ℂ} (hf : IsNonneg f) (g : E) : f g = ((f g).re : ℂ) :=
  Complex.ext (by simp) (by simp [(hf g).2])

/-- `‖λ_E(f)‖ ≤ ‖λ_Γ(F)‖` for the sums `F` of `f ≥ 0` over the fibres of `φ`. -/
theorem norm_leftReg_le_push (φ : E →* Γ) {f : E →₀ ℂ} (hf : IsNonneg f) :
    ‖leftReg f‖ ≤ ‖leftReg (f.mapDomain φ)‖ := by
  classical
  set c := ‖leftReg (f.mapDomain φ)‖ with hc
  have hc0 : 0 ≤ c := norm_nonneg _
  have h2 : 0 < (2 : ENNReal).toReal := by norm_num
  have h2' : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by norm_num
  refine ContinuousLinearMap.opNorm_le_bound _ hc0 fun ξ => ?_
  refine lp.norm_le_of_forall_sum_le h2 (mul_nonneg hc0 (norm_nonneg _)) fun Y => ?_
  have h3 := lp.sum_rpow_le_norm_rpow h2 ξ
  simp only [h2', Real.rpow_natCast] at h3 ⊢
  set S : Finset E := (f.support ×ˢ Y).image fun p => p.1⁻¹ * p.2 with hSdef
  have hS : ∀ g ∈ f.support, ∀ y ∈ Y, g⁻¹ * y ∈ S := fun g hg y hy =>
    Finset.mem_image.2 ⟨(g, y), Finset.mem_product.2 ⟨hg, hy⟩, rfl⟩
  obtain ⟨ζ, hζ, hζn⟩ := exists_fibre_vector φ S fun x => ‖ξ x‖
  -- the value of the convolution on `Γ`
  have hval : ∀ q : Γ, ‖leftReg (f.mapDomain φ) ζ q‖ =
      ∑ g ∈ f.support, (f g).re * √(∑ x ∈ S with φ x = (φ g)⁻¹ * q, ‖ξ x‖ ^ 2) := fun q => by
    have h4 : leftReg (f.mapDomain φ) ζ q = f.sum fun g m => m * ζ ((φ g)⁻¹ * q) := by
      rw [PolyLocalAux.leftReg_apply]
      exact Finsupp.sum_mapDomain_index (h := fun h m => m * ζ (h⁻¹ * q)) (by simp) (by intros; ring)
    have h5 : leftReg (f.mapDomain φ) ζ q =
        ((∑ g ∈ f.support, (f g).re * √(∑ x ∈ S with φ x = (φ g)⁻¹ * q, ‖ξ x‖ ^ 2) : ℝ) : ℂ) := by
      rw [h4, Finsupp.sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [hζ, Complex.ofReal_mul, ← norm_eq_re hf g]
    rw [h5, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact Finset.sum_nonneg fun g _ => mul_nonneg (hf g).1 (Real.sqrt_nonneg _)
  -- one fibre
  have hfib : ∀ q : Γ, ∑ y ∈ Y with φ y = q, ‖leftReg f ξ y‖ ^ 2 ≤ ‖leftReg (f.mapDomain φ) ζ q‖ ^ 2 := by
    intro q
    rw [hval]
    calc ∑ y ∈ Y with φ y = q, ‖leftReg f ξ y‖ ^ 2
        ≤ ∑ y ∈ Y with φ y = q, (∑ g ∈ f.support, (f g).re * ‖ξ (g⁻¹ * y)‖) ^ 2 := by
          refine Finset.sum_le_sum fun y _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          rw [PolyLocalAux.leftReg_apply]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => ?_)
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_right (le_of_eq ?_) (norm_nonneg _)
          rw [norm_eq_re hf g, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re, abs_of_nonneg (hf g).1]
      _ ≤ (∑ g ∈ f.support, (f g).re * √(∑ y ∈ Y with φ y = q, ‖ξ (g⁻¹ * y)‖ ^ 2)) ^ 2 :=
          minkowski _ _ _ (fun g _ => (hf g).1) _
      _ ≤ _ := by
          refine pow_le_pow_left₀ (Finset.sum_nonneg fun g _ => mul_nonneg (hf g).1 (Real.sqrt_nonneg _)) ?_ 2
          refine Finset.sum_le_sum fun g hg => mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (hf g).1
          rw [← Finset.sum_image (s := Y.filter fun y => φ y = q) (g := fun y => g⁻¹ * y)
            (f := fun x => ‖ξ x‖ ^ 2) fun _ _ _ _ h => mul_left_cancel h]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => sq_nonneg _
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
          obtain ⟨hy, hyq⟩ := Finset.mem_filter.1 hy
          exact Finset.mem_filter.2 ⟨hS g hg y hy, by rw [map_mul, map_inv, hyq]⟩
  have h6 := lp.sum_rpow_le_norm_rpow h2 (leftReg (f.mapDomain φ) ζ) (Y.image φ)
  simp only [h2', Real.rpow_natCast] at h6
  calc ∑ y ∈ Y, ‖leftReg f ξ y‖ ^ 2 = ∑ q ∈ Y.image φ, ∑ y ∈ Y with φ y = q, ‖leftReg f ξ y‖ ^ 2 :=
        (Finset.sum_fiberwise_of_maps_to (fun y hy => Finset.mem_image_of_mem φ hy) _).symm
    _ ≤ ∑ q ∈ Y.image φ, ‖leftReg (f.mapDomain φ) ζ q‖ ^ 2 := Finset.sum_le_sum fun q _ => hfib q
    _ ≤ ‖leftReg (f.mapDomain φ) ζ‖ ^ 2 := h6
    _ ≤ (c * ‖ζ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2
    _ = c ^ 2 * ∑ x ∈ S, ‖ξ x‖ ^ 2 := by rw [mul_pow, hζn]
    _ ≤ c ^ 2 * ‖ξ‖ ^ 2 := mul_le_mul_of_nonneg_left (h3 S) (sq_nonneg c)
    _ = (c * ‖ξ‖) ^ 2 := (mul_pow _ _ _).symm

/-- `‖F‖₂² ≤ V ‖f‖₂²` if every fibre meets the support of `f` in at most `V` points. -/
theorem sum_sq_push_le [DecidableEq Γ] (φ : E →* Γ) (f : E →₀ ℂ) {V : ℝ}
    (hV : ∀ q, (((f.support.filter fun g => φ g = q).card : ℕ) : ℝ) ≤ V) :
    ∑ q ∈ (f.mapDomain φ).support, ‖f.mapDomain φ q‖ ^ 2 ≤ V * ∑ g ∈ f.support, ‖f g‖ ^ 2 := by
  classical
  have hsub : (f.mapDomain φ).support ⊆ f.support.image φ := Finsupp.mapDomain_support
  have hval : ∀ q, f.mapDomain φ q = ∑ g ∈ f.support with φ g = q, f g := fun q => by
    rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun g _ => by rw [Finsupp.single_apply]
  calc _ ≤ ∑ q ∈ f.support.image φ, ‖f.mapDomain φ q‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    _ ≤ ∑ q ∈ f.support.image φ, V * ∑ g ∈ f.support with φ g = q, ‖f g‖ ^ 2 := by
        refine Finset.sum_le_sum fun q _ => ?_
        rw [hval]
        calc _ ≤ (∑ g ∈ f.support with φ g = q, ‖f g‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
          _ ≤ _ := sq_sum_le_card_mul_sum_sq
          _ ≤ _ := mul_le_mul_of_nonneg_right (hV q) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = V * ∑ g ∈ f.support, ‖f g‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to fun g hg => Finset.mem_image_of_mem φ hg]

theorem ball_finite {ι : Type*} [Finite ι] (P : Group.Generators Γ ι) (R : ℝ) :
    {g : Γ | (P.wordLength g : ℝ) ≤ R}.Finite := by
  classical
  obtain ⟨γ, hγ, h⟩ := exists_growth_rate P
  by_contra hinf
  obtain ⟨F, hF, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (⌈Real.exp (γ * (R + 1))⌉₊ + 1)
  have h1 := card_le_exp hγ h F fun g hg => hF hg
  rw [hcard] at h1
  have h2 := Nat.le_ceil (Real.exp (γ * (R + 1)))
  push_cast at h1
  linarith

theorem leftReg_smul (c : ℂ) (f : Γ →₀ ℂ) : leftReg (c • f) = c • leftReg f := by
  rw [leftReg, leftReg, Finsupp.sum_smul_index' (by simp), Finsupp.smul_sum]
  simp only [smul_eq_mul, mul_smul]

theorem norm_leftReg_le_sum (f : Γ →₀ ℂ) : ‖leftReg f‖ ≤ ∑ g ∈ f.support, ‖f g‖ := by
  rw [leftReg, Finsupp.sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (LinearIsometry.norm_toContinuousLinearMap_le _)

theorem growthSet_bddAbove {ι : Type*} [Finite ι] (P : Group.Generators Γ ι) (R : ℝ) :
    BddAbove (growthSet P R) := by
  classical
  refine ⟨((ball_finite P R).toFinset.card : ℝ), ?_⟩
  rintro t ⟨f, hsupp, hnorm, rfl⟩
  have h1 : ∀ g ∈ f.support, ‖f g‖ ≤ 1 := fun g hg => by
    have := Finset.single_le_sum (f := fun g => ‖f g‖ ^ 2) (fun _ _ => sq_nonneg _) hg
    rw [hnorm] at this
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 this
  calc ‖leftReg f‖ ≤ ∑ g ∈ f.support, ‖f g‖ := norm_leftReg_le_sum f
    _ ≤ ∑ g ∈ f.support, (1 : ℝ) := Finset.sum_le_sum h1
    _ = f.support.card := by simp
    _ ≤ _ := by
        exact_mod_cast Finset.card_le_card fun g hg => (ball_finite P R).mem_toFinset.2 (hsupp g hg)

/-- The norm of `λ(F)` for `F` supported in the ball of radius `R`, without normalization. -/
theorem norm_leftReg_le_convGrowth {ι : Type*} [Finite ι] (P : Group.Generators Γ ι) {R : ℝ} (F : Γ →₀ ℂ)
    (hF : ∀ g ∈ F.support, (P.wordLength g : ℝ) ≤ R) :
    ‖leftReg F‖ ≤ √(∑ g ∈ F.support, ‖F g‖ ^ 2) * convGrowth P R := by
  classical
  set t := √(∑ g ∈ F.support, ‖F g‖ ^ 2) with ht
  have hsum : 0 ≤ ∑ g ∈ F.support, ‖F g‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases (Real.sqrt_nonneg (∑ g ∈ F.support, ‖F g‖ ^ 2)).eq_or_lt with h0 | h0
  · have h1 : ∑ g ∈ F.support, ‖F g‖ ^ 2 = 0 := (Real.sqrt_eq_zero hsum).1 h0.symm
    have h2 : F = 0 := by
      ext g
      by_contra hg
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h1 g (Finsupp.mem_support_iff.2 hg)
      exact hg (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3))
    have h4 : leftReg F = 0 := by rw [h2, leftReg, Finsupp.sum_zero_index]
    rw [h4, norm_zero, ht, ← h0, zero_mul]
  · have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    set F' : Γ →₀ ℂ := ((t : ℂ)⁻¹) • F with hF'
    have hs : F'.support = F.support := Finsupp.support_smul_eq (inv_ne_zero ht0)
    have h1 : F = (t : ℂ) • F' := by rw [hF', smul_smul, mul_inv_cancel₀ ht0, one_smul]
    have h2 : ‖leftReg F'‖ ∈ growthSet P R := by
      refine ⟨F', fun g hg => hF g (hs ▸ hg), ?_, rfl⟩
      rw [hs]
      have h3 : ∀ g, ‖F' g‖ ^ 2 = (t ^ 2)⁻¹ * ‖F g‖ ^ 2 := fun g => by
        rw [hF', Finsupp.smul_apply, norm_smul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow,
          sq_abs]
      simp_rw [h3]
      rw [← Finset.mul_sum, ht, Real.sq_sqrt hsum]
      exact inv_mul_cancel₀ fun h => by rw [h, Real.sqrt_zero] at h0; exact lt_irrefl _ h0
    have h4 : ‖leftReg F‖ = t * ‖leftReg F'‖ := by
      conv_lhs => rw [h1]
      rw [leftReg_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
    rw [h4]
    exact mul_le_mul_of_nonneg_left (le_csSup (growthSet_bddAbove P R) h2) h0.le

/-- A homomorphism is Lipschitz for word lengths. -/
theorem exists_lipschitz {κ ι : Type*} [Finite κ] (PE : Group.Generators E κ) (P : Group.Generators Γ ι)
    (φ : E →* Γ) : ∃ C : ℕ, 1 ≤ C ∧ ∀ g, P.wordLength (φ g) ≤ C * PE.wordLength g := by
  classical
  have _ := Fintype.ofFinite κ
  refine ⟨1 + ∑ k, P.wordLength (φ (PE.val k)), by omega, fun g => ?_⟩
  set M : ℕ := 1 + ∑ k, P.wordLength (φ (PE.val k)) with hM
  have hgen : ∀ k, P.wordLength (φ (PE.val k)) ≤ M := fun k => by
    have := Finset.single_le_sum (f := fun k => P.wordLength (φ (PE.val k))) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)
    omega
  have hword : ∀ l : List (κ × Bool), P.wordLength (φ (PE.wordProd l)) ≤ M * l.length := by
    intro l
    induction l with
    | nil => simp [Group.Generators.wordProd_nil]
    | cons a l ih =>
      obtain ⟨k, b⟩ := a
      rw [Group.Generators.wordProd_cons, map_mul, List.length_cons, Nat.mul_succ, add_comm]
      refine (P.wordLength_mul_le _ _).trans (Nat.add_le_add ?_ ih)
      cases b
      · simpa [P.wordLength_inv] using hgen k
      · simpa using hgen k
  obtain ⟨l, hl, rfl⟩ := PE.exists_isGeodesic g
  rw [hl.eq]; exact hword l

/-- A fibre meets the ball of radius `R` in at most `|ker φ ∩ B(2R)|` points. -/
theorem card_fibre_le {κ : Type*} [Finite κ] (PE : Group.Generators E κ) [DecidableEq Γ] (φ : E →* Γ) {R : ℝ}
    (F : Finset E) (hF : ∀ g ∈ F, (PE.wordLength g : ℝ) ≤ R) (q : Γ) :
    (F.filter fun g => φ g = q).card ≤ Nat.card {n : E // n ∈ φ.ker ∧ (PE.wordLength n : ℝ) ≤ 2 * R} := by
  classical
  have hfin : {n : E | n ∈ φ.ker ∧ (PE.wordLength n : ℝ) ≤ 2 * R}.Finite :=
    (ball_finite PE (2 * R)).subset fun n hn => hn.2
  have hcard : Nat.card {n : E // n ∈ φ.ker ∧ (PE.wordLength n : ℝ) ≤ 2 * R} = hfin.toFinset.card :=
    Nat.card_eq_card_finite_toFinset hfin
  rw [hcard]
  rcases (F.filter fun g => φ g = q).eq_empty_or_nonempty with h | ⟨g₀, h₀⟩
  · rw [h]; exact Nat.zero_le _
  obtain ⟨hg₀, hq₀⟩ := Finset.mem_filter.1 h₀
  refine Finset.card_le_card_of_injOn (fun g => g₀⁻¹ * g) (fun g hg => ?_) fun _ _ _ _ h => mul_left_cancel h
  obtain ⟨hg, hq⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hg)
  refine Finset.mem_coe.2 (hfin.mem_toFinset.2 ⟨?_, ?_⟩)
  · rw [MonoidHom.mem_ker, map_mul, map_inv, hq₀, hq, inv_mul_cancel]
  · have h1 := PE.wordLength_mul_le g₀⁻¹ g
    rw [PE.wordLength_inv] at h1
    have h2 : (PE.wordLength (g₀⁻¹ * g) : ℝ) ≤ PE.wordLength g₀ + PE.wordLength g := by exact_mod_cast h1
    linarith [hF g₀ hg₀, hF g hg]

end DecayHomAux

open DecayHomAux in
/-- **Zero decay rate passes along homomorphisms with small kernel.** Let `φ : E → Γ` be a homomorphism of finitely
generated groups with `log |ker φ ∩ B_E(R)| = o(R)`. If `Γ` has zero decay rate, then so has `E`. -/
theorem zeroDecay_of_hom {E Γ κ ι : Type*} [Group E] [Group Γ] [Finite κ] [Finite ι] (PE : Group.Generators E κ)
    (P : Group.Generators Γ ι) (φ : E →* Γ) (hP : ZeroDecay P)
    (hN : Tendsto (fun R : ℝ => Real.log (Nat.card {n : E // n ∈ φ.ker ∧ (PE.wordLength n : ℝ) ≤ R}) / R) atTop
      (𝓝 0)) : ZeroDecay PE := by
  classical
  obtain ⟨C, hC1, hC⟩ := exists_lipschitz PE P φ
  have hC0 : (0 : ℝ) < C := by exact_mod_cast hC1
  refine zeroDecay_of_nonneg PE fun ε hε => ?_
  have e1 := (hP.comp (tendsto_id.const_mul_atTop hC0)).eventually (gt_mem_nhds (show 0 < ε / (2 * C) by positivity))
  have e2 := (hN.comp (tendsto_id.const_mul_atTop (zero_lt_two' ℝ))).eventually
    (gt_mem_nhds (show 0 < ε / 2 by positivity))
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (e1.and (e2.and (eventually_gt_atTop 0)))
  refine ⟨R₀, fun R hR f hf hnorm hsupp => ?_⟩
  obtain ⟨h1, h2, hR0⟩ := hR₀ R hR
  simp only [Function.comp, id] at h1 h2
  rw [div_lt_iff₀ (by positivity)] at h1 h2
  set v : ℝ := (Nat.card {n : E // n ∈ φ.ker ∧ (PE.wordLength n : ℝ) ≤ 2 * R} : ℝ) with hv
  have hsupp' : ∀ q ∈ (f.mapDomain φ).support, (P.wordLength q : ℝ) ≤ C * R := fun q hq => by
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hq)
    have h3 : (P.wordLength (φ g) : ℝ) ≤ C * PE.wordLength g := by exact_mod_cast hC g
    exact h3.trans (mul_le_mul_of_nonneg_left (hsupp g hg) hC0.le)
  have h4 := sum_sq_push_le φ f (V := v) fun q => by
    rw [hv]; exact_mod_cast card_fibre_le PE φ f.support hsupp q
  rw [hnorm, mul_one] at h4
  have hG0 : 0 ≤ convGrowth P (C * R) := Real.sSup_nonneg fun t ht => by
    obtain ⟨_, _, _, rfl⟩ := ht; exact norm_nonneg _
  have h5 : ‖leftReg f‖ ≤ √v * convGrowth P (C * R) :=
    (norm_leftReg_le_push φ hf).trans ((norm_leftReg_le_convGrowth P _ hsupp').trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h4) hG0))
  rcases (norm_nonneg (leftReg f)).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]; positivity
  have h6 : 0 < √v * convGrowth P (C * R) := h0.trans_le h5
  have h7 : √v ≠ 0 := fun h => by rw [h, zero_mul] at h6; exact lt_irrefl _ h6
  have h8 : convGrowth P (C * R) ≠ 0 := fun h => by rw [h, mul_zero] at h6; exact lt_irrefl _ h6
  have h9 : 0 ≤ v := Nat.cast_nonneg _
  have h10 := Real.log_le_log h0 h5
  rw [Real.log_mul h7 h8, Real.log_sqrt h9] at h10
  have h11 : ε / (2 * C) * (C * R) = ε / 2 * R := by field_simp
  rw [h11] at h1
  linarith

end BaumConnesCAT0
