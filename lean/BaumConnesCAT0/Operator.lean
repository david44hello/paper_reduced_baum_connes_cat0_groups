-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Mass

/-!
# Compressions of nonnegative operators and the Perron weight

Norms of `P_S T P_S`, and the argument from the proof of Lemma 2.3 that is used throughout the paper: the
square of a top singular vector of `T` is a probability weight, and a set whose `2R`-neighbourhood is not much
heavier than the set itself keeps the norm of `T` on its `3R`-neighbourhood.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Matrix

namespace BaumConnesCAT0

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

/-! ### Vectors and the operator norm -/

omit [DecidableEq W] in
theorem sum_sq_mulVec_le (T : Matrix W V ℝ) (v : V → ℝ) :
    ∑ y, (T *ᵥ v) y ^ 2 ≤ ‖T‖ ^ 2 * ∑ x, v x ^ 2 := by
  have h := l2_opNorm_mulVec T (WithLp.toLp 2 v)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  simpa [Real.norm_eq_abs, sq_abs] using h2

omit [DecidableEq W] in
theorem norm_le_of_forall {T : Matrix W V ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : V → ℝ, ∑ y, (T *ᵥ v) y ^ 2 ≤ c ^ 2 * ∑ x, v x ^ 2) : ‖T‖ ≤ c := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun v => ?_
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simpa [Real.norm_eq_abs, sq_abs, Matrix.toLpLin_apply] using h (WithLp.ofLp v)

omit [DecidableEq W] in
/-- The norm is attained at a unit vector. -/
theorem exists_extremal [Nonempty V] (T : Matrix W V ℝ) :
    ∃ h : V → ℝ, ∑ x, h x ^ 2 = 1 ∧ ∑ y, (T *ᵥ h) y ^ 2 = ‖T‖ ^ 2 := by
  have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ V) 1) := isCompact_sphere _ _
  have hne : (Metric.sphere (0 : EuclideanSpace ℝ V) 1).Nonempty :=
    NormedSpace.sphere_nonempty.2 zero_le_one
  have hcont : Continuous fun v : EuclideanSpace ℝ V => ∑ y, (T *ᵥ (WithLp.ofLp v)) y ^ 2 := by
    refine continuous_finsetSum _ fun y _ => ?_
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  obtain ⟨h, hh, hmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  have hunit : ∑ x, (WithLp.ofLp h) x ^ 2 = 1 := by
    have h1 : ‖h‖ = 1 := by simpa using hh
    have h2 := EuclideanSpace.norm_sq_eq h
    rw [h1] at h2
    simpa [Real.norm_eq_abs, sq_abs] using h2.symm
  refine ⟨WithLp.ofLp h, hunit, le_antisymm ?_ ?_⟩
  · simpa [hunit] using sum_sq_mulVec_le T (WithLp.ofLp h)
  · set m := ∑ y, (T *ᵥ (WithLp.ofLp h)) y ^ 2 with hm
    have hm0 : 0 ≤ m := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have key : ‖T‖ ≤ √m := by
      refine norm_le_of_forall (Real.sqrt_nonneg _) fun v => ?_
      rw [Real.sq_sqrt hm0]
      rcases eq_or_ne (∑ x, v x ^ 2) 0 with h0 | h0
      · have hv : v = 0 := by
          funext x
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg (v x))).1 h0 x (Finset.mem_univ _)
          simpa using this
        simp [hv]
      · have hpos : 0 < ∑ x, v x ^ 2 := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) h0.symm
        set c := √(∑ x, v x ^ 2) with hc
        have hcpos : 0 < c := Real.sqrt_pos.2 hpos
        have hc2 : c ^ 2 = ∑ x, v x ^ 2 := Real.sq_sqrt hpos.le
        have hmem : WithLp.toLp 2 (c⁻¹ • v) ∈ Metric.sphere (0 : EuclideanSpace ℝ V) 1 := by
          have h3 : ‖WithLp.toLp 2 (c⁻¹ • v)‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs, mul_pow]
            rw [← Finset.mul_sum, ← hc2]
            field_simp
          have h4 : ‖WithLp.toLp 2 (c⁻¹ • v)‖ = 1 := by
            have := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3
            exact this
          simpa using h4
        have h5 := hmax hmem
        simp only [Set.mem_ofPred_eq, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_pow] at h5
        rw [← Finset.mul_sum, ← hm] at h5
        rw [← hc2]
        have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg c)
        have h7 : (c⁻¹) ^ 2 * (∑ y, (T *ᵥ v) y ^ 2) * c ^ 2 = ∑ y, (T *ᵥ v) y ^ 2 := by
          generalize ∑ y, (T *ᵥ v) y ^ 2 = t
          field_simp
        rwa [h7] at h6
    calc ‖T‖ ^ 2 ≤ √m ^ 2 := pow_le_pow_left₀ (norm_nonneg _) key 2
      _ = m := Real.sq_sqrt hm0

theorem norm_transpose_real (T : Matrix W V ℝ) : ‖Tᵀ‖ = ‖T‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]

/-- For a real matrix the operator norms on real and on complex `ℓ²(W)` agree. -/
theorem norm_map_ofReal [Nonempty W] (T : Matrix W W ℝ) :
    ‖T.map (Complex.ofReal)‖ = ‖T‖ := by
  have hsplit : ∀ z : W → ℂ, ∑ y, ‖(T.map Complex.ofReal *ᵥ z) y‖ ^ 2 =
      ∑ y, (T *ᵥ fun x => (z x).re) y ^ 2 + ∑ y, (T *ᵥ fun x => (z x).im) y ^ 2 := by
    intro z
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Matrix.mulVec, dotProduct, sq]
  refine le_antisymm ?_ ?_
  · rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have h1 := hsplit (WithLp.ofLp z)
    have h2 := sum_sq_mulVec_le T fun x => (z x).re
    have h3 := sum_sq_mulVec_le T fun x => (z x).im
    have h4 : ∑ x, ‖z x‖ ^ 2 = ∑ x, (z x).re ^ 2 + ∑ x, (z x).im ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    have h5 : ∑ y, ‖(T.map Complex.ofReal *ᵥ (WithLp.ofLp z)) y‖ ^ 2 ≤ ‖T‖ ^ 2 * ∑ x, ‖z x‖ ^ 2 := by
      rw [h1, h4, mul_add]
      exact add_le_add h2 h3
    simpa [Matrix.toLpLin_apply] using h5
  · obtain ⟨h, hh, hT⟩ := exists_extremal T
    have h1 := l2_opNorm_mulVec (T.map Complex.ofReal) (WithLp.toLp 2 fun x => (h x : ℂ))
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
    have h3 := hsplit fun x => (h x : ℂ)
    simp only [Complex.ofReal_re, Complex.ofReal_im] at h3
    have h4 : (T *ᵥ fun _ => (0 : ℝ)) = 0 := by
      have : (fun _ : W => (0 : ℝ)) = 0 := rfl
      rw [this, Matrix.mulVec_zero]
    rw [h4, hT] at h3
    have h5 : ‖T‖ ^ 2 ≤ ‖T.map Complex.ofReal‖ ^ 2 := by
      have h6 : ∑ x, ‖((h x : ℝ) : ℂ)‖ ^ 2 = 1 := by simpa [sq_abs] using hh
      have h7 : ∑ y, ‖(T.map Complex.ofReal *ᵥ fun x => (h x : ℂ)) y‖ ^ 2 ≤
          ‖T.map Complex.ofReal‖ ^ 2 * ∑ x, ‖((h x : ℝ) : ℂ)‖ ^ 2 := by simpa using h2
      rw [h6, mul_one, h3] at h7
      simpa using h7
    exact abs_le_of_sq_le_sq' h5 (norm_nonneg _) |>.2

/-! ### Compressions -/

open Classical in
theorem compress_apply (S : Set W) (T : Matrix W W ℝ) (y x : W) :
    compress S T y x = if y ∈ S ∧ x ∈ S then T y x else 0 := by
  rw [compress, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hy : y ∈ S <;> by_cases hx : x ∈ S <;> simp [hy, hx]

@[simp] theorem compress_univ (T : Matrix W W ℝ) : compress Set.univ T = T := by
  ext y x; simp [compress_apply]

theorem compress_compress {S S' : Set W} (h : S' ⊆ S) (T : Matrix W W ℝ) :
    compress S' (compress S T) = compress S' T := by
  classical
  ext y x
  simp only [compress_apply]
  by_cases hy : y ∈ S' <;> by_cases hx : x ∈ S' <;> simp [hy, hx]
  intro h'
  exact absurd (h hx) (h' (h hy))

theorem compress_compress' {S S' : Set W} (h : S' ⊆ S) (T : Matrix W W ℝ) :
    compress S (compress S' T) = compress S' T := by
  classical
  ext y x
  simp only [compress_apply]
  by_cases hy : y ∈ S' <;> by_cases hx : x ∈ S' <;> simp [hy, hx]
  intro h'
  exact absurd (h hx) (h' (h hy))

theorem compress_nonneg (S : Set W) {T : Matrix W W ℝ} (hT : ∀ y x, 0 ≤ T y x) (y x : W) :
    0 ≤ compress S T y x := by
  classical
  rw [compress_apply]; split_ifs <;> simp [hT]

theorem norm_compress_le (S : Set W) (T : Matrix W W ℝ) : ‖compress S T‖ ≤ ‖T‖ := by
  have hP : ‖(Matrix.diagonal (S.indicator 1) : Matrix W W ℝ)‖ ≤ 1 := by
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun w => ?_
    by_cases hw : w ∈ S <;> simp [hw]
  calc ‖compress S T‖
      ≤ ‖(Matrix.diagonal (S.indicator 1) : Matrix W W ℝ) * T‖ *
        ‖(Matrix.diagonal (S.indicator 1) : Matrix W W ℝ)‖ := l2_opNorm_mul _ _
    _ ≤ (‖(Matrix.diagonal (S.indicator 1) : Matrix W W ℝ)‖ * ‖T‖) *
        ‖(Matrix.diagonal (S.indicator 1) : Matrix W W ℝ)‖ := by
          gcongr; exact l2_opNorm_mul _ _
    _ ≤ (1 * ‖T‖) * 1 := by gcongr
    _ = ‖T‖ := by ring

theorem norm_compress_mono {S S' : Set W} (h : S' ⊆ S) (T : Matrix W W ℝ) :
    ‖compress S' T‖ ≤ ‖compress S T‖ := by
  rw [← compress_compress h]; exact norm_compress_le _ _

/-- Restricting `T` to the coordinates in the range of an injective map is the same as compressing it. -/
theorem norm_submatrix {f : V → W} (hf : Function.Injective f) (T : Matrix W W ℝ) :
    ‖T.submatrix f f‖ = ‖compress (Set.range f) T‖ := by
  classical
  set J : Matrix W V ℝ := Matrix.of fun w v => if w = f v then 1 else 0 with hJ
  have hJJ : Jᵀ * J = 1 := by
    ext v v'
    simp [hJ, Matrix.mul_apply, Matrix.one_apply, hf.eq_iff, eq_comm]
  have hJn : ‖J‖ ≤ 1 := by
    have h1 : ‖J‖ * ‖J‖ = ‖(1 : Matrix V V ℝ)‖ := by
      rw [← l2_opNorm_conjTranspose_mul_self, conjTranspose_eq_transpose_of_trivial, hJJ]
    have h2 : ‖(1 : Matrix V V ℝ)‖ ≤ 1 := by
      rw [← Matrix.diagonal_one, l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp
    nlinarith [norm_nonneg J]
  have hJt : ‖Jᵀ‖ ≤ 1 := by rw [norm_transpose_real]; exact hJn
  have hsub : ∀ A : Matrix W W ℝ, A.submatrix f f = Jᵀ * A * J := by
    intro A; ext v v'
    simp [hJ, Matrix.mul_apply]
  have hback : compress (Set.range f) T = J * T.submatrix f f * Jᵀ := by
    ext y x
    rw [compress_apply]
    simp only [hJ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.submatrix_apply]
    by_cases hy : y ∈ Set.range f
    · by_cases hx : x ∈ Set.range f
      · obtain ⟨v, rfl⟩ := hy
        obtain ⟨v', rfl⟩ := hx
        simp [hf.eq_iff]
      · have hx' : ∀ v, x ≠ f v := fun v h => hx ⟨v, h.symm⟩
        simp [hx, hx']
    · have hy' : ∀ v, y ≠ f v := fun v h => hy ⟨v, h.symm⟩
      simp [hy, hy']
  refine le_antisymm ?_ ?_
  · have h1 : T.submatrix f f = (compress (Set.range f) T).submatrix f f := by
      ext v v'; simp [compress_apply]
    rw [h1, hsub]
    calc _ ≤ ‖Jᵀ * compress (Set.range f) T‖ * ‖J‖ := l2_opNorm_mul _ _
      _ ≤ (‖Jᵀ‖ * ‖compress (Set.range f) T‖) * ‖J‖ := by gcongr; exact l2_opNorm_mul _ _
      _ ≤ (1 * ‖compress (Set.range f) T‖) * 1 := by gcongr
      _ = _ := by ring
  · rw [hback]
    calc _ ≤ ‖J * T.submatrix f f‖ * ‖Jᵀ‖ := l2_opNorm_mul _ _
      _ ≤ (‖J‖ * ‖T.submatrix f f‖) * ‖Jᵀ‖ := by gcongr; exact l2_opNorm_mul _ _
      _ ≤ (1 * ‖T.submatrix f f‖) * 1 := by gcongr
      _ = _ := by ring

theorem norm_compress_submatrix {f : V → W} (hf : Function.Injective f) (T : Matrix W W ℝ) (S : Set V) :
    ‖compress S (T.submatrix f f)‖ = ‖compress (f '' S) T‖ := by
  classical
  have h1 : compress S (T.submatrix f f) = (compress (f '' S) T).submatrix f f := by
    ext v v'
    simp [compress_apply, hf.mem_set_image]
  rw [h1, norm_submatrix hf, compress_compress' (Set.image_subset_range f S)]

/-! ### Neighbourhoods in finite spaces -/

/-- The points at distance at most `ρ` from some point of `Z`. For finite `Z` this is the closed
`ρ`-neighbourhood, see `near_eq_cthickening`. -/
def near {X : Type*} [PseudoMetricSpace X] (ρ : ℝ) (Z : Set X) : Set X := {x | ∃ z ∈ Z, dist x z ≤ ρ}

theorem near_eq_cthickening {X : Type*} [PseudoMetricSpace X] {ρ : ℝ} (hρ : 0 ≤ ρ) {Z : Set X}
    (hZ : Z.Finite) : near ρ Z = Metric.cthickening ρ Z := by
  rw [hZ.isCompact.cthickening_eq_biUnion_closedBall hρ]
  ext x; simp [near]

theorem subset_near {X : Type*} [PseudoMetricSpace X] {ρ : ℝ} (hρ : 0 ≤ ρ) (Z : Set X) : Z ⊆ near ρ Z :=
  fun z hz => ⟨z, hz, by simpa using hρ⟩

theorem near_mono {X : Type*} [PseudoMetricSpace X] {ρ ρ' : ℝ} (h : ρ ≤ ρ') (Z : Set X) :
    near ρ Z ⊆ near ρ' Z := fun _ ⟨z, hz, hd⟩ => ⟨z, hz, hd.trans h⟩

/-! ### The Perron weight -/

/-- **The Perron weight of a nonnegative operator.** Let `T` be entrywise nonnegative of propagation at most
`R`. There is a probability weight `π` such that a set `Z` of positive weight whose `2R`-neighbourhood weighs
at most `M π(Z)` satisfies `‖T‖ ≤ √M ‖P T P‖` for the projection `P` onto its `3R`-neighbourhood. -/
theorem exists_perron_weight [Nonempty W] [PseudoMetricSpace W] {R : ℝ} (hR : 0 ≤ R) (T : Matrix W W ℝ)
    (hT : ∀ y x, 0 ≤ T y x) (hprop : ∀ y x, R < dist y x → T y x = 0) :
    ∃ π : W → ℝ, (∀ x, 0 ≤ π x) ∧ ∑ x, π x = 1 ∧
      ∀ (Z : Set W) (M : ℝ), 0 < mass Finset.univ π Z →
        mass Finset.univ π (near (2 * R) Z) ≤ M * mass Finset.univ π Z →
        ‖T‖ ≤ √M * ‖compress (near (3 * R) Z) T‖ := by
  classical
  obtain ⟨h₀, hh₀, hTh₀⟩ := exists_extremal T
  -- a nonnegative extremal vector
  set h : W → ℝ := fun x => |h₀ x| with hdef
  have h0 : ∀ x, 0 ≤ h x := fun x => abs_nonneg _
  have hh : ∑ x, h x ^ 2 = 1 := by simpa [hdef, sq_abs] using hh₀
  have hTnn : ∀ v : W → ℝ, (∀ x, 0 ≤ v x) → ∀ y, 0 ≤ (T *ᵥ v) y := fun v hv y =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hT y x) (hv x)
  have hTh : ∑ y, (T *ᵥ h) y ^ 2 = ‖T‖ ^ 2 := by
    refine le_antisymm (by simpa [hh] using sum_sq_mulVec_le T h) ?_
    rw [← hTh₀]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    calc |(T *ᵥ h₀) y| ≤ ∑ x, |T y x * h₀ x| := Finset.abs_sum_le_sum_abs _ _
      _ = (T *ᵥ h) y := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [abs_mul, abs_of_nonneg (hT y x)]
  -- it is an eigenvector of `Tᵀ T`
  have heig : ∀ x, (Tᵀ *ᵥ (T *ᵥ h)) x = ‖T‖ ^ 2 * h x := by
    have hcross : ∑ x, (Tᵀ *ᵥ (T *ᵥ h)) x * h x = ‖T‖ ^ 2 := by
      rw [← hTh]
      have : (Tᵀ *ᵥ (T *ᵥ h)) ⬝ᵥ h = (T *ᵥ h) ⬝ᵥ (T *ᵥ h) := by
        rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
      simpa [dotProduct, sq] using this
    have hsq : ∑ x, (Tᵀ *ᵥ (T *ᵥ h)) x ^ 2 ≤ ‖T‖ ^ 2 * ‖T‖ ^ 2 := by
      have := sum_sq_mulVec_le Tᵀ (T *ᵥ h)
      rwa [norm_transpose_real, hTh] at this
    have hzero : ∑ x, ((Tᵀ *ᵥ (T *ᵥ h)) x - ‖T‖ ^ 2 * h x) ^ 2 ≤ 0 := by
      have hexp : ∑ x, ((Tᵀ *ᵥ (T *ᵥ h)) x - ‖T‖ ^ 2 * h x) ^ 2 =
          ∑ x, (Tᵀ *ᵥ (T *ᵥ h)) x ^ 2 - 2 * ‖T‖ ^ 2 * ∑ x, (Tᵀ *ᵥ (T *ᵥ h)) x * h x +
            ‖T‖ ^ 2 * ‖T‖ ^ 2 * ∑ x, h x ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [hexp, hcross, hh]; linarith
    intro x
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg _)).1
      (le_antisymm hzero (Finset.sum_nonneg fun x _ => sq_nonneg _)) x (Finset.mem_univ _)
    have h2 := pow_eq_zero_iff two_ne_zero |>.1 h1
    linarith
  refine ⟨fun x => h x ^ 2, fun x => sq_nonneg _, hh, fun Z M hZ hM => ?_⟩
  simp only [mass_eq_filter] at hZ hM
  set u : W → ℝ := (near (2 * R) Z).indicator h with hu
  have hu0 : ∀ x, 0 ≤ u x := fun x => Set.indicator_nonneg (fun x _ => h0 x) x
  have husq : ∑ x, u x ^ 2 = ∑ x with x ∈ near (2 * R) Z, h x ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ near (2 * R) Z <;> simp [hu, hx]
  -- near `Z` the vectors `T u` and `T h` agree
  have hagree : ∀ x ∈ Z, ∀ y, T y x * (T *ᵥ u) y = T y x * (T *ᵥ h) y := by
    intro x hx y
    by_cases hd : R < dist y x
    · simp [hprop y x hd]
    · congr 1
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : R < dist y w
      · simp [hprop y w hw]
      · have hwm : w ∈ near (2 * R) Z :=
          ⟨x, hx, by linarith [dist_triangle_left w x y, not_lt.1 hd, not_lt.1 hw]⟩
        simp [hu, hwm]
  have hlower : ‖T‖ ^ 2 * ∑ x with x ∈ Z, h x ^ 2 ≤ ∑ y, (T *ᵥ u) y ^ 2 := by
    have h1 : ∑ y, (T *ᵥ u) y ^ 2 = ∑ x, u x * ∑ y, T y x * (T *ᵥ u) y := by
      calc ∑ y, (T *ᵥ u) y ^ 2 = ∑ y, ∑ x, u x * (T y x * (T *ᵥ u) y) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            have h2 : (T *ᵥ u) y = ∑ x, T y x * u x := rfl
            rw [sq]
            nth_rewrite 1 [h2]
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun x _ => by ring
        _ = ∑ x, ∑ y, u x * (T y x * (T *ᵥ u) y) := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
    rw [h1, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun x _ => ?_
    have hin : 0 ≤ ∑ y, T y x * (T *ᵥ u) y :=
      Finset.sum_nonneg fun y _ => mul_nonneg (hT y x) (hTnn u hu0 y)
    split_ifs with hx
    · have hux : u x = h x := by simp [hu, subset_near (by linarith : (0:ℝ) ≤ 2 * R) Z hx]
      have h2 : ∑ y, T y x * (T *ᵥ u) y = ‖T‖ ^ 2 * h x := by
        rw [Finset.sum_congr rfl fun y _ => hagree x hx y, ← heig x]
        rfl
      rw [hux, h2]
      exact le_of_eq (by ring)
    · exact mul_nonneg (hu0 x) hin
  have hcomp : compress (near (3 * R) Z) T *ᵥ u = T *ᵥ u := by
    funext y
    refine Finset.sum_congr rfl fun x _ => ?_
    change compress (near (3 * R) Z) T y x * u x = T y x * u x
    by_cases hx : x ∈ near (2 * R) Z
    · by_cases hd : R < dist y x
      · rw [compress_apply]; simp [hprop y x hd]
      · obtain ⟨z, hz, hxz⟩ := hx
        have hy : y ∈ near (3 * R) Z := ⟨z, hz, by linarith [dist_triangle y x z, not_lt.1 hd]⟩
        have hx3 : x ∈ near (3 * R) Z := ⟨z, hz, by linarith⟩
        rw [compress_apply, ite_eq_left ⟨hy, hx3⟩]
    · simp [hu, hx]
  set C := ‖compress (near (3 * R) Z) T‖ with hC
  have hupper : ∑ y, (T *ᵥ u) y ^ 2 ≤ C ^ 2 * ∑ x with x ∈ near (2 * R) Z, h x ^ 2 := by
    rw [← husq, ← hcomp]; exact sum_sq_mulVec_le _ _
  set z := ∑ x with x ∈ Z, h x ^ 2 with hz
  have hle : z ≤ ∑ x with x ∈ near (2 * R) Z, h x ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact subset_near (by linarith) Z hx
  have hM0 : 0 ≤ M := by
    by_contra hneg
    have : M * z < 0 := mul_neg_of_neg_of_pos (not_le.1 hneg) hZ
    linarith
  have hfin : ‖T‖ ^ 2 * z ≤ (M * C ^ 2) * z := by
    calc ‖T‖ ^ 2 * z ≤ C ^ 2 * ∑ x with x ∈ near (2 * R) Z, h x ^ 2 := hlower.trans hupper
      _ ≤ C ^ 2 * (M * z) := by gcongr
      _ = _ := by ring
  have h2 : ‖T‖ ^ 2 ≤ (√M * C) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hM0]
    exact le_of_mul_le_mul_right hfin hZ
  exact abs_le_of_sq_le_sq' h2 (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) |>.2

end BaumConnesCAT0
