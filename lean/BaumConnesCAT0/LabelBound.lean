-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Paths

/-!
# Blocks with a fixed label

This is Lemma 2.2 of Ma, Tiwari and Yu. If a label of paths in the group changes by left multiplication with
`h⁻¹` when all vertices are multiplied by `h` on the right, then fixing the label removes one factor `‖λ(f)‖`
from the norm of a block.

The counting is done with sums in `ℝ≥0∞`, where no summability has to be checked.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Matrix

namespace BaumConnesCAT0

open DPath

namespace LabelBoundAux
open scoped ENNReal

/-! ### Sums in `ℝ≥0∞` -/

/-- Cauchy-Schwarz for sums in `ℝ≥0∞`. -/
theorem tsum_mul_sq_le {ι : Type*} (a b : ι → ℝ≥0∞) :
    (∑' i, a i * b i) ^ 2 ≤ (∑' i, a i ^ 2) * ∑' i, b i ^ 2 := by
  have h : ∑' i, a i * b i ≤ (∑' i, a i ^ 2) ^ (1 / 2 : ℝ) * (∑' i, b i ^ 2) ^ (1 / 2 : ℝ) := by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    refine (ENNReal.inner_le_Lp_mul_Lq s a b Real.HolderConjugate.two_two).trans ?_
    simp only [ENNReal.rpow_two]
    gcongr <;> exact ENNReal.sum_le_tsum s
  refine (pow_le_pow_left₀ (zero_le) h 2).trans (le_of_eq ?_)
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num

theorem tsum_sq_le {ι : Type*} (a : ι → ℝ≥0∞) : ∑' i, a i ^ 2 ≤ (∑' i, a i) ^ 2 := by
  rw [sq (∑' i, a i), ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [sq]
  gcongr
  exact ENNReal.le_tsum i

/-! ### Convolution -/

section conv
variable {Γ : Type*} [Group Γ]

/-- Convolution `(F ⋆ v)(y) = ∑ F(y x⁻¹) v(x)`. -/
noncomputable def conv (F v : Γ → ℝ≥0∞) (y : Γ) : ℝ≥0∞ := ∑' x, F (y * x⁻¹) * v x

/-- The square of the `ℓ²`-norm. -/
noncomputable def sqN (v : Γ → ℝ≥0∞) : ℝ≥0∞ := ∑' x, v x ^ 2

/-- The adjoint `F*(h) = F(h⁻¹)`. -/
def star' (F : Γ → ℝ≥0∞) (h : Γ) : ℝ≥0∞ := F h⁻¹

/-- The kernel of `F* ⋆ F ⋆`. -/
noncomputable def ker (F : Γ → ℝ≥0∞) (h : Γ) : ℝ≥0∞ := ∑' u, F (u * h⁻¹) * F u

/-- The point mass at `1`. -/
noncomputable def delta (x : Γ) : ℝ≥0∞ := open Classical in if x = 1 then 1 else 0

theorem conv_delta (F : Γ → ℝ≥0∞) : conv F delta = F := by
  funext y
  rw [conv, tsum_eq_single 1]
  · simp [delta]
  · intro x hx
    simp [delta, hx]

theorem conv_ker (F v : Γ → ℝ≥0∞) : conv (ker F) v = conv (star' F) (conv F v) := by
  funext y
  simp only [conv, ker, star', ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  refine Eq.trans ?_ ENNReal.tsum_comm
  refine tsum_congr fun x => ?_
  rw [← (Equiv.mulRight x⁻¹).tsum_eq]
  refine tsum_congr fun t => ?_
  have h : t * x⁻¹ * (y * x⁻¹)⁻¹ = (y * t⁻¹)⁻¹ := by group
  simp only [Equiv.coe_mulRight, h, mul_assoc]

/-- The bound for `F ⋆` gives the same bound for the adjoint. -/
theorem sqN_conv_star_le {F : Γ → ℝ≥0∞} {c : ℝ≥0∞} (hF : sqN F ≠ ⊤) (hc : 1 ≤ c)
    (h : ∀ v, sqN (conv F v) ≤ c * sqN v) (v : Γ → ℝ≥0∞) : sqN (conv (star' F) v) ≤ c * sqN v := by
  classical
  by_cases hv : sqN v = ⊤
  · rw [hv, ENNReal.mul_top (zero_lt_one.trans_le hc).ne']
    exact le_top
  set u := conv (star' F) v with hu
  have hfin : ∀ y, u y ≠ ⊤ := by
    intro y hy
    have h1 := tsum_mul_sq_le (fun x => star' F (y * x⁻¹)) v
    have h2 : ∑' x, star' F (y * x⁻¹) ^ 2 = sqN F := by
      rw [sqN, ← (Equiv.mulRight y⁻¹).tsum_eq fun x => F x ^ 2]
      simp [star']
    rw [h2] at h1
    change u y ^ 2 ≤ sqN F * sqN v at h1
    rw [hy] at h1
    exact ENNReal.mul_ne_top hF hv (top_le_iff.1 (by simpa using h1))
  rw [sqN, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  set w : Γ → ℝ≥0∞ := fun y => if y ∈ S then u y else 0 with hw
  set M := ∑ y ∈ S, u y ^ 2 with hM
  have hwM : sqN w = M := by
    rw [sqN, tsum_eq_sum (s := S) fun y hy => by simp [hw, hy]]
    exact Finset.sum_congr rfl fun y hy => by simp [hw, hy]
  have hMfin : M ≠ ⊤ := ENNReal.sum_ne_top.2 fun y _ => ENNReal.pow_ne_top (hfin y)
  have hMeq : M = ∑' x, v x * conv F w x := by
    have h1 : M = ∑' y, u y * w y := by
      rw [tsum_eq_sum (s := S) fun y hy => by simp [hw, hy]]
      exact Finset.sum_congr rfl fun y hy => by simp [hw, hy, sq]
    rw [h1]
    simp only [hu, conv, star', ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun x => tsum_congr fun y => ?_
    rw [_root_.mul_inv_rev, inv_inv]
    ring
  have hsq : M * M ≤ c * sqN v * M := by
    have h1 := tsum_mul_sq_le v (conv F w)
    rw [← hMeq, sq] at h1
    refine h1.trans ?_
    calc sqN v * sqN (conv F w) ≤ sqN v * (c * sqN w) := by gcongr; exact h w
      _ = c * sqN v * M := by rw [hwM]; ring
  by_cases hM0 : M = 0
  · rw [hM0]; exact zero_le
  · exact (ENNReal.mul_le_mul_iff_left hM0 hMfin).1 hsq

theorem sqN_conv_ker_iterate_le {F : Γ → ℝ≥0∞} {c : ℝ≥0∞} (hF : sqN F = 1) (hc : 1 ≤ c)
    (h : ∀ v, sqN (conv F v) ≤ c * sqN v) (n : ℕ) :
    sqN ((conv (ker F))^[n + 1] delta) ≤ c ^ (2 * n + 1) := by
  have hF' : sqN F ≠ ⊤ := by simp [hF]
  induction n with
  | zero =>
    rw [zero_add, Function.iterate_one, conv_ker, conv_delta]
    simpa [hF] using sqN_conv_star_le hF' hc h F
  | succ n ih =>
    rw [Function.iterate_succ_apply', conv_ker]
    calc _ ≤ c * sqN (conv F ((conv (ker F))^[n + 1] delta)) := sqN_conv_star_le hF' hc h _
      _ ≤ c * (c * c ^ (2 * n + 1)) := by
          gcongr
          exact (h _).trans (by gcongr)
      _ = _ := by ring

end conv

/-! ### The operator `λ(f)` -/

section operator
variable {Γ : Type*} [Group Γ]

theorem leftReg_apply (f : Γ →₀ ℂ) (ξ : EllTwo Γ) (y : Γ) :
    leftReg f ξ y = ∑ g ∈ f.support, f g * ξ (g⁻¹ * y) := by
  have h : leftReg f ξ = ∑ g ∈ f.support, f g • translate g ξ := by
    simp [leftReg, Finsupp.sum]
  rw [h, lp.coeFn_sum, Finset.sum_apply]
  rfl

omit [Group Γ] in
theorem sqN_eq_norm (ξ : EllTwo Γ) :
    sqN (fun x => ENNReal.ofReal ‖ξ x‖) = ENNReal.ofReal (‖ξ‖ ^ 2) := by
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h := lp.norm_rpow_eq_tsum h2 ξ
  have hs := (memℓp_gen_iff h2).1 (lp.memℓp ξ)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h hs
  rw [h, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs, sqN]
  exact tsum_congr fun x => (ENNReal.ofReal_pow (norm_nonneg _) 2).symm

/-- The function `f` with values in `ℝ≥0∞`. -/
noncomputable def toE (f : Γ →₀ ℂ) (g : Γ) : ℝ≥0∞ := ENNReal.ofReal (f g).re

theorem sqN_conv_toE_le_of_ne_top {f : Γ →₀ ℂ} (hf : IsNonneg f) (v : Γ → ℝ≥0∞) (hv : sqN v ≠ ⊤) :
    sqN (conv (toE f) v) ≤ ENNReal.ofReal (‖leftReg f‖ ^ 2) * sqN v := by
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hvx : ∀ x, v x ≠ ⊤ := fun x hx => ENNReal.ne_top_of_tsum_ne_top hv x (by simp [hx])
  have hmem : Memℓp (fun x => ((v x).toReal : ℂ)) 2 := by
    refine (memℓp_gen_iff h2).2 ?_
    have := ENNReal.summable_toReal hv
    simpa [ENNReal.toReal_pow] using this
  set ξ : EllTwo Γ := ⟨fun x => ((v x).toReal : ℂ), hmem⟩ with hξ
  have hξx : ∀ x, ξ x = ((v x).toReal : ℂ) := fun _ => rfl
  have h1 : (fun x => ENNReal.ofReal ‖ξ x‖) = v := by
    funext x
    rw [hξx, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hvx x)]
  have h3 : (fun y => ENNReal.ofReal ‖leftReg f ξ y‖) = conv (toE f) v := by
    funext y
    have e1 : conv (toE f) v y = ∑ g ∈ f.support, toE f g * v (g⁻¹ * y) := by
      rw [conv, ← ((Equiv.inv Γ).trans (Equiv.mulRight y)).tsum_eq,
        tsum_eq_sum (s := f.support) fun g hg => ?_]
      · simp
      · simp [toE, Finsupp.notMem_support_iff.1 hg]
    have e2 : leftReg f ξ y = ((∑ g ∈ f.support, (f g).re * (v (g⁻¹ * y)).toReal : ℝ) : ℂ) := by
      rw [leftReg_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [hξx, Complex.ofReal_mul]
      congr 1
      exact Complex.ext rfl (hf g).2
    have e3 : ∀ g ∈ f.support, 0 ≤ (f g).re * (v (g⁻¹ * y)).toReal := fun g _ =>
      mul_nonneg (hf g).1 ENNReal.toReal_nonneg
    rw [e1, e2, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg e3), ENNReal.ofReal_sum_of_nonneg e3]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [ENNReal.ofReal_mul (hf g).1, ENNReal.ofReal_toReal (hvx _), toE]
  have h4 := sqN_eq_norm (leftReg f ξ)
  have h5 := sqN_eq_norm ξ
  rw [h3] at h4
  rw [h1] at h5
  rw [h4, h5, ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ((leftReg f).le_opNorm ξ) 2)

omit [Group Γ] in
theorem sqN_toE {f : Γ →₀ ℂ} (hf : IsNonneg f) (hf1 : ∑ g ∈ f.support, ‖f g‖ ^ 2 = 1) : sqN (toE f) = 1 := by
  rw [sqN, tsum_eq_sum (s := f.support) fun g hg => by simp [toE, Finsupp.notMem_support_iff.1 hg],
    ← ENNReal.ofReal_one, ← hf1, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  refine Finset.sum_congr rfl fun g _ => ?_
  have h : f g = ((f g).re : ℂ) := Complex.ext rfl (hf g).2
  rw [toE, ← ENNReal.ofReal_pow (hf g).1]
  conv_rhs => rw [h, Complex.norm_real, Real.norm_of_nonneg (hf g).1]

theorem sqN_delta : sqN (delta : Γ → ℝ≥0∞) = 1 := by
  rw [sqN, tsum_eq_single 1 fun x hx => by simp [delta, hx]]
  simp [delta]

theorem one_le_ofReal {f : Γ →₀ ℂ} (hf : IsNonneg f) (hf1 : ∑ g ∈ f.support, ‖f g‖ ^ 2 = 1) :
    1 ≤ ENNReal.ofReal (‖leftReg f‖ ^ 2) := by
  have h := sqN_conv_toE_le_of_ne_top hf delta (by simp [sqN_delta])
  rwa [conv_delta, sqN_toE hf hf1, sqN_delta, mul_one] at h

theorem sqN_conv_toE_le {f : Γ →₀ ℂ} (hf : IsNonneg f) (hf1 : ∑ g ∈ f.support, ‖f g‖ ^ 2 = 1) (v : Γ → ℝ≥0∞) :
    sqN (conv (toE f) v) ≤ ENNReal.ofReal (‖leftReg f‖ ^ 2) * sqN v := by
  by_cases hv : sqN v = ⊤
  · rw [hv, ENNReal.mul_top (zero_lt_one.trans_le (one_le_ofReal hf hf1)).ne']
    exact le_top
  · exact sqN_conv_toE_le_of_ne_top hf v hv

end operator

/-! ### Paths in the group -/

section paths
variable {Γ : Type*} [Group Γ]

/-- The product of `a (x_{i+1} x_i⁻¹)` over the steps of a path. -/
noncomputable def wt (a : Γ → ℝ≥0∞) : {l : ℕ} → DPath Γ l → ℝ≥0∞
  | 0, _ => 1
  | _ + 1, p => wt a p.1 * a (first p.2 * (last p.1)⁻¹) * wt a p.2

theorem first_map {V V' : Type*} (φ : V → V') : ∀ {l : ℕ} (p : DPath V l), first (p.map φ) = φ (first p)
  | 0, _ => rfl
  | _ + 1, p => first_map φ p.1

theorem last_map {V V' : Type*} (φ : V → V') : ∀ {l : ℕ} (p : DPath V l), last (p.map φ) = φ (last p)
  | 0, _ => rfl
  | _ + 1, p => last_map φ p.2

theorem map_map {V V' V'' : Type*} (φ : V → V') (ψ : V' → V'') :
    ∀ {l : ℕ} (p : DPath V l), (p.map φ).map ψ = p.map fun x => ψ (φ x)
  | 0, _ => rfl
  | _ + 1, p => Prod.ext (map_map φ ψ p.1) (map_map φ ψ p.2)

theorem map_id' {V : Type*} : ∀ {l : ℕ} (p : DPath V l), (p.map fun x => x) = p
  | 0, _ => rfl
  | _ + 1, p => Prod.ext (map_id' p.1) (map_id' p.2)

theorem map_injective {V V' : Type*} {φ : V → V'} (hφ : Function.Injective φ) :
    ∀ {l : ℕ}, Function.Injective (DPath.map φ : DPath V l → DPath V' l)
  | 0 => hφ
  | _ + 1 => fun _ _ h =>
    Prod.ext (map_injective hφ (congrArg Prod.fst h)) (map_injective hφ (congrArg Prod.snd h))

theorem wt_map_mul (a : Γ → ℝ≥0∞) (h : Γ) : ∀ {l : ℕ} (p : DPath Γ l), wt a (p.map fun x => x * h) = wt a p
  | 0, _ => rfl
  | _ + 1, p => by
    change wt a (p.1.map _) * a (first (p.2.map _) * (last (p.1.map _))⁻¹) * wt a (p.2.map _) = _
    rw [wt_map_mul a h p.1, wt_map_mul a h p.2, first_map, last_map]
    simp [wt]

/-- The sum over all paths of level `l` is a power of the convolution operator. -/
theorem tsum_wt_eq (a : Γ → ℝ≥0∞) : ∀ (l : ℕ) (v : Γ → ℝ≥0∞) (y : Γ),
    ∑' u : DPath Γ l, wt a u * a (y * (last u)⁻¹) * v (first u) = (conv a)^[2 ^ l] v y
  | 0, v, y => by
    change ∑' u : Γ, 1 * a (y * u⁻¹) * v u = _
    simp [conv]
  | l + 1, v, y => by
    rw [pow_succ, mul_two, Function.iterate_add_apply, ← tsum_wt_eq a l]
    simp_rw [← tsum_wt_eq a l v]
    change ∑' u : DPath Γ l × DPath Γ l, wt a u.1 * a (first u.2 * (last u.1)⁻¹) * wt a u.2 *
      a (y * (last u.2)⁻¹) * v (first u.1) = _
    rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
    refine tsum_congr fun q => ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun p => by ring

/-- The sum of the weights of the paths from `x` with label `z`, with one more step to `y`. -/
noncomputable def blockE (a : Γ → ℝ≥0∞) {j : ℕ} (lab : DPath Γ j → Γ) (z y x : Γ) : ℝ≥0∞ :=
  open Classical in ∑' p : DPath Γ j, if first p = x ∧ lab p = z then wt a p * a (y * (last p)⁻¹) else 0

/-- **Counting.** A path with label `z` is determined by its steps. -/
theorem tsum_blockE_le (a : Γ → ℝ≥0∞) {j : ℕ} (lab : DPath Γ j → Γ)
    (hlab : ∀ (p : DPath Γ j) (h : Γ), lab (p.map fun x => x * h) = h⁻¹ * lab p) (z g : Γ) :
    ∑' x, blockE a lab z (g * x) x ≤ (conv a)^[2 ^ j] delta g := by
  classical
  rw [← tsum_wt_eq]
  simp only [blockE]
  rw [ENNReal.tsum_comm]
  have h1 : ∀ p : DPath Γ j, (∑' x, if first p = x ∧ lab p = z then wt a p * a (g * x * (last p)⁻¹) else 0) =
      {p | lab p = z}.indicator (fun p => wt a p * a (g * first p * (last p)⁻¹)) p := by
    intro p
    rw [tsum_eq_single (first p) fun x hx => by simp [Ne.symm hx]]
    simp [Set.indicator_apply]
  simp_rw [h1]
  rw [← tsum_subtype]
  set φ : {p : DPath Γ j | lab p = z} → DPath Γ j := fun p => p.1.map fun x => x * (first p.1)⁻¹ with hφ
  have hinj : Function.Injective φ := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩ hpq
    replace hp : lab p = z := hp
    replace hq : lab q = z := hq
    simp only [hφ] at hpq
    have h2 := congrArg lab hpq
    rw [hlab, hlab, hp, hq, inv_inv, inv_inv, mul_left_inj] at h2
    have h3 := congrArg (DPath.map fun x => x * first p) hpq
    rw [map_map, map_map, h2] at h3
    simp only [inv_mul_cancel_right, map_id'] at h3
    exact Subtype.ext h3
  refine le_trans (le_of_eq ?_) (ENNReal.tsum_comp_le_tsum_of_injective hinj _)
  refine tsum_congr fun p => ?_
  simp only [hφ, wt_map_mul, first_map, last_map, mul_inv_cancel, _root_.mul_inv_rev, inv_inv]
  simp [delta, mul_assoc]

/-- The Hilbert-Schmidt norm of the block. -/
theorem tsum_blockE_sq_le (a : Γ → ℝ≥0∞) {j : ℕ} (lab : DPath Γ j → Γ)
    (hlab : ∀ (p : DPath Γ j) (h : Γ), lab (p.map fun x => x * h) = h⁻¹ * lab p) (z : Γ) :
    ∑' y, ∑' x, blockE a lab z y x ^ 2 ≤ sqN ((conv a)^[2 ^ j] delta) := by
  rw [ENNReal.tsum_comm]
  have h1 : ∀ x, ∑' y, blockE a lab z y x ^ 2 = ∑' g, blockE a lab z (g * x) x ^ 2 := fun x =>
    ((Equiv.mulRight x).tsum_eq fun y => blockE a lab z y x ^ 2).symm
  simp_rw [h1]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun g => (tsum_sq_le _).trans ?_
  exact pow_le_pow_left₀ zero_le (tsum_blockE_le a lab hlab z g) 2

end paths

/-! ### The matrices on `W` -/

section matrices
variable {Γ : Type*} [Group Γ]

theorem gram_nonneg {f : Γ →₀ ℂ} (hf : IsNonneg f) (W : Finset Γ) (y x : W) :
    0 ≤ ((convMat f W)ᵀ * convMat f W) y x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (hf _).1 (hf _).1

theorem ofReal_gram_le {f : Γ →₀ ℂ} (hf : IsNonneg f) (W : Finset Γ) (y x : W) :
    ENNReal.ofReal (((convMat f W)ᵀ * convMat f W) y x) ≤ ker (toE f) ((y : Γ) * (x : Γ)⁻¹) := by
  have e : ((convMat f W)ᵀ * convMat f W) y x =
      ∑ u : W, (f ((u : Γ) * (y : Γ)⁻¹)).re * (f ((u : Γ) * (x : Γ)⁻¹)).re := rfl
  rw [e, ENNReal.ofReal_sum_of_nonneg fun u _ => mul_nonneg (hf _).1 (hf _).1]
  have hinj : Function.Injective fun u : W => (u : Γ) * (x : Γ)⁻¹ := fun u u' h =>
    Subtype.ext (mul_right_cancel h)
  refine le_trans (le_of_eq ?_) (ENNReal.tsum_comp_le_tsum_of_injective hinj _)
  rw [tsum_fintype]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [ENNReal.ofReal_mul (hf _).1]
  simp [toE, mul_assoc]

theorem weight_nonneg {V : Type*} {A : Matrix V V ℝ} (hA : ∀ y x, 0 ≤ A y x) :
    ∀ {l : ℕ} (p : DPath V l), 0 ≤ weight A p
  | 0, _ => zero_le_one
  | _ + 1, p => mul_nonneg (mul_nonneg (weight_nonneg hA p.1) (hA _ _)) (weight_nonneg hA p.2)

theorem ofReal_weight_le {W : Finset Γ} {A : Matrix W W ℝ} (hA : ∀ y x, 0 ≤ A y x) {a : Γ → ℝ≥0∞}
    (h : ∀ y x : W, ENNReal.ofReal (A y x) ≤ a ((y : Γ) * (x : Γ)⁻¹)) :
    ∀ {l : ℕ} (p : DPath W l), ENNReal.ofReal (weight A p) ≤ wt a (p.map Subtype.val)
  | 0, _ => by simp [weight, wt]
  | _ + 1, p => by
    change ENNReal.ofReal (weight A p.1 * A (first p.2) (last p.1) * weight A p.2) ≤
      wt a (p.1.map Subtype.val) * a (first (p.2.map Subtype.val) * (last (p.1.map Subtype.val))⁻¹) *
        wt a (p.2.map Subtype.val)
    rw [ENNReal.ofReal_mul (mul_nonneg (weight_nonneg hA _) (hA _ _)), ENNReal.ofReal_mul (weight_nonneg hA _),
      first_map, last_map]
    exact mul_le_mul' (mul_le_mul' (ofReal_weight_le hA h p.1) (h _ _)) (ofReal_weight_le hA h p.2)

theorem ofReal_blockMat_le {W : Finset Γ} {A : Matrix W W ℝ} (hA : ∀ y x, 0 ≤ A y x) {a : Γ → ℝ≥0∞}
    (h : ∀ y x : W, ENNReal.ofReal (A y x) ≤ a ((y : Γ) * (x : Γ)⁻¹)) (j : ℕ) (lab : DPath Γ j → Γ) (z : Γ)
    (y x : W) :
    ENNReal.ofReal (blockMat A j (fun p => lab (p.map Subtype.val)) z y x) ≤ blockE a lab z y x := by
  classical
  have e : blockMat A j (fun p => lab (p.map Subtype.val)) z y x =
      ∑ p : DPath W j, if first p = x ∧ lab (p.map Subtype.val) = z then weight A p * A y (last p) else 0 := by
    rw [blockMat, Finset.sum_filter]
    exact Finset.sum_congr rfl fun p _ => by congr
  have hnn : ∀ p : DPath W j, 0 ≤ weight A p * A y (last p) := fun p => mul_nonneg (weight_nonneg hA p) (hA _ _)
  rw [e, ENNReal.ofReal_sum_of_nonneg fun p _ => by split_ifs <;> [exact hnn p; exact le_rfl], blockE]
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective (map_injective (V := W) Subtype.val_injective) _)
  rw [tsum_fintype]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [first_map, last_map]
  by_cases hp : first p = x ∧ lab (p.map Subtype.val) = z
  · rw [ite_eq_left hp, ite_eq_left ⟨congrArg _ hp.1, hp.2⟩, ENNReal.ofReal_mul (weight_nonneg hA p)]
    exact mul_le_mul' (ofReal_weight_le hA h p) (h _ _)
  · rw [ite_eq_right hp, ENNReal.ofReal_zero]
    exact zero_le

theorem ofReal_sum_sq {ι κ : Type*} [Fintype ι] [Fintype κ] {K : ι → κ → ℝ} (hK : ∀ y x, 0 ≤ K y x) :
    ENNReal.ofReal (∑ y, ∑ x, K y x ^ 2) = ∑ y, ∑ x, ENNReal.ofReal (K y x) ^ 2 := by
  rw [ENNReal.ofReal_sum_of_nonneg fun y _ => Finset.sum_nonneg fun x _ => sq_nonneg _]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun x _ => sq_nonneg _]
  exact Finset.sum_congr rfl fun x _ => ENNReal.ofReal_pow (hK y x) 2

omit [Group Γ] in
theorem sum_sum_le_tsum (W : Finset Γ) (k : Γ → Γ → ℝ≥0∞) : ∑ y : W, ∑ x : W, k y x ≤ ∑' y, ∑' x, k y x := by
  rw [Finset.sum_coe_sort W fun y => ∑ x : W, k y x]
  refine le_trans (Finset.sum_le_sum fun y _ => ?_) (ENNReal.sum_le_tsum W)
  rw [Finset.sum_coe_sort W fun x => k y x]
  exact ENNReal.sum_le_tsum W

/-- The operator norm is at most the Hilbert-Schmidt norm. -/
theorem norm_le_of_sum_sq_le {W : Type*} [Fintype W] [DecidableEq W] (K : Matrix W W ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∑ y, ∑ x, K y x ^ 2 ≤ c ^ 2) : ‖K‖ ≤ c := by
  refine norm_le_of_forall hc fun v => ?_
  calc ∑ y, (K *ᵥ v) y ^ 2 ≤ ∑ y, (∑ x, K y x ^ 2) * ∑ x, v x ^ 2 :=
        Finset.sum_le_sum fun y _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ y, ∑ x, K y x ^ 2) * ∑ x, v x ^ 2 := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end matrices

end LabelBoundAux

open LabelBoundAux in
/-- **Lemma 2.2 of Ma, Tiwari and Yu.** -/
theorem norm_blockMat_le {Γ : Type*} [Group Γ] (f : Γ →₀ ℂ) (hf : IsNonneg f)
    (hf1 : ∑ g ∈ f.support, ‖f g‖ ^ 2 = 1) (W : Finset Γ) [DecidableEq W] (j : ℕ) (lab : DPath Γ j → Γ)
    (hlab : ∀ (p : DPath Γ j) (h : Γ), lab (p.map fun x => x * h) = h⁻¹ * lab p) (z : Γ) :
    ‖blockMat ((convMat f W)ᵀ * convMat f W) j (fun p => lab (p.map Subtype.val)) z‖ ≤
      ‖leftReg f‖ ^ (2 * 2 ^ j - 1) := by
  set K := blockMat ((convMat f W)ᵀ * convMat f W) j (fun p => lab (p.map Subtype.val)) z with hK
  refine norm_le_of_sum_sq_le K (by positivity) ?_
  have hA := gram_nonneg hf W
  have hK0 : ∀ y x, 0 ≤ K y x := fun y x =>
    Finset.sum_nonneg fun p _ => mul_nonneg (weight_nonneg hA p) (hA _ _)
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ j = n + 1 := ⟨2 ^ j - 1, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  calc ENNReal.ofReal (∑ y, ∑ x, K y x ^ 2)
      = ∑ y, ∑ x, ENNReal.ofReal (K y x) ^ 2 := ofReal_sum_sq hK0
    _ ≤ ∑ y : W, ∑ x : W, blockE (ker (toE f)) lab z y x ^ 2 := by
        refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun x _ => ?_
        exact pow_le_pow_left₀ zero_le (ofReal_blockMat_le hA (ofReal_gram_le hf W) j lab z y x) 2
    _ ≤ ∑' y, ∑' x, blockE (ker (toE f)) lab z y x ^ 2 :=
        sum_sum_le_tsum W fun y x => blockE (ker (toE f)) lab z y x ^ 2
    _ ≤ sqN ((conv (ker (toE f)))^[2 ^ j] delta) := tsum_blockE_sq_le _ lab hlab z
    _ ≤ ENNReal.ofReal (‖leftReg f‖ ^ 2) ^ (2 * n + 1) := by
        rw [hn]
        exact sqN_conv_ker_iterate_le (sqN_toE hf hf1) (one_le_ofReal hf hf1) (sqN_conv_toE_le hf hf1) n
    _ = ENNReal.ofReal ((‖leftReg f‖ ^ (2 * 2 ^ j - 1)) ^ 2) := by
        rw [← ENNReal.ofReal_pow (sq_nonneg _), ← pow_mul, ← pow_mul, hn]
        congr 2
        omega

end BaumConnesCAT0
