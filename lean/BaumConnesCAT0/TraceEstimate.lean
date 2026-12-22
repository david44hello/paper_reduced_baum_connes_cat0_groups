-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.GoodLevel
public import BaumConnesCAT0.Transfer
public import BaumConnesCAT0.LabelBound
public import BaumConnesCAT0.Growth

/-!
# The trace estimate with explicit constants

This is the estimate of Sections 2 to 4 of Ma, Tiwari and Yu, with explicit dependence on the radius `B` of the
set `W` and on the part `c` of the norm that is seen on `W`. Both may depend on the radius of the support of `f`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Matrix

namespace BaumConnesCAT0

namespace TraceEstimateAux

open DPath Filter Topology
open scoped ENNReal

/-! ### The convolution operator has norm at least one -/

theorem one_le_norm_leftReg {Γ : Type*} [Group Γ] (f : Γ →₀ ℂ) (hf1 : ∑ g ∈ f.support, ‖f g‖ ^ 2 = 1) :
    1 ≤ ‖leftReg f‖ := by
  classical
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  set e : EllTwo Γ := lp.single 2 (1 : Γ) (1 : ℂ) with he
  have he1 : ‖e‖ = 1 := by rw [he, lp.norm_single (by norm_num)]; simp
  have h3 : ∀ g x : Γ, e (g⁻¹ * x) = if g = x then 1 else 0 := by
    intro g x
    rw [he, lp.single_apply]
    by_cases h : g = x
    · subst h; simp
    · rw [ite_eq_right h, Pi.single_eq_of_ne]
      exact fun h' => h (inv_mul_eq_one.1 h')
  have hval : ∀ x, leftReg f e x = f x := by
    intro x
    have h4 : leftReg f e = ∑ g ∈ f.support, f g • translate g e := by
      simp [leftReg, Finsupp.sum]
    rw [h4, lp.coeFn_sum]
    simp only [Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, translate_apply, smul_eq_mul, h3]
    simp [eq_comm]
  have hn : ‖leftReg f e‖ ^ 2 = 1 := by
    have h5 := lp.norm_rpow_eq_tsum h2 (leftReg f e)
    simp only [hval, ENNReal.toReal_ofNat, Real.rpow_ofNat] at h5
    rw [h5, tsum_eq_sum (s := f.support), hf1]
    intro x hx
    rw [Finsupp.notMem_support_iff.1 hx]; simp
  have hn1 : ‖leftReg f e‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hn
  have h6 := (leftReg f).le_opNorm e
  rwa [hn1, he1, mul_one] at h6

/-! ### Labels -/

section labels
variable {V V' X Γ : Type*}

theorem first_map (g : V → V') : ∀ {l : ℕ} (p : DPath V l), first (p.map g) = g (first p)
  | 0, _ => rfl
  | _ + 1, p => first_map g p.1

theorem center_map (mid : X → X → X) (pt : V' → X) (g : V → V') :
    ∀ (l : ℕ) (p : DPath V l), center mid pt l (p.map g) = center mid (fun v => pt (g v)) l p
  | 0, _ => rfl
  | l + 1, p => congrArg₂ mid (center_map mid pt g l p.1) (center_map mid pt g l p.2)

theorem all_of_forall {Q : V → Prop} (h : ∀ v, Q v) : ∀ {l : ℕ} (p : DPath V l), p.All Q
  | 0, v => h v
  | _ + 1, p => ⟨all_of_forall h p.1, all_of_forall h p.2⟩

variable [Group Γ] [MulAction Γ X]

theorem center_smul {mid : X → X → X} (hmidΓ : ∀ (g : Γ) (x y : X), g • mid x y = mid (g • x) (g • y))
    (pt : V → X) (h : Γ) :
    ∀ (l : ℕ) (p : DPath V l), center mid (fun v => h • pt v) l p = h • center mid pt l p
  | 0, _ => rfl
  | l + 1, p => by
    rw [center, center, hmidΓ, center_smul hmidΓ pt h l p.1, center_smul hmidΓ pt h l p.2]

/-- The label of a path in the group: an element whose orbit point is close to the dyadic midpoint. -/
def label (mid : X → X → X) (r : X → Γ) (o : X) (l : ℕ) (p : DPath Γ l) : Γ :=
  (first p)⁻¹ * r (first p • center mid (fun x : Γ => x⁻¹ • o) l p)

theorem label_map {mid : X → X → X} (hmidΓ : ∀ (g : Γ) (x y : X), g • mid x y = mid (g • x) (g • y))
    (r : X → Γ) (o : X) (l : ℕ) (p : DPath Γ l) (h : Γ) :
    label mid r o l (p.map fun x => x * h) = h⁻¹ * label mid r o l p := by
  have h1 : center mid (fun x : Γ => x⁻¹ • o) l (p.map fun x => x * h) =
      h⁻¹ • center mid (fun x : Γ => x⁻¹ • o) l p := by
    rw [center_map, ← center_smul hmidΓ]
    simp only [_root_.mul_inv_rev, mul_smul]
  rw [label, label, first_map, h1, smul_smul, mul_inv_cancel_right, _root_.mul_inv_rev, mul_assoc]

theorem dist_label_le {X : Type*} [MetricSpace X] [MulAction Γ X]
    (hiso : ∀ (g : Γ) (x y : X), dist (g • x) (g • y) = dist x y) (mid : X → X → X) {r : X → Γ} (o : X) {b₀ : ℝ}
    (hr : ∀ x, dist x (r x • o) ≤ b₀) (l : ℕ) (p : DPath Γ l) :
    dist (label mid r o l p • o) (center mid (fun x : Γ => x⁻¹ • o) l p) ≤ b₀ := by
  rw [← hiso (first p), label, smul_smul, mul_inv_cancel_left, dist_comm]
  exact hr _

end labels

/-! ### Comparison of chains -/

section chains
variable {V Y Y' : Type*} (R : Y → Y' → Prop) {j : ℕ} {q : ∀ l, DPath V l → Y} {q' : ∀ l, DPath V l → Y'}
  (hq : ∀ l p, R (q l p) (q' l p))
include hq

theorem firstQ_rel : ∀ (L : ℕ) (p : DPath V L), R (firstQ j q L p) (firstQ j q' L p)
  | 0, p => hq 0 p
  | L + 1, p => by
    rw [firstQ, firstQ]; split_ifs
    · exact hq _ _
    · exact firstQ_rel L p.1

theorem lastQ_rel : ∀ (L : ℕ) (p : DPath V L), R (lastQ j q L p) (lastQ j q' L p)
  | 0, p => hq 0 p
  | L + 1, p => by
    rw [lastQ, lastQ]; split_ifs
    · exact hq _ _
    · exact lastQ_rel L p.2

theorem chain_le {d : Y → Y → ℝ} {d' : Y' → Y' → ℝ} {a E : ℝ}
    (hd : ∀ y₁ y₂ x₁ x₂, R y₁ x₁ → R y₂ x₂ → d y₁ y₂ ≤ a * d' x₁ x₂ + E) {L : ℕ} (hL : j ≤ L) (p : DPath V L) :
    chain j q d L p ≤ a * chain j q' d' L p + (2 ^ (L - j) - 1) * E := by
  induction L, hL using Nat.le_induction with
  | base => rw [BaumConnesCAT0.chain_self, BaumConnesCAT0.chain_self]; simp
  | succ L hL ih =>
    have hn : ¬ L + 1 ≤ j := by omega
    rw [chain, chain, ite_eq_right hn, ite_eq_right hn, Nat.succ_sub hL, pow_succ]
    have h1 := ih p.1
    have h2 := ih p.2
    have h3 := hd _ _ _ _ (lastQ_rel R (j := j) hq L p.1) (firstQ_rel R (j := j) hq L p.2)
    linarith

end chains

/-! ### The norm of a nonnegative symmetric matrix -/

section matrices
variable {W : Type*} [Fintype W] [DecidableEq W]

theorem norm_le_sum_entries (M : Matrix W W ℝ) (hM : ∀ y x, 0 ≤ M y x) : ‖M‖ ≤ ∑ y, ∑ x, M y x := by
  have hS : 0 ≤ ∑ y, ∑ x, M y x := Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun x _ => hM y x
  refine norm_le_of_forall hS fun v => ?_
  have hv : 0 ≤ ∑ x, v x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ∀ y, (M *ᵥ v) y ^ 2 ≤ (∑ x, M y x) ^ 2 * ∑ x, v x ^ 2 := fun y => by
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => M y x) v).trans ?_
    exact mul_le_mul_of_nonneg_right (Finset.sum_sq_le_sq_sum_of_nonneg fun x _ => hM y x) hv
  calc ∑ y, (M *ᵥ v) y ^ 2 ≤ ∑ y, (∑ x, M y x) ^ 2 * ∑ x, v x ^ 2 := Finset.sum_le_sum fun y _ => h1 y
    _ = (∑ y, (∑ x, M y x) ^ 2) * ∑ x, v x ^ 2 := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.sum_sq_le_sq_sum_of_nonneg fun y _ =>
        Finset.sum_nonneg fun x _ => hM y x) hv

theorem pow_entries_nonneg {M : Matrix W W ℝ} (hM : ∀ y x, 0 ≤ M y x) (n : ℕ) : ∀ y x, 0 ≤ (M ^ n) y x := by
  induction n with
  | zero => intro y x; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ n ih =>
    intro y x
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (ih y z) (hM z x)

theorem norm_gram_pow (U : Matrix W W ℝ) (L : ℕ) : ‖(Uᵀ * U) ^ 2 ^ L‖ = ‖U‖ ^ (2 * 2 ^ L) := by
  have h1 : IsSelfAdjoint (Uᵀ * U) := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact IsSelfAdjoint.star_mul_self U
  rw [h1.norm_pow_two_pow, ← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose_mul_self, pow_mul, sq]

/-- The norm of `U` is seen by the paths of level `L` for `Uᵀ U`. -/
theorem norm_pow_le_sum_weight (U : Matrix W W ℝ) (hU : ∀ y x, 0 ≤ (Uᵀ * U) y x) (L : ℕ) :
    ‖U‖ ^ (2 * 2 ^ L) ≤ ∑ p : DPath W L, ∑ x' : W, weight (Uᵀ * U) p * (Uᵀ * U) x' (last p) := by
  rw [sum_weight_eq, ← norm_gram_pow]
  exact norm_le_sum_entries _ (pow_entries_nonneg hU _)

end matrices

/-! ### The limit -/

theorem sum_exchange {P I : Type*} [Fintype P] [Fintype I] (s : Finset ℕ) (e : ℕ → ℝ) (g : ℕ → P → I → ℝ) :
    ∑ p, ∑ x, ∑ j ∈ s, e j * g j p x = ∑ j ∈ s, e j * ∑ p, ∑ x, g j p x := by
  simp_rw [Finset.mul_sum]
  exact (Finset.sum_congr rfl fun p _ => Finset.sum_comm).trans Finset.sum_comm

theorem limit_bound {J : ℕ} {t S ℓ : ℝ} (hℓ : 0 ≤ ℓ) (C : ℕ → ℝ) (hC : ∀ j, 0 ≤ C j)
    (h : ∀ L, J ≤ L → Real.exp (2 * 2 ^ L * (t - ℓ)) ≤ ∑ j ∈ Finset.Icc 1 J,
      Real.exp (2 ^ (L - j) * S) * (C j * Real.exp ((2 * 2 ^ j - 1) * 2 ^ (L - j) * t))) :
    t ≤ S + 2 ^ (J + 1) * ℓ := by
  by_contra hlt
  rw [not_le] at hlt
  set δ : ℝ := t - S - 2 ^ (J + 1) * ℓ with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have h1 : ∀ L, J ≤ L → 1 ≤ ∑ j ∈ Finset.Icc 1 J, C j * Real.exp (-(δ * 2 ^ (L - j))) := by
    intro L hL
    have hpos := Real.exp_pos (2 * 2 ^ L * (t - ℓ))
    refine le_of_mul_le_mul_left ?_ hpos
    rw [mul_one, Finset.mul_sum]
    refine (h L hL).trans (Finset.sum_le_sum fun j hj => ?_)
    have hjJ := (Finset.mem_Icc.1 hj).2
    rw [mul_left_comm, mul_left_comm (Real.exp _) (C j), ← Real.exp_add, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hC j)
    have hk : (2 : ℝ) ^ L = 2 ^ j * 2 ^ (L - j) := by rw [← pow_add]; congr 1; omega
    have hk0 : (0 : ℝ) < 2 ^ (L - j) := by positivity
    have hj2 : (2 : ℝ) * 2 ^ j ≤ 2 ^ (J + 1) := by
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hjJ) (by norm_num)
    have h2 : 2 * 2 ^ j * ℓ ≤ 2 ^ (J + 1) * ℓ := mul_le_mul_of_nonneg_right hj2 hℓ
    have h3 := mul_le_mul_of_nonneg_left h2 hk0.le
    rw [hk, hδ]
    linarith
  have h2 : Tendsto (fun L : ℕ => ∑ j ∈ Finset.Icc 1 J, C j * Real.exp (-(δ * 2 ^ (L - j)))) atTop
      (𝓝 (∑ j ∈ Finset.Icc 1 J, C j * 0)) := by
    refine tendsto_finsetSum _ fun j _ => Tendsto.const_mul _ ?_
    refine Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hδ0 ?_)
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp (tendsto_sub_atTop_nat j)
  have h3 := ge_of_tendsto h2 (eventually_atTop.2 ⟨J, h1⟩)
  simp at h3
  linarith

end TraceEstimateAux

open DPath TraceEstimateAux

/-- **The trace estimate.** Let `f ≥ 0` have norm one, let the points `x⁻¹ o`, `x ∈ W`, lie in the ball of radius
`B` around `o`, and let `W` see the part `c ≤ 1` of the norm of `λ(f)`. Then for every `J ≥ 1` the logarithm of the
norm is at most `γ (8 a B / √J + 2 a b₀ + b + 1) + 2^(J+1) log (1/c)`. -/
theorem trace_estimate {Γ ι X : Type*} [Group Γ] (P : Group.Generators Γ ι) [MetricSpace X] [MulAction Γ X]
    (hiso : ∀ (g : Γ) (x y : X), dist (g • x) (g • y) = dist x y) {mid : X → X → X} (hmid : IsMidpointMap mid)
    (hmidΓ : ∀ (g : Γ) (x y : X), g • mid x y = mid (g • x) (g • y)) (o : X) {a b b₀ : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hb₀ : 0 ≤ b₀) (hw : ∀ g : Γ, (P.wordLength g : ℝ) ≤ a * dist o (g • o) + b) {r : X → Γ}
    (hr : ∀ x, dist x (r x • o) ≤ b₀) {γ : ℝ} (hγ : 0 < γ)
    (hsum : ∀ F : Finset Γ, ∑ g ∈ F, Real.exp (-(γ * (P.wordLength g + 1))) ≤ 1) (f : Γ →₀ ℂ) (hf : IsNonneg f)
    (hf1 : ∑ g ∈ f.support, ‖f g‖ ^ 2 = 1) (W : Finset Γ) [DecidableEq W] {B : ℝ} (hB : 0 ≤ B)
    (hWB : ∀ x ∈ W, dist o (x⁻¹ • o) ≤ B) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hcW : c * ‖leftReg f‖ ≤ ‖convMat f W‖) {J : ℕ} (hJ : 1 ≤ J) :
    Real.log ‖leftReg f‖ ≤ γ * (8 * a * B / √J + 2 * a * b₀ + b + 1) + 2 ^ (J + 1) * Real.log (1 / c) := by
  classical
  set T : ℝ := ‖leftReg f‖ with hT
  have hT1 : 1 ≤ T := one_le_norm_leftReg f hf1
  have hT0 : 0 < T := by linarith
  set A : Matrix W W ℝ := (convMat f W)ᵀ * convMat f W with hA
  have hA0 : ∀ y x, 0 ≤ A y x := fun y x => by
    rw [hA, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (hf _).1 (hf _).1
  set E : ℝ := 2 * a * b₀ + b + 1 with hE
  have hE0 : 0 ≤ E := by positivity
  set Θ : ℝ := 8 * a * B / √J + 2 * a * b₀ + b + 1 with hΘ
  let labW : ∀ l, DPath W l → Γ := fun l p => label mid r o l (p.map Subtype.val)
  let ctr : ∀ l, DPath W l → X := center mid fun x : W => (x : Γ)⁻¹ • o
  let d : Γ → Γ → ℝ := fun z z' => (P.wordLength (z⁻¹ * z') : ℝ) + 1
  -- the bound for each level
  have hlevel : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ L, j ≤ L →
      ∑ p : DPath W L, ∑ x' : W, weight A p * A x' (last p) * Real.exp (-(γ * chain j labW d L p)) ≤
        C * (T ^ (2 * 2 ^ j - 1)) ^ (2 ^ (L - j)) := fun j =>
    exists_transfer_bound A hA0 j labW (fun g => (P.wordLength g : ℝ)) γ _ (by positivity)
      (fun z => norm_blockMat_le f hf hf1 W j (label mid r o j) (fun p h => label_map hmidΓ r o j p h) z) hsum
  choose C hC0 hC using hlevel
  -- every path is good at some level
  have hlabel : ∀ l (p : DPath W l), dist (labW l p • o) (ctr l p) ≤ b₀ := fun l p => by
    have h1 := dist_label_le hiso mid o hr l (p.map Subtype.val)
    rwa [center_map] at h1
  have hlink : ∀ (z z' : Γ) (x x' : X), dist (z • o) x ≤ b₀ → dist (z' • o) x' ≤ b₀ →
      d z z' ≤ a * dist x x' + E := by
    intro z z' x x' hz hz'
    have h1 := hw (z⁻¹ * z')
    have h2 : dist o ((z⁻¹ * z') • o) = dist (z • o) (z' • o) := by
      rw [← hiso z, smul_smul, mul_inv_cancel_left]
    have h3 := dist_triangle4 (z • o) x x' (z' • o)
    rw [dist_comm x'] at h3
    have h4 : a * dist (z • o) (z' • o) ≤ a * (dist x x' + 2 * b₀) :=
      mul_le_mul_of_nonneg_left (by linarith) ha
    rw [h2] at h1
    change (P.wordLength (z⁻¹ * z') : ℝ) + 1 ≤ _
    rw [hE]
    linarith
  have hgood : ∀ L, J ≤ L → ∀ p : DPath W L, ∃ j ∈ Finset.Icc 1 J, chain j labW d L p ≤ 2 ^ (L - j) * Θ := by
    intro L hL p
    obtain ⟨j, hj1, hjJ, hj⟩ := exists_good_level (pt := fun x : W => (x : Γ)⁻¹ • o) hmid o hB (L := L) hJ p
      (all_of_forall (fun x : W => hWB x x.2) p)
    refine ⟨j, Finset.mem_Icc.2 ⟨hj1, hjJ⟩, ?_⟩
    have hjL := hjJ.trans hL
    have h1 := chain_le (fun z x => dist (z • o) x ≤ b₀) (j := j) hlabel hlink hjL p
    have h2 := mul_le_mul_of_nonneg_left (hj hjL) ha
    calc chain j labW d L p ≤ _ := h1
      _ ≤ a * (8 * B * 2 ^ (L - j) / √J) + 2 ^ (L - j) * E := by linarith
      _ = 2 ^ (L - j) * Θ := by rw [hΘ, hE]; ring
  -- the two bounds together
  have htog : ∀ L, J ≤ L → (c * T) ^ (2 * 2 ^ L) ≤ ∑ j ∈ Finset.Icc 1 J,
      Real.exp (2 ^ (L - j) * (γ * Θ)) * (C j * (T ^ (2 * 2 ^ j - 1)) ^ (2 ^ (L - j))) := by
    intro L hL
    have hterm : ∀ (p : DPath W L) (x' : W), 0 ≤ weight A p * A x' (last p) := fun p x' =>
      mul_nonneg (TransferAux.weight_nonneg hA0 p) (hA0 _ _)
    calc (c * T) ^ (2 * 2 ^ L) ≤ ‖convMat f W‖ ^ (2 * 2 ^ L) := pow_le_pow_left₀ (by positivity) hcW _
      _ ≤ ∑ p : DPath W L, ∑ x' : W, weight A p * A x' (last p) := norm_pow_le_sum_weight _ hA0 L
      _ ≤ ∑ p : DPath W L, ∑ x' : W, ∑ j ∈ Finset.Icc 1 J, Real.exp (2 ^ (L - j) * (γ * Θ)) *
            (weight A p * A x' (last p) * Real.exp (-(γ * chain j labW d L p))) := by
          refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun x' _ => ?_
          obtain ⟨j, hj, hle⟩ := hgood L hL p
          refine le_trans ?_ (Finset.single_le_sum (f := fun j => Real.exp (2 ^ (L - j) * (γ * Θ)) *
            (weight A p * A x' (last p) * Real.exp (-(γ * chain j labW d L p)))) (fun j _ =>
              mul_nonneg (Real.exp_pos _).le (mul_nonneg (hterm p x') (Real.exp_pos _).le)) hj)
          rw [mul_left_comm, ← Real.exp_add]
          refine le_mul_of_one_le_right (hterm p x') (Real.one_le_exp ?_)
          have := mul_le_mul_of_nonneg_left hle hγ.le
          linarith
      _ = ∑ j ∈ Finset.Icc 1 J, Real.exp (2 ^ (L - j) * (γ * Θ)) * ∑ p : DPath W L, ∑ x' : W,
            weight A p * A x' (last p) * Real.exp (-(γ * chain j labW d L p)) := by
          exact sum_exchange (Finset.Icc 1 J) (fun j => Real.exp (2 ^ (L - j) * (γ * Θ))) fun j p x' =>
            weight A p * A x' (last p) * Real.exp (-(γ * chain j labW d L p))
      _ ≤ _ := Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
          (hC j L ((Finset.mem_Icc.1 hj).2.trans hL)) (Real.exp_pos _).le
  -- the limit
  have hℓ : 0 ≤ Real.log (1 / c) := Real.log_nonneg (by rw [le_div_iff₀ hc]; linarith)
  refine limit_bound hℓ C hC0 fun L hL => ?_
  have hexpT : Real.exp (Real.log T) = T := Real.exp_log hT0
  have h1 : Real.exp (2 * 2 ^ L * (Real.log T - Real.log (1 / c))) = (c * T) ^ (2 * 2 ^ L) := by
    have h2 : c * T = Real.exp (Real.log T - Real.log (1 / c)) := by
      rw [Real.exp_sub, hexpT, Real.exp_log (by positivity)]
      field_simp
    rw [h2, ← Real.exp_nat_mul]
    push_cast; rfl
  have h2 : ∀ j, Real.exp ((2 * 2 ^ j - 1) * 2 ^ (L - j) * Real.log T) =
      (T ^ (2 * 2 ^ j - 1)) ^ (2 ^ (L - j)) := fun j => by
    have h3 : ((2 * 2 ^ j - 1 : ℕ) : ℝ) = 2 * 2 ^ j - 1 := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (by positivity))]; push_cast; ring
    conv_rhs => rw [← hexpT, ← pow_mul, ← Real.exp_nat_mul]
    rw [Nat.cast_mul, h3]; push_cast; rfl
  rw [h1]
  simp_rw [h2]
  exact htog L hL

end BaumConnesCAT0
