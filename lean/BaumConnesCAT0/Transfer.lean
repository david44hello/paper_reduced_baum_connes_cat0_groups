-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Paths

/-!
# Transfer matrices for dyadic paths

Sums over all dyadic paths are entries of powers of matrices. With the cost of a label sequence as an extra
factor, the matrix of a path of level `L` is a power of the matrix of one block, whose norm is at most the
largest norm of a block with fixed label.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Matrix

namespace BaumConnesCAT0

open DPath

variable {W : Type*} [Fintype W] [DecidableEq W]

namespace TransferAux

/-! ### Matrices of sums over a finite set of paths -/

section general
variable {P I : Type*} [Fintype P] [Fintype I] [DecidableEq I]

/-- The matrix of a finite set `P` of paths with start `s p`, where `u i p` is the weight of `p` with one more
step to `i`. -/
def pathMat (s : P → I) (u : I → P → ℝ) : Matrix I I ℝ := fun i k => ∑ p, if s p = k then u i p else 0

theorem pathMat_mul (s : P → I) (u : I → P → ℝ) (i k : I) :
    (pathMat s u * pathMat s u) i k = ∑ p, ∑ p', if s p = k then u (s p') p * u i p' else 0 := by
  calc (pathMat s u * pathMat s u) i k
      = ∑ m, ∑ p', ∑ p, (if s p' = m then u i p' else 0) * (if s p = k then u m p else 0) := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun m _ => by rw [pathMat, pathMat, Finset.sum_mul_sum]
    _ = ∑ p', ∑ p, ∑ m, (if s p' = m then u i p' else 0) * (if s p = k then u m p else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p' _ => Finset.sum_comm
    _ = ∑ p', ∑ p, if s p = k then u (s p') p * u i p' else 0 := by
        refine Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun p _ => ?_
        simp [mul_comm]
    _ = _ := Finset.sum_comm

theorem sum_pathMat (s : P → I) (u : I → P → ℝ) :
    ∑ i, ∑ k, pathMat s u i k = ∑ p, ∑ i, u i p := by
  calc ∑ i, ∑ k, pathMat s u i k = ∑ i, ∑ p, u i p := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [pathMat]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => by simp
    _ = _ := Finset.sum_comm

theorem entry_le_norm (M : Matrix I I ℝ) (i k : I) : M i k ≤ ‖M‖ := by
  have h := sum_sq_mulVec_le M (Pi.single k 1)
  have h1 : ∑ x, (Pi.single k (1 : ℝ) : I → ℝ) x ^ 2 = 1 := by simp [Pi.single_apply]
  rw [h1, mul_one] at h
  have h2 : M i k ^ 2 ≤ ‖M‖ ^ 2 := by
    refine le_trans ?_ h
    have h3 := Finset.single_le_sum (f := fun y => (M *ᵥ Pi.single k 1) y ^ 2)
      (fun y _ => sq_nonneg _) (Finset.mem_univ i)
    simpa using h3
  exact (abs_le_of_sq_le_sq' h2 (norm_nonneg _)).2

theorem sum_entries_le (M : Matrix I I ℝ) : ∑ i, ∑ k, M i k ≤ (Fintype.card I : ℝ) ^ 2 * ‖M‖ := by
  calc ∑ i, ∑ k, M i k ≤ ∑ _i : I, ∑ _k : I, ‖M‖ :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => entry_le_norm M i k
    _ = _ := by simp; ring

end general

/-! ### Schur's bound -/

/-- A block matrix with blocks `E z z' • K z`, where all row and column sums of `E` are at most one. -/
theorem norm_block_le {Z : Type*} [Fintype Z] [DecidableEq Z] (K : Z → Matrix W W ℝ) (E : Z → Z → ℝ)
    (hE : ∀ z z', 0 ≤ E z z') (hcol : ∀ z', ∑ z, E z z' ≤ 1) (hrow : ∀ z, ∑ z', E z z' ≤ 1)
    {κ : ℝ} (hκ : 0 ≤ κ) (hK : ∀ z, ‖K z‖ ≤ κ) (N : Matrix (W × Z) (W × Z) ℝ)
    (hN : ∀ x' z' x z, N (x', z') (x, z) = K z x' x * E z z') : ‖N‖ ≤ κ := by
  refine norm_le_of_forall hκ fun v => ?_
  set t : Z → W → ℝ := fun z => K z *ᵥ fun x => v (x, z) with ht
  have h1 : ∀ x' z', (N *ᵥ v) (x', z') = ∑ z, E z z' * t z x' := by
    intro x' z'
    simp only [Matrix.mulVec, dotProduct, ht]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [hN]; ring
  have h2 : ∀ x' z', (N *ᵥ v) (x', z') ^ 2 ≤ ∑ z, E z z' * t z x' ^ 2 := by
    intro x' z'
    rw [h1]
    have h3 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun z => E z z' * t z x') (f := fun z => E z z') (g := fun z => E z z' * t z x' ^ 2)
      (fun z _ => hE z z') (fun z _ => mul_nonneg (hE z z') (sq_nonneg _)) (fun z _ => le_of_eq (by ring))
    refine h3.trans (mul_le_of_le_one_left ?_ (hcol z'))
    exact Finset.sum_nonneg fun z _ => mul_nonneg (hE z z') (sq_nonneg _)
  have h4 : ∀ z, ∑ x', t z x' ^ 2 ≤ κ ^ 2 * ∑ x, v (x, z) ^ 2 := by
    intro z
    refine (sum_sq_mulVec_le (K z) fun x => v (x, z)).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hK z) 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc ∑ y, (N *ᵥ v) y ^ 2 = ∑ x', ∑ z', (N *ᵥ v) (x', z') ^ 2 := Fintype.sum_prod_type _
    _ ≤ ∑ x', ∑ z', ∑ z, E z z' * t z x' ^ 2 :=
        Finset.sum_le_sum fun x' _ => Finset.sum_le_sum fun z' _ => h2 x' z'
    _ = ∑ z, (∑ z', E z z') * ∑ x', t z x' ^ 2 := by
        simp only [Finset.sum_mul_sum]
        rw [Finset.sum_congr rfl fun x' _ => Finset.sum_comm, Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ => Finset.sum_comm
    _ ≤ ∑ z, κ ^ 2 * ∑ x, v (x, z) ^ 2 := by
        refine Finset.sum_le_sum fun z _ => ?_
        exact (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hrow z)).trans (h4 z)
    _ = κ ^ 2 * ∑ y, v y ^ 2 := by
        rw [← Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_comm]

/-! ### Paths -/

theorem sum_dpath_succ {V : Type*} [Fintype V] {l : ℕ} (f : DPath V (l + 1) → ℝ) :
    ∑ p, f p = ∑ p : DPath V l, ∑ p' : DPath V l, f (p, p') :=
  Fintype.sum_prod_type (α₁ := DPath V l) (α₂ := DPath V l) f

omit [Fintype W] [DecidableEq W] in
theorem weight_nonneg {A : Matrix W W ℝ} (hA : ∀ y x, 0 ≤ A y x) : ∀ {l : ℕ} (p : DPath W l), 0 ≤ weight A p
  | 0, _ => zero_le_one
  | _ + 1, p => mul_nonneg (mul_nonneg (weight_nonneg hA p.1) (hA _ _)) (weight_nonneg hA p.2)

section blocks
variable {V Y : Type*} (j : ℕ) (q : ∀ l, DPath V l → Y) (d : Y → Y → ℝ)

theorem firstQ_self (p : DPath V j) : firstQ j q j p = q j p := by
  cases j with
  | zero => rfl
  | succ j => simp [firstQ]

theorem lastQ_self (p : DPath V j) : lastQ j q j p = q j p := by
  cases j with
  | zero => rfl
  | succ j => simp [lastQ]

theorem chain_self (p : DPath V j) : chain j q d j p = 0 := by
  cases j with
  | zero => rfl
  | succ j => simp [chain]

variable {j} {L : ℕ} (hL : j ≤ L)
include hL

theorem firstQ_succ (p p' : DPath V L) : firstQ j q (L + 1) (p, p') = firstQ j q L p := by
  simp [firstQ, not_le.2 (Nat.lt_succ_of_le hL)]

theorem lastQ_succ (p p' : DPath V L) : lastQ j q (L + 1) (p, p') = lastQ j q L p' := by
  simp [lastQ, not_le.2 (Nat.lt_succ_of_le hL)]

theorem chain_succ (p p' : DPath V L) : chain j q d (L + 1) (p, p') =
    chain j q d L p + chain j q d L p' + d (lastQ j q L p) (firstQ j q L p') := by
  simp [chain, not_le.2 (Nat.lt_succ_of_le hL)]

theorem firstQ_mem {Z : Finset Y} (hZ : ∀ p, q j p ∈ Z) (p : DPath V L) : firstQ j q L p ∈ Z := by
  induction L, hL using Nat.le_induction with
  | base => rw [firstQ_self]; exact hZ p
  | succ L hL ih => obtain ⟨p, p'⟩ := p; rw [firstQ_succ q hL]; exact ih p

theorem lastQ_mem {Z : Finset Y} (hZ : ∀ p, q j p ∈ Z) (p : DPath V L) : lastQ j q L p ∈ Z := by
  induction L, hL using Nat.le_induction with
  | base => rw [lastQ_self]; exact hZ p
  | succ L hL ih => obtain ⟨p, p'⟩ := p; rw [lastQ_succ q hL]; exact ih p'

end blocks

/-- The matrix of all paths of level `l` is the `2^l`-th power of `A`. -/
theorem pathMat_weight (A : Matrix W W ℝ) (l : ℕ) :
    pathMat (first (l := l)) (fun x' p => weight A p * A x' (last p)) = A ^ (2 ^ l) := by
  induction l with
  | zero =>
    ext x' x
    have h : ∑ p : W, (if p = x then 1 * A x' p else 0) = A x' x := by simp
    rw [pow_zero, pow_one]
    exact h
  | succ l ih =>
    rw [pow_succ, pow_mul, sq, ← ih]
    ext x' x
    rw [pathMat_mul, pathMat, sum_dpath_succ]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
    change (if first p = x then weight A p * A (first p') (last p) * weight A p' * A x' (last p') else 0) = _
    simp only [mul_assoc]

end TransferAux

open TransferAux

/-- The sum of the weights of all paths of level `L`, each with one more step, is the sum of all entries of the
`2^L`-th power. -/
theorem sum_weight_eq (A : Matrix W W ℝ) (L : ℕ) :
    ∑ p : DPath W L, ∑ x' : W, weight A p * A x' (last p) = ∑ x', ∑ x, (A ^ (2 ^ L)) x' x := by
  rw [← pathMat_weight, sum_pathMat]

/-- **The transfer bound.** Blocks of level `j` with a fixed label have norm at most `κ`, and the costs
`exp (- γ (len g + 1))` of the label steps `g` have sum at most one over every finite set. Then the sum over all
paths of level `L`, weighted with the cost of their label sequence, is at most `C κ^(2^(L-j))` with a constant `C`
that does not depend on `L`. -/
theorem exists_transfer_bound {G : Type*} [Group G] (A : Matrix W W ℝ) (hA : ∀ y x, 0 ≤ A y x) (j : ℕ)
    (lab : ∀ l, DPath W l → G) (len : G → ℝ) (γ κ : ℝ) (hκ : 0 ≤ κ)
    (hK : ∀ z, ‖blockMat A j (lab j) z‖ ≤ κ)
    (hsum : ∀ F : Finset G, ∑ g ∈ F, Real.exp (-(γ * (len g + 1))) ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L, j ≤ L →
      ∑ p : DPath W L, ∑ x' : W, weight A p * A x' (last p) *
        Real.exp (-(γ * chain j lab (fun z z' => len (z⁻¹ * z') + 1) L p)) ≤ C * κ ^ (2 ^ (L - j)) := by
  classical
  set e : G → ℝ := fun g => Real.exp (-(γ * (len g + 1))) with he
  have he0 : ∀ g, 0 < e g := fun g => Real.exp_pos _
  set d : G → G → ℝ := fun z z' => len (z⁻¹ * z') + 1 with hd
  set Z : Finset G := Finset.univ.image (lab j) with hZdef
  have hZ : ∀ p, lab j p ∈ Z := fun p => Finset.mem_image_of_mem _ (Finset.mem_univ p)
  let start : ∀ L, j ≤ L → DPath W L → W × Z := fun L hL p =>
    (first p, ⟨firstQ j lab L p, firstQ_mem lab hL hZ p⟩)
  let u : ∀ L, W × Z → DPath W L → ℝ := fun L i p =>
    weight A p * A i.1 (last p) * Real.exp (-(γ * chain j lab d L p)) * e ((lastQ j lab L p)⁻¹ * i.2)
  have hu0 : ∀ L i p, 0 ≤ u L i p := fun L i p =>
    mul_nonneg (mul_nonneg (mul_nonneg (weight_nonneg hA p) (hA _ _)) (Real.exp_pos _).le) (he0 _).le
  -- one block
  have hbase : ‖pathMat (start j le_rfl) (u j)‖ ≤ κ := by
    refine norm_block_le (fun z : Z => blockMat A j (lab j) z) (fun z z' => e ((z : G)⁻¹ * z'))
      (fun _ _ => (he0 _).le) (fun z' => ?_) (fun z => ?_) hκ (fun z => hK z) _ fun x' z' x z => ?_
    · have h := hsum (Finset.univ.image fun z : Z => (z : G)⁻¹ * z')
      rwa [Finset.sum_image fun a _ b _ hab => Subtype.ext (inv_injective (mul_right_cancel hab))] at h
    · have h := hsum (Finset.univ.image fun z' : Z => (z : G)⁻¹ * z')
      rwa [Finset.sum_image fun a _ b _ hab => Subtype.ext (mul_left_cancel hab)] at h
    · rw [pathMat, blockMat, Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : first p = x ∧ lab j p = z
      · have hs : start j le_rfl p = (x, z) :=
          Prod.ext hp.1 (Subtype.ext ((firstQ_self j lab p).trans hp.2))
        rw [ite_eq_left hs, ite_eq_left hp]
        simp only [u]
        rw [chain_self, lastQ_self, hp.2]
        simp
      · have hs : start j le_rfl p ≠ (x, z) := fun h => hp
          ⟨congrArg Prod.fst h, (firstQ_self j lab p).symm.trans (congrArg (fun i => (i.2 : G)) h)⟩
        rw [ite_eq_right hs, ite_eq_right hp, zero_mul]
  -- the recursion
  have hstep : ∀ L (hL : j ≤ L), pathMat (start (L + 1) (Nat.le_succ_of_le hL)) (u (L + 1)) =
      pathMat (start L hL) (u L) * pathMat (start L hL) (u L) := by
    intro L hL
    ext i k
    rw [pathMat_mul, pathMat, sum_dpath_succ]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
    have hs : start (L + 1) (Nat.le_succ_of_le hL) (p, p') = start L hL p :=
      Prod.ext rfl (Subtype.ext (firstQ_succ lab hL p p'))
    have hu : u (L + 1) i (p, p') = u L (start L hL p') p * u L i p' := by
      simp only [u, start]
      rw [chain_succ lab d hL, lastQ_succ lab hL]
      change weight A p * A (first p') (last p) * weight A p' * A i.1 (last p') * _ * _ = _
      have hexp : Real.exp (-(γ * (chain j lab d L p + chain j lab d L p' +
          d (lastQ j lab L p) (firstQ j lab L p')))) = Real.exp (-(γ * chain j lab d L p)) *
          Real.exp (-(γ * chain j lab d L p')) * e ((lastQ j lab L p)⁻¹ * firstQ j lab L p') := by
        rw [he, hd, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      rw [hexp]; ring
    rw [hs, hu]
  have hnorm : ∀ L (hL : j ≤ L), ‖pathMat (start L hL) (u L)‖ ≤ κ ^ (2 ^ (L - j)) := by
    intro L hL
    induction L, hL using Nat.le_induction with
    | base => simpa using hbase
    | succ L hL ih =>
      rw [hstep L hL, Nat.succ_sub hL, pow_succ, pow_mul, sq]
      exact (l2_opNorm_mul _ _).trans (mul_le_mul ih ih (norm_nonneg _) (pow_nonneg hκ _))
  refine ⟨(e 1)⁻¹ * (Fintype.card (W × Z) : ℝ) ^ 2, by have := he0 1; positivity, fun L hL => ?_⟩
  have hsumle : (∑ p : DPath W L, ∑ x' : W, weight A p * A x' (last p) *
      Real.exp (-(γ * chain j lab d L p))) * e 1 ≤ (Fintype.card (W × Z) : ℝ) ^ 2 * κ ^ (2 ^ (L - j)) := by
    calc _ ≤ ∑ p : DPath W L, ∑ i, u L i p := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun p _ => ?_
          rw [Finset.sum_mul, Fintype.sum_prod_type]
          refine Finset.sum_le_sum fun x' _ => ?_
          have h := Finset.single_le_sum (f := fun z' : Z => u L (x', z') p) (fun z' _ => hu0 L _ p)
            (Finset.mem_univ ⟨lastQ j lab L p, lastQ_mem lab hL hZ p⟩)
          simpa [u] using h
      _ = ∑ i, ∑ k, pathMat (start L hL) (u L) i k := (sum_pathMat _ _).symm
      _ ≤ (Fintype.card (W × Z) : ℝ) ^ 2 * ‖pathMat (start L hL) (u L)‖ := sum_entries_le _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hnorm L hL) (by positivity)
  rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀ (he0 1)]
  exact hsumle

end BaumConnesCAT0
