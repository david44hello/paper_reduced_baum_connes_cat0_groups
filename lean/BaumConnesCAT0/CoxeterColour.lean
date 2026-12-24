-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.CoxeterPos

/-!
# A colouring of a Coxeter group with finitely many colours

A Coxeter group with finitely many generators has a finite quotient whose kernel is torsion-free. The colour of an
element is, up to names, its image in this quotient.
-/

@[expose] public section

namespace BaumConnesCAT0.Cox

variable {B : Type*} [Fintype B] [DecidableEq B] {W : Type*} [Group W] {M : CoxeterMatrix B}

namespace ColourAux

section Ring

variable {R : Type*} [Ring R]

/-- The first two terms of the binomial formula. -/
theorem one_add_pow_expand (x : R) (n : ℕ) : ∃ q : R, (1 + x) ^ n = 1 + (n : ℤ) • x + x * x * q := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨(n : ℤ) • 1 + q + q * x, ?_⟩
    rw [pow_succ, hq]
    simp only [mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, Nat.cast_add, Nat.cast_one,
      add_smul, one_smul]
    abel

/-- One step of the lemma of Minkowski, for a prime `p ≠ 3`. -/
theorem step_ne_three (hT : ∀ (a : ℤ) (x : R), a ≠ 0 → a • x = 0 → x = 0) {p : ℕ} (hp : p.Prime) (h3 : p ≠ 3)
    (j : ℕ) (m : R) (h : (1 + (3 ^ (j + 1) : ℤ) • m) ^ p = 1) : ∃ m' : R, m = (3 : ℤ) • m' := by
  obtain ⟨q, hq⟩ := one_add_pow_expand ((3 ^ (j + 1) : ℤ) • m) p
  rw [h] at hq
  have h1 : (p : ℤ) • m + (3 ^ (j + 1) : ℤ) • (m * m * q) = 0 := by
    apply hT (3 ^ (j + 1)) _ (by positivity)
    have h2 : (p : ℤ) • (3 ^ (j + 1) : ℤ) • m + (3 ^ (j + 1) : ℤ) • m * (3 ^ (j + 1) : ℤ) • m * q = 0 := by
      have h4 := hq.symm
      rwa [add_assoc, add_eq_left] at h4
    rw [← h2]
    simp only [smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
    rw [mul_comm (p : ℤ)]
  have hcop : IsCoprime (p : ℤ) (3 : ℤ) := by
    have h5 : Nat.Coprime p 3 := (Nat.coprime_primes hp Nat.prime_three).2 h3
    exact_mod_cast Nat.isCoprime_iff_coprime.2 h5
  obtain ⟨a, b, hab⟩ := hcop
  refine ⟨a • (-((3 ^ j : ℤ) • (m * m * q))) + b • m, ?_⟩
  have h6 : (p : ℤ) • m = -((3 ^ (j + 1) : ℤ) • (m * m * q)) := eq_neg_of_add_eq_zero_left h1
  calc m = (a * p + b * 3) • m := by rw [hab, one_smul]
    _ = a • ((p : ℤ) • m) + (b * 3) • m := by rw [add_smul, mul_smul]
    _ = _ := by rw [h6]; module

/-- One step of the lemma of Minkowski, for the prime `3`. -/
theorem step_three (hT : ∀ (a : ℤ) (x : R), a ≠ 0 → a • x = 0 → x = 0)
    (j : ℕ) (m : R) (h : (1 + (3 ^ (j + 1) : ℤ) • m) ^ 3 = 1) : ∃ m' : R, m = (3 : ℤ) • m' := by
  have hx : ∀ x : R, (1 + x) ^ 3 = 1 + ((3 : ℤ) • x + (3 : ℤ) • (x * x) + x * x * x) := by
    intro x
    noncomm_ring
  rw [hx, add_eq_left] at h
  have h1 : m + (3 ^ (j + 1) : ℤ) • (m * m) + (3 ^ (2 * j + 1) : ℤ) • (m * m * m) = 0 := by
    apply hT (3 ^ (j + 2)) _ (by positivity)
    rw [← h]
    simp only [smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
    congr 1
    · congr 1
      · congr 1; ring
      · congr 1; ring
    · congr 1; ring
  refine ⟨-((3 ^ j : ℤ) • (m * m)) - (3 ^ (2 * j) : ℤ) • (m * m * m), ?_⟩
  have h2 : m = 0 - (3 ^ (j + 1) : ℤ) • (m * m) - (3 ^ (2 * j + 1) : ℤ) • (m * m * m) := by
    rw [← h1]
    abel
  exact h2.trans (by module)

/-- The lemma of Minkowski: an element of finite order that is `1` modulo `3` is `1`. -/
theorem minkowski (hT : ∀ (a : ℤ) (x : R), a ≠ 0 → a • x = 0 → x = 0)
    (hI : ∀ x : R, (∀ k : ℕ, ∃ m : R, x = (3 ^ (k + 1) : ℤ) • m) → x = 0) (n : ℕ) :
    ∀ g : R, 0 < n → (∃ m : R, g = 1 + (3 : ℤ) • m) → g ^ n = 1 → g = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro g hn ⟨m, hm⟩ hg
    rcases Nat.lt_or_ge 1 n with h1 | h1
    swap
    · have h2 : n = 1 := by omega
      rwa [h2, pow_one] at hg
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hgp : g ^ n.minFac = 1 := by
      apply ih (n / n.minFac) (Nat.div_lt_self hn hp.one_lt) _ (Nat.div_pos (Nat.minFac_le hn) hp.pos)
      · obtain ⟨q, hq⟩ := one_add_pow_expand ((3 : ℤ) • m) n.minFac
        refine ⟨(n.minFac : ℤ) • m + (3 : ℤ) • (m * m * q), ?_⟩
        rw [hm, hq, add_assoc]
        simp only [smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
        rw [mul_comm (3 : ℤ) (n.minFac : ℤ)]
      · rw [← pow_mul, Nat.mul_div_cancel' (Nat.minFac_dvd n), hg]
    rw [← sub_eq_zero]
    apply hI
    intro k
    induction k with
    | zero => exact ⟨m, by rw [hm]; simp⟩
    | succ j ihj =>
      obtain ⟨m', hm'⟩ := ihj
      have h3 : (1 + (3 ^ (j + 1) : ℤ) • m') ^ n.minFac = 1 := by
        rw [← hm', add_sub_cancel, hgp]
      have h4 : ∃ m'' : R, m' = (3 : ℤ) • m'' := by
        by_cases h5 : n.minFac = 3
        · rw [h5] at h3
          exact step_three hT j m' h3
        · exact step_ne_three hT hp h5 j m' h3
      obtain ⟨m'', hm''⟩ := h4
      exact ⟨m'', by rw [hm', hm'', smul_smul, ← pow_succ]⟩

end Ring

/-- The lemma of Minkowski for integer matrices. -/
theorem minkowski_matrix {r : ℕ} (g : Matrix (Fin r) (Fin r) ℤ) (hg : IsOfFinOrder g)
    (h : (Int.castRingHom (ZMod 3)).mapMatrix g = 1) : g = 1 := by
  obtain ⟨n, hn, hgn⟩ := isOfFinOrder_iff_pow_eq_one.1 hg
  refine minkowski ?_ ?_ n g hn ?_ hgn
  · intro a x ha hx
    ext i j
    have h1 := congrFun (congrFun hx i) j
    simpa [ha] using h1
  · intro x hx
    ext i j
    obtain ⟨m, hm⟩ := hx (x i j).natAbs
    have h1 : x i j = 3 ^ ((x i j).natAbs + 1) * m i j := by
      conv_lhs => rw [hm]
      simp
    have h2 : (3 ^ ((x i j).natAbs + 1) : ℤ) ∣ x i j := ⟨_, h1⟩
    refine Int.eq_zero_of_abs_lt_dvd h2 ?_
    have h3 : (x i j).natAbs < 3 ^ ((x i j).natAbs + 1) :=
      (Nat.lt_succ_self _).trans (Nat.lt_pow_self (by norm_num))
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h3
  · have h1 : ∀ i j, ∃ a : ℤ, g i j - (1 : Matrix (Fin r) (Fin r) ℤ) i j = 3 * a := by
      intro i j
      have h2 := congrFun (congrFun h i) j
      have h3 : ((g i j - (1 : Matrix (Fin r) (Fin r) ℤ) i j : ℤ) : ZMod 3) = 0 := by
        rw [Int.cast_sub, sub_eq_zero]
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom] at h2
        rw [h2, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 h3
    choose m hm using h1
    refine ⟨Matrix.of m, ?_⟩
    ext i j
    have h2 := hm i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    linarith

/-- A group with a faithful integral matrix representation has a colouring. -/
theorem colouring_of_matrix {W : Type*} [Group W] {r : ℕ} (φ : W →* Matrix (Fin r) (Fin r) ℤ)
    (hφ : ∀ w, φ w = 1 → w = 1) :
    ∃ (n : ℕ) (c : W → Fin n), ∀ x y, c x = c y → IsOfFinOrder (x * y⁻¹) → x = y := by
  classical
  let ψ : W →* Matrix (Fin r) (Fin r) (ZMod 3) := (Int.castRingHom (ZMod 3)).mapMatrix.toMonoidHom.comp φ
  have : Finite (Matrix (Fin r) (Fin r) (ZMod 3)) := inferInstanceAs (Finite (Fin r → Fin r → ZMod 3))
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Matrix (Fin r) (Fin r) (ZMod 3))
  refine ⟨n, fun w => e (ψ w), fun x y hxy hfin => ?_⟩
  have h1 : ψ x = ψ y := e.injective hxy
  have h2 : ψ (x * y⁻¹) = 1 := by rw [map_mul, h1, ← map_mul, mul_inv_cancel, map_one]
  exact mul_inv_eq_one.1 (hφ _ (minkowski_matrix _ (φ.isOfFinOrder hfin) h2))

omit [Fintype B] [DecidableEq B] in
/-- The coefficients are algebraic integers. -/
theorem coef_isIntegral (M : CoxeterMatrix B) (i j : B) : IsIntegral ℤ (coef M i j) := by
  have h := Real.isIntegral_two_mul_cos_rat_mul_pi (1 / (M i j : ℚ))
  have h1 : Real.pi / M i j = ((1 / (M i j : ℚ) : ℚ) : ℝ) * Real.pi := by
    push_cast
    ring
  rw [coef, h1]
  exact h

/-- The ring generated by the coefficients. -/
noncomputable def coefRing (M : CoxeterMatrix B) : Subalgebra ℤ ℝ :=
  Algebra.adjoin ℤ (Set.range fun p : B × B => coef M p.1 p.2)

omit [Fintype B] [DecidableEq B] in
theorem coef_mem (M : CoxeterMatrix B) (i j : B) : coef M i j ∈ coefRing M :=
  Algebra.subset_adjoin ⟨(i, j), rfl⟩

omit [DecidableEq B] in
theorem coefRing_fg (M : CoxeterMatrix B) : (Subalgebra.toSubmodule (coefRing M)).FG := by
  apply fg_adjoin_of_finite (Set.finite_range _)
  rintro _ ⟨p, rfl⟩
  exact coef_isIntegral M p.1 p.2

/-- The vectors with coordinates in the ring of coefficients. -/
noncomputable def lattice (M : CoxeterMatrix B) : Submodule ℤ (B → ℝ) :=
  Submodule.pi Set.univ fun _ => Subalgebra.toSubmodule (coefRing M)

omit [Fintype B] [DecidableEq B] in
theorem mem_lattice {M : CoxeterMatrix B} {v : B → ℝ} : v ∈ lattice M ↔ ∀ j, v j ∈ coefRing M := by
  simp [lattice, Submodule.mem_pi]

omit [DecidableEq B] in
theorem lattice_fg (M : CoxeterMatrix B) : (lattice M).FG :=
  Submodule.fg_pi fun _ => coefRing_fg M

omit [Fintype B] in
theorem single_mem (M : CoxeterMatrix B) (i : B) : (Pi.single i 1 : B → ℝ) ∈ lattice M := by
  rw [mem_lattice]
  intro j
  rw [Pi.single_apply]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

theorem refl_apply (M : CoxeterMatrix B) (i : B) (v : B → ℝ) :
    refl M i v = v + (∑ j, coef M i j * v j) • (Pi.single i 1 : B → ℝ) := by
  simp [refl, form]

theorem refl_mem (M : CoxeterMatrix B) (i : B) {v : B → ℝ} (hv : v ∈ lattice M) : refl M i v ∈ lattice M := by
  rw [mem_lattice] at hv ⊢
  intro j
  rw [refl_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_mem (hv j) (mul_mem (sum_mem fun k _ => mul_mem (coef_mem M i k) (hv k))
    (mem_lattice.1 (single_mem M i) j))

theorem rep_mem (cs : CoxeterSystem M W) (w : W) : ∀ v ∈ lattice M, rep cs w v ∈ lattice M := by
  induction w using cs.simple_induction_left with
  | one => intro v hv; simpa using hv
  | mul_simple_left w i ih =>
    intro v hv
    rw [map_mul, rep_simple]
    exact refl_mem M i (ih v hv)

theorem refl_single (M : CoxeterMatrix B) (i : B) :
    refl M i (Pi.single i 1) = -(Pi.single i 1 : B → ℝ) := by
  have h : ∑ j, coef M i j * (Pi.single i 1 : B → ℝ) j = -2 := by
    simp [Pi.single_apply, coef]
  rw [refl_apply, h]
  module

/-- The geometric representation is faithful. -/
theorem rep_faithful (cs : CoxeterSystem M W) (w : W)
    (h : ∀ i, rep cs w (Pi.single i 1) = Pi.single i 1) : w = 1 := by
  by_contra hw
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hw
  have h1 : cs.length (w * cs.simple i) < cs.length (w * cs.simple i * cs.simple i) := by
    rw [cs.simple_mul_simple_cancel_right]
    exact hi
  have h2 := rep_nonneg cs (w * cs.simple i) i h1 i
  rw [map_mul, rep_simple, Module.End.mul_apply, refl_single, map_neg, h i] at h2
  simp at h2
  linarith

/-- The geometric representation on the lattice. -/
noncomputable def latticeRep (cs : CoxeterSystem M W) : W →* Module.End ℤ (lattice M) where
  toFun w := ((rep cs w).restrictScalars ℤ).restrict (rep_mem cs w)
  map_one' := by
    ext v : 2
    simp
  map_mul' x y := by
    ext v : 2
    exact congrArg (fun f : Module.End ℝ (B → ℝ) => f v) (map_mul (rep cs) x y)

theorem latticeRep_apply (cs : CoxeterSystem M W) (w : W) (v : lattice M) :
    (latticeRep cs w v : B → ℝ) = rep cs w v := rfl

end ColourAux

/-- There is a colouring of `W` with finitely many colours such that `x = y` whenever `x` and `y` have the same colour
and `x y⁻¹` has finite order. -/
theorem exists_colouring (cs : CoxeterSystem M W) :
    ∃ (n : ℕ) (c : W → Fin n), ∀ x y, c x = c y → IsOfFinOrder (x * y⁻¹) → x = y := by
  have : Module.Finite ℤ (ColourAux.lattice M) := Module.Finite.iff_fg.2 (ColourAux.lattice_fg M)
  have : Module.Free ℤ (ColourAux.lattice M) := inferInstance
  let b := Module.finBasis ℤ (ColourAux.lattice M)
  let φ := (LinearMap.toMatrixAlgEquiv b).toMulEquiv.toMonoidHom.comp (ColourAux.latticeRep cs)
  refine ColourAux.colouring_of_matrix φ fun w hw => ?_
  have h1 : ColourAux.latticeRep cs w = 1 := (LinearMap.toMatrixAlgEquiv b).injective (hw.trans (map_one _).symm)
  refine ColourAux.rep_faithful cs w fun i => ?_
  have h2 := ColourAux.latticeRep_apply cs w ⟨_, ColourAux.single_mem M i⟩
  rw [h1] at h2
  exact h2.symm

end BaumConnesCAT0.Cox
