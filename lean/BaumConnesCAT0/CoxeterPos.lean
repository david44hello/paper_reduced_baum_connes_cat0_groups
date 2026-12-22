-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.CoxeterRep

/-!
# Roots are positive or negative
-/

@[expose] public section

namespace BaumConnesCAT0.Cox

variable {B : Type*} [Fintype B] [DecidableEq B] {W : Type*} [Group W] {M : CoxeterMatrix B}

namespace PosAux

open CoxeterSystem

omit [Fintype B] [DecidableEq B] in
theorem coef_comm (M : CoxeterMatrix B) (i j : B) : coef M i j = coef M j i := by
  unfold coef
  rw [M.symmetric i j]

omit [Fintype B] [DecidableEq B] in
theorem coef_self (M : CoxeterMatrix B) (i : B) : coef M i i = -2 := by
  simp [coef]

theorem form_single (M : CoxeterMatrix B) (i j : B) : form M i (Pi.single j 1) = coef M i j := by
  classical
  simp [form, LinearMap.sum_apply, Pi.single_apply]

/-- The action of `s_i` on the plane spanned by `e_i` and `e_j`. -/
theorem refl_comb (M : CoxeterMatrix B) (i j : B) (a b : ℝ) :
    refl M i (a • Pi.single i 1 + b • Pi.single j 1) =
      (coef M i j * b - a) • Pi.single i 1 + b • Pi.single j 1 := by
  have hform : form M i (a • Pi.single i 1 + b • Pi.single j 1) = coef M i j * b - 2 * a := by
    rw [map_add, map_smul, map_smul, form_single, form_single, coef_self, smul_eq_mul, smul_eq_mul]
    ring
  simp only [refl, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smulRight_apply, hform]
  module

/-- The Chebyshev type recursion `U_0 = 0`, `U_1 = 1`, `U_{n+2} = κ U_{n+1} - U_n`. -/
noncomputable def chebU (kappa : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => kappa * chebU kappa (n + 1) - chebU kappa n

theorem chebU_two (n : ℕ) : chebU 2 n = n ∧ chebU 2 (n + 1) = n + 1 := by
  induction n with
  | zero => simp [chebU]
  | succ n ih =>
    refine ⟨by push_cast; exact ih.2, ?_⟩
    rw [chebU, ih.1, ih.2]
    push_cast
    ring

theorem chebU_sin (theta : ℝ) (n : ℕ) :
    chebU (2 * Real.cos theta) n * Real.sin theta = Real.sin (n * theta) ∧
    chebU (2 * Real.cos theta) (n + 1) * Real.sin theta = Real.sin ((n + 1) * theta) := by
  induction n with
  | zero => simp [chebU]
  | succ n ih =>
    refine ⟨by push_cast; exact ih.2, ?_⟩
    rw [chebU, sub_mul, mul_assoc, ih.1, ih.2]
    have h1 : ((n + 1 : ℕ) + 1 : ℝ) * theta = (n + 1) * theta + theta := by push_cast; ring
    have h2 : (n : ℝ) * theta = (n + 1) * theta - theta := by ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring

omit [Fintype B] [DecidableEq B] in
theorem chebU_nonneg (M : CoxeterMatrix B) {i j : B} (hij : i ≠ j) (n : ℕ) (hn : M i j ≠ 0 → n ≤ M i j) :
    0 ≤ chebU (coef M i j) n := by
  by_cases hm : M i j = 0
  · have : coef M i j = 2 := by simp [coef, hm]
    rw [this, (chebU_two n).1]
    positivity
  · have hn' := hn hm
    have hm1 : M i j ≠ 1 := M.off_diagonal i j hij
    have hm2 : (2 : ℝ) ≤ M i j := by
      have : 2 ≤ M i j := by omega
      exact_mod_cast this
    have hpos : (0 : ℝ) < M i j := by linarith
    have hsin : 0 < Real.sin (Real.pi / M i j) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · exact div_pos Real.pi_pos hpos
      · rw [div_lt_iff₀ hpos]
        nlinarith [Real.pi_pos]
    have hprod := (chebU_sin (Real.pi / M i j) n).1
    have hsin' : 0 ≤ Real.sin (n * (Real.pi / M i j)) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · exact mul_nonneg (Nat.cast_nonneg n) (div_pos Real.pi_pos hpos).le
      · rw [← mul_div_assoc, div_le_iff₀ hpos, mul_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn') Real.pi_pos.le
    rw [← hprod] at hsin'
    exact nonneg_of_mul_nonneg_left hsin' hsin

/-- The alternating product of `k` generators that ends with `s_j`. -/
noncomputable def alt (cs : CoxeterSystem M W) (i j : B) (k : ℕ) : W :=
  cs.wordProd (alternatingWord i j k)

omit [Fintype B] [DecidableEq B] in
theorem alt_succ (cs : CoxeterSystem M W) (i j : B) (k : ℕ) :
    alt cs i j (k + 1) = cs.simple (if Even k then j else i) * alt cs i j k := by
  rw [alt, alternatingWord_succ', wordProd_cons, alt]

omit [Fintype B] [DecidableEq B] in
theorem length_alt_le (cs : CoxeterSystem M W) (i j : B) (k : ℕ) : cs.length (alt cs i j k) ≤ k := by
  simpa [alt] using cs.length_wordProd_le (alternatingWord i j k)

omit [Fintype B] [DecidableEq B] in
/-- By the braid relation, a long alternating product gets shorter by the other generator. -/
theorem length_alt_mul (cs : CoxeterSystem M W) (i j : B) (hm : M i j ≠ 0) (k : ℕ) (hk : M i j ≤ k) :
    cs.length (alt cs i j k * cs.simple i) + 1 ≤ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    obtain ⟨m, hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have h1 : alt cs i j (M i j) = alt cs i j m * cs.simple i := by
      have hbraid := cs.wordProd_braidWord_eq i j
      rw [braidWord, braidWord, M.symmetric j i, hm', Nat.succ_eq_add_one, alternatingWord_succ j i,
        wordProd_concat] at hbraid
      rw [hm']
      exact hbraid
    rw [h1, simple_mul_simple_cancel_right]
    have := length_alt_le cs i j m
    omega
  | succ k hk ih =>
    rw [alt_succ, mul_assoc]
    have h1 := cs.length_mul_le (cs.simple (if Even k then j else i)) (alt cs i j k * cs.simple i)
    rw [cs.length_simple] at h1
    omega

/-- The explicit formula for `a_k e_i`. -/
theorem rep_alt (cs : CoxeterSystem M W) (i j : B) (k : ℕ) :
    rep cs (alt cs i j k) (Pi.single i 1) =
      if Even k then
        chebU (coef M i j) (k + 1) • Pi.single i 1 + chebU (coef M i j) k • Pi.single j 1
      else chebU (coef M i j) k • Pi.single i 1 + chebU (coef M i j) (k + 1) • Pi.single j 1 := by
  induction k with
  | zero => simp [alt, alternatingWord, chebU]
  | succ k ih =>
    rw [alt_succ, map_mul, Module.End.mul_apply, ih, rep_simple]
    by_cases hk : Even k
    · have hk' : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
      simp only [hk, hk', ite_true, ite_false]
      rw [add_comm, refl_comb, coef_comm M j i, add_comm]
      rfl
    · have hk' : Even (k + 1) := by simpa [Nat.even_add_one] using hk
      simp only [hk, hk', ite_true, ite_false]
      rw [refl_comb]
      rfl

omit [Fintype B] [DecidableEq B] in
/-- Steps 2 to 5: split off a maximal alternating end. -/
theorem exists_split (cs : CoxeterSystem M W) (w : W) (i j : B) (hi : cs.length w < cs.length (w * cs.simple i))
    (hj : cs.length (w * cs.simple j) < cs.length w) :
    ∃ (v : W) (k : ℕ), w = v * alt cs i j k ∧ cs.length v < cs.length w ∧
      cs.length v < cs.length (v * cs.simple i) ∧ cs.length v < cs.length (v * cs.simple j) ∧
      (M i j ≠ 0 → k < M i j) := by
  classical
  let good : ℕ → Prop := fun k ↦ cs.length (w * (alt cs i j k)⁻¹) + k = cs.length w
  have hgood1 : good 1 := by
    have h1 : alt cs i j 1 = cs.simple j := by simp [alt, alternatingWord]
    change cs.length (w * (alt cs i j 1)⁻¹) + 1 = cs.length w
    rw [h1, inv_simple]
    rcases cs.length_mul_simple w j with h | h <;> omega
  have hle : 1 ≤ cs.length w := by omega
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.findGreatest good (cs.length w) := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := hk ▸ Nat.le_findGreatest hle hgood1
  have hgood : cs.length (w * (alt cs i j k)⁻¹) + k = cs.length w := by
    have : good (Nat.findGreatest good (cs.length w)) := Nat.findGreatest_spec hle hgood1
    rw [← hk] at this
    exact this
  have hmax : ¬ good (k + 1) := by
    intro hnext
    have h1 : k + 1 ≤ cs.length w := by
      have : cs.length (w * (alt cs i j (k + 1))⁻¹) + (k + 1) = cs.length w := hnext
      omega
    have h2 := Nat.le_findGreatest h1 hnext
    omega
  obtain ⟨v, hv⟩ : ∃ v, v = w * (alt cs i j k)⁻¹ := ⟨_, rfl⟩
  have hw : w = v * alt cs i j k := by rw [hv, inv_mul_cancel_right]
  rw [← hv] at hgood
  -- the letter that continues the alternating product
  have hy : ¬ cs.length (v * cs.simple (if Even k then j else i)) < cs.length v := by
    intro hlt
    apply hmax
    change cs.length (w * (alt cs i j (k + 1))⁻¹) + (k + 1) = cs.length w
    rw [alt_succ, mul_inv_rev, inv_simple, ← mul_assoc, ← hv]
    rcases cs.length_mul_simple v (if Even k then j else i) with h | h <;> omega
  -- the first letter of the alternating product
  have hx : ¬ cs.length (v * cs.simple (if Even k then i else j)) < cs.length v := by
    intro hlt
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have hletter : (if Even (n + 1) then i else j) = if Even n then j else i := by
      by_cases hn : Even n <;> simp [Nat.even_add_one, hn]
    rw [hletter] at hlt
    have h1 := cs.length_mul_le (v * cs.simple (if Even n then j else i)) (alt cs i j n)
    rw [mul_assoc, ← alt_succ, ← hw] at h1
    have h2 := length_alt_le cs i j n
    omega
  have hboth : ¬ cs.length (v * cs.simple i) < cs.length v ∧ ¬ cs.length (v * cs.simple j) < cs.length v := by
    by_cases hev : Even k
    · simp only [hev, ite_true] at hx hy
      exact ⟨hx, hy⟩
    · simp only [hev, ite_false] at hx hy
      exact ⟨hy, hx⟩
  refine ⟨v, k, hw, by omega, ?_, ?_, ?_⟩
  · rcases cs.length_mul_simple v i with h | h <;> omega
  · rcases cs.length_mul_simple v j with h | h <;> omega
  · intro hm
    by_contra hcon
    have h1 := length_alt_mul cs i j hm k (by omega)
    have h2 := cs.length_mul_le v (alt cs i j k * cs.simple i)
    rw [← mul_assoc, ← hw] at h2
    omega

end PosAux

/-- If `w s_i` is longer than `w`, then all coordinates of the root `w e_i` are nonnegative. -/
theorem rep_nonneg (cs : CoxeterSystem M W) (w : W) (i : B) (h : cs.length w < cs.length (w * cs.simple i)) (j : B) :
    0 ≤ rep cs w (Pi.single i 1) j := by
  obtain ⟨n, hn⟩ : ∃ n, n = cs.length w := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing w i j with
  | _ n ih =>
    by_cases hw1 : w = 1
    · subst hw1
      rw [map_one, Module.End.one_apply, Pi.single_apply]
      split_ifs <;> norm_num
    · obtain ⟨t, ht⟩ := cs.exists_rightDescent_of_ne_one hw1
      have ht' : cs.length (w * cs.simple t) < cs.length w := ht
      have hit : i ≠ t := by
        rintro rfl
        omega
      obtain ⟨v, k, hw, hlt, hvi, hvt, hk⟩ := PosAux.exists_split cs w i t h ht'
      have hi := ih _ (hn ▸ hlt) v i hvi j rfl
      have ht := ih _ (hn ▸ hlt) v t hvt j rfl
      have hU := PosAux.chebU_nonneg M hit k fun hm ↦ (hk hm).le
      have hU' := PosAux.chebU_nonneg M hit (k + 1) hk
      rw [hw, map_mul, Module.End.mul_apply, PosAux.rep_alt]
      split_ifs <;>
      · simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        positivity

end BaumConnesCAT0.Cox
