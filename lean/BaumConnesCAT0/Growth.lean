-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.WordSpace

/-!
# Exponential growth of word balls
-/

@[expose] public section

namespace BaumConnesCAT0

variable {Γ ι : Type*} [Group Γ]

/-- Every element other than `1` is a letter times an element that is shorter by one. -/
theorem exists_first_letter (P : Group.Generators Γ ι) {g : Γ} (hg : g ≠ 1) :
    ∃ a : ι × Bool, P.wordLength ((P.wordProd [a])⁻¹ * g) + 1 = P.wordLength g := by
  obtain ⟨l, hl, rfl⟩ := P.exists_isGeodesic g
  cases l with
  | nil => exact absurd P.wordProd_nil hg
  | cons a l =>
    refine ⟨a, ?_⟩
    have h1 : P.wordProd (a :: l) = P.wordProd [a] * P.wordProd l := by
      rw [← Group.Generators.wordProd_append]; rfl
    have h2 : (P.wordProd [a])⁻¹ * P.wordProd (a :: l) = P.wordProd l := by rw [h1]; group
    have h3 := P.wordLength_wordProd_le l
    have h4 := P.wordLength_mul_le (P.wordProd [a]) (P.wordProd l)
    have h5 := P.wordLength_wordProd_le [a]
    have h6 := hl.eq
    rw [← h1] at h4
    rw [h2]
    simp only [List.length_cons, List.length_nil] at h5 h6
    omega

/-- For some rate `γ > 0` the sum of `exp (- γ (w(g) + 1))` over every finite set of group elements is at most
one. -/
theorem exists_growth_rate [Finite ι] (P : Group.Generators Γ ι) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ F : Finset Γ, ∑ g ∈ F, Real.exp (-(γ * (P.wordLength g + 1))) ≤ 1 := by
  classical
  have _ := Fintype.ofFinite ι
  set N : ℕ := Fintype.card (ι × Bool) with hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  set t : ℝ := (N + 2 : ℝ)⁻¹ with ht
  have ht0 : 0 < t := by positivity
  have hγ : Real.exp (-Real.log (N + 2)) = t := by rw [Real.exp_neg, Real.exp_log (by positivity)]
  have hexp : ∀ n : ℕ, Real.exp (-(Real.log (N + 2) * ((n : ℝ) + 1))) = t ^ (n + 1) := fun n => by
    rw [← hγ, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  refine ⟨Real.log (N + 2), Real.log_pos (by linarith), ?_⟩
  simp_rw [hexp]
  have key : ∀ k : ℕ, ∀ F : Finset Γ, (∀ g ∈ F, P.wordLength g ≤ k) → ∑ g ∈ F, t ^ (P.wordLength g + 1) ≤ 1 := by
    intro k
    induction k with
    | zero =>
      intro F hF
      have hsub : F ⊆ {1} := fun g hg => by
        have := Nat.le_zero.1 (hF g hg)
        rwa [P.wordLength_eq_zero_iff, ← Finset.mem_singleton] at this
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
      rw [Finset.sum_singleton, P.wordLength_one, zero_add, pow_one, ht]
      exact inv_le_one_of_one_le₀ (by linarith)
    | succ k ih =>
      intro F hF
      -- split off `1` and sort the other elements by a first letter
      have hsplit : ∑ g ∈ F, t ^ (P.wordLength g + 1) ≤ t + ∑ _a : ι × Bool, t := by
        have hF' : ∀ g ∈ F.erase 1, ∃ a : ι × Bool, P.wordLength ((P.wordProd [a])⁻¹ * g) + 1 = P.wordLength g :=
          fun g hg => exists_first_letter P (Finset.ne_of_mem_erase hg)
        have h1 : ∑ g ∈ F, t ^ (P.wordLength g + 1) ≤ t + ∑ g ∈ F.erase 1, t ^ (P.wordLength g + 1) := by
          have hFi : F ⊆ insert 1 (F.erase 1) := fun g hg => by
            by_cases h : g = 1
            · exact Finset.mem_insert.2 (Or.inl h)
            · exact Finset.mem_insert.2 (Or.inr (Finset.mem_erase.2 ⟨h, hg⟩))
          refine (Finset.sum_le_sum_of_subset_of_nonneg hFi fun _ _ _ => by positivity).trans ?_
          rw [Finset.sum_insert (Finset.notMem_erase _ _), P.wordLength_one, zero_add, pow_one]
        refine h1.trans (add_le_add le_rfl ?_)
        have hsort : ∑ g ∈ F.erase 1, t ^ (P.wordLength g + 1) ≤ ∑ a : ι × Bool,
            ∑ g ∈ (F.erase 1).filter fun g => P.wordLength ((P.wordProd [a])⁻¹ * g) + 1 = P.wordLength g,
              t ^ (P.wordLength g + 1) := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun g hg => ?_
          obtain ⟨a, ha⟩ := hF' g hg
          refine le_trans (le_of_eq (ite_eq_left ha).symm) (Finset.single_le_sum (f := fun a : ι × Bool =>
            if P.wordLength ((P.wordProd [a])⁻¹ * g) + 1 = P.wordLength g then t ^ (P.wordLength g + 1) else 0)
            (fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ a))
        refine hsort.trans (Finset.sum_le_sum fun a _ => ?_)
        set Fa := (F.erase 1).filter fun g => P.wordLength ((P.wordProd [a])⁻¹ * g) + 1 = P.wordLength g with hFa
        have h2 : ∑ g ∈ Fa, t ^ (P.wordLength g + 1) =
            t * ∑ g ∈ Fa.image fun g => (P.wordProd [a])⁻¹ * g, t ^ (P.wordLength g + 1) := by
          rw [Finset.sum_image fun g _ g' _ h => mul_left_cancel h, Finset.mul_sum]
          refine Finset.sum_congr rfl fun g hg => ?_
          rw [← (Finset.mem_filter.1 hg).2, pow_succ t (_ + 1)]; ring
        rw [h2]
        refine mul_le_of_le_one_right ht0.le (ih _ fun g hg => ?_)
        obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hg
        have h3 := (Finset.mem_filter.1 hg').2
        have h4 := hF g' (Finset.mem_of_mem_erase (Finset.mem_filter.1 hg').1)
        omega
      refine hsplit.trans ?_
      rw [Finset.sum_const, Finset.card_univ, ← hN, nsmul_eq_mul, ht]
      rw [← one_add_mul, mul_inv_le_iff₀ (by positivity)]
      linarith
  intro F
  exact key (F.sup fun g => P.wordLength g) F fun g hg => Finset.le_sup (f := fun g => P.wordLength g) hg

/-- The number of group elements of length at most `n` is at most `exp (γ (n + 1))`. -/
theorem card_le_exp {P : Group.Generators Γ ι} {γ : ℝ} (hγ : 0 < γ)
    (h : ∀ F : Finset Γ, ∑ g ∈ F, Real.exp (-(γ * (P.wordLength g + 1))) ≤ 1) {n : ℝ} (F : Finset Γ)
    (hF : ∀ g ∈ F, (P.wordLength g : ℝ) ≤ n) : (F.card : ℝ) ≤ Real.exp (γ * (n + 1)) := by
  have h1 : (F.card : ℝ) * Real.exp (-(γ * (n + 1))) ≤ 1 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum fun g hg => ?_).trans (h F)
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (hF g hg) hγ.le
    linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at h1
  exact h1

end BaumConnesCAT0
