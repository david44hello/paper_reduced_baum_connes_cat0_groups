-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Defs

/-!
# The weight of a set, and a pigeonhole for light neighbourhoods
-/

@[expose] public section

namespace BaumConnesCAT0

/-- The weight of the points of `s` that lie in `A`. -/
noncomputable def mass {α : Type*} (s : Finset α) (w : α → ℝ) (A : Set α) : ℝ := ∑ a ∈ s, A.indicator w a

section mass
variable {α : Type*} {s : Finset α} {w : α → ℝ} {A B : Set α}

theorem mass_eq_filter (s : Finset α) (w : α → ℝ) (A : Set α) [DecidablePred (· ∈ A)] :
    mass s w A = ∑ a ∈ s with a ∈ A, w a := by
  rw [mass, Finset.sum_filter]
  exact Finset.sum_congr rfl fun a _ => by by_cases h : a ∈ A <;> simp [h]

theorem mass_coe {t : Finset α} (h : t ⊆ s) : mass s w (t : Set α) = ∑ a ∈ t, w a := by
  classical
  rw [mass_eq_filter]
  exact Finset.sum_congr (by ext x; simpa using fun hx => h hx) fun _ _ => rfl

theorem mass_nonneg (hw : ∀ a ∈ s, 0 ≤ w a) (A : Set α) : 0 ≤ mass s w A :=
  Finset.sum_nonneg fun a ha => Set.indicator_apply_nonneg fun _ => hw a ha

theorem mass_mono (hw : ∀ a ∈ s, 0 ≤ w a) (h : A ⊆ B) : mass s w A ≤ mass s w B :=
  Finset.sum_le_sum fun a ha => Set.indicator_le_indicator_apply_of_subset h (hw a ha)

theorem nonempty_of_mass_pos (h : 0 < mass s w A) : A.Nonempty := by
  by_contra hA
  rw [Set.not_nonempty_iff_eq_empty] at hA
  simp [mass, hA] at h

end mass

/-- **A light neighbourhood.** Sets `Z j` cover the weighted points `s`. They carry colours from a finite set
`t`, and the sets `N j` of one colour are disjoint. Then some `Z j` has positive weight and `N j` weighs at most
`t.card` times as much. -/
theorem exists_light {α J γ : Type*} (s : Finset α) (w : α → ℝ) (hw : ∀ a ∈ s, 0 ≤ w a)
    (hpos : 0 < ∑ a ∈ s, w a) (I : Finset J) (t : Finset γ) (col : J → γ)
    (hcol : ∀ j ∈ I, col j ∈ t) (Z N : J → Set α)
    (hcov : ∀ a ∈ s, ∃ j ∈ I, a ∈ Z j)
    (hdis : ∀ j ∈ I, ∀ j' ∈ I, j ≠ j' → col j = col j' → Disjoint (N j) (N j')) :
    ∃ j ∈ I, 0 < mass s w (Z j) ∧ mass s w (N j) ≤ t.card * mass s w (Z j) := by
  classical
  simp only [mass_eq_filter]
  have hZ : ∑ a ∈ s, w a ≤ ∑ j ∈ I, ∑ a ∈ s with a ∈ Z j, w a := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun a ha => ?_
    obtain ⟨j, hj, haj⟩ := hcov a ha
    calc w a = if a ∈ Z j then w a else 0 := by simp [haj]
      _ ≤ ∑ j ∈ I, if a ∈ Z j then w a else 0 :=
        Finset.single_le_sum (f := fun j => if a ∈ Z j then w a else 0)
          (fun j _ => by split_ifs <;> simp [hw a ha]) hj
  have hN : ∑ j ∈ I, ∑ a ∈ s with a ∈ N j, w a ≤ t.card * ∑ a ∈ s, w a := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hw a ha)
    have hinj : Set.InjOn col (I.filter fun j => a ∈ N j : Finset J) := by
      intro j hj j' hj' h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hj hj'
      by_contra hne
      exact Set.disjoint_left.1 (hdis j hj.1 j' hj'.1 hne h) hj.2 hj'.2
    exact_mod_cast Finset.card_le_card_of_injOn (t := t) col
      (fun j hj => hcol j (Finset.mem_filter.1 hj).1) hinj
  by_contra hcon
  push Not at hcon
  have hlt : ∑ j ∈ I, (t.card : ℝ) * ∑ a ∈ s with a ∈ Z j, w a < ∑ j ∈ I, ∑ a ∈ s with a ∈ N j, w a := by
    have hZ0 : ∀ j ∈ I, 0 ≤ ∑ a ∈ s with a ∈ Z j, w a := fun j _ =>
      Finset.sum_nonneg fun a ha => hw a (Finset.mem_filter.1 ha).1
    refine Finset.sum_lt_sum (fun j hj => ?_) ?_
    · rcases (hZ0 j hj).eq_or_lt with h | h
      · rw [← h, mul_zero]
        exact Finset.sum_nonneg fun a ha => hw a (Finset.mem_filter.1 ha).1
      · exact (hcon j hj h).le
    · obtain ⟨j, hj, h⟩ := Finset.exists_lt_of_sum_lt
        (s := I) (f := fun _ => (0 : ℝ)) (g := fun j => ∑ a ∈ s with a ∈ Z j, w a)
        (by simpa using hpos.trans_le hZ)
      exact ⟨j, hj, hcon j hj h⟩
  rw [← Finset.mul_sum] at hlt
  have hK : (0 : ℝ) ≤ t.card := Nat.cast_nonneg _
  linarith [mul_le_mul_of_nonneg_left hZ hK]

end BaumConnesCAT0
