-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Halving

/-!
# The halving stages

This is the common part of the proofs of Theorems 4.2, 4.4 and 4.5. In every nonempty subset `C` of a finite
space `W` there are `m` pieces `L C i`, and what remains of `C` falls apart into sets of at most half the size
that are more than `2 r` away from each other. After about `log₂ |W|` stages nothing remains. So the pieces that
were removed cover `W`, and one of them has a light `r`-neighbourhood.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace BaumConnesCAT0

/-! ### Chain components -/

section comp
variable {W : Type*} [PseudoMetricSpace W]

/-- One step of length at most `ρ` inside `B`. -/
def Step (ρ : ℝ) (B : Set W) (x y : W) : Prop := x ∈ B ∧ y ∈ B ∧ dist x y ≤ ρ

/-- The `ρ`-component of `x` in `B`: all points that a chain of steps of length at most `ρ` in `B` reaches. -/
def comp (ρ : ℝ) (B : Set W) (x : W) : Set W := {y | Relation.ReflTransGen (Step ρ B) x y}

theorem mem_comp_self (ρ : ℝ) (B : Set W) (x : W) : x ∈ comp ρ B x := Relation.ReflTransGen.refl

theorem comp_subset {ρ : ℝ} {B : Set W} {x : W} (hx : x ∈ B) : comp ρ B x ⊆ B := by
  intro y hy
  induction hy with
  | refl => exact hx
  | tail _ h _ => exact h.2.1

theorem step_symm {ρ : ℝ} {B : Set W} {x y : W} (h : Step ρ B x y) : Step ρ B y x :=
  ⟨h.2.1, h.1, by rw [dist_comm]; exact h.2.2⟩

theorem comp_symm {ρ : ℝ} {B : Set W} {x y : W} (h : y ∈ comp ρ B x) : x ∈ comp ρ B y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih => exact Relation.ReflTransGen.head (step_symm h) ih

theorem comp_eq {ρ : ℝ} {B : Set W} {x y : W} (h : y ∈ comp ρ B x) : comp ρ B y = comp ρ B x := by
  ext z
  exact ⟨fun hz => Relation.ReflTransGen.trans h hz, fun hz => Relation.ReflTransGen.trans (comp_symm h) hz⟩

/-- Points of different components are more than `ρ` apart. -/
theorem lt_dist_of_comp_ne {ρ : ℝ} {B : Set W} {x y a b : W} (hx : x ∈ B) (hy : y ∈ B)
    (hne : comp ρ B x ≠ comp ρ B y) (ha : a ∈ comp ρ B x) (hb : b ∈ comp ρ B y) : ρ < dist a b := by
  by_contra h
  have hab : b ∈ comp ρ B a :=
    Relation.ReflTransGen.single ⟨comp_subset hx ha, comp_subset hy hb, not_lt.1 h⟩
  exact hne (by rw [← comp_eq ha, ← comp_eq hab, comp_eq hb])

/-- A set that is closed under steps and contains `x` contains the component of `x`. -/
theorem comp_subset_of_closed {ρ : ℝ} {B A : Set W} {x : W} (hx : x ∈ A)
    (hA : ∀ a ∈ A, ∀ y, Step ρ B a y → y ∈ A) : comp ρ B x ⊆ A := by
  intro y hy
  induction hy with
  | refl => exact hx
  | tail _ h ih => exact hA _ ih _ h

end comp

/-! ### The stages -/

section stages
variable {W : Type*} [Finite W] [PseudoMetricSpace W] {m : ℕ}

/-- The pieces `L i` of `C` leave sets of at most half the size of `C`, separated by more than `ρ`. -/
def Halves (ρ : ℝ) (C : Set W) (L : Fin m → Set W) : Prop :=
  (∀ i, L i ⊆ C) ∧
  ∀ x ∈ C, (∀ i, x ∉ L i) → ∃ A ⊆ C, x ∈ A ∧ 2 * A.ncard ≤ C.ncard ∧
    ∀ a ∈ A, (∀ i, a ∉ L i) → ∀ y ∈ C, (∀ i, y ∉ L i) → dist a y ≤ ρ → y ∈ A

/-- `n` stages remove a set all of whose components have fewer than `2^n` points. The pieces are listed as
triples of a stage, a component, and a number `i < m`. -/
theorem exists_stages {ρ : ℝ} (L : Set W → Fin m → Set W)
    (hL : ∀ C : Set W, C.Nonempty → Halves ρ C (L C)) (n : ℕ) :
    ∀ B : Set W, (∀ x ∈ B, (comp ρ B x).ncard < 2 ^ n) →
      ∃ I : Finset (ℕ × Set W × Fin m), (∀ j ∈ I, j.1 < n ∧ j.2.1.Nonempty) ∧
        (∀ x ∈ B, ∃ j ∈ I, x ∈ L j.2.1 j.2.2) ∧
        ∀ j ∈ I, ∀ j' ∈ I, j ≠ j' → j.1 = j'.1 → j.2.2 = j'.2.2 →
          ∀ x ∈ L j.2.1 j.2.2, ∀ y ∈ L j'.2.1 j'.2.2, ρ < dist x y := by
  classical
  induction n with
  | zero =>
    intro B hB
    have hempty : ∀ x, x ∉ B := fun x hx => by
      have h1 := hB x hx
      have h2 : 0 < (comp ρ B x).ncard := (Set.ncard_pos (Set.toFinite _)).2 ⟨x, mem_comp_self ρ B x⟩
      omega
    exact ⟨∅, by simp, fun x hx => absurd hx (hempty x), by simp⟩
  | succ n ih =>
    intro B hB
    -- what remains after this stage
    set B' : Set W := {x | x ∈ B ∧ ∀ i, x ∉ L (comp ρ B x) i} with hB'
    have hsmall : ∀ x ∈ B', (comp ρ B' x).ncard < 2 ^ n := by
      rintro x ⟨hx, hxL⟩
      obtain ⟨A, _, hxA, hcard, hclosed⟩ := (hL (comp ρ B x) ⟨x, mem_comp_self ρ B x⟩).2 x
        (mem_comp_self ρ B x) hxL
      have hsub : comp ρ B' x ⊆ A ∩ comp ρ B x := by
        refine comp_subset_of_closed ⟨hxA, mem_comp_self ρ B x⟩ ?_
        rintro a ⟨haA, hac⟩ y ⟨ha, hy, hay⟩
        have hyc : y ∈ comp ρ B x := Relation.ReflTransGen.tail hac ⟨ha.1, hy.1, hay⟩
        have haL := ha.2
        have hyL := hy.2
        rw [comp_eq hac] at haL
        rw [comp_eq hyc] at hyL
        exact ⟨hclosed a haA haL y hyc hyL hay, hyc⟩
      have h1 := Set.ncard_le_ncard (hsub.trans Set.inter_subset_left) (Set.toFinite A)
      have h2 := hB x hx
      rw [pow_succ] at h2
      omega
    obtain ⟨I, hI1, hI2, hI3⟩ := ih B' hsmall
    have hfin : (comp ρ B '' B).Finite := Set.toFinite _
    refine ⟨I ∪ (hfin.toFinset ×ˢ Finset.univ).image fun c => (n, c.1, c.2), ?_, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_union.1 hj with h | h
      · exact ⟨(hI1 j h).1.trans (Nat.lt_succ_self n), (hI1 j h).2⟩
      · obtain ⟨⟨C, i⟩, hc, rfl⟩ := Finset.mem_image.1 h
        obtain ⟨x, _, rfl⟩ := hfin.mem_toFinset.1 (Finset.mem_product.1 hc).1
        exact ⟨Nat.lt_succ_self n, ⟨x, mem_comp_self ρ B x⟩⟩
    · intro x hx
      by_cases h : ∀ i, x ∉ L (comp ρ B x) i
      · obtain ⟨j, hj, hxj⟩ := hI2 x ⟨hx, h⟩
        exact ⟨j, Finset.mem_union_left _ hj, hxj⟩
      · push Not at h
        obtain ⟨i, hi⟩ := h
        refine ⟨(n, comp ρ B x, i), Finset.mem_union_right _ (Finset.mem_image.2
          ⟨(comp ρ B x, i), Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩, rfl⟩), hi⟩
        exact hfin.mem_toFinset.2 ⟨x, hx, rfl⟩
    · intro j hj j' hj' hne h1 h2
      rcases Finset.mem_union.1 hj with h | h <;> rcases Finset.mem_union.1 hj' with h' | h'
      · exact hI3 j h j' h' hne h1 h2
      · obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 h'
        exact absurd h1 (hI1 j h).1.ne
      · obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 h
        exact absurd h1.symm (hI1 j' h').1.ne
      · obtain ⟨⟨C, i⟩, hc, rfl⟩ := Finset.mem_image.1 h
        obtain ⟨⟨C', i'⟩, hc', rfl⟩ := Finset.mem_image.1 h'
        obtain ⟨x, hx, rfl⟩ := hfin.mem_toFinset.1 (Finset.mem_product.1 hc).1
        obtain ⟨x', hx', rfl⟩ := hfin.mem_toFinset.1 (Finset.mem_product.1 hc').1
        dsimp only at h2 hne ⊢
        subst h2
        have hcc : comp ρ B x ≠ comp ρ B x' := fun h => hne (by rw [h])
        intro a ha b hb
        exact lt_dist_of_comp_ne hx hx' hcc
          ((hL _ ⟨x, mem_comp_self ρ B x⟩).1 i ha) ((hL _ ⟨x', mem_comp_self ρ B x'⟩).1 i hb)

end stages

/-- **One of the pieces is light.** With `K = ⌈log₂ |W|⌉ + 1` stages and `m` pieces in each, some piece has
positive weight, and its `r`-neighbourhood weighs at most `m K` times as much. -/
theorem exists_light_piece {W : Type*} [Fintype W] [PseudoMetricSpace W] {m : ℕ} {r : ℝ}
    (π : W → ℝ) (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1) (L : Set W → Fin m → Set W)
    (hL : ∀ C : Set W, C.Nonempty → Halves (2 * r) C (L C)) :
    ∃ C : Set W, C.Nonempty ∧ ∃ i, 0 < mass Finset.univ π (L C i) ∧
      mass Finset.univ π (near r (L C i)) ≤
        ((Nat.clog 2 (Fintype.card W) + 1 : ℕ) * m : ℝ) * mass Finset.univ π (L C i) := by
  classical
  set n := Nat.clog 2 (Fintype.card W) + 1 with hn
  have hcard : ∀ x ∈ (Set.univ : Set W), (comp (2 * r) Set.univ x).ncard < 2 ^ n := by
    intro x _
    have h1 : (comp (2 * r) Set.univ x).ncard ≤ Fintype.card W := by
      rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
      exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    have h2 : Fintype.card W ≤ 2 ^ Nat.clog 2 (Fintype.card W) := Nat.le_pow_clog (by norm_num) _
    have h3 : 0 < 2 ^ Nat.clog 2 (Fintype.card W) := by positivity
    rw [hn, pow_succ]; omega
  obtain ⟨I, hI1, hI2, hI3⟩ := exists_stages L hL n Set.univ hcard
  obtain ⟨j, hj, hpos, hlight⟩ := exists_light Finset.univ π (fun x _ => hπ0 x)
    (by rw [hπ1]; exact one_pos) I (Finset.range n ×ˢ (Finset.univ : Finset (Fin m)))
    (fun j => (j.1, j.2.2)) (fun j hj => by simpa using (hI1 j hj).1)
    (fun j => L j.2.1 j.2.2) (fun j => near r (L j.2.1 j.2.2))
    (fun x _ => hI2 x (Set.mem_univ x))
    (by
      intro j hj j' hj' hne hcol
      rw [Prod.mk.injEq] at hcol
      rw [Set.disjoint_left]
      rintro x ⟨z, hz, hxz⟩ ⟨z', hz', hxz'⟩
      have h1 := hI3 j hj j' hj' hne hcol.1 hcol.2 z hz z' hz'
      linarith [dist_triangle_left z z' x])
  refine ⟨j.2.1, (hI1 j hj).2, j.2.2, hpos, hlight.trans_eq ?_⟩
  simp

end BaumConnesCAT0
