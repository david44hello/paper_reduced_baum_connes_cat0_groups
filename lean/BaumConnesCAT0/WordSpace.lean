-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Definitions
public import BaumConnesCAT0.QuasiIsometry

/-!
# Groups as metric spaces

`WordSpace P` is the group `Γ` with the word metric `d(g, h) = w(g⁻¹ h)` of a generating family `P`, and
`SubgroupSpace P H` is a subgroup with the restricted metric.

The definitions that the compared theorems need stand in `Definitions.lean`.
-/

@[expose] public section

namespace BaumConnesCAT0

variable {Γ ι : Type*} [Group Γ]

/-- An element of `Γ` as a point of the metric space. -/
def WordSpace.of (P : Group.Generators Γ ι) (g : Γ) : WordSpace P := g

theorem WordSpace.dist_eq {P : Group.Generators Γ ι} (g h : WordSpace P) :
    dist g h = P.wordLength (g.val⁻¹ * h.val) := rfl

theorem WordSpace.dist_of (P : Group.Generators Γ ι) (g h : Γ) :
    dist (WordSpace.of P g) (WordSpace.of P h) = P.wordLength (g⁻¹ * h) := rfl

theorem SubgroupSpace.dist_eq {P : Group.Generators Γ ι} {H : Subgroup Γ} (g h : SubgroupSpace P H) :
    dist g h = P.wordLength (g.1.val⁻¹ * h.1.val) := rfl

/-- Conjugate subgroups have quasi-isometric restricted metrics. -/
theorem memODH_conj {P : Group.Generators Γ ι} {H K : Subgroup Γ} (c : Γ) (hHK : ∀ h ∈ H, c * h * c⁻¹ ∈ K)
    (hK : MemODH (SubgroupSpace P K)) : MemODH (SubgroupSpace P H) := by
  let f : SubgroupSpace P H → SubgroupSpace P K := fun h =>
    ⟨WordSpace.of P (c * h.1.val * c⁻¹), hHK _ h.2⟩
  refine prop_2_4_1 (L := 1) (A := 2 * P.wordLength c) (f := f) ⟨le_rfl, by positivity, fun x y => ?_⟩ hK
  have hf : dist (f x) (f y) = P.wordLength (c * (x.1.val⁻¹ * y.1.val) * c⁻¹) := by
    change (P.wordLength ((c * x.1.val * c⁻¹)⁻¹ * (c * y.1.val * c⁻¹)) : ℝ) = _
    congr 2; group
  rw [hf, SubgroupSpace.dist_eq]
  set z := x.1.val⁻¹ * y.1.val with hz
  have h1 : P.wordLength (c * z * c⁻¹) ≤ P.wordLength c + P.wordLength z + P.wordLength c := by
    calc _ ≤ P.wordLength (c * z) + P.wordLength c⁻¹ := P.wordLength_mul_le _ _
      _ ≤ _ := by rw [P.wordLength_inv]; exact Nat.add_le_add_right (P.wordLength_mul_le _ _) _
  have h2 : P.wordLength z ≤ P.wordLength c + P.wordLength (c * z * c⁻¹) + P.wordLength c := by
    calc P.wordLength z = P.wordLength (c⁻¹ * (c * z * c⁻¹) * c) := by congr 1; group
      _ ≤ P.wordLength (c⁻¹ * (c * z * c⁻¹)) + P.wordLength c := P.wordLength_mul_le _ _
      _ ≤ _ := by
        refine Nat.add_le_add_right ((P.wordLength_mul_le _ _).trans ?_) _
        rw [P.wordLength_inv]
  have h1' : (P.wordLength (c * z * c⁻¹) : ℝ) ≤ P.wordLength c + P.wordLength z + P.wordLength c := by
    exact_mod_cast h1
  have h2' : (P.wordLength z : ℝ) ≤ P.wordLength c + P.wordLength (c * z * c⁻¹) + P.wordLength c := by
    exact_mod_cast h2
  constructor <;> linarith

/-- An undistorted subgroup that belongs to `C_ODH` for its own word metric does so for the restricted
metric. -/
theorem memODH_of_undistorted {P : Group.Generators Γ ι} {H : Subgroup Γ} {κ : Type*} [Finite κ]
    (Q : Group.Generators H κ) {L A : ℝ} (hL : 1 ≤ L) (hA : 0 ≤ A)
    (hund : ∀ h : H, (Q.wordLength h : ℝ) ≤ L * P.wordLength (h : Γ) + A)
    (hQ : MemODH (WordSpace Q)) : MemODH (SubgroupSpace P H) := by
  classical
  have _ := Fintype.ofFinite κ
  -- the length of the generators of `H` in `Γ`
  set M : ℕ := 1 + ∑ k, P.wordLength ((Q.val k : H) : Γ) with hM
  have hgen : ∀ k, P.wordLength ((Q.val k : H) : Γ) ≤ M := fun k => by
    have := Finset.single_le_sum (f := fun k => P.wordLength ((Q.val k : H) : Γ)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)
    omega
  have hword : ∀ l : List (κ × Bool), P.wordLength ((Q.wordProd l : H) : Γ) ≤ M * l.length := by
    intro l
    induction l with
    | nil => simp [Group.Generators.wordProd_nil]
    | cons a l ih =>
      obtain ⟨k, b⟩ := a
      rw [Group.Generators.wordProd_cons, Subgroup.coe_mul, List.length_cons, Nat.mul_succ, add_comm]
      refine (P.wordLength_mul_le _ _).trans (Nat.add_le_add ?_ ih)
      cases b
      · simpa [P.wordLength_inv] using hgen k
      · simpa using hgen k
  have hlen : ∀ h : H, P.wordLength (h : Γ) ≤ M * Q.wordLength h := fun h => by
    obtain ⟨l, hl, rfl⟩ := Q.exists_isGeodesic h
    rw [hl.eq]; exact hword l
  let f : SubgroupSpace P H → WordSpace Q := fun h => WordSpace.of Q ⟨h.1.val, h.2⟩
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hLM : 1 ≤ max L M := hL.trans (le_max_left _ _)
  refine prop_2_4_1 (L := max L M) (A := A) (f := f) ⟨hLM, hA, fun x y => ?_⟩ hQ
  have hf : dist (f x) (f y) = Q.wordLength (⟨x.1.val, x.2⟩⁻¹ * ⟨y.1.val, y.2⟩ : H) := rfl
  rw [hf, SubgroupSpace.dist_eq]
  set z : H := ⟨x.1.val, x.2⟩⁻¹ * ⟨y.1.val, y.2⟩ with hz
  have hzc : x.1.val⁻¹ * y.1.val = (z : Γ) := rfl
  rw [hzc]
  have h1 : (P.wordLength (z : Γ) : ℝ) ≤ M * Q.wordLength z := by exact_mod_cast hlen z
  have h2 := hund z
  constructor
  · have h3 : (P.wordLength (z : Γ) : ℝ) ≤ max L M * Q.wordLength z :=
      h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
    have h4 : (max L M)⁻¹ * (P.wordLength (z : Γ) : ℝ) ≤ Q.wordLength z := by
      rw [inv_mul_le_iff₀ (by linarith)]; exact h3
    linarith
  · have h3 : L * (P.wordLength (z : Γ) : ℝ) ≤ max L M * P.wordLength (z : Γ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
    linarith

end BaumConnesCAT0
