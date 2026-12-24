-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.DecayCore
public import BaumConnesCAT0.DecayEnd
public import BaumConnesCAT0.DecayHom

/-!
# Theorem 2.5 and Corollary 2.6: zero convolution decay rate
-/

@[expose] public section

open Filter Topology

namespace BaumConnesCAT0

variable {Γ ι X : Type*} [Group Γ] [Finite ι] [MetricSpace X] [ProperSpace X] [MulAction Γ X]

/-- **Theorem 2.5, first conclusion.** Let `Γ` act properly and cocompactly by isometries on a proper `CAT(0)`
space `X` in `C_ODH`. Then `log C_w(R) / R → 0`, for the word length `w` of every finite generating family. The
only input from the literature is the polynomial partition of `X` (Peteranderl and Stadler, Proposition 5.7). -/
theorem thm_2_5_decay (P : Group.Generators Γ ι) (hX : IsCAT0 X) (hact : IsGeometricAction Γ X)
    (hODH : MemODH X) (hPS : HasPolynomialPartitions X) : ZeroDecay P :=
  zeroDecay_of_nonneg P (decay_core P hX hact hODH hPS)

/-- **Corollary 2.6, zero decay for subgroups.** Every finitely generated subgroup `H` of `Γ`, with the word
length of any finite generating family of `H`, has zero decay rate. -/
theorem cor_2_6_subgroup_decay (P : Group.Generators Γ ι) (hX : IsCAT0 X) (hact : IsGeometricAction Γ X)
    (hODH : MemODH X) (hPS : HasPolynomialPartitions X) (H : Subgroup Γ) {κ : Type*} [Finite κ]
    (Q : Group.Generators H κ) : ZeroDecay Q := by
  refine zeroDecay_of_hom Q P H.subtype (thm_2_5_decay P hX hact hODH hPS) ?_
  have h1 : ∀ R : ℝ, Real.log (Nat.card {n : H // n ∈ H.subtype.ker ∧ (Q.wordLength n : ℝ) ≤ R}) / R = 0 := by
    intro R
    have h2 : Subsingleton {n : H // n ∈ H.subtype.ker ∧ (Q.wordLength n : ℝ) ≤ R} := by
      refine ⟨fun x y => Subtype.ext ?_⟩
      have h3 : ∀ z : {n : H // n ∈ H.subtype.ker ∧ (Q.wordLength n : ℝ) ≤ R}, z.1 = 1 := fun z => by
        have h4 := z.2.1
        exact Subtype.ext (MonoidHom.mem_ker.1 h4)
      rw [h3 x, h3 y]
    have h5 : Nat.card {n : H // n ∈ H.subtype.ker ∧ (Q.wordLength n : ℝ) ≤ R} ≤ 1 :=
      Finite.card_le_one_iff_subsingleton.2 h2
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h5 with h | h <;> rw [h] <;> simp
  simp_rw [h1]
  exact tendsto_const_nhds

/-- **Corollary 2.6, zero decay for extensions.** Let `E` be a finitely generated group with a surjective
homomorphism `π` to a subgroup `H` of `Γ` whose kernel `N` satisfies `log |N ∩ B_E(R)| = o(R)`. Then `E` has zero
decay rate. The amenability of `N` is not needed for this conclusion. -/
theorem cor_2_6_extension_decay (P : Group.Generators Γ ι) (hX : IsCAT0 X) (hact : IsGeometricAction Γ X)
    (hODH : MemODH X) (hPS : HasPolynomialPartitions X) (H : Subgroup Γ) {E κ : Type*} [Group E] [Finite κ]
    (PE : Group.Generators E κ) (π : E →* H) (_hπ : Function.Surjective π)
    (hN : Tendsto (fun R : ℝ => Real.log (Nat.card {n : E // n ∈ π.ker ∧ (PE.wordLength n : ℝ) ≤ R}) / R) atTop
      (𝓝 0)) : ZeroDecay PE := by
  refine zeroDecay_of_hom PE P (H.subtype.comp π) (thm_2_5_decay P hX hact hODH hPS) ?_
  have h1 : (H.subtype.comp π).ker = π.ker := by
    ext x
    simp [MonoidHom.mem_ker]
  rw [h1]
  exact hN

end BaumConnesCAT0
