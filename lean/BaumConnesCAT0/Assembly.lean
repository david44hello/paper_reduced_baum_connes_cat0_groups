-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Definitions
public import BaumConnesCAT0.BaumConnes.Definition
public import BaumConnesCAT0.CoxeterTheorem
public import BaumConnesCAT0.TreeAction

/-!
# The conclusions on the reduced Baum-Connes conjecture

They follow from zero decay rate by one result of the literature, Lemma 6.4 of Q. Ma, S. Tiwari and G. Yu, Decay rate and
the Baum-Connes conjecture. It rests on the theorem of V. Lafforgue with coefficients. It is the hypothesis
`DecayCriterion` of every theorem in this file.

The definitions that the compared theorems need stand in `Definitions.lean`.
-/

@[expose] public section

open Filter Topology

namespace BaumConnesCAT0

theorem isAmenableGroup_of_subsingleton (N : Type*) [Group N] [Subsingleton N] : IsAmenableGroup N := by
  intro S ε hε
  refine ⟨{1}, Finset.singleton_nonempty 1, fun s _ => ?_⟩
  have h : ({x | x ∈ ({1} : Finset N) ∧ s * x ∉ ({1} : Finset N)} : Set N) = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun x hx => hx.2 (Finset.mem_singleton.2 (Subsingleton.elim _ _))
  rw [h, Set.ncard_empty, Nat.cast_zero]
  positivity

/-- An injective homomorphism has a kernel without growth. -/
theorem tendsto_card_ker {E Q ι : Type*} [Group E] [Group Q] (P : Group.Generators E ι) {π : E →* Q}
    (hπ : Function.Injective π) :
    Tendsto (fun R : ℝ => Real.log (Nat.card {n : E // n ∈ π.ker ∧ (P.wordLength n : ℝ) ≤ R}) / R) atTop (𝓝 0) := by
  have h1 : ∀ R : ℝ, Real.log (Nat.card {n : E // n ∈ π.ker ∧ (P.wordLength n : ℝ) ≤ R}) / R = 0 := by
    intro R
    have h2 : Subsingleton {n : E // n ∈ π.ker ∧ (P.wordLength n : ℝ) ≤ R} :=
      ⟨fun x y => Subtype.ext (hπ ((MonoidHom.mem_ker.1 x.2.1).trans (MonoidHom.mem_ker.1 y.2.1).symm))⟩
    have h5 : Nat.card {n : E // n ∈ π.ker ∧ (P.wordLength n : ℝ) ≤ R} ≤ 1 := Finite.card_le_one_iff_subsingleton.2 h2
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h5 with h | h <;> rw [h] <;> simp
  simp_rw [h1]
  exact tendsto_const_nhds

universe uΓ uX uι uE uκ

variable {Γ : Type uΓ} {ι : Type uι} {X : Type uX} [Group Γ] [Countable Γ] [Finite ι] [MetricSpace X] [ProperSpace X] [MulAction Γ X]

/-- **Theorem 2.5, second conclusion.** Let `Γ` act properly and cocompactly by isometries on a proper `CAT(0)` space `X`
in `C_ODH`. Then `Γ` satisfies the reduced Baum-Connes conjecture with trivial complex coefficients. The inputs are the
polynomial partition of `X` and the criterion of Ma, Tiwari and Yu. The paper cites their Theorems 1.6 and 5.1 here. This is the
case of a trivial kernel in Lemma 6.4. -/
theorem thm_2_5_baumConnes (P : Group.Generators Γ ι) (hX : IsCAT0 X) (hact : IsGeometricAction Γ X) (hODH : MemODH X)
    (hPS : HasPolynomialPartitions X) (hMTY : DecayCriterion.{uΓ, uΓ, uΓ, uX, uι}) : ReducedBaumConnes Γ := by
  have hinj : Function.Injective (MonoidHom.id Γ) := Function.injective_id
  have hker : Subsingleton (MonoidHom.id Γ).ker :=
    ⟨fun x y => Subtype.ext (hinj ((MonoidHom.mem_ker.1 x.2).trans (MonoidHom.mem_ker.1 y.2).symm))⟩
  exact hMTY Γ Γ Γ X ι P (MonoidHom.id Γ) Function.surjective_id (MonoidHom.id Γ) hinj (isAmenableGroup_of_subsingleton _)
    (thm_2_5_decay _ hX hact hODH hPS) (tendsto_card_ker P hinj) hX hact

omit [Countable Γ] in
/-- **Corollary 2.6 for extensions, second conclusion.** Let `E` be a finitely generated group with a surjective
homomorphism `π` to a subgroup `H` of `Γ`, with amenable kernel `N` and `log |N ∩ B_E(R)| = o(R)`. Then `E` satisfies the
reduced Baum-Connes conjecture. -/
theorem cor_2_6_extension_baumConnes (P : Group.Generators Γ ι) (hX : IsCAT0 X) (hact : IsGeometricAction Γ X)
    (hODH : MemODH X) (hPS : HasPolynomialPartitions X) (hMTY : DecayCriterion.{uE, uΓ, uΓ, uX, uκ}) (H : Subgroup Γ) {E : Type uE} {κ : Type uκ} [Group E]
    [Countable E] [Finite κ] (PE : Group.Generators E κ) (π : E →* H) (hπ : Function.Surjective π)
    (hamen : IsAmenableGroup π.ker)
    (hN : Tendsto (fun R : ℝ => Real.log (Nat.card {n : E // n ∈ π.ker ∧ (PE.wordLength n : ℝ) ≤ R}) / R) atTop
      (𝓝 0)) : ReducedBaumConnes E :=
  hMTY E H Γ X κ PE π hπ H.subtype H.subtype_injective hamen
    (cor_2_6_subgroup_decay P hX hact hODH hPS H (PE.map π hπ)) hN hX hact

/-- **Corollary 2.6 for subgroups, second conclusion.** Every finitely generated subgroup of `Γ` satisfies the reduced
Baum-Connes conjecture. -/
theorem cor_2_6_subgroup_baumConnes (P : Group.Generators Γ ι) (hX : IsCAT0 X) (hact : IsGeometricAction Γ X)
    (hODH : MemODH X) (hPS : HasPolynomialPartitions X) (hMTY : DecayCriterion.{uΓ, uΓ, uΓ, uX, uκ}) (H : Subgroup Γ) {κ : Type uκ} [Finite κ]
    (Q : Group.Generators H κ) : ReducedBaumConnes H := by
  have hinj : Function.Injective (MonoidHom.id H) := Function.injective_id
  have hker : Subsingleton (MonoidHom.id H).ker :=
    ⟨fun x y => Subtype.ext (hinj ((MonoidHom.mem_ker.1 x.2).trans (MonoidHom.mem_ker.1 y.2).symm))⟩
  exact cor_2_6_extension_baumConnes P hX hact hODH hPS hMTY H Q (MonoidHom.id H) Function.surjective_id
    (isAmenableGroup_of_subsingleton _) (tendsto_card_ker Q hinj)

omit [Countable Γ] in
/-- **Theorem 4.2, zero decay.** Let `Γ` act on a tree as in the first conclusion, and properly and cocompactly by
isometries on a proper `CAT(0)` space `X`. Then `Γ` has zero decay rate. -/
theorem thm_4_2_decay {V : Type*} (P : Group.Generators Γ ι) {T : SimpleGraph V} (hT : T.IsTree) [MulAction Γ V]
    (hadj : ∀ (g : Γ) (u v : V), T.Adj u v → T.Adj (g • u) (g • v))
    (hstab : ∀ v : V, ∃ g : Γ, MemODH (SubgroupSpace P (MulAction.stabilizer Γ (g • v))))
    (hX : IsCAT0 X) (hact : IsGeometricAction Γ X) (hPS : HasPolynomialPartitions X) : ZeroDecay P :=
  thm_2_5_decay P hX hact (memODH_of_geometricAction P hX hact (thm_4_2_odh P hT hadj hstab)) hPS

/-- **Theorem 4.2, reduced Baum-Connes conjecture.** -/
theorem thm_4_2_baumConnes {V : Type*} (P : Group.Generators Γ ι) {T : SimpleGraph V} (hT : T.IsTree) [MulAction Γ V]
    (hadj : ∀ (g : Γ) (u v : V), T.Adj u v → T.Adj (g • u) (g • v))
    (hstab : ∀ v : V, ∃ g : Γ, MemODH (SubgroupSpace P (MulAction.stabilizer Γ (g • v))))
    (hX : IsCAT0 X) (hact : IsGeometricAction Γ X) (hPS : HasPolynomialPartitions X) (hMTY : DecayCriterion.{uΓ, uΓ, uΓ, uX, uι}) :
    ReducedBaumConnes Γ :=
  thm_2_5_baumConnes P hX hact (memODH_of_geometricAction P hX hact (thm_4_2_odh P hT hadj hstab)) hPS hMTY

/-- **Theorem 4.5, reduced Baum-Connes conjecture.** Let the Coxeter group `W` act properly and cocompactly by isometries on
the proper `CAT(0)` space `X`, for example on its Davis complex. Then every group `Γ` that acts properly and cocompactly by
isometries on `X` satisfies the reduced Baum-Connes conjecture. -/
theorem thm_4_5_baumConnes {B W : Type*} [Finite B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    [MulAction W X] (hX : IsCAT0 X) (hactW : IsGeometricAction W X) (P : Group.Generators Γ ι)
    (hact : IsGeometricAction Γ X) (hPS : HasPolynomialPartitions X) (hMTY : DecayCriterion.{uΓ, uΓ, uΓ, uX, uι}) : ReducedBaumConnes Γ :=
  thm_2_5_baumConnes P hX hact (thm_4_5_odh cs hX hactW) hPS hMTY

end BaumConnesCAT0
