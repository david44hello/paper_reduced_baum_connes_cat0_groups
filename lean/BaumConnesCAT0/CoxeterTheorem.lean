-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.CoxeterWalls
public import BaumConnesCAT0.GeometricModel
public import BaumConnesCAT0.DecayTheorem

/-!
# Theorem 4.5: Coxeter groups
-/

@[expose] public section

namespace BaumConnesCAT0

/-- **Theorem 4.5, first conclusion.** Let `W` be a Coxeter group with finitely many generators that acts properly and
cocompactly by isometries on a proper `CAT(0)` space `X`. Then `X` belongs to `C_ODH`. The Davis complex of `W` is such
a space: it is proper with a proper cocompact action by isometries (Davis), and it is `CAT(0)` (Moussong). It is not
defined in this project. -/
theorem thm_4_5_odh {B W X : Type*} [Finite B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    [MetricSpace X] [ProperSpace X] [MulAction W X] (hX : IsCAT0 X) (hact : IsGeometricAction W X) : MemODH X := by
  classical
  have _ := Fintype.ofFinite B
  -- the word length of the simple reflections is the Coxeter length
  let P : Group.Generators W B := ⟨cs.simple, cs.subgroup_closure_range_simple⟩
  have hP1 : ∀ g, P.wordLength g ≤ cs.length g := fun g => by
    obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced g
    have h1 : P.wordProd (ω.map fun i => (i, true)) = cs.wordProd ω := by
      induction ω with
      | nil => simp [Group.Generators.wordProd_nil]
      | cons i ω ih =>
        rw [List.map_cons, Group.Generators.wordProd_cons, cs.wordProd_cons, ih (hω.drop 1)]
        simp [P]
    rw [hω.eq, ← h1]
    exact (P.wordLength_wordProd_le _).trans (List.length_map _).le
  have hP2 : ∀ g, cs.length g ≤ P.wordLength g := fun g => by
    obtain ⟨l, hl, rfl⟩ := P.exists_isGeodesic g
    rw [hl.eq]
    clear hl
    induction l with
    | nil => simp [Group.Generators.wordProd_nil]
    | cons p l ih =>
      obtain ⟨i, s⟩ := p
      rw [Group.Generators.wordProd_cons, List.length_cons, add_comm]
      refine (cs.length_mul_le _ _).trans (Nat.add_le_add ?_ ih)
      cases s <;> simp [P]
  refine memODH_of_geometricAction P hX hact ((Cox.memODH_length cs).of_isometry
    (f := fun g : WordSpace P => (show Cox.LengthSpace cs from g.val)) (Isometry.of_dist_eq fun g h => ?_))
  rw [WordSpace.dist_eq]
  change ((cs.length (g.val⁻¹ * h.val) : ℕ) : ℝ) = _
  rw [le_antisymm (hP2 _) (hP1 _)]

/-- **Theorem 4.5, zero decay.** Every group `Γ` that acts properly and cocompactly by isometries on such a space `X`
has zero decay rate, in particular `W` itself. The only input from the literature is the polynomial partition of `X`
(Peteranderl and Stadler, Proposition 5.7). -/
theorem thm_4_5_decay {B W X Γ ι : Type*} [Finite B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    [MetricSpace X] [ProperSpace X] [MulAction W X] (hX : IsCAT0 X) (hactW : IsGeometricAction W X) [Group Γ]
    [Finite ι] (P : Group.Generators Γ ι) [MulAction Γ X] (hact : IsGeometricAction Γ X)
    (hPS : HasPolynomialPartitions X) : ZeroDecay P :=
  thm_2_5_decay P hX hact (thm_4_5_odh cs hX hactW) hPS

end BaumConnesCAT0
