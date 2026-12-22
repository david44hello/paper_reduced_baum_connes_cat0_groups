-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.ProductFactor
public import BaumConnesCAT0.Assembly
public import BaumConnesCAT0.Example
public import BaumConnesCAT0.Products

/-!
# Theorem 3.6: Hadamard spaces of higher rank and products

The proof goes through the finite asymptotic Assouad-Nagata dimension of symmetric spaces and Euclidean buildings (Lang and
Schlichenmaier) and Proposition 2.4 (2). The direct argument of the paper with regular ideal points (Proposition 3.5), which
avoids this dimension, is not part of this project.
-/

@[expose] public section

namespace BaumConnesCAT0

universe u v w

/-- In a symmetric space the isometry at the midpoint of `x` and `y` exchanges them. -/
theorem IsSymmetricSpace.homogeneous {X : Type*} [MetricSpace X] (hX : IsHadamard X) (h : IsSymmetricSpace X) (x y : X) :
    ∃ g : X ≃ᵢ X, g x = y := by
  by_cases hxy : x = y
  · exact ⟨IsometryEquiv.refl X, hxy⟩
  obtain ⟨c, hc, h0, h1⟩ := hX.extends_line x y hxy
  obtain ⟨g, hg⟩ := h.2 (c (dist x y / 2))
  have h2 := hg (fun t => c (t + dist x y / 2)) (hc.comp (isometry_add_right _)) (by simp) (-(dist x y / 2))
  refine ⟨g, ?_⟩
  simp only [neg_add_cancel, neg_neg, add_halves] at h2
  rwa [h0, h1] at h2

/-- Symmetric spaces and Euclidean buildings belong to `C_MH`. -/
theorem memMH_of_model (LSb : BuildingDimension.{u}) (LSh : HomogeneousDimension.{u}) {X : Type u} [MetricSpace X]
    (hX : IsHadamard X) (h : IsSymmetricSpace X ∨ ∃ n, IsEuclideanBuilding n X) : MemMH X := by
  rcases h with h | ⟨n, h⟩
  · exact prop_2_4_2 (LSh X h.1 fun x y => h.homogeneous hX x y)
  · exact prop_2_4_2 ⟨n, LSb X n h⟩

/-- **Theorem 3.6 (1), first conclusion.** An irreducible Hadamard space of higher rank with a geometric group action belongs
to `C_MH`. -/
theorem thm_3_6_1_mh (CLS : RankRigidityA.{u, v}) (LSb : BuildingDimension.{u}) (LSh : HomogeneousDimension.{u})
    {X : Type u} {Γ : Type v} [MetricSpace X] [Group Γ] [MulAction Γ X] (hX : IsHadamard X) (hact : IsGeometricAction Γ X)
    (hirr : IsIrreducible X) (hrank : HasHigherRank X) : MemMH X := by
  rcases subsingleton_or_nontrivial X with hs | hn
  · refine prop_2_4_2 ⟨0, 0, 0, fun s _ => ⟨fun _ => {Set.univ}, fun z => ⟨0, Set.univ, rfl, trivial⟩,
      fun i t _ x _ y _ => by rw [Subsingleton.elim x y, dist_self, zero_mul],
      fun i t ht t' ht' hne => absurd ((show t = Set.univ from ht).trans (show t' = Set.univ from ht').symm) hne⟩⟩
  rcases CLS X Γ hX hact with ⟨c, hc, h1, _⟩ | ⟨_, h⟩ | h
  · exact absurd (hrank c hc) h1
  · exact memMH_of_model LSb LSh hX h
  · exact absurd hirr h

/-- **Theorem 3.6 (1).** The group has zero decay rate. -/
theorem thm_3_6_1_decay (CLS : RankRigidityA.{u, v}) (LSb : BuildingDimension.{u}) (LSh : HomogeneousDimension.{u})
    {X : Type u} {Γ : Type v} {ι : Type w} [MetricSpace X] [ProperSpace X] [Group Γ] [Finite ι] [MulAction Γ X]
    (P : Group.Generators Γ ι) (hX : IsHadamard X) (hact : IsGeometricAction Γ X) (hirr : IsIrreducible X)
    (hrank : HasHigherRank X) (hPS : HasPolynomialPartitions X) : ZeroDecay P :=
  thm_2_5_decay P hX.cat0 hact (lem_2_3 (thm_3_6_1_mh CLS LSb LSh hX hact hirr hrank)) hPS

/-- **Theorem 3.6 (1), reduced Baum-Connes conjecture.** -/
theorem thm_3_6_1_baumConnes (CLS : RankRigidityA.{u, v}) (LSb : BuildingDimension.{u}) (LSh : HomogeneousDimension.{u})
    {X : Type u} {Γ : Type v} {ι : Type w} [MetricSpace X] [ProperSpace X] [Group Γ] [Countable Γ] [Finite ι]
    [MulAction Γ X] (P : Group.Generators Γ ι) (hX : IsHadamard X) (hact : IsGeometricAction Γ X) (hirr : IsIrreducible X)
    (hrank : HasHigherRank X) (hPS : HasPolynomialPartitions X) (hMTY : DecayCriterion.{v, v, v, u, w}) :
    ReducedBaumConnes Γ :=
  thm_2_5_baumConnes P hX.cat0 hact (lem_2_3 (thm_3_6_1_mh CLS LSb LSh hX hact hirr hrank)) hPS hMTY

/-- The cases (a), (b) and (c) of Theorem 3.6 (2) for one factor. In (a) symmetric spaces and buildings of any rank are
allowed. In (b) a geometric group action or a group of isometries with the duality condition is given. -/
def FactorCase (Y : Type u) [MetricSpace Y] : Prop :=
  (IsSymmetricSpace Y ∨ ∃ n, IsEuclideanBuilding n Y) ∨
  (HasHigherRank Y ∧ ((∃ (Λ : Type) (_ : Group Λ) (_ : MulAction Λ Y), IsGeometricAction Λ Y) ∨
    ∃ H : Subgroup (Y ≃ᵢ Y), SatisfiesDuality H)) ∨ MemODH Y

/-- **Theorem 3.6 (2), first conclusion.** Let the Hadamard space `X` with a geometric group action be the product of `ℝ^k`
and of irreducible Hadamard spaces `Y i` that are neither a line nor a point, each in one of the cases (a), (b), (c). Then
`X` belongs to `C_ODH`. By Foertsch and Lytchak, Theorem 1.1, such a splitting exists and is unique. Its existence is not part of
this statement. -/
theorem thm_3_6_2_odh (CLSa : RankRigidityA.{u, 0}) (CLSb : RankRigidityB.{u}) (LSb : BuildingDimension.{u})
    (LSh : HomogeneousDimension.{u}) (FL : ProductIsometries.{u}) (LN : CompactEmbedding.{u}) {X : Type u} {Γ : Type v}
    [MetricSpace X] [Group Γ] [MulAction Γ X] (hX : IsHadamard X) (hact : IsGeometricAction Γ X) {k m : ℕ}
    {Y : Fin m → Type u} [∀ i, MetricSpace (Y i)] (e : X ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin k) × PiLp 2 Y))
    (hY : ∀ i, IsHadamard (Y i) ∧ Nontrivial (Y i) ∧ IsIrreducible (Y i) ∧ IsEmpty (Y i ≃ᵢ ℝ))
    (hcase : ∀ i, FactorCase (Y i)) : MemODH X := by
  have hc : IsCocompactSpace X := by
    obtain ⟨K, hK, hcov⟩ := hact.cocompact
    refine ⟨K, hK, fun x => ?_⟩
    obtain ⟨g, k, hk, rfl⟩ := hcov x
    refine ⟨⟨MulAction.toPerm g⁻¹, Isometry.of_dist_eq fun a b => hact.isometric _ a b⟩, ?_⟩
    change g⁻¹ • g • k ∈ K
    rwa [inv_smul_smul]
  have hfac : ∀ i, MemODH (Y i) := fun i => by
    obtain ⟨hH, hn, hirr, _⟩ := hY i
    rcases hcase i with h | ⟨hrank, h⟩ | h
    · exact lem_2_3 (memMH_of_model LSb LSh hH h)
    · rcases h with ⟨Λ, _, _, hΛ⟩ | ⟨H, hdual⟩
      · exact lem_2_3 (thm_3_6_1_mh CLSa LSb LSh hH hΛ hirr hrank)
      · rcases CLSb (Y i) hH (isCocompactSpace_factor FL LN hX hc e hY i) H hdual with ⟨c, hc', h1, _⟩ | ⟨_, h⟩ | h
        · exact absurd (hrank c hc') h1
        · exact lem_2_3 (memMH_of_model LSb LSh hH h)
        · exact absurd hirr h
    · exact h
  exact (thm_4_1 (memODH_euclideanSpace k) (thm_4_1_finite hfac)).of_isometry e.isometry

/-- **Theorem 3.6 (2).** The group has zero decay rate. -/
theorem thm_3_6_2_decay (CLSa : RankRigidityA.{u, 0}) (CLSb : RankRigidityB.{u}) (LSb : BuildingDimension.{u})
    (LSh : HomogeneousDimension.{u}) (FL : ProductIsometries.{u}) (LN : CompactEmbedding.{u}) {X : Type u} {Γ : Type v}
    {ι : Type w} [MetricSpace X] [ProperSpace X] [Group Γ] [Finite ι] [MulAction Γ X] (P : Group.Generators Γ ι)
    (hX : IsHadamard X) (hact : IsGeometricAction Γ X) {k m : ℕ} {Y : Fin m → Type u} [∀ i, MetricSpace (Y i)]
    (e : X ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin k) × PiLp 2 Y))
    (hY : ∀ i, IsHadamard (Y i) ∧ Nontrivial (Y i) ∧ IsIrreducible (Y i) ∧ IsEmpty (Y i ≃ᵢ ℝ))
    (hcase : ∀ i, FactorCase (Y i)) (hPS : HasPolynomialPartitions X) : ZeroDecay P :=
  thm_2_5_decay P hX.cat0 hact (thm_3_6_2_odh CLSa CLSb LSb LSh FL LN hX hact e hY hcase) hPS

/-- **Theorem 3.6 (2), reduced Baum-Connes conjecture.** -/
theorem thm_3_6_2_baumConnes (CLSa : RankRigidityA.{u, 0}) (CLSb : RankRigidityB.{u}) (LSb : BuildingDimension.{u})
    (LSh : HomogeneousDimension.{u}) (FL : ProductIsometries.{u}) (LN : CompactEmbedding.{u}) {X : Type u} {Γ : Type v}
    {ι : Type w} [MetricSpace X] [ProperSpace X] [Group Γ] [Countable Γ] [Finite ι] [MulAction Γ X]
    (P : Group.Generators Γ ι) (hX : IsHadamard X) (hact : IsGeometricAction Γ X) {k m : ℕ} {Y : Fin m → Type u}
    [∀ i, MetricSpace (Y i)] (e : X ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin k) × PiLp 2 Y))
    (hY : ∀ i, IsHadamard (Y i) ∧ Nontrivial (Y i) ∧ IsIrreducible (Y i) ∧ IsEmpty (Y i ≃ᵢ ℝ))
    (hcase : ∀ i, FactorCase (Y i)) (hPS : HasPolynomialPartitions X) (hMTY : DecayCriterion.{v, v, v, u, w}) :
    ReducedBaumConnes Γ :=
  thm_2_5_baumConnes P hX.cat0 hact (thm_3_6_2_odh CLSa CLSb LSb LSh FL LN hX hact e hY hcase) hPS hMTY

end BaumConnesCAT0
