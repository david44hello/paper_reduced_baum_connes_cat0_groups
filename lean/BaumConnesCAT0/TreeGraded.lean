-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Cones
public import BaumConnesCAT0.DecayDefs
public import BaumConnesCAT0.WordSpace

/-!
# Tree-graded spaces and relatively hyperbolic groups

The definitions of C. Druţu and M. Sapir (Tree-graded spaces and asymptotic cones of groups, Topology 44 (2005), 959-1058),
and the two results of the literature on which Corollary 3.4 rests.
-/

@[expose] public section

open Filter

namespace BaumConnesCAT0

universe u v w

section graded
variable {Z : Type*} [PseudoMetricSpace Z]

/-- `c` is a geodesic from `a` to `b`, parametrized by the distance from `a`. Points at distance zero are regarded as equal. -/
def IsGeodesicPath (a b : Z) (c : ℝ → Z) : Prop :=
  dist (c 0) a = 0 ∧ dist (c (dist a b)) b = 0 ∧
    ∀ s ∈ Set.Icc 0 (dist a b), ∀ t ∈ Set.Icc 0 (dist a b), dist (c s) (c t) = |s - t|

/-- The geodesics `α` from `a` to `b`, `β` from `b` to `c` and `δ` from `c` to `a` form a simple loop: two of them meet only
in the common vertex. -/
def IsSimpleTriangle (a b c : Z) (α β δ : ℝ → Z) : Prop :=
  (∀ s ∈ Set.Icc 0 (dist a b), ∀ t ∈ Set.Icc 0 (dist b c), dist (α s) (β t) = 0 → dist (α s) b = 0) ∧
  (∀ s ∈ Set.Icc 0 (dist b c), ∀ t ∈ Set.Icc 0 (dist c a), dist (β s) (δ t) = 0 → dist (β s) c = 0) ∧
  ∀ s ∈ Set.Icc 0 (dist c a), ∀ t ∈ Set.Icc 0 (dist a b), dist (δ s) (α t) = 0 → dist (δ s) a = 0

/-- **Druţu and Sapir, Definition 2.1.** The space is tree-graded with respect to the collection `pieces`: pieces are
geodesic, two different pieces have at most one common point (T1), and every simple geodesic triangle lies in one piece
(T2). The source also asks for a complete geodesic space and for closed pieces. The asymptotic cones of geodesic spaces and of
groups with a word metric are complete and geodesic, and limits of subsets are closed. -/
structure IsTreeGraded (pieces : Set (Set Z)) : Prop where
  geodesic : ∀ M ∈ pieces, ∀ a ∈ M, ∀ b ∈ M, ∃ c, IsGeodesicPath a b c ∧ ∀ t ∈ Set.Icc 0 (dist a b), c t ∈ M
  one_point : ∀ M ∈ pieces, ∀ N ∈ pieces, M ≠ N → ∀ x ∈ M ∩ N, ∀ y ∈ M ∩ N, dist x y = 0
  triangle : ∀ a b c α β δ, IsGeodesicPath a b α → IsGeodesicPath b c β → IsGeodesicPath c a δ →
    IsSimpleTriangle a b c α β δ → ∃ M ∈ pieces, (∀ t ∈ Set.Icc 0 (dist a b), α t ∈ M) ∧
      (∀ t ∈ Set.Icc 0 (dist b c), β t ∈ M) ∧ ∀ t ∈ Set.Icc 0 (dist c a), δ t ∈ M

end graded

/-- The limit of a sequence of subsets of `X` in an asymptotic cone. -/
def limitPiece {X : Type*} [MetricSpace X] (D : ConeData X) (A : ℕ → Set X) : Set (Cone D) :=
  {y | ∃ z : Cone D, (∀ᶠ n in (D.ω : Filter ℕ), z.1 n ∈ A n) ∧ dist y z = 0}

/-- **Druţu and Sapir, Definition 3.19.** `X` is asymptotically tree-graded with respect to the family `A` of subsets: every
asymptotic cone is tree-graded with respect to the nonempty limits of sequences of members of the family. Limits of
different members count as different pieces, also if they are the same set, as in the proof of Lemma 4.7 there. This is the
second condition. Without it `ℤ` would be hyperbolic relative to `2ℤ`. The scales of a cone tend to infinity in the ordinary
sense, see `ConeData`. -/
def IsAsympTreeGraded {X I : Type*} [MetricSpace X] (A : I → Set X) : Prop :=
  ∀ D : ConeData X, IsTreeGraded {M | ∃ i : ℕ → I, M = limitPiece D (fun n => A (i n)) ∧ M.Nonempty} ∧
    ∀ i j : ℕ → I, (∀ᶠ n in (D.ω : Filter ℕ), A (i n) ≠ A (j n)) →
      ∀ x ∈ limitPiece D (fun n => A (i n)) ∩ limitPiece D (fun n => A (j n)),
      ∀ y ∈ limitPiece D (fun n => A (i n)) ∩ limitPiece D (fun n => A (j n)), dist x y = 0

/-- The group `Γ` is hyperbolic relative to the subgroups `H j`: with a word metric it is asymptotically tree-graded with
respect to the left cosets of the `H j`. This is the definition of A. Sisto (Projections and relative hyperbolicity,
Definition 1.8). By Theorem 8.5 of Druţu and Sapir it is equivalent, for finitely generated `H j`, to the definition of
B. Farb with bounded coset penetration. A word metric is `1/2`-dense in the Cayley graph, so both have the same asymptotic
cones. The family must not be empty: a hyperbolic group is hyperbolic relative to the trivial subgroup in this sense. -/
def IsHyperbolicRelativeTo {Γ ι : Type*} [Group Γ] (P : Group.Generators Γ ι) {k : ℕ} (H : Fin k → Subgroup Γ) : Prop :=
  IsAsympTreeGraded (X := WordSpace P) fun i : Γ × Fin k => {x | i.1⁻¹ * x.val ∈ H i.2}

/-- The orbit `g H_j o` of the coset `g H_j`. -/
def orbitPiece {Γ X : Type*} [Group Γ] [MulAction Γ X] {k : ℕ} (H : Fin k → Subgroup Γ) (o : X) (i : Γ × Fin k) : Set X :=
  {x | ∃ h ∈ H i.2, x = i.1 • h • o}

/-- **Druţu and Sapir, Theorem 5.1 (3),** for the orbit map of a geometric action, which is a quasi-isometry. If `Γ` is
hyperbolic relative to the `H j`, then `X` is asymptotically tree-graded with respect to the orbits `g H_j o`. -/
def TreeGradedOrbits : Prop :=
  ∀ (X : Type u) (Γ : Type v) (ι : Type w) [MetricSpace X] [ProperSpace X] [Group Γ] [Finite ι] [MulAction Γ X]
    (P : Group.Generators Γ ι), IsCAT0 X → IsGeometricAction Γ X → ∀ (k : ℕ) (H : Fin k → Subgroup Γ),
    IsHyperbolicRelativeTo P H → ∀ o : X, IsAsympTreeGraded (orbitPiece H o)

/-- The maps `π i` from `X` to the sets `A i` form an almost-projection system with constant `C`: the properties (AP1),
(AP2), (AP3) of A. Sisto, Definition 2.1. -/
def IsAlmostProjectionSystem {X I : Type*} [MetricSpace X] (A : I → Set X) (C : ℝ) (π : I → X → X) : Prop :=
  (∀ i x, π i x ∈ A i) ∧ (∀ i x, ∀ p ∈ A i, dist x (π i x) + dist (π i x) p - C ≤ dist x p) ∧
    (∀ i x y z, dist x y < Metric.infDist x (A i) → dist x z < Metric.infDist x (A i) → dist (π i y) (π i z) ≤ C) ∧
      ∀ i j, A i ≠ A j → ∀ x ∈ A j, ∀ y ∈ A j, dist (π i x) (π i y) ≤ C

/-- **Sisto, Theorem 2.14,** one direction, for `CAT(0)` spaces. If `X` is asymptotically tree-graded with respect to a
family of nonempty subsets, then this family has an almost-projection system. -/
def ProjectionSystems : Prop :=
  ∀ (X : Type u) (I : Type v) [MetricSpace X] (A : I → Set X), IsCAT0 X → (∀ i, (A i).Nonempty) → IsAsympTreeGraded A →
    ∃ (C : ℝ) (π : I → X → X), 0 ≤ C ∧ IsAlmostProjectionSystem A C π

end BaumConnesCAT0
