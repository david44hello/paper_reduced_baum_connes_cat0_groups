-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Definitions

/-!
# `CAT(0)` spaces, trees of spaces, and cube complexes of spaces (Definition 4.3)

A `CAT(0)` cube complex is given by its 1-skeleton. By a theorem of V. Chepoi (Graphs of some `CAT(0)`
complexes, Adv. in Appl. Math. 24 (2000), 125-179) the 1-skeleta of `CAT(0)` cube
complexes are exactly the median graphs, the cubes are the subgraphs isomorphic to cube graphs, and the two
halves that a hyperplane separates are the sets of vertices closer to one end of a dual edge.

The definitions that the compared theorems need stand in `Definitions.lean`.
-/

@[expose] public section

namespace BaumConnesCAT0

/-- A subset of a `CAT(0)` space is convex if it contains the segment between any two of its points. -/
def GeodConvex {X : Type*} [PseudoMetricSpace X] (A : Set X) : Prop := ∀ x ∈ A, ∀ y ∈ A, seg x y ⊆ A

/-- The vertices of a graph that are closer to `v` than to `w`. For an edge `v w` of a median graph this is one
of the two halves that the hyperplane dual to the edge separates. -/
def half {V : Type*} (G : SimpleGraph V) (v w : V) : Set V := {u | G.dist u v < G.dist u w}

/-- The hyperplanes of a median graph, each given as the pair of its two halves. -/
def Hyperplane {V : Type*} (G : SimpleGraph V) : Type _ :=
  {h : Set (Set V) // ∃ v w, G.Adj v w ∧ h = {half G v w, half G w v}}

/-- The hyperplane dual to an edge. -/
def Hyperplane.ofAdj {V : Type*} {G : SimpleGraph V} {v w : V} (h : G.Adj v w) : Hyperplane G :=
  ⟨{half G v w, half G w v}, v, w, h, rfl⟩

/-- The graph `G` is the 1-skeleton of a locally finite `CAT(0)` cube complex of dimension at most `d` and
vertex degree at most `q`: a connected median graph with these bounds. -/
structure IsCubeSkeleton (d q : ℕ) {V : Type*} (G : SimpleGraph V) : Prop where
  connected : G.Connected
  median : ∀ x y z, ∃! m, G.dist x m + G.dist m y = G.dist x y ∧ G.dist y m + G.dist m z = G.dist y z ∧
    G.dist x m + G.dist m z = G.dist x z
  degree : ∀ v, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard ≤ q
  dimension : ¬ ∃ f : (Fin (d + 1) → Bool) → V, Function.Injective f ∧
    ∀ a b, (∃ i, a i ≠ b i ∧ ∀ j, j ≠ i → a j = b j) → G.Adj (f a) (f b)

/-- `X` is a `CAT(0)` tree of spaces over the tree `T` with vertex spaces `Xv v`, as in Theorem 4.4 (1). -/
structure IsTreeOfSpaces {X V : Type*} [MetricSpace X] (T : SimpleGraph V) (Xv : V → Set X) : Prop where
  proper : ProperSpace X
  cat0 : IsCAT0 X
  tree : T.IsTree
  closed : ∀ v, IsClosed (Xv v)
  convex : ∀ v, GeodConvex (Xv v)
  cover : ⋃ v, Xv v = Set.univ
  separates : ∀ u v w, T.dist u v + T.dist v w = T.dist u w → ∀ x ∈ Xv u, ∀ y ∈ Xv w, (seg x y ∩ Xv v).Nonempty

/-- `X` is a `CAT(0)` cube complex of spaces over the cube complex with 1-skeleton `G`, with vertex spaces
`Xv v` and wall spaces `XH H`, as in (1) and (2) of Definition 4.3. -/
structure IsCubeOfSpaces (d q : ℕ) {X V : Type*} [MetricSpace X] (G : SimpleGraph V) (Xv : V → Set X)
    (XH : Hyperplane G → Set X) : Prop where
  proper : ProperSpace X
  cat0 : IsCAT0 X
  skeleton : IsCubeSkeleton d q G
  nonempty : ∀ v, (Xv v).Nonempty
  closed : ∀ v, IsClosed (Xv v)
  convex : ∀ v, GeodConvex (Xv v)
  wall_nonempty : ∀ H, (XH H).Nonempty
  wall_closed : ∀ H, IsClosed (XH H)
  wall_convex : ∀ H, GeodConvex (XH H)
  cover : ⋃ v, Xv v = Set.univ
  separates : ∀ (v w : V) (h : G.Adj v w), ∀ u ∈ half G v w, ∀ u' ∈ half G w v, ∀ x ∈ Xv u, ∀ y ∈ Xv u',
    (seg x y ∩ XH (Hyperplane.ofAdj h)).Nonempty

universe u v

/-- **Definition 4.3.** The class `Cube(d, q, U)` for the family `U` of the spaces `P k`. A space in
`Cube(0, q, U)` is an isometric copy of a member of `U`. A space in `Cube(d + 1, q, U)` is a cube complex of
spaces of dimension at most `d + 1` and degree at most `q` with vertex spaces in `U` and wall spaces in
`Cube(d, q, U)`. In the paper the wall space of `H` is a space over the cube complex `H` itself. Here any cube complex of
dimension at most `d` and degree at most `q` is allowed, so the class is larger and Theorem 4.4 (2) is stronger. -/
def MemCube (q : ℕ) {κ : Type v} (P : κ → Type u) [∀ k, MetricSpace (P k)] :
    ℕ → (X : Type u) → [MetricSpace X] → Prop
  | 0, X, _ => ∃ k, Nonempty (X ≃ᵢ P k)
  | d + 1, X, _ => ∃ (V : Type u) (G : SimpleGraph V) (Xv : V → Set X) (XH : Hyperplane G → Set X),
      IsCubeOfSpaces (d + 1) q G Xv XH ∧ (∀ v, ∃ k, Nonempty (Xv v ≃ᵢ P k)) ∧
        ∀ H, MemCube q P d (XH H)

end BaumConnesCAT0
