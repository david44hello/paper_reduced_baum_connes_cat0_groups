-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.SpacesDefs
public import BaumConnesCAT0.FiniteFamily
public import BaumConnesCAT0.Graphs

/-!
# Theorem 4.4 (1) and (2): trees of spaces and cube complexes of spaces
-/

@[expose] public section

namespace BaumConnesCAT0

/-- Trees of spaces have cuts along their vertex spaces, with one piece in every stage. -/
theorem IsTreeOfSpaces.hasCuts {X V : Type*} [MetricSpace X] {T : SimpleGraph V} {Xv : V → Set X}
    (h : IsTreeOfSpaces T Xv) : HasCuts 1 0 (fun v => Xv v) X := by
  classical
  have _ := h.tree.connected.nonempty
  intro R _ W _ _ ψ hψ C _
  have hcov : ∀ x : X, ∃ v, x ∈ Xv v := fun x => by
    have : x ∈ ⋃ v, Xv v := h.cover ▸ Set.mem_univ x
    exact Set.mem_iUnion.1 this
  choose τ hτ using fun w : W => hcov (ψ w)
  obtain ⟨v, hv⟩ := exists_centroid T τ C
  refine ⟨fun _ => {x | x ∈ C ∧ ∃ p ∈ Xv v, dist (ψ x) p ≤ 4 * R}, ⟨fun i x hx => hx.1, fun x hx hxL => ?_⟩,
    fun i _ => ⟨v, Subtype.val, isometry_subtype_coe, fun x ⟨_, p, hp, hd⟩ => ⟨⟨p, hp⟩, hd⟩⟩⟩
  have hR0 : 0 ≤ R := by assumption
  have hne : τ x ≠ v := fun hxv =>
    hxL 0 ⟨hx, ψ x, hxv ▸ hτ x, by rw [dist_self]; linarith⟩
  obtain ⟨z, hvz, hxz⟩ := exists_adj_side h.tree.connected hne
  refine ⟨{y | y ∈ C ∧ τ y ∈ side T v z}, fun y hy => hy.1, ⟨hx, hxz⟩, hv z hvz, ?_⟩
  intro a ha haL y hy _ hay
  refine ⟨hy, ?_⟩
  by_contra hys
  obtain ⟨p, hp, hpv⟩ := h.separates (τ a) v (τ y) (dist_add_dist_of_cross h.tree hvz ha.2 hys)
    (ψ a) (hτ a) (ψ y) (hτ y)
  refine haL 0 ⟨ha.1, p, hpv, ?_⟩
  have h1 : dist (ψ a) (ψ y) ≤ dist a y := by simpa using hψ.dist_le_mul a y
  have h2 : dist (ψ a) p + dist p (ψ y) = dist (ψ a) (ψ y) := hp
  linarith [dist_nonneg (x := p) (y := ψ y)]

/-- **Theorem 4.4 (1).** A proper `CAT(0)` space that is a `CAT(0)` tree of spaces, over a tree of any degree,
with vertex spaces that belong uniformly to `C_ODH`, belongs to `C_ODH`. -/
theorem thm_4_4_1 {X V : Type*} [MetricSpace X] {T : SimpleGraph V} {Xv : V → Set X}
    (h : IsTreeOfSpaces T Xv) (hv : UniformODH fun v => Xv v) : MemODH X :=
  MemODH.of_hasCuts hv h.hasCuts

/-- Cube complexes of spaces have cuts along vertex spaces and wall spaces, with `q + 1` pieces in every
stage. -/
theorem IsCubeOfSpaces.hasCuts {d q : ℕ} {X V : Type*} [MetricSpace X] {G : SimpleGraph V} {Xv : V → Set X}
    {XH : Hyperplane G → Set X} (h : IsCubeOfSpaces d q G Xv XH) :
    HasCuts (q + 1) 0 (fun s : V ⊕ Hyperplane G => (Sum.elim Xv XH s : Set X)) X := by
  classical
  have _ := h.skeleton.connected.nonempty
  intro R hR W _ _ ψ hψ C _
  have hcov : ∀ x : X, ∃ v, x ∈ Xv v := fun x => by
    have : x ∈ ⋃ v, Xv v := h.cover ▸ Set.mem_univ x
    exact Set.mem_iUnion.1 this
  choose τ hτ using fun w : W => hcov (ψ w)
  obtain ⟨v, hv⟩ := exists_centroid G τ C
  -- number the neighbours of `v`
  obtain ⟨hNfin, hNcard⟩ := h.skeleton.degree v
  obtain ⟨e, he⟩ : ∃ e : Fin q → Option (G.neighborSet v), ∀ z, ∃ i, e i = some z := by
    have _ := hNfin.fintype
    have hc : Fintype.card (G.neighborSet v) ≤ q := by
      rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    let f := Fintype.equivFin (G.neighborSet v)
    refine ⟨fun i => if hi : i.1 < Fintype.card (G.neighborSet v) then some (f.symm ⟨i.1, hi⟩) else none,
      fun z => ⟨⟨(f z).1, (f z).2.trans_le hc⟩, ?_⟩⟩
    have h1 : (f z).1 < Fintype.card (G.neighborSet v) := (f z).2
    exact (dite_eq_left h1).trans (by simp)
  -- the space that belongs to each of the `q + 1` numbers
  let s : Fin (q + 1) → Option (V ⊕ Hyperplane G) :=
    Fin.cons (some (Sum.inl v)) fun i => (e i).map fun z => Sum.inr (Hyperplane.ofAdj z.2)
  refine ⟨fun i => {x | x ∈ C ∧ ∃ k, s i = some k ∧ ∃ p ∈ (Sum.elim Xv XH k : Set X), dist (ψ x) p ≤ 4 * R},
    ⟨fun i x hx => hx.1, fun x hx hxL => ?_⟩, fun i ⟨x₀, _, k, hk, _⟩ => ?_⟩
  · have hne : τ x ≠ v := fun hxv =>
      hxL 0 ⟨hx, Sum.inl v, rfl, ψ x, by simpa using hxv ▸ hτ x, by rw [dist_self]; linarith⟩
    obtain ⟨z, hvz, hxz⟩ := exists_adj_side h.skeleton.connected hne
    refine ⟨{y | y ∈ C ∧ τ y ∈ side G v z}, fun y hy => hy.1, ⟨hx, hxz⟩, hv z hvz, ?_⟩
    intro a ha haL y hy _ hay
    refine ⟨hy, ?_⟩
    by_contra hys
    obtain ⟨i, hi⟩ := he ⟨z, hvz⟩
    -- `τ y` is on the side of `v`, because in a median graph no vertex is equally far from both ends
    have hys' : τ y ∈ half G v z := by
      refine lt_of_le_of_ne (not_lt.1 (show ¬ G.dist (τ y) z < G.dist (τ y) v from hys)) fun heq => ?_
      obtain ⟨m, ⟨h1, h2, h3⟩, _⟩ := h.skeleton.median (τ y) v z
      have h4 : G.dist v z = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hvz
      have h5 : G.dist v m = 0 ∨ G.dist m z = 0 := by omega
      rcases h5 with h5 | h5
      · rw [h.skeleton.connected.dist_eq_zero_iff] at h5
        subst h5; omega
      · rw [h.skeleton.connected.dist_eq_zero_iff] at h5
        subst h5
        rw [SimpleGraph.dist_comm (u := m) (v := v)] at h1
        omega
    obtain ⟨p, hp, hpH⟩ := h.separates v z hvz (τ y) hys' (τ a) ha.2 (ψ y) (hτ y) (ψ a) (hτ a)
    refine haL i.succ ⟨ha.1, Sum.inr (Hyperplane.ofAdj hvz), by simp [s, hi], p, hpH, ?_⟩
    have h1 : dist (ψ a) (ψ y) ≤ dist a y := by simpa using hψ.dist_le_mul a y
    have h2 : dist (ψ y) p + dist p (ψ a) = dist (ψ y) (ψ a) := hp
    rw [dist_comm (ψ y) (ψ a), dist_comm p (ψ a)] at h2
    linarith [dist_nonneg (x := ψ y) (y := p)]
  · refine ⟨k, Subtype.val, isometry_subtype_coe, ?_⟩
    rintro x ⟨_, k', hk', p, hp, hd⟩
    rw [hk] at hk'
    obtain rfl := Option.some.inj hk'
    exact ⟨⟨p, hp⟩, hd⟩

universe u v w

/-- **Theorem 4.4 (2).** For all `d` and `q` and every family `U` of the spaces `P k` that belongs uniformly to
`C_ODH`, the class `Cube(d, q, U)` belongs uniformly to `C_ODH`: this holds for every family `X` of spaces in
the class, so also for the family of all of them. -/
theorem thm_4_4_2 (d q : ℕ) {κ : Type v} {P : κ → Type u} [∀ k, MetricSpace (P k)] (hP : UniformODH P)
    {ι : Type (max u w)} (X : ι → Type u) [∀ i, MetricSpace (X i)] (hX : ∀ i, MemCube q P d (X i)) :
    UniformODH X := by
  induction d generalizing ι X with
  | zero =>
    refine hP.of_isometry fun i => ?_
    obtain ⟨k, ⟨f⟩⟩ := hX i
    exact ⟨k, f, f.isometry⟩
  | succ d ih =>
    choose V G Xv XH hcube hXv hXH using hX
    -- the wall spaces of all the `X i` form one family of the class of smaller dimension
    have hwalls := ih (ι := Σ i, Hyperplane (G i)) (fun s : Σ i, Hyperplane (G i) => (XH s.1 s.2 : Set (X s.1)))
      fun s : Σ i, Hyperplane (G i) => hXH s.1 s.2
    -- together with the vertex spaces they are uniform
    have hall : UniformODH fun s : Σ i, V i ⊕ Hyperplane (G i) =>
        (Sum.elim (Xv s.1) (XH s.1) s.2 : Set (X s.1)) := by
      refine hP.union hwalls ?_
      rintro ⟨i, v | H⟩
      · obtain ⟨k, ⟨f⟩⟩ := hXv i v
        exact Or.inl ⟨k, f, f.isometry⟩
      · exact Or.inr ⟨⟨i, H⟩, id, isometry_id⟩
    exact UniformODH.of_hasCuts (X := X) hall fun i =>
      ((hcube i).hasCuts).reindex (P := fun s : Σ i, V i ⊕ Hyperplane (G i) =>
        (Sum.elim (Xv s.1) (XH s.1) s.2 : Set (X s.1))) (Sigma.mk i)

end BaumConnesCAT0
