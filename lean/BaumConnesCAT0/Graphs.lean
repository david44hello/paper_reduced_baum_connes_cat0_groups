-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Centroids and sides of edges in graphs

`side G v w` is the set of vertices closer to `w` than to `v`. A vertex `v` that minimizes the sum of the
distances to finitely many given vertices has at most half of them on the far side of every edge at `v`. In a
tree every walk from one side of an edge to the other passes both of its ends.
-/

@[expose] public section

namespace BaumConnesCAT0

variable {V : Type*} {G : SimpleGraph V}

/-- The vertices that are closer to `w` than to `v`. -/
def side (G : SimpleGraph V) (v w : V) : Set V := {u | G.dist u w < G.dist u v}

/-- The first edge of a shortest path from `v` to `u ≠ v` leads to the side of `u`. -/
theorem exists_adj_side (hG : G.Connected) {u v : V} (h : u ≠ v) : ∃ w, G.Adj v w ∧ u ∈ side G v w := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v u
  cases p with
  | nil => exact absurd rfl h
  | cons hadj q =>
    rename_i w
    refine ⟨w, hadj, ?_⟩
    have h1 := SimpleGraph.dist_le q
    rw [SimpleGraph.Walk.length_cons] at hp
    change G.dist u w < G.dist u v
    rw [SimpleGraph.dist_comm (u := u) (v := w), SimpleGraph.dist_comm (u := u) (v := v)]
    omega

/-- **A centroid.** For finitely many vertices `τ x`, `x ∈ C`, some vertex `v` has at most half of them on the
far side of each edge at `v`. -/
theorem exists_centroid (G : SimpleGraph V) [Nonempty V] {W : Type*} [Finite W] (τ : W → V) (C : Set W) :
    ∃ v, ∀ w, G.Adj v w → 2 * {x | x ∈ C ∧ τ x ∈ side G v w}.ncard ≤ C.ncard := by
  classical
  have hCfin : C.Finite := Set.toFinite C
  set S := hCfin.toFinset with hS
  obtain ⟨v, hv⟩ : ∃ v, ∀ w, ∑ x ∈ S, G.dist (τ x) v ≤ ∑ x ∈ S, G.dist (τ x) w := by
    obtain ⟨v, hv⟩ := WellFounded.has_min (measure fun v => ∑ x ∈ S, G.dist (τ x) v).wf Set.univ
      Set.univ_nonempty
    exact ⟨v, fun w => not_lt.1 (hv.2 w (Set.mem_univ w))⟩
  refine ⟨v, fun w hvw => ?_⟩
  set F := S.filter fun x => τ x ∈ side G v w with hF
  set N := S.filter fun x => τ x ∉ side G v w with hN
  have hFcard : {x | x ∈ C ∧ τ x ∈ side G v w}.ncard = F.card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext x; simp [hF, hS]
  have hCcard : C.ncard = F.card + N.card := by
    rw [hF, hN, Finset.card_filter_add_card_filter_not, hS, Set.ncard_eq_toFinset_card C hCfin]
  have hsplit : ∀ z, ∑ x ∈ S, G.dist (τ x) z = ∑ x ∈ F, G.dist (τ x) z + ∑ x ∈ N, G.dist (τ x) z := fun z =>
    (Finset.sum_filter_add_sum_filter_not S _ _).symm
  have h1 : ∑ x ∈ F, G.dist (τ x) v = ∑ x ∈ F, G.dist (τ x) w + F.card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' : G.dist (τ x) w < G.dist (τ x) v := (Finset.mem_filter.1 hx).2
    have := hvw.diff_dist_adj (u := τ x)
    omega
  have h2 : ∑ x ∈ N, G.dist (τ x) w ≤ ∑ x ∈ N, G.dist (τ x) v + N.card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have := hvw.diff_dist_adj (u := τ x)
    omega
  have h3 := hv w
  rw [hsplit v, hsplit w] at h3
  omega

/-- A shortest walk from `w` to a vertex on the side of `w` does not pass `v`. -/
theorem notMem_support_of_side {v w a : V} (hvw : G.Adj v w) (ha : a ∈ side G v w) (q : G.Walk w a)
    (hq : q.length = G.dist w a) : v ∉ q.support := by
  classical
  intro hv
  have h1 := congrArg SimpleGraph.Walk.length (q.take_spec hv)
  rw [SimpleGraph.Walk.length_append] at h1
  have h2 := SimpleGraph.dist_le (q.takeUntil v hv)
  have h3 := SimpleGraph.dist_le (q.dropUntil v hv)
  have h4 : G.dist w v = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hvw.symm
  have h5 : G.dist a w < G.dist a v := ha
  rw [SimpleGraph.dist_comm (u := a) (v := w), SimpleGraph.dist_comm (u := a) (v := v)] at h5
  omega

/-- **Crossing an edge of a tree.** Every walk from the side of `w` to the other side passes `v`. -/
theorem mem_support_of_cross (hG : G.IsTree) {v w a b : V} (hvw : G.Adj v w) (ha : a ∈ side G v w)
    (hb : b ∉ side G v w) (p : G.Walk a b) : v ∈ p.support := by
  have hb' : b ∈ side G w v :=
    lt_of_le_of_ne (not_lt.1 hb) (hG.dist_ne_of_adj b hvw)
  obtain ⟨q, hq⟩ := hG.connected.exists_walk_length_eq_dist w a
  obtain ⟨r, hr⟩ := hG.connected.exists_walk_length_eq_dist v b
  have hbridge : G.IsBridge s(w, v) :=
    SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hG.isAcyclic hvw.symm
  have hmem := SimpleGraph.isBridge_iff_forall_walk_mem_edges.1 hbridge ((q.append p).append r.reverse)
  rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse,
    List.mem_append, List.mem_append, List.mem_reverse] at hmem
  rcases hmem with (h | h) | h
  · exact absurd (q.snd_mem_support_of_mem_edges h) (notMem_support_of_side hvw ha q hq)
  · exact p.snd_mem_support_of_mem_edges h
  · exact absurd (r.fst_mem_support_of_mem_edges h) (notMem_support_of_side hvw.symm hb' r hr)

/-- In a tree, `v` lies between the two sides of an edge at `v`. -/
theorem dist_add_dist_of_cross (hG : G.IsTree) {v w a b : V} (hvw : G.Adj v w) (ha : a ∈ side G v w)
    (hb : b ∉ side G v w) : G.dist a v + G.dist v b = G.dist a b := by
  classical
  obtain ⟨p, hp⟩ := hG.connected.exists_walk_length_eq_dist a b
  have hv := mem_support_of_cross hG hvw ha hb p
  have h1 := congrArg SimpleGraph.Walk.length (p.take_spec hv)
  rw [SimpleGraph.Walk.length_append] at h1
  have h2 := SimpleGraph.dist_le (p.takeUntil v hv)
  have h3 := SimpleGraph.dist_le (p.dropUntil v hv)
  have h4 := hG.connected.dist_triangle (u := a) (v := v) (w := b)
  omega

end BaumConnesCAT0
