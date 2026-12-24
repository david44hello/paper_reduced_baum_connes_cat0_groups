-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.WordSpace
public import BaumConnesCAT0.FiniteFamily
public import BaumConnesCAT0.Graphs

/-!
# Theorem 4.2, first conclusion: groups acting on trees

By Serre's structure theorem a group is the fundamental group of a finite graph of groups exactly when it acts
on a tree without inversions and with finite quotient. The vertex groups are then the stabilizers of
representatives of the vertex orbits. Theorem 4.2 is stated in this form, for the action on the Bass-Serre
tree. The proof needs neither the absence of inversions nor the finiteness of the quotient.
-/

@[expose] public section

namespace BaumConnesCAT0

variable {Γ ι V : Type*} [Group Γ]

section walks
variable {T : SimpleGraph V} [MulAction Γ V]

/-- The element `g` as a graph homomorphism. -/
def actHom (hadj : ∀ (g : Γ) (u v : V), T.Adj u v → T.Adj (g • u) (g • v)) (g : Γ) : T →g T :=
  ⟨fun v => g • v, fun h => hadj g _ _ h⟩

/-- A word in the generators gives a walk in the tree between the translates of `v₀`. All its vertices are
translates `g' • u` of vertices `u ∈ F` by group elements `g'` on the way. -/
theorem exists_walk_of_word (hadj : ∀ (g : Γ) (u v : V), T.Adj u v → T.Adj (g • u) (g • v))
    (P : Group.Generators Γ ι) (v₀ : V) (w : ∀ i, T.Walk v₀ (P.val i • v₀)) (F : Set V) (hv₀ : v₀ ∈ F)
    (hF : ∀ i, ∀ u ∈ (w i).support, u ∈ F) (l : List (ι × Bool)) :
    ∀ g : Γ, ∃ p : T.Walk (g • v₀) ((g * P.wordProd l) • v₀), ∀ z ∈ p.support,
      ∃ g' : Γ, ∃ u ∈ F, z = g' • u ∧ P.wordLength (g⁻¹ * g') ≤ l.length := by
  induction l with
  | nil =>
    intro g
    refine ⟨SimpleGraph.Walk.nil.copy rfl (by simp [Group.Generators.wordProd_nil]), fun z hz => ?_⟩
    refine ⟨g, v₀, hv₀, by simpa using hz, by simp⟩
  | cons a l ih =>
    intro g
    obtain ⟨i, b⟩ := a
    set s : Γ := cond b (P.val i) (P.val i)⁻¹ with hs
    have hs1 : P.wordLength s ≤ 1 := by
      have h := P.wordLength_wordProd_le [(i, b)]
      rwa [Group.Generators.wordProd_singleton] at h
    -- the first step
    obtain ⟨p, hp⟩ : ∃ p : T.Walk (g • v₀) ((g * s) • v₀), ∀ z ∈ p.support,
        ∃ g' : Γ, ∃ u ∈ F, z = g' • u ∧ P.wordLength (g⁻¹ * g') ≤ 1 := by
      cases b with
      | true =>
        refine ⟨((w i).map (actHom hadj g)).copy (show actHom hadj g v₀ = g • v₀ from rfl)
          (show actHom hadj g (P.val i • v₀) = (g * s) • v₀ by simp [actHom, hs, mul_smul]), fun z hz => ?_⟩
        rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.mem_map] at hz
        obtain ⟨u, hu, rfl⟩ := hz
        exact ⟨g, u, hF i u hu, rfl, by simp⟩
      | false =>
        have hback : actHom hadj (g * s) (P.val i • v₀) = g • v₀ := by simp [actHom, hs, smul_smul]
        refine ⟨(((w i).map (actHom hadj (g * s))).reverse).copy hback
          (show actHom hadj (g * s) v₀ = (g * s) • v₀ from rfl), fun z hz => ?_⟩
        rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.mem_reverse,
          SimpleGraph.Walk.support_map, List.mem_map] at hz
        obtain ⟨u, hu, rfl⟩ := hz
        exact ⟨g * s, u, hF i u hu, rfl, by simpa using hs1⟩
    obtain ⟨q, hq⟩ := ih (g * s)
    refine ⟨(p.append q).copy rfl (by rw [Group.Generators.wordProd_cons, mul_assoc]), fun z hz => ?_⟩
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.mem_support_append_iff] at hz
    rcases hz with hz | hz
    · obtain ⟨g', u, hu, h1, h2⟩ := hp z hz
      exact ⟨g', u, hu, h1, h2.trans (by simp)⟩
    · obtain ⟨g', u, hu, h1, h2⟩ := hq z hz
      refine ⟨g', u, hu, h1, ?_⟩
      have h3 : g⁻¹ * g' = s * ((g * s)⁻¹ * g') := by group
      rw [h3, List.length_cons, add_comm]
      exact (P.wordLength_mul_le _ _).trans (Nat.add_le_add hs1 h2)

end walks

/-- Groups acting on trees have cuts along finitely many vertex stabilizers. -/
theorem hasCuts_of_tree [Finite ι] (P : Group.Generators Γ ι) {T : SimpleGraph V} (hT : T.IsTree)
    [MulAction Γ V] (hadj : ∀ (g : Γ) (u v : V), T.Adj u v → T.Adj (g • u) (g • v)) :
    ∃ F : Finset V, HasCuts F.card 0 (fun u : F => SubgroupSpace P (MulAction.stabilizer Γ (u : V)))
      (WordSpace P) := by
  classical
  have _ := hT.connected.nonempty
  have v₀ : V := Classical.arbitrary V
  -- the vertices of the tree segments from `v₀` to its translates by the generators
  choose w _ using fun i => hT.connected.exists_walk_length_eq_dist v₀ (P.val i • v₀)
  have hfin : ({v₀} ∪ ⋃ i, {u | u ∈ (w i).support} : Set V).Finite :=
    (Set.finite_singleton v₀).union (Set.finite_iUnion fun i => List.finite_toSet _)
  set F : Finset V := hfin.toFinset with hF
  have hv₀ : v₀ ∈ (F : Set V) := by simp [hF]
  have hwF : ∀ i, ∀ u ∈ (w i).support, u ∈ (F : Set V) := fun i u hu => by
    simp only [hF, Set.Finite.coe_toFinset]
    exact Or.inr (Set.mem_iUnion.2 ⟨i, hu⟩)
  refine ⟨F, fun R hR W _ _ ψ hψ C _ => ?_⟩
  let τ : W → V := fun x => (ψ x).val • v₀
  obtain ⟨v, hv⟩ := exists_centroid T τ C
  let e : Fin F.card ≃ F := F.equivFin.symm
  -- the pieces: points close to the elements that move `u` to `v`
  refine ⟨fun i => {x | x ∈ C ∧ ∃ g : WordSpace P, g.val • (e i : V) = v ∧ dist (ψ x) g ≤ 4 * R},
    ⟨fun i x hx => hx.1, fun x hx hxL => ?_⟩, fun i ⟨x₀, _, g₀, hg₀, _⟩ => ?_⟩
  · have hout : ∀ y ∈ C, (∀ i, y ∉ {x | x ∈ C ∧ ∃ g : WordSpace P, g.val • (e i : V) = v ∧
        dist (ψ x) g ≤ 4 * R}) → ∀ g : Γ, ∀ u ∈ (F : Set V), g • u = v →
        ¬ dist (ψ y) (WordSpace.of P g) ≤ 4 * R := by
      intro y hy hyL g u hu hgu hd
      exact hyL (e.symm ⟨u, hu⟩) ⟨hy, WordSpace.of P g, by rw [Equiv.apply_symm_apply]; exact hgu, hd⟩
    have hne : τ x ≠ v := fun h =>
      hout x hx hxL (ψ x).val v₀ hv₀ h (by change dist (ψ x) (ψ x) ≤ _; rw [dist_self]; linarith)
    obtain ⟨z, hvz, hxz⟩ := exists_adj_side hT.connected hne
    refine ⟨{y | y ∈ C ∧ τ y ∈ side T v z}, fun y hy => hy.1, ⟨hx, hxz⟩, hv z hvz, ?_⟩
    intro a ha haL y hy hyL hay
    refine ⟨hy, ?_⟩
    by_contra hys
    -- a geodesic word from `ψ a` to `ψ y` passes an element that moves some `u ∈ F` to `v`
    obtain ⟨l, hl, hlg⟩ := P.exists_isGeodesic ((ψ a).val⁻¹ * (ψ y).val)
    obtain ⟨p, hp⟩ := exists_walk_of_word hadj P v₀ w F hv₀ hwF l (ψ a).val
    have hend : ((ψ a).val * P.wordProd l) • v₀ = τ y := by rw [hlg]; simp [τ]
    have hmem := mem_support_of_cross hT hvz ha.2 (by rw [← hend] at hys; exact hys) p
    obtain ⟨g', u, hu, hgu, hlen⟩ := hp v hmem
    refine hout a ha.1 haL g' u hu hgu.symm ?_
    have h1 : dist (ψ a) (ψ y) ≤ 4 * R := by
      have : dist (ψ a) (ψ y) ≤ dist a y := by simpa using hψ.dist_le_mul a y
      linarith
    have h2 : dist (ψ a) (ψ y) = l.length := by
      rw [WordSpace.dist_eq, ← hlg]; exact_mod_cast hl
    have h3 : dist (ψ a) (WordSpace.of P g') ≤ l.length := by
      rw [WordSpace.dist_eq]; exact_mod_cast hlen
    linarith
  · -- left multiplication by `g₀` is an isometry from the stabilizer of `u` onto these elements
    refine ⟨e i, fun h => WordSpace.of P (g₀.val * h.1.val), ?_, ?_⟩
    · refine Isometry.of_dist_eq fun a b => ?_
      rw [WordSpace.dist_of, SubgroupSpace.dist_eq]
      congr 2; group
    · rintro x ⟨_, g, hg, hd⟩
      refine ⟨⟨WordSpace.of P (g₀.val⁻¹ * g.val), ?_⟩, ?_⟩
      · change (g₀.val⁻¹ * g.val) • (e i : V) = e i
        rw [mul_smul, hg, ← hg₀, inv_smul_smul]
      · have : WordSpace.of P (g₀.val * (g₀.val⁻¹ * g.val)) = g := mul_inv_cancel_left g₀.val g.val
        change dist (ψ x) (WordSpace.of P (g₀.val * (g₀.val⁻¹ * g.val))) ≤ 4 * R
        rw [this]; exact hd

/-- **Theorem 4.2, first conclusion.** Let the finitely generated group `Γ`, with the word metric of a finite
generating family `P`, act on a tree `T` by automorphisms. Suppose that every orbit of vertices contains a
vertex whose stabilizer, with the restricted word metric of `Γ`, belongs to `C_ODH`. Then `Γ` belongs to
`C_ODH`. For the Bass-Serre tree of a finite graph of groups this is the printed statement. -/
theorem thm_4_2_odh [Finite ι] (P : Group.Generators Γ ι) {T : SimpleGraph V} (hT : T.IsTree)
    [MulAction Γ V] (hadj : ∀ (g : Γ) (u v : V), T.Adj u v → T.Adj (g • u) (g • v))
    (hstab : ∀ v : V, ∃ g : Γ, MemODH (SubgroupSpace P (MulAction.stabilizer Γ (g • v)))) :
    MemODH (WordSpace P) := by
  obtain ⟨F, hF⟩ := hasCuts_of_tree P hT hadj
  refine MemODH.of_hasCuts (uniformODH_of_finite fun u => ?_) hF
  obtain ⟨g, hg⟩ := hstab u
  refine memODH_conj g (fun h hh => ?_) hg
  rw [MulAction.mem_stabilizer_iff] at hh ⊢
  rw [mul_smul, mul_smul, inv_smul_smul, hh]

/-- **Theorem 4.2, first conclusion, for undistorted vertex groups.** It is enough that every orbit of vertices
contains a vertex whose stabilizer is finitely generated, undistorted in `Γ`, and in `C_ODH` for its own word
metric. -/
theorem thm_4_2_odh_undistorted [Finite ι] (P : Group.Generators Γ ι) {T : SimpleGraph V} (hT : T.IsTree)
    [MulAction Γ V] (hadj : ∀ (g : Γ) (u v : V), T.Adj u v → T.Adj (g • u) (g • v))
    (hstab : ∀ v : V, ∃ (g : Γ) (n : ℕ) (Q : Group.Generators (MulAction.stabilizer Γ (g • v)) (Fin n))
      (L A : ℝ), 1 ≤ L ∧ 0 ≤ A ∧
        (∀ h : MulAction.stabilizer Γ (g • v), (Q.wordLength h : ℝ) ≤ L * P.wordLength (h : Γ) + A) ∧
        MemODH (WordSpace Q)) :
    MemODH (WordSpace P) :=
  thm_4_2_odh P hT hadj fun v => by
    obtain ⟨g, _, Q, L, A, hL, hA, hund, hQ⟩ := hstab v
    exact ⟨g, memODH_of_undistorted Q hL hA hund hQ⟩

end BaumConnesCAT0
