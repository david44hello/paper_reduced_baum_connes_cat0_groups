-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Assembly
public import BaumConnesCAT0.ConeTheorem
public import BaumConnesCAT0.OrbitPieces
public import BaumConnesCAT0.TreeGradedLine

/-!
# Corollary 3.4: relatively hyperbolic `CAT(0)` groups

The strong contraction (P2) of the orbits follows directly from the properties (AP1) and (AP2) of an almost-projection
system. The paper takes it from a theorem of C. Cashen.
-/

@[expose] public section

open Filter

namespace BaumConnesCAT0

universe u v w

section projection
variable {X I : Type*} [MetricSpace X] {A : I → Set X} {C : ℝ} {π : I → X → X}

/-- **Property (P2).** The sets of an almost-projection system are strongly contracting. -/
theorem IsAlmostProjectionSystem.stronglyContracting (h : IsAlmostProjectionSystem A C π) (i : I) {D₁ : ℝ}
    (hD₁ : 3 * C ≤ D₁) [ProperSpace X] (hcl : IsClosed (A i)) : StronglyContracting D₁ (A i) := by
  obtain ⟨hmem, h1, h2, -⟩ := h
  intro z r hdis x hx y hy q q' hq hq'
  have hne : (A i).Nonempty := ⟨q, hq.1⟩
  -- a nearest point is within `C` of the projection
  have hnear : ∀ x q, IsNearest (A i) x q → dist (π i x) q ≤ C := fun x q hq => by
    linarith [h1 i x q hq.1, hq.2 _ (hmem i x)]
  have hr : r < Metric.infDist z (A i) := by
    obtain ⟨p, hp, hd⟩ := hcl.exists_infDist_eq_dist hne z
    rw [hd]
    by_contra hcon
    exact Set.disjoint_left.1 hdis (by rw [Metric.mem_closedBall, dist_comm]; exact not_lt.1 hcon) hp
  have h3 := h2 i z x y (by rw [dist_comm]; exact (Metric.mem_closedBall.1 hx).trans_lt hr)
    (by rw [dist_comm]; exact (Metric.mem_closedBall.1 hy).trans_lt hr)
  linarith [hnear x q hq, hnear y q' hq', dist_triangle4 q (π i x) (π i y) q', dist_comm q (π i x)]

/-- **Property (P1*),** with multiplicity at most one, for a family of pairwise different sets. -/
theorem IsAlmostProjectionSystem.fellowTravelBound (h : IsAlmostProjectionSystem A C π) (hinj : Function.Injective A)
    (hne : ∀ i, (A i).Nonempty) {D₁ : ℝ} (hD₁ : 0 ≤ D₁) (hC : 0 ≤ C) : FellowTravelBound D₁ A := by
  obtain ⟨hmem, h1, -, h3⟩ := h
  intro β C₁ _ _
  obtain ⟨R₁, h16, hD⟩ := exists_le_scaleD (25 * (36 + 54 * D₁ + 6 + 3 * C) + 1)
  refine ⟨1, R₁, one_pos, fun R hR Δ hΔ _ x y hxy => ?_⟩
  have hR16 : 16 ≤ R := h16.trans hR
  have hbig : (25 * (36 + 54 * D₁ + 6 + 3 * C) + 1) * R ≤ Δ := (mul_le_mul_of_nonneg_right (hD R hR) (by linarith)).trans hΔ
  have hsub : {i | Metric.infDist x (A i) ≤ 6 * R + 9 * D₁ ∧ Metric.infDist y (A i) ≤ 6 * R + 9 * D₁}.Subsingleton := by
    rintro i ⟨hxi, hyi⟩ j ⟨hxj, hyj⟩
    by_contra hij
    obtain ⟨a, ha, hxa⟩ := (Metric.infDist_lt_iff (hne j)).1 (hxj.trans_lt (lt_add_one _))
    obtain ⟨b, hb, hyb⟩ := (Metric.infDist_lt_iff (hne j)).1 (hyj.trans_lt (lt_add_one _))
    -- the projection to `A i` moves a point near `A i` only a little
    have hmove : ∀ z c, dist z c < 6 * R + 9 * D₁ + 1 → Metric.infDist z (A i) ≤ 6 * R + 9 * D₁ →
        dist c (π i c) ≤ 2 * (6 * R + 9 * D₁ + 1) + C := by
      intro z c hzc hz
      obtain ⟨p, hp, hzp⟩ := (Metric.infDist_lt_iff (hne i)).1 (hz.trans_lt (lt_add_one _))
      linarith [h1 i c p hp, dist_triangle_left c p z, dist_nonneg (x := π i c) (y := p)]
    have h4 := h3 i j (fun h => hij (hinj h)) a ha b hb
    have h5 := hmove x a hxa hxi
    have h6 := hmove y b hyb hyi
    have h7 := dist_triangle4 x a (π i a) y
    have h8 := dist_triangle4 (π i a) (π i b) b y
    norm_num at hxy
    have h9 : 0 ≤ D₁ * R := by positivity
    have h10 : 0 ≤ C * R := by positivity
    nlinarith [dist_comm (π i b) b, dist_comm b y]
  refine ⟨hsub.finite, ?_⟩
  have h11 : (Set.ncard {i | Metric.infDist x (A i) ≤ 6 * R + 9 * D₁ ∧ Metric.infDist y (A i) ≤ 6 * R + 9 * D₁} : ℝ) ≤ 1 := by
    exact_mod_cast (Set.ncard_le_one hsub.finite).2 fun a ha b hb => hsub ha hb
  exact h11.trans (Real.one_le_exp (lossExp_nonneg zero_le_one (by linarith)))

end projection

/-- **Corollary 3.4, first conclusion.** Let `Γ` act geometrically on the proper `CAT(0)` space `X`, and let `Γ` be hyperbolic
relative to finitely many finitely generated subgroups `H j`, each of which belongs to `C_ODH` with a word metric. Then `X`
belongs to `C_ODH`. -/
theorem cor_3_4_odh (DS : TreeGradedOrbits.{u, v, w}) (Sis : ProjectionSystems.{u, u}) {X : Type u} {Γ : Type v}
    {ι : Type w} [MetricSpace X] [ProperSpace X] [Group Γ] [Finite ι] [MulAction Γ X] (P : Group.Generators Γ ι)
    (hX : IsCAT0 X) (hact : IsGeometricAction Γ X) {k : ℕ} (H : Fin k → Subgroup Γ) (hH : IsHyperbolicRelativeTo P H)
    {κ : Fin k → Type*} [∀ j, Finite (κ j)] (Q : ∀ j, Group.Generators (H j) (κ j))
    (hQ : ∀ j, MemODH (WordSpace (Q j))) : MemODH X := by
  obtain ⟨o⟩ := hact.nonempty
  -- the family of the different orbits
  let I := {S : Set X // ∃ i, S = orbitPiece H o i}
  let A : I → Set X := Subtype.val
  have hne : ∀ i : I, (A i).Nonempty := by
    rintro ⟨_, i, rfl⟩
    exact ⟨i.1 • (1 : Γ) • o, 1, (H i.2).one_mem, rfl⟩
  have hcl : ∀ i : I, IsClosed (A i) := by
    rintro ⟨_, i, rfl⟩
    exact isClosed_orbitPiece hact H o i
  have hDS := DS X Γ ι P hX hact k H hH o
  have hA : IsAsympTreeGraded A := by
    intro D
    constructor
    · convert (hDS D).1 using 1
      ext M
      constructor
      · rintro ⟨i, hi, hM⟩
        choose j hj using fun n => (i n).2
        exact ⟨j, by rw [hi]; congr 1; funext n; exact hj n, hM⟩
      · rintro ⟨i, hi, hM⟩
        exact ⟨fun n => ⟨_, i n, rfl⟩, hi, hM⟩
    · intro i i' hii'
      choose j hj using fun n => (i n).2
      choose j' hj' using fun n => (i' n).2
      have h1 : (fun n => A (i n)) = fun n => orbitPiece H o (j n) := funext hj
      have h2 : (fun n => A (i' n)) = fun n => orbitPiece H o (j' n) := funext hj'
      rw [h1, h2]
      exact (hDS D).2 j j' (hii'.mono fun n hn => by rwa [← hj n, ← hj' n])
  obtain ⟨C, π, hC, hπ⟩ := Sis X I A hX hne hA
  have hD₁ : 0 < 3 * C + 1 := by linarith
  have hcon : ∀ i, StronglyContracting (3 * C + 1) (A i) := fun i => hπ.stronglyContracting i (by linarith) (hcl i)
  have hODH := uniformODH_orbitPiece hX hact H Q hQ o hD₁ fun i => hcon ⟨_, i, rfl⟩
  have hc : IsCocompactSpace X := by
    obtain ⟨K, hK, hcov⟩ := hact.cocompact
    refine ⟨K, hK, fun x => ?_⟩
    obtain ⟨g, k, hk, rfl⟩ := hcov x
    refine ⟨⟨MulAction.toPerm g⁻¹, Isometry.of_dist_eq fun a b => hact.isometric _ a b⟩, ?_⟩
    change g⁻¹ • g • k ∈ K
    rwa [inv_smul_smul]
  refine thm_3_3_2 hX hc A hne hcl hD₁ (hπ.fellowTravelBound Subtype.val_injective hne hD₁.le hC) hcon
    (coneLocalization_of_treeGraded hX hA) (hODH.of_isometry fun i => ?_)
  obtain ⟨S, i, rfl⟩ := i
  exact ⟨i, id, isometry_id⟩

/-- **Corollary 3.4.** The group has zero decay rate. -/
theorem cor_3_4_decay (DS : TreeGradedOrbits.{u, v, w}) (Sis : ProjectionSystems.{u, u}) {X : Type u} {Γ : Type v}
    {ι : Type w} [MetricSpace X] [ProperSpace X] [Group Γ] [Finite ι] [MulAction Γ X] (P : Group.Generators Γ ι)
    (hX : IsCAT0 X) (hact : IsGeometricAction Γ X) {k : ℕ} (H : Fin k → Subgroup Γ) (hH : IsHyperbolicRelativeTo P H)
    {κ : Fin k → Type*} [∀ j, Finite (κ j)] (Q : ∀ j, Group.Generators (H j) (κ j))
    (hQ : ∀ j, MemODH (WordSpace (Q j))) (hPS : HasPolynomialPartitions X) : ZeroDecay P :=
  thm_2_5_decay P hX hact (cor_3_4_odh DS Sis P hX hact H hH Q hQ) hPS

/-- **Corollary 3.4, reduced Baum-Connes conjecture.** -/
theorem cor_3_4_baumConnes (DS : TreeGradedOrbits.{u, v, w}) (Sis : ProjectionSystems.{u, u}) {X : Type u} {Γ : Type v}
    {ι : Type w} [MetricSpace X] [ProperSpace X] [Group Γ] [Countable Γ] [Finite ι] [MulAction Γ X]
    (P : Group.Generators Γ ι) (hX : IsCAT0 X) (hact : IsGeometricAction Γ X) {k : ℕ} (H : Fin k → Subgroup Γ)
    (hH : IsHyperbolicRelativeTo P H) {κ : Fin k → Type*} [∀ j, Finite (κ j)] (Q : ∀ j, Group.Generators (H j) (κ j))
    (hQ : ∀ j, MemODH (WordSpace (Q j))) (hPS : HasPolynomialPartitions X) (hMTY : DecayCriterion.{v, v, v, u, w}) :
    ReducedBaumConnes Γ :=
  thm_2_5_baumConnes P hX hact (cor_3_4_odh DS Sis P hX hact H hH Q hQ) hPS hMTY

end BaumConnesCAT0
