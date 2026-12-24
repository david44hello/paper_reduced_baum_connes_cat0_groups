-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.DirectionTree

/-!
# Cuts through a geometric median
-/

@[expose] public section

open Filter Topology

namespace BaumConnesCAT0

universe u

variable {X : Type u} [MetricSpace X]

/-- Labels for the points outside of the tree at `v`. They are locally constant, and for finitely many points with the same
label some small move of `v` by at most `t` brings `v` closer to all of them by at least `2/3 t`. -/
def HasExitLabels (A : X → X → Prop) (v : X) : Prop :=
  ∃ (ι : Type u) (lab : X → ι),
    (∀ x ∉ dirTree A v, ∀ᶠ y in 𝓝 x, y ∉ dirTree A v ∧ lab y = lab x) ∧
    ∀ (i : ι) (S : Finset X), (∀ y ∈ S, y ∉ dirTree A v ∧ lab y = i) →
      ∃ (v' : X) (t : ℝ), 0 < t ∧ dist v v' ≤ t ∧ ∀ y ∈ S, dist v' y ≤ dist v y - 2 / 3 * t

namespace MedianCutAux

/-- A sum of distances to a finite nonempty set has a minimum on a proper space. -/
lemma exists_median [ProperSpace X] (C : Finset X) (hC : C.Nonempty) :
    ∃ v : X, ∀ x : X, ∑ y ∈ C, dist v y ≤ ∑ y ∈ C, dist x y := by
  obtain ⟨y₀, hy₀⟩ := hC
  have hcont : Continuous fun x : X => ∑ y ∈ C, dist x y :=
    continuous_finsetSum C fun y _ => continuous_id.dist continuous_const
  have hnonneg : 0 ≤ ∑ y ∈ C, dist y₀ y := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hmem : y₀ ∈ Metric.closedBall y₀ (∑ y ∈ C, dist y₀ y) := Metric.mem_closedBall_self hnonneg
  obtain ⟨v, _, hv⟩ := (isCompact_closedBall y₀ (∑ y ∈ C, dist y₀ y)).exists_isMinOn ⟨y₀, hmem⟩
    hcont.continuousOn
  refine ⟨v, fun x => ?_⟩
  by_cases hx : x ∈ Metric.closedBall y₀ (∑ y ∈ C, dist y₀ y)
  · exact hv hx
  · have hfar : ∑ y ∈ C, dist y₀ y < dist x y₀ := by
      simpa [Metric.mem_closedBall] using hx
    have hsingle : dist x y₀ ≤ ∑ y ∈ C, dist x y :=
      Finset.single_le_sum (f := fun y => dist x y) (fun _ _ => dist_nonneg) hy₀
    have hmin : ∑ y ∈ C, dist v y ≤ ∑ y ∈ C, dist y₀ y := hv hmem
    linarith

/-- Locally constant labels outside of `T` agree at the ends of a geodesic that avoids `T`. -/
lemma label_eq (hX : IsCAT0 X) {T : Set X} {ι : Type*} {lab : X → ι}
    (hloc : ∀ x ∉ T, ∀ᶠ y in 𝓝 x, y ∉ T ∧ lab y = lab x) {R : ℝ} {x y : X}
    (hx : ∀ z ∈ T, ¬ dist x z ≤ R) (hxy : dist x y ≤ R) : lab x = lab y := by
  obtain ⟨geo, hzero, hone, hdist⟩ := hX.geodesic x y
  have hiso : Isometry fun s : Set.Icc (0 : ℝ) (dist x y) => geo s :=
    Isometry.of_dist_eq fun s t => by
      rw [hdist s s.2 t t.2, Subtype.dist_eq, Real.dist_eq]
  have hmem0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (dist x y) := ⟨le_rfl, dist_nonneg⟩
  have hmem1 : dist x y ∈ Set.Icc (0 : ℝ) (dist x y) := ⟨dist_nonneg, le_rfl⟩
  have havoid : ∀ s : Set.Icc (0 : ℝ) (dist x y), geo s ∉ T := by
    intro s hs
    refine hx _ hs ?_
    have hds := hdist 0 hmem0 s s.2
    rw [hzero, zero_sub, abs_neg, abs_of_nonneg s.2.1] at hds
    rw [hds]
    exact s.2.2.trans hxy
  have hlc : IsLocallyConstant fun s : Set.Icc (0 : ℝ) (dist x y) => lab (geo s) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s
    exact (hiso.continuous.continuousAt.eventually (hloc _ (havoid s))).mono fun _ ht => ht.2
  have : PreconnectedSpace (Set.Icc (0 : ℝ) (dist x y)) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hends := hlc.apply_eq_of_preconnectedSpace ⟨0, hmem0⟩ ⟨dist x y, hmem1⟩
  simpa [hzero, hone] using hends

/-- If a move by at most `t` from a median brings it closer to all points of `S` by `2/3 t`, then `S` is small. -/
lemma card_le_of_median {C S : Finset X} (hSC : S ⊆ C) {v v' : X} {t : ℝ} (ht : 0 < t)
    (hmin : ∑ y ∈ C, dist v y ≤ ∑ y ∈ C, dist v' y) (hvv' : dist v v' ≤ t)
    (hS : ∀ y ∈ S, dist v' y ≤ dist v y - 2 / 3 * t) : 5 * S.card ≤ 3 * C.card := by
  classical
  have hsplit := Finset.sum_sdiff (f := fun y => dist v' y - dist v y) hSC
  have hnear : ∑ y ∈ S, (dist v' y - dist v y) ≤ S.card * (-(2 / 3 * t)) := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun y hy => by linarith [hS y hy]
  have hfar : ∑ y ∈ C \ S, (dist v' y - dist v y) ≤ (C \ S).card * t := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun y _ => ?_
    have htri := dist_triangle v' v y
    rw [dist_comm v' v] at htri
    linarith
  have hcard : ((C \ S).card : ℝ) + S.card = C.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hSC
  have htotal : 0 ≤ ∑ y ∈ C, (dist v' y - dist v y) := by
    rw [Finset.sum_sub_distrib]
    linarith
  have hprod : 0 ≤ t * (3 * (C.card : ℝ) - 5 * S.card) := by
    rw [← hcard]
    linarith
  have hreal : (5 * S.card : ℝ) ≤ 3 * C.card := by
    linarith [nonneg_of_mul_nonneg_right hprod ht]
  exact_mod_cast hreal

end MedianCutAux

/-- **The cut through a geometric median.** -/
theorem hasThinCuts_of_exitLabels [ProperSpace X] (hX : IsCAT0 X) {A : X → X → Prop} {κ : ℝ} {K : ℕ}
    (hcov : ∀ R : ℝ, 0 < R → ∀ v : X, ∃ (J : Type u) (U : J → Set X),
      (∀ x, (∃ z ∈ dirTree A v, dist x z ≤ R) → ∃ j, x ∈ U j) ∧ (∀ j, ∀ x ∈ U j, ∀ y ∈ U j, dist x y ≤ κ * R) ∧
      ∀ (x : X) (t : Finset J), (∀ j ∈ t, ∃ y ∈ U j, dist x y ≤ R) → t.card ≤ K)
    (hlab : ∀ v, HasExitLabels A v) : HasThinCuts X κ 1 K := by
  classical
  intro R hR C hC
  have hRpos : 0 < R := by linarith
  obtain ⟨v, hv⟩ := MedianCutAux.exists_median C hC
  obtain ⟨J, U, hcover, hdiam, hmult⟩ := hcov R hRpos v
  obtain ⟨ι, lab, hloc, hmove⟩ := hlab v
  refine ⟨C.filter fun x => ∃ z ∈ dirTree A v, dist x z ≤ R, Finset.filter_subset _ _,
    ⟨J, U, fun x hx => hcover x (Finset.mem_filter.mp hx).2, hdiam, hmult⟩, ι, lab, ?_, ?_⟩
  · intro x hxC hxL y _ _ hxy
    exact MedianCutAux.label_eq hX hloc
      (fun z hz hxz => hxL (Finset.mem_filter.mpr ⟨hxC, z, hz, hxz⟩)) hxy
  · intro i S hSC hS
    obtain ⟨v', t, ht, hvv', hcloser⟩ := hmove i S fun y hy =>
      ⟨fun hyT => (hS y hy).1 (Finset.mem_filter.mpr ⟨hSC hy, y, hyT, by simpa using hRpos.le⟩),
        (hS y hy).2⟩
    exact MedianCutAux.card_le_of_median hSC ht (hv v') hvv' hcloser

end BaumConnesCAT0
