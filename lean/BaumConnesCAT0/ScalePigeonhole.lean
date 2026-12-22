-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# A scale with many separated points
-/

@[expose] public section

namespace BaumConnesCAT0

namespace ScalePigeonholeAux

/-- One step: a largest `δ`-separated subset of `E ∩ closedBall z R` is a `δ`-net of `E ∩ closedBall z R`. -/
theorem step {X : Type*} [MetricSpace X] (E : Finset X) (z : X) {R δ : ℝ} (hδ : 0 ≤ δ) (M : ℕ)
    (hM : ∀ G : Finset X, G ⊆ E → (∀ y ∈ G, dist z y ≤ R) →
      (∀ y ∈ G, ∀ y' ∈ G, y ≠ y' → δ < dist y y') → G.card ≤ M) :
    ∃ G : Finset X, G ⊆ E ∧ G.card ≤ M ∧ ∀ y ∈ E, dist z y ≤ R → ∃ g ∈ G, dist y g ≤ δ := by
  classical
  let S : Finset (Finset X) := E.powerset.filter fun G =>
    (∀ y ∈ G, dist z y ≤ R) ∧ ∀ y ∈ G, ∀ y' ∈ G, y ≠ y' → δ < dist y y'
  have hS : S.Nonempty := ⟨∅, by simp [S]⟩
  obtain ⟨G, hGS, hGmax⟩ := Finset.exists_max_image S Finset.card hS
  obtain ⟨hGE, hGR, hGδ⟩ : G ⊆ E ∧ (∀ y ∈ G, dist z y ≤ R) ∧
      ∀ y ∈ G, ∀ y' ∈ G, y ≠ y' → δ < dist y y' := by
    simpa only [S, Finset.mem_filter, Finset.mem_powerset] using hGS
  refine ⟨G, hGE, hM G hGE hGR hGδ, fun y hy hyR => ?_⟩
  by_contra hcon
  push Not at hcon
  have hyG : y ∉ G := fun hyG => by
    have := hcon y hyG
    rw [dist_self] at this
    exact absurd this (not_lt.mpr hδ)
  have hins : insert y G ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.insert_subset hy hGE, ?_, ?_⟩
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hyR
      · exact hGR w hw
    · intro w hw w' hw' hne
      rcases Finset.mem_insert.mp hw with rfl | hwG
      · rcases Finset.mem_insert.mp hw' with rfl | hwG'
        · exact absurd rfl hne
        · exact hcon w' hwG'
      · rcases Finset.mem_insert.mp hw' with rfl | hwG'
        · rw [dist_comm]
          exact hcon w hwG
        · exact hGδ w hwG w' hwG' hne
  have hle := hGmax _ hins
  rw [Finset.card_insert_of_notMem hyG] at hle
  omega

/-- The induction: if every separated set at every scale `k < J` has at most `M` points, then `E` has a
`r₀ / 2 ^ k`-net with at most `M ^ k` points, for all `k ≤ J`. -/
theorem net {X : Type*} [MetricSpace X] (E : Finset X) {z₀ : X} (hz₀ : z₀ ∈ E) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hE : ∀ y ∈ E, dist z₀ y ≤ r₀) (J M : ℕ)
    (hM : ∀ k < J, ∀ z ∈ E, ∀ G : Finset X, G ⊆ E → (∀ y ∈ G, dist z y ≤ r₀ / 2 ^ k) →
      (∀ y ∈ G, ∀ y' ∈ G, y ≠ y' → r₀ / 2 ^ (k + 1) < dist y y') → G.card ≤ M) (k : ℕ) (hk : k ≤ J) :
    ∃ F : Finset X, F ⊆ E ∧ F.card ≤ M ^ k ∧ ∀ y ∈ E, ∃ z ∈ F, dist y z ≤ r₀ / 2 ^ k := by
  classical
  induction k with
  | zero =>
    refine ⟨{z₀}, Finset.singleton_subset_iff.mpr hz₀, by simp, fun y hy =>
      ⟨z₀, Finset.mem_singleton_self z₀, ?_⟩⟩
    rw [dist_comm, pow_zero, div_one]
    exact hE y hy
  | succ k ih =>
    obtain ⟨F, hFE, hFcard, hF⟩ := ih (Nat.le_of_succ_le hk)
    have hstep : ∀ z : X, ∃ G : Finset X, z ∈ E → G ⊆ E ∧ G.card ≤ M ∧
        ∀ y ∈ E, dist z y ≤ r₀ / 2 ^ k → ∃ g ∈ G, dist y g ≤ r₀ / 2 ^ (k + 1) := by
      intro z
      by_cases hz : z ∈ E
      · obtain ⟨G, hG⟩ := step E z (R := r₀ / 2 ^ k) (δ := r₀ / 2 ^ (k + 1)) (by positivity) M
          (hM k hk z hz)
        exact ⟨G, fun _ => hG⟩
      · exact ⟨∅, fun hz' => absurd hz' hz⟩
    choose G hG using hstep
    refine ⟨F.biUnion G, Finset.biUnion_subset.mpr fun z hz => (hG z (hFE hz)).1, ?_, fun y hy => ?_⟩
    · calc (F.biUnion G).card ≤ F.card * M :=
            Finset.card_biUnion_le_card_mul F G M fun z hz => (hG z (hFE hz)).2.1
        _ ≤ M ^ k * M := Nat.mul_le_mul_right M hFcard
        _ = M ^ (k + 1) := (pow_succ M k).symm
    · obtain ⟨z, hz, hyz⟩ := hF y hy
      obtain ⟨g, hg, hyg⟩ := (hG z (hFE hz)).2.2 y hy (by rwa [dist_comm])
      exact ⟨g, Finset.mem_biUnion.mpr ⟨z, hz, hg⟩, hyg⟩

end ScalePigeonholeAux

/-- If a finite set `E` in the ball of radius `r₀` around its point `z₀` is not covered by `M ^ J` balls of radius
`r₀ / 2 ^ J` with centres in `E`, then at some scale `r₀ / 2 ^ k`, `k < J`, a ball around a point of `E` contains `M + 1`
points of `E` at mutual distance more than `r₀ / 2 ^ (k + 1)`. -/
theorem exists_scale {X : Type*} [MetricSpace X] (E : Finset X) {z₀ : X} (hz₀ : z₀ ∈ E) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hE : ∀ y ∈ E, dist z₀ y ≤ r₀) (J M : ℕ)
    (h : ¬ ∃ F : Finset X, F ⊆ E ∧ F.card ≤ M ^ J ∧ ∀ y ∈ E, ∃ z ∈ F, dist y z ≤ r₀ / 2 ^ J) :
    ∃ k < J, ∃ z ∈ E, ∃ G : Finset X, G ⊆ E ∧ G.card = M + 1 ∧ (∀ y ∈ G, dist z y ≤ r₀ / 2 ^ k) ∧
      ∀ y ∈ G, ∀ y' ∈ G, y ≠ y' → r₀ / 2 ^ (k + 1) < dist y y' := by
  by_contra hcon
  refine h (ScalePigeonholeAux.net E hz₀ hr₀ hE J M ?_ J le_rfl)
  intro k hk z hz G hGE hGR hGδ
  by_contra hcard
  obtain ⟨G', hG'G, hG'card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt (not_le.mp hcard))
  exact hcon ⟨k, hk, z, hz, G', hG'G.trans hGE, hG'card, fun y hy => hGR y (hG'G hy),
    fun y hy y' hy' hne => hGδ y (hG'G hy) y' (hG'G hy') hne⟩

end BaumConnesCAT0
