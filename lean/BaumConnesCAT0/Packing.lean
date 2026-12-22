-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Hadamard

/-!
# Exponential packing in cocompact spaces
-/

@[expose] public section

namespace BaumConnesCAT0

/-- In a proper cocompact space the closed balls of radius `2` are covered by a bounded number of balls of radius
`1 / 3`. -/
theorem pack_uniform_cover {X : Type*} [MetricSpace X] [ProperSpace X] (hc : IsCocompactSpace X) :
    ∃ N : ℕ, ∀ x : X, ∃ s : Finset X, s.card ≤ N ∧ ∀ y : X, dist x y ≤ 2 → ∃ z ∈ s, dist z y ≤ 1 / 3 := by
  classical
  obtain ⟨K, hK, hKg⟩ := hc
  obtain ⟨t, -, htf, ht⟩ := (hK.cthickening (r := 2)).finite_cover_balls (e := 1 / 3) (by norm_num)
  refine ⟨htf.toFinset.card, fun x => ?_⟩
  obtain ⟨g, hg⟩ := hKg x
  refine ⟨htf.toFinset.image g.symm, Finset.card_image_le, fun y hy => ?_⟩
  have hmem : g y ∈ Metric.cthickening 2 K := by
    apply Metric.closedBall_subset_cthickening hg 2
    rw [Metric.mem_closedBall, dist_comm, g.isometry.dist_eq]
    exact hy
  obtain ⟨z, hz, hzy⟩ := Set.mem_iUnion₂.1 (ht hmem)
  refine ⟨g.symm z, Finset.mem_image_of_mem _ (htf.mem_toFinset.2 hz), ?_⟩
  rw [Metric.mem_ball, dist_comm] at hzy
  rw [← g.isometry.dist_eq, g.apply_symm_apply]
  exact hzy.le

/-- On a geodesic of length at most `a + 1` there is a point at distance at most `a` from the start and at most `1` from
the end. -/
theorem pack_midpoint {X : Type*} [MetricSpace X] (hX : IsCAT0 X) (x y : X) (a : ℝ) (ha : 0 ≤ a)
    (h : dist x y ≤ a + 1) : ∃ p : X, dist x p ≤ a ∧ dist p y ≤ 1 := by
  rcases le_total (dist x y) a with h1 | h1
  · exact ⟨y, h1, by simp⟩
  · obtain ⟨c, h0, h2, hd⟩ := hX.geodesic x y
    have hm : a ∈ Set.Icc 0 (dist x y) := ⟨ha, h1⟩
    refine ⟨c a, ?_, ?_⟩
    · have h3 := hd 0 ⟨le_rfl, dist_nonneg⟩ a hm
      rw [h0, zero_sub, abs_neg, abs_of_nonneg ha] at h3
      exact h3.le
    · have h3 := hd a hm (dist x y) ⟨dist_nonneg, le_rfl⟩
      rw [h2, abs_sub_comm, abs_of_nonneg (by linarith)] at h3
      linarith

/-- The closed balls of radius `n + 1` are covered by `N ^ (n + 1)` balls of radius `1 / 3`. -/
theorem pack_cover_pow {X : Type*} [MetricSpace X] (hX : IsCAT0 X) (N : ℕ)
    (hN : ∀ x : X, ∃ s : Finset X, s.card ≤ N ∧ ∀ y : X, dist x y ≤ 2 → ∃ z ∈ s, dist z y ≤ 1 / 3) (x : X) (n : ℕ) :
    ∃ s : Finset X, s.card ≤ N ^ (n + 1) ∧ ∀ y : X, dist x y ≤ n + 1 → ∃ z ∈ s, dist z y ≤ 1 / 3 := by
  classical
  induction n with
  | zero =>
    obtain ⟨s, hs, hc⟩ := hN x
    refine ⟨s, by simpa using hs, fun y hy => hc y ?_⟩
    norm_num at hy
    linarith
  | succ n ih =>
    obtain ⟨s, hs, hc⟩ := ih
    choose T hT hTc using hN
    refine ⟨s.biUnion T, ?_, fun y hy => ?_⟩
    · calc (s.biUnion T).card ≤ s.card * N := Finset.card_biUnion_le_card_mul _ _ _ fun z _ => hT z
        _ ≤ N ^ (n + 1) * N := Nat.mul_le_mul_right _ hs
        _ = N ^ (n + 1 + 1) := (pow_succ _ _).symm
    · push_cast at hy
      obtain ⟨p, hp, hpy⟩ := pack_midpoint hX x y (n + 1) (by positivity) hy
      obtain ⟨z, hz, hzp⟩ := hc p hp
      have hzy : dist z y ≤ 2 := by linarith [dist_triangle z p y]
      obtain ⟨w, hw, hwy⟩ := hTc z y hzy
      exact ⟨w, Finset.mem_biUnion.2 ⟨z, hz, hw⟩, hwy⟩

/-- A set of points at mutual distance at least `1` has at most as many points as any cover by balls of radius `1 / 3`. -/
theorem pack_card_le {X : Type*} [MetricSpace X] (F s : Finset X)
    (hF : ∀ y ∈ F, ∀ z ∈ F, y ≠ z → 1 ≤ dist y z) (hs : ∀ y ∈ F, ∃ z ∈ s, dist z y ≤ 1 / 3) : F.card ≤ s.card := by
  classical
  choose! f hf hfd using hs
  refine Finset.card_le_card_of_injOn f hf fun y hy z hz hyz => ?_
  by_contra hne
  have h1 := hF y hy z hz hne
  have h2 := hfd y hy
  have h3 := hfd z hz
  rw [← hyz] at h3
  linarith [dist_triangle_left y z (f y)]

/-- In a proper cocompact `CAT(0)` space a set of points at mutual distance at least `1` in a ball of radius `r` has at
most `exp (C (r + 1))` elements. -/
theorem exists_packing {X : Type*} [MetricSpace X] [ProperSpace X] (hX : IsCAT0 X) (hc : IsCocompactSpace X) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : X) (r : ℝ), 0 ≤ r → ∀ F : Finset X, (∀ y ∈ F, dist x y ≤ r) →
      (∀ y ∈ F, ∀ z ∈ F, y ≠ z → 1 ≤ dist y z) → (F.card : ℝ) ≤ Real.exp (C * (r + 1)) := by
  obtain ⟨N, hN⟩ := pack_uniform_cover hc
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hlog : 0 < Real.log (N + 2) := Real.log_pos (by linarith)
  refine ⟨2 * Real.log (N + 2), by positivity, fun x r hr F hFr hF => ?_⟩
  obtain ⟨s, hs, hsc⟩ := pack_cover_pow hX N hN x ⌈r⌉₊
  have hcard : F.card ≤ N ^ (⌈r⌉₊ + 1) :=
    (pack_card_le F s hF fun y hy => hsc y (by linarith [hFr y hy, Nat.le_ceil r])).trans hs
  have hceil : (⌈r⌉₊ : ℝ) < r + 1 := Nat.ceil_lt_add_one hr
  calc (F.card : ℝ) ≤ (N : ℝ) ^ (⌈r⌉₊ + 1) := by exact_mod_cast hcard
    _ ≤ ((N : ℝ) + 2) ^ (⌈r⌉₊ + 1) := pow_le_pow_left₀ hN0 (by linarith) _
    _ = Real.exp (((⌈r⌉₊ + 1 : ℕ) : ℝ) * Real.log (N + 2)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    _ ≤ Real.exp (2 * Real.log (N + 2) * (r + 1)) := by
      apply Real.exp_le_exp.2
      push_cast
      nlinarith

end BaumConnesCAT0
