-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Cones

/-!
# Lemma 3.2: strongly contracting sets
-/

@[expose] public section

namespace BaumConnesCAT0

variable {X : Type*} [MetricSpace X] [ProperSpace X]

namespace ContractingAux

omit [ProperSpace X] in
/-- The distance to a nearest point is the distance to the set. -/
theorem dist_nearest {P : Set X} {x q : X} (h : IsNearest P x q) : dist x q = Metric.infDist x P :=
  le_antisymm ((Metric.le_infDist ⟨q, h.1⟩).2 fun p hp => h.2 p hp) (Metric.infDist_le_dist_of_mem h.1)

/-- Nearest points exist. -/
theorem exists_nearest {P : Set X} (hne : P.Nonempty) (hcl : IsClosed P) (x : X) : ∃ q, IsNearest P x q := by
  obtain ⟨q, hq, h⟩ := hcl.exists_infDist_eq_dist hne x
  exact ⟨q, hq, fun p hp => h ▸ Metric.infDist_le_dist_of_mem hp⟩

omit [ProperSpace X] in
/-- The contraction property for a ball whose radius is less than the distance of its centre to `P`. -/
theorem ball {P : Set X} {D : ℝ} (hP : StronglyContracting D P) {z x y q q' : X} {r : ℝ}
    (hr : r < Metric.infDist z P) (hx : dist x z ≤ r) (hy : dist y z ≤ r) (hq : IsNearest P x q)
    (hq' : IsNearest P y q') : dist q q' ≤ D := by
  refine hP z r (Set.disjoint_left.2 fun p hp hpP => ?_) x hx y hy q q' hq hq'
  have h1 : Metric.infDist z P ≤ dist z p := Metric.infDist_le_dist_of_mem hpP
  have h2 : dist p z ≤ r := hp
  rw [dist_comm] at h2
  linarith

omit [ProperSpace X] in
/-- The distance to `P` is 1-Lipschitz along a geodesic. -/
theorem infDist_geod {P : Set X} {c : ℝ → X} {l : ℝ}
    (hc : ∀ s ∈ Set.Icc 0 l, ∀ t ∈ Set.Icc 0 l, dist (c s) (c t) = |s - t|) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ l) : Metric.infDist (c s) P ≤ Metric.infDist (c t) P + (t - s) ∧
      Metric.infDist (c t) P ≤ Metric.infDist (c s) P + (t - s) := by
  have h : dist (c s) (c t) = t - s := by
    rw [hc s ⟨hs, hst.trans ht⟩ t ⟨hs.trans hst, ht⟩, abs_sub_comm, abs_of_nonneg (by linarith)]
  constructor
  · rw [← h]; exact Metric.infDist_le_infDist_add_dist
  · rw [← h, dist_comm]; exact Metric.infDist_le_infDist_add_dist

/-- Division of a far segment into parts of length at most `4 D`. -/
theorem chain {P : Set X} (hne : P.Nonempty) (hcl : IsClosed P) {D : ℝ} (hD : 0 < D)
    (hP : StronglyContracting D P) {c : ℝ → X} {l : ℝ}
    (hc : ∀ s ∈ Set.Icc 0 l, ∀ t ∈ Set.Icc 0 l, dist (c s) (c t) = |s - t|) (n : ℕ) :
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ l → (∀ u ∈ Set.Icc s t, 2 * D < Metric.infDist (c u) P) →
      t - s ≤ (n + 1) * (4 * D) → ∀ p q, IsNearest P (c s) p → IsNearest P (c t) q → dist p q ≤ (n + 1) * D := by
  have short : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ l → (∀ u ∈ Set.Icc s t, 2 * D < Metric.infDist (c u) P) →
      t - s ≤ 4 * D → ∀ p q, IsNearest P (c s) p → IsNearest P (c t) q → dist p q ≤ D := by
    intro s t hs hst ht hfar hlen p q hp hq
    have hm : (s + t) / 2 ∈ Set.Icc 0 l := ⟨by linarith, by linarith⟩
    refine ball hP (hfar ((s + t) / 2) ⟨by linarith, by linarith⟩) ?_ ?_ hp hq
    · rw [hc s ⟨hs, by linarith⟩ _ hm, abs_le]; constructor <;> linarith
    · rw [hc t ⟨by linarith, ht⟩ _ hm, abs_le]; constructor <;> linarith
  induction n with
  | zero =>
    intro s t hs hst ht hfar hlen p q hp hq
    have := short s t hs hst ht hfar (by simpa using hlen) p q hp hq
    simpa using this
  | succ n ih =>
    intro s t hs hst ht hfar hlen p q hp hq
    push_cast at hlen ⊢
    by_cases h : t - s ≤ 4 * D
    · have h1 := short s t hs hst ht hfar h p q hp hq
      have h2 : 0 ≤ (n : ℝ) * D := by positivity
      linarith
    · push Not at h
      obtain ⟨m, hm⟩ := exists_nearest hne hcl (c (s + 4 * D))
      have h1 := short s (s + 4 * D) hs (by linarith) (by linarith)
        (fun u hu => hfar u ⟨hu.1, by linarith [hu.2]⟩) (by linarith) p m hp hm
      have h2 := ih (s + 4 * D) t (by linarith) (by linarith) ht
        (fun u hu => hfar u ⟨by linarith [hu.1], hu.2⟩) (by linarith) m q hm hq
      have h3 := dist_triangle p m q
      linarith

/-- **Claim A.** The ends of a segment that stays farther than `2 D` from `P` have nearest points at distance at most
`6 D`. -/
theorem far {P : Set X} (hne : P.Nonempty) (hcl : IsClosed P) {D : ℝ} (hD : 0 < D)
    (hP : StronglyContracting D P) {c : ℝ → X} {l : ℝ}
    (hc : ∀ s ∈ Set.Icc 0 l, ∀ t ∈ Set.Icc 0 l, dist (c s) (c t) = |s - t|) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ l) (hfar : ∀ u ∈ Set.Icc s t, 2 * D < Metric.infDist (c u) P) {p q : X} (hp : IsNearest P (c s) p)
    (hq : IsNearest P (c t) q) : dist p q ≤ 6 * D := by
  by_contra hcon
  push Not at hcon
  have hsl : s ∈ Set.Icc 0 l := ⟨hs, hst.trans ht⟩
  have htl : t ∈ Set.Icc 0 l := ⟨hs.trans hst, ht⟩
  have hα := hfar s ⟨le_rfl, hst⟩
  have hβ := hfar t ⟨hst, le_rfl⟩
  have hst' : dist (c s) (c t) = t - s := by rw [hc s hsl t htl, abs_sub_comm, abs_of_nonneg (by linarith)]
  have hpα := dist_nearest hp
  have hqβ := dist_nearest hq
  set α := Metric.infDist (c s) P with hαd
  set β := Metric.infDist (c t) P with hβd
  have h1 : α ≤ t - s := by
    by_contra h
    push Not at h
    have := ball hP (z := c s) (r := t - s) h (by rw [dist_self]; linarith) (by rw [dist_comm, hst']) hp hq
    linarith
  have h2 : β ≤ t - s := by
    by_contra h
    push Not at h
    have := ball hP (z := c t) (r := t - s) h (by rw [hst']) (by rw [dist_self]; linarith) hp hq
    linarith
  obtain ⟨p', hp'⟩ := exists_nearest hne hcl (c (s + α - D / 2))
  obtain ⟨q', hq'⟩ := exists_nearest hne hcl (c (t - β + D / 2))
  have hul : s + α - D / 2 ∈ Set.Icc 0 l := ⟨by linarith, by linarith⟩
  have hvl : t - β + D / 2 ∈ Set.Icc 0 l := ⟨by linarith, by linarith⟩
  have h3 : dist p p' ≤ D := by
    refine ball hP (z := c s) (r := α - D / 2) (by linarith) (by rw [dist_self]; linarith) ?_ hp hp'
    rw [hc _ hul s hsl, abs_le]; constructor <;> linarith
  have h4 : dist q' q ≤ D := by
    refine ball hP (z := c t) (r := β - D / 2) (by linarith) ?_ (by rw [dist_self]; linarith) hq' hq
    rw [hc _ hvl t htl, abs_le]; constructor <;> linarith
  by_cases h5 : s + α - D / 2 ≤ t - β + D / 2
  · have h6 : t - s ≤ α + dist p q + β := by
      have e1 := dist_triangle4 (c s) p q (c t)
      rw [hst', hpα, dist_comm q, hqβ] at e1
      exact e1
    set m := (t - β + D / 2) - (s + α - D / 2) with hm
    have hm0 : 0 ≤ m / (4 * D) := div_nonneg (by linarith) (by linarith)
    have h7 := Nat.floor_le hm0
    have h8 := (Nat.lt_floor_add_one (m / (4 * D))).le
    rw [div_le_iff₀ (by linarith)] at h8
    rw [le_div_iff₀ (by linarith)] at h7
    have h9 := chain hne hcl hD hP hc ⌊m / (4 * D)⌋₊ _ _ hul.1 h5 hvl.2
      (fun u hu => hfar u ⟨by linarith [hu.1], by linarith [hu.2]⟩) h8 p' q' hp' hq'
    have h10 := dist_triangle4 p p' q' q
    linarith
  · push Not at h5
    have h6 : dist p q' ≤ D := by
      refine ball hP (z := c s) (r := α - D / 2) (by linarith) (by rw [dist_self]; linarith) ?_ hp hq'
      rw [hc _ hvl s hsl, abs_le]; constructor <;> linarith
    have h7 := dist_triangle p q' q
    linarith

omit [ProperSpace X] in
/-- A point of the segment is the point of the geodesic at the same distance from the first end. -/
theorem seg_unique (hX : IsCAT0 X) {a b : X} {c : ℝ → X} (h0 : c 0 = a) (h1 : c (dist a b) = b)
    (hc : ∀ s ∈ Set.Icc 0 (dist a b), ∀ t ∈ Set.Icc 0 (dist a b), dist (c s) (c t) = |s - t|) {q : X}
    (hq : q ∈ seg a b) : dist a q ∈ Set.Icc 0 (dist a b) ∧ c (dist a q) = q := by
  have hq' : dist a q + dist q b = dist a b := hq
  have ht : dist a q ∈ Set.Icc 0 (dist a b) := ⟨dist_nonneg, by linarith [dist_nonneg (x := q) (y := b)]⟩
  refine ⟨ht, ?_⟩
  have hl : (0 : ℝ) ≤ dist a b := dist_nonneg
  have e1 : dist (c (dist a q)) a = dist a q := by
    have := hc _ ht 0 ⟨le_rfl, hl⟩
    rwa [h0, sub_zero, abs_of_nonneg dist_nonneg] at this
  have e2 : dist (c (dist a q)) b = dist q b := by
    have := hc _ ht (dist a b) ⟨hl, le_rfl⟩
    rw [h1, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])] at this
    linarith
  rcases hl.eq_or_lt with h | h
  · have h2 : dist a q = 0 := by linarith [dist_nonneg (x := a) (y := q), ht.2]
    rw [h2, h0]
    exact dist_eq_zero.1 h2
  · have h3 := hX.comparison (c (dist a q)) a b q hq
    rw [e1, e2, ← hq'] at h3
    rw [← hq'] at h
    have h4 : (dist a q + dist q b) * dist (c (dist a q)) q ^ 2 ≤ 0 := by nlinarith
    have h5 : dist (c (dist a q)) q ^ 2 ≤ 0 := by
      by_contra h6
      push Not at h6
      linarith [mul_pos h h6]
    exact dist_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h5 (sq_nonneg _)))

omit [ProperSpace X] in
/-- The parameters of a geodesic at which the distance to `P` is at most `K` form a compact set. -/
theorem compact_near {P : Set X} {c : ℝ → X} {l : ℝ}
    (hc : ∀ s ∈ Set.Icc 0 l, ∀ t ∈ Set.Icc 0 l, dist (c s) (c t) = |s - t|) (K : ℝ) {s t : ℝ} (hs : 0 ≤ s)
    (ht : t ≤ l) : IsCompact {u | u ∈ Set.Icc s t ∧ Metric.infDist (c u) P ≤ K} := by
  have hcont : ContinuousOn c (Set.Icc s t) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun x hx y hy => ?_).continuousOn
    rw [hc x ⟨hs.trans hx.1, hx.2.trans ht⟩ y ⟨hs.trans hy.1, hy.2.trans ht⟩, Real.dist_eq]
    simp
  have h2 : ContinuousOn (fun u => Metric.infDist (c u) P) (Set.Icc s t) :=
    (Metric.continuous_infDist_pt P).comp_continuousOn hcont
  exact isCompact_Icc.of_isClosed_subset (h2.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
    fun u hu => hu.1

omit [ProperSpace X] in
/-- The limit argument in Lemma (1). -/
theorem limit {P : Set X} {D : ℝ} {x a' : X} (hx : Metric.infDist x P ≤ 2 * D)
    (h : ∀ ε : ℝ, 0 < ε → ∃ y q, dist x y ≤ ε ∧ IsNearest P y q ∧ dist a' q ≤ 6 * D) : dist x a' ≤ 8 * D := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨y, q, h1, h2, h3⟩ := h (ε / 2) (by linarith)
  have h4 := dist_triangle4 x y q a'
  have h5 : Metric.infDist y P ≤ Metric.infDist x P + dist y x := Metric.infDist_le_infDist_add_dist
  rw [dist_nearest h2, dist_comm q] at h4
  rw [dist_comm] at h5
  linarith

end ContractingAux

open ContractingAux

/-- **Lemma 3.2 (1).** If the nearest points `a', b'` of `a, b` are more than `6 D₁` apart, then the segment from `a` to `b`
meets the closed `2 D₁`-neighbourhood of `P`, and its first and last points there are within `8 D₁` of `a'` and `b'`. -/
theorem lem_3_2_1 (hX : IsCAT0 X) {P : Set X} (hne : P.Nonempty) (hcl : IsClosed P) {D₁ : ℝ} (hD : 0 < D₁)
    (hP : StronglyContracting D₁ P) {a b a' b' : X} (ha : IsNearest P a a') (hb : IsNearest P b b')
    (hab : 6 * D₁ < dist a' b') :
    ∃ qa ∈ seg a b, ∃ qb ∈ seg a b, Metric.infDist qa P ≤ 2 * D₁ ∧ Metric.infDist qb P ≤ 2 * D₁ ∧
      (∀ q ∈ seg a b, Metric.infDist q P ≤ 2 * D₁ → dist a qa ≤ dist a q ∧ dist a q ≤ dist a qb) ∧
      dist qa a' ≤ 8 * D₁ ∧ dist qb b' ≤ 8 * D₁ := by
  obtain ⟨c, h0, h1, hc⟩ := hX.geodesic a b
  have hl : (0 : ℝ) ≤ dist a b := dist_nonneg
  have ha0 : IsNearest P (c 0) a' := by rwa [h0]
  have hb0 : IsNearest P (c (dist a b)) b' := by rwa [h1]
  have hda : ∀ t ∈ Set.Icc 0 (dist a b), dist a (c t) = t := fun t ht => by
    have := hc 0 ⟨le_rfl, hl⟩ t ht
    rwa [h0, zero_sub, abs_neg, abs_of_nonneg ht.1] at this
  have hdb : ∀ t ∈ Set.Icc 0 (dist a b), dist (c t) b = dist a b - t := fun t ht => by
    have := hc t ht (dist a b) ⟨hl, le_rfl⟩
    rwa [h1, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])] at this
  have hseg : ∀ t ∈ Set.Icc 0 (dist a b), c t ∈ seg a b := fun t ht => by
    change dist a (c t) + dist (c t) b = dist a b
    rw [hda t ht, hdb t ht]; ring
  have hcomp := compact_near (P := P) hc (2 * D₁) le_rfl le_rfl
  have hnon : {u | u ∈ Set.Icc 0 (dist a b) ∧ Metric.infDist (c u) P ≤ 2 * D₁}.Nonempty := by
    by_contra h
    have := far hne hcl hD hP hc le_rfl hl le_rfl (fun u hu => by
      by_contra h2
      exact h ⟨u, hu, not_lt.1 h2⟩) ha0 hb0
    linarith
  obtain ⟨s, ⟨hs, hs2⟩, hsl⟩ := hcomp.exists_isLeast hnon
  obtain ⟨t, ⟨ht, ht2⟩, htg⟩ := hcomp.exists_isGreatest hnon
  refine ⟨c s, hseg s hs, c t, hseg t ht, hs2, ht2, fun q hq hqP => ?_, limit hs2 fun ε hε => ?_,
    limit ht2 fun ε hε => ?_⟩
  · obtain ⟨e1, e2⟩ := seg_unique hX h0 h1 hc hq
    rw [hda s hs, hda t ht]
    rw [← e2] at hqP
    exact ⟨hsl ⟨e1, hqP⟩, htg ⟨e1, hqP⟩⟩
  · rcases hs.1.eq_or_lt with h | h
    · exact ⟨c 0, a', by rw [← h, dist_self]; exact hε.le, ha0, by rw [dist_self]; linarith⟩
    · have hr0 : 0 ≤ max 0 (s - ε) := le_max_left _ _
      have hr1 : s - ε ≤ max 0 (s - ε) := le_max_right _ _
      have hr2 : max 0 (s - ε) < s := max_lt h (by linarith)
      set r := max 0 (s - ε)
      obtain ⟨q, hq⟩ := exists_nearest hne hcl (c r)
      refine ⟨c r, q, ?_, hq, far hne hcl hD hP hc le_rfl hr0 (hr2.le.trans hs.2) (fun u hu => ?_) ha0 hq⟩
      · rw [hc s hs r ⟨hr0, hr2.le.trans hs.2⟩, abs_le]; constructor <;> linarith
      · by_contra h2
        have := hsl ⟨⟨hu.1, by linarith [hu.2, hs.2]⟩, not_lt.1 h2⟩
        linarith [hu.2]
  · rcases ht.2.eq_or_lt with h | h
    · exact ⟨c (dist a b), b', by rw [← h, dist_self]; exact hε.le, hb0, by rw [dist_self]; linarith⟩
    · have hr0 : min (dist a b) (t + ε) ≤ dist a b := min_le_left _ _
      have hr1 : min (dist a b) (t + ε) ≤ t + ε := min_le_right _ _
      have hr2 : t < min (dist a b) (t + ε) := lt_min h (by linarith)
      set r := min (dist a b) (t + ε)
      obtain ⟨q, hq⟩ := exists_nearest hne hcl (c r)
      have ht0 := ht.1
      refine ⟨c r, q, ?_, hq, ?_⟩
      · rw [hc t ht r ⟨by linarith, hr0⟩, abs_le]; constructor <;> linarith
      · rw [dist_comm]
        refine far hne hcl hD hP hc (by linarith) hr0 le_rfl (fun u hu => ?_) hq hb0
        by_contra h2
        have := htg ⟨⟨by linarith [hu.1], hu.2⟩, not_lt.1 h2⟩
        linarith [hu.1]

/-- **Lemma 3.2 (2).** Segments between points of `P` stay in the `7 D₁`-neighbourhood of `P`. -/
theorem lem_3_2_2 (hX : IsCAT0 X) {P : Set X} (hcl : IsClosed P) {D₁ : ℝ} (hD : 0 < D₁) (hP : StronglyContracting D₁ P)
    {u₁ u₂ : X} (h₁ : u₁ ∈ P) (h₂ : u₂ ∈ P) {w : X} (hw : w ∈ seg u₁ u₂) : Metric.infDist w P ≤ 7 * D₁ := by
  have hne : P.Nonempty := ⟨u₁, h₁⟩
  by_cases hfar : Metric.infDist w P ≤ 2 * D₁
  · linarith
  push Not at hfar
  obtain ⟨c, h0, h1, hc⟩ := hX.geodesic u₁ u₂
  obtain ⟨hτ, hcw⟩ := seg_unique hX h0 h1 hc hw
  set τ := dist u₁ w
  set l := dist u₁ u₂
  rw [← hcw] at hfar ⊢
  have hτ0 := hτ.1
  have hτ1 := hτ.2
  obtain ⟨s, ⟨hs, hs2⟩, hsg⟩ := (compact_near (P := P) hc (2 * D₁) le_rfl hτ1).exists_isGreatest
    ⟨0, ⟨le_rfl, hτ0⟩, by rw [h0, Metric.infDist_zero_of_mem h₁]; linarith⟩
  obtain ⟨t, ⟨ht, ht2⟩, htl⟩ := (compact_near (P := P) hc (2 * D₁) hτ0 le_rfl).exists_isLeast
    ⟨l, ⟨hτ1, le_rfl⟩, by rw [h1, Metric.infDist_zero_of_mem h₂]; linarith⟩
  have hs0 := hs.1
  have htl' := ht.2
  have hsτ : s < τ := lt_of_le_of_ne hs.2 fun h => by rw [h] at hs2; linarith
  have hτt : τ < t := lt_of_le_of_ne ht.1 fun h => by rw [← h] at ht2; linarith
  have key : t - s ≤ 10 * D₁ := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨δ, hδ, hδε, hδs, hδt⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε / 4 ∧ δ ≤ τ - s ∧ δ ≤ t - τ :=
      ⟨min (ε / 4) (min (τ - s) (t - τ)), lt_min (by linarith) (lt_min (by linarith) (by linarith)),
        min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    obtain ⟨p, hp⟩ := exists_nearest hne hcl (c (s + δ))
    obtain ⟨q, hq⟩ := exists_nearest hne hcl (c (t - δ))
    have e1 := far hne hcl hD hP hc (s := s + δ) (t := t - δ) (by linarith) (by linarith) (by linarith)
      (fun u hu => by
        by_contra h2
        rcases le_total u τ with h | h
        · linarith [hsg ⟨⟨by linarith [hu.1], h⟩, not_lt.1 h2⟩, hu.1]
        · linarith [htl ⟨⟨h, by linarith [hu.2]⟩, not_lt.1 h2⟩, hu.2]) hp hq
    have e2 := dist_triangle4 (c (s + δ)) p q (c (t - δ))
    rw [dist_nearest hp, dist_comm q, dist_nearest hq, hc _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩,
      abs_sub_comm, abs_of_nonneg (by linarith)] at e2
    have e3 := (infDist_geod (P := P) hc hs0 (show s ≤ s + δ by linarith) (by linarith)).2
    have e4 := (infDist_geod (P := P) hc (show 0 ≤ t - δ by linarith) (show t - δ ≤ t by linarith) htl').1
    linarith
  have f1 := (infDist_geod (P := P) hc hs0 hsτ.le hτ1).2
  have f2 := (infDist_geod (P := P) hc hτ0 hτt.le htl').1
  linarith

end BaumConnesCAT0
