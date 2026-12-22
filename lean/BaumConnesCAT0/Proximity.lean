-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Comparison
public import BaumConnesCAT0.Contracting

/-!
# Points near a strongly contracting set (the finite part of Theorem 3.3 (2))
-/

@[expose] public section

namespace BaumConnesCAT0

namespace ProximityAux

variable {X : Type*} [MetricSpace X]

/-- On a segment `[p, y]` the points are ordered by their distance from `p`. -/
theorem seg_order (hX : IsCAT0 X) {p y q q' : X} (hq : q ∈ seg p y) (hq' : q' ∈ seg p y) (h : dist p q ≤ dist p q') :
    dist p q + dist q q' = dist p q' ∧ dist q q' + dist q' y = dist q y := by
  have h1 : dist p q + dist q y = dist p y := hq
  have h2 : dist p q' + dist q' y = dist p y := hq'
  -- the point of `[p, q']` with the radius of `q` is `q`
  obtain ⟨z, hz, hpz⟩ : ∃ z, dist p z + dist z q' = dist p q' ∧ dist p z = dist p q := by
    rcases (dist_nonneg (x := p) (y := q')).eq_or_lt with h0 | h0
    · exact ⟨p, by simp, by rw [dist_self]; linarith [dist_nonneg (x := p) (y := q)]⟩
    · obtain ⟨z, hz⟩ := exists_fraction hX p q' (l := dist p q / dist p q') (by positivity) ((div_le_one h0).2 h)
      exact ⟨z, ComparisonAux.mem_seg_of_isFraction hz, by rw [hz.1, div_mul_cancel₀ _ h0.ne']⟩
  have hzy : z ∈ seg p y := by
    change dist p z + dist z y = dist p y
    refine le_antisymm ?_ (dist_triangle _ _ _)
    linarith [dist_triangle z q' y]
  have h3 := radial_le hX hq rfl hzy hpz
  rw [dist_self] at h3
  obtain rfl : q = z := dist_le_zero.1 h3
  exact ⟨hz, by linarith⟩

theorem exists_radius (hX : IsCAT0 X) {p y : X} {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ dist p y) : ∃ q ∈ seg p y, dist p q = r := by
  rcases h0.eq_or_lt with rfl | h
  · exact ⟨p, by simp [seg], dist_self p⟩
  · have hd : 0 < dist p y := h.trans_le h1
    obtain ⟨q, hq⟩ := exists_fraction hX p y (l := r / dist p y) (by positivity) ((div_le_one hd).2 h1)
    exact ⟨q, ComparisonAux.mem_seg_of_isFraction hq, by rw [hq.1, div_mul_cancel₀ _ hd.ne']⟩

theorem infDist_of_nearest {P : Set X} {x q : X} (h : IsNearest P x q) : dist x q = Metric.infDist x P :=
  le_antisymm ((Metric.le_infDist ⟨q, h.1⟩).2 fun {p} hp => h.2 p hp) (Metric.infDist_le_dist_of_mem h.1)

end ProximityAux

open ProximityAux

/-- Let a segment `[p, w]` stay near the strongly contracting set `P` between the radii `ρ - 50 s` and `ρ + 50 s`, and let
`x` be within `4 R` of `w`. If two segments from `p` to points of the ball of radius `4 R` around `x` are `s / 2` apart at
a radius `u ≤ ρ - 50 s`, then `x` is within `4 R` of `P`, and the end of `[p, x]` stays within `4 R + 9 D₁` of `P`. -/
theorem proximity_step {X : Type*} [MetricSpace X] [ProperSpace X] (hX : IsCAT0 X) {P : Set X} (hne : P.Nonempty)
    (hcl : IsClosed P) {D₁ : ℝ} (hD : 0 < D₁) (hP : StronglyContracting D₁ P) {p x w y₁ y₂ a b z₁ z₂ : X}
    {R s u ρ : ℝ} (hs : 100 * D₁ ≤ s) (hu : 0 ≤ u) (huρ : u ≤ ρ - 50 * s) (hxw : dist x w ≤ 4 * R)
    (ha : a ∈ seg p w) (hb : b ∈ seg p w) (hpa : dist p a = ρ - 50 * s) (hpb : dist p b = ρ + 50 * s)
    (haP : Metric.infDist a P ≤ s) (hbP : Metric.infDist b P ≤ s) (hρx : ρ + 50 * s ≤ dist p x)
    (hy₁ : dist x y₁ ≤ 4 * R) (hy₂ : dist x y₂ ≤ 4 * R) (hz₁ : z₁ ∈ seg p y₁) (hz₂ : z₂ ∈ seg p y₂)
    (hpz₁ : dist p z₁ = u) (hpz₂ : dist p z₂ = u) (hz : s / 2 ≤ dist z₁ z₂) :
    Metric.infDist x P ≤ 4 * R ∧ ∀ v ∈ seg p x, ρ + 50 * s ≤ dist p v → Metric.infDist v P ≤ 4 * R + 9 * D₁ := by
  have hs0 : 0 < s := by linarith
  have hR : 0 ≤ 4 * R := dist_nonneg.trans hxw
  have hnear : ∀ z : X, ∃ q, IsNearest P z q := fun z => by
    obtain ⟨q, hq, hd⟩ := hcl.exists_infDist_eq_dist hne z
    exact ⟨q, hq, fun p hp => hd ▸ Metric.infDist_le_dist_of_mem hp⟩
  have hLip : ∀ y z : X, Metric.infDist y P ≤ Metric.infDist z P + dist y z := fun y z => Metric.infDist_le_infDist_add_dist
  -- 1. points near `P` between `a` and `b`
  obtain ⟨hab1, hab2⟩ := seg_order hX ha hb (by rw [hpa, hpb]; linarith)
  have hab : dist a b = 100 * s := by rw [hpa, hpb] at hab1; linarith
  have hsub : ∀ q ∈ seg a b, q ∈ seg p w ∧ dist p q = dist p a + dist a q := fun q hq => by
    have h1 : dist a q + dist q b = dist a b := hq
    have h2 : dist p a + dist a w = dist p w := ha
    have h3 := dist_triangle p a q
    have h4 := dist_triangle q b w
    have h5 := dist_triangle p q w
    have h6 : dist p q + dist q w = dist p w := by linarith
    exact ⟨h6, by linarith⟩
  obtain ⟨a', ha'⟩ := hnear a
  obtain ⟨b', hb'⟩ := hnear b
  have haa := infDist_of_nearest ha'
  have hbb := infDist_of_nearest hb'
  have hab' : 98 * s ≤ dist a' b' := by linarith [dist_triangle4 a a' b' b, dist_comm b b']
  obtain ⟨qa, hqa, qb, hqb, hqaP, hqbP, hord, hqa', hqb'⟩ := lem_3_2_1 hX hne hcl hD hP ha' hb' (by linarith)
  obtain ⟨hqa1, hqa2⟩ := hsub qa hqa
  obtain ⟨hqb1, hqb2⟩ := hsub qb hqb
  have hqq : 97 * s ≤ dist qa qb := by
    linarith [dist_triangle4 a' qa qb b', dist_comm a' qa]
  have hle := (hord qa hqa hqaP).2
  obtain ⟨hq1, hq2⟩ := seg_order hX hqa1 hqb1 (by linarith)
  have hqa3 : dist p qa ≤ ρ + 50 * s := by
    have h1 : dist a qa + dist qa b = dist a b := hqa
    linarith [dist_nonneg (x := qa) (y := b)]
  have hqb3 : ρ + 47 * s ≤ dist p qb := by linarith [dist_nonneg (x := a) (y := qa)]
  -- 2. `x` is near `P`
  have hx : Metric.infDist x P ≤ 4 * R := by
    by_contra hcon
    push Not at hcon
    have hdis : Disjoint (Metric.closedBall x (4 * R)) P := by
      rw [Set.disjoint_left]
      intro z hz hzP
      rw [Metric.mem_closedBall, dist_comm] at hz
      linarith [Metric.infDist_le_dist_of_mem (x := x) hzP]
    obtain ⟨p', hp'⟩ := hnear p
    obtain ⟨w', hw'⟩ := hnear w
    have hwB : w ∈ Metric.closedBall x (4 * R) := by rwa [Metric.mem_closedBall, dist_comm]
    have hpw' : 97 * s - 4 * D₁ ≤ dist p' w' := by
      have h1 : dist p qa + dist qa w = dist p w := hqa1
      linarith [infDist_of_nearest hp', infDist_of_nearest hw', hLip p qa, hLip w qb, dist_triangle4 p p' w' w,
        dist_comm w w', dist_comm w qb]
    -- the last points near `P` on the segments to points of the ball
    have hlast : ∀ y, dist x y ≤ 4 * R → ∃ q ∈ seg p y, (∀ q' ∈ seg p y, Metric.infDist q' P ≤ 2 * D₁ → dist p q' ≤ dist p q) ∧
        dist q w' ≤ 9 * D₁ := by
      intro y hy
      obtain ⟨y', hy'⟩ := hnear y
      have h1 := hP x (4 * R) hdis y (by rwa [Metric.mem_closedBall, dist_comm]) w hwB y' w' hy' hw'
      obtain ⟨_, _, q, hq, _, _, h2, _, h3⟩ := lem_3_2_1 hX hne hcl hD hP hp' hy'
        (by linarith [dist_triangle p' y' w'])
      exact ⟨q, hq, fun q' hq' hq'P => (h2 q' hq' hq'P).2, by linarith [dist_triangle q y' w']⟩
    obtain ⟨qw, hqw, hqwl, hqw'⟩ := hlast w hxw
    have hqw3 : ρ + 47 * s ≤ dist p qw := hqb3.trans (hqwl qb hqb1 hqbP)
    obtain ⟨z, hz', hpz⟩ := exists_radius hX hu (show u ≤ dist p qw by linarith)
    have hclose : ∀ y zy, dist x y ≤ 4 * R → zy ∈ seg p y → dist p zy = u → dist zy z ≤ 18 * D₁ := by
      intro y zy hy hzy hpzy
      obtain ⟨q, hq, -, hqw''⟩ := hlast y hy
      have h1 : dist q qw ≤ 18 * D₁ := by linarith [dist_triangle_right q qw w']
      have h2 : u ≤ dist p q := by linarith [dist_triangle p q qw]
      have h3 : zy ∈ seg p q := (seg_order hX hzy hq (by rwa [hpzy])).1
      exact (radial_le hX h3 hpzy hz' hpz).trans h1
    linarith [hclose y₁ z₁ hy₁ hz₁ hpz₁, hclose y₂ z₂ hy₂ hz₂ hpz₂, dist_triangle_right z₁ z₂ z]
  -- 3. the end of `[p, x]`
  refine ⟨hx, fun v hv hρv => ?_⟩
  obtain ⟨x', hx'⟩ := hnear x
  obtain ⟨qa'', hqa''⟩ := hnear qa
  have hvx : dist p v ≤ dist p x := by
    have h1 : dist p v + dist v x = dist p x := hv
    linarith [dist_nonneg (x := v) (y := x)]
  obtain ⟨q, hq, hpq⟩ := exists_radius hX (p := p) (y := x) (dist_nonneg (x := p) (y := qa)) (by linarith)
  have hqqa : dist q qa ≤ 4 * R := (radial_le hX hq hpq hqa1 rfl).trans hxw
  obtain ⟨h1, h2⟩ := seg_order hX hq hv (by linarith)
  rcases (dist_nonneg (x := q) (y := x)).eq_or_lt with h0 | h0
  · have h3 : dist v x = 0 := by linarith [dist_nonneg (x := q) (y := v), dist_nonneg (x := v) (y := x)]
    rw [dist_eq_zero.1 h3]; linarith
  · have hl : IsFraction (dist q v / dist q x) q x v := ComparisonAux.isFraction_of_dist h0.ne' rfl rfl (by linarith)
    set l := dist q v / dist q x with hldef
    have hl0 : 0 ≤ l := by positivity
    have hl1 : l ≤ 1 := (div_le_one h0).2 (by linarith [dist_nonneg (x := v) (y := x)])
    obtain ⟨v', hv'⟩ := exists_fraction hX qa'' x' hl0 hl1
    have h3 := fraction_convex hX hl0 hl1 hl hv'
    have h4 := lem_3_2_2 hX hcl hD hP hqa''.1 hx'.1 (ComparisonAux.mem_seg_of_isFraction hv')
    have h5 : dist q qa'' ≤ 4 * R + 2 * D₁ := by linarith [dist_triangle q qa qa'', infDist_of_nearest hqa'']
    have h6 : dist x x' ≤ 4 * R := by rw [infDist_of_nearest hx']; exact hx
    have h7 : (1 - l) * dist q qa'' ≤ (1 - l) * (4 * R + 2 * D₁) := mul_le_mul_of_nonneg_left h5 (by linarith)
    have h8 : l * dist x x' ≤ l * (4 * R) := mul_le_mul_of_nonneg_left h6 hl0
    have h9 := hLip v v'
    nlinarith

end BaumConnesCAT0
