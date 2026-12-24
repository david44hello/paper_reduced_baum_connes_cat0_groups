-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.SpacesDefs

/-!
# Comparison in `CAT(0)` spaces
-/

@[expose] public section

namespace BaumConnesCAT0

variable {X : Type*} [MetricSpace X]

/-- `q` divides the segment from `x` to `y` in the ratio `l : 1 - l`. -/
def IsFraction (l : ℝ) (x y q : X) : Prop := dist x q = l * dist x y ∧ dist q y = (1 - l) * dist x y

namespace ComparisonAux

theorem mem_seg_of_isFraction {l : ℝ} {x y q : X} (hq : IsFraction l x y q) : q ∈ seg x y := by
  change dist x q + dist q y = dist x y
  rw [hq.1, hq.2]
  ring

theorem isFraction_symm {l : ℝ} {x y q : X} (hq : IsFraction l x y q) : IsFraction (1 - l) y x q := by
  refine ⟨?_, ?_⟩
  · rw [dist_comm y q, dist_comm y x, hq.2]
  · rw [dist_comm q x, dist_comm y x, hq.1]
    ring

/-- A point of a segment divides it in the ratio of the distances. -/
theorem isFraction_of_dist {x y q : X} {u v : ℝ} (hv : v ≠ 0) (hxy : dist x y = v) (hxq : dist x q = u)
    (hqy : dist q y = v - u) : IsFraction (u / v) x y q := by
  refine ⟨?_, ?_⟩
  · rw [hxq, hxy]
    field_simp
  · rw [hqy, hxy]
    field_simp

/-- The inequality of Stewart. -/
theorem stewart (hX : IsCAT0 X) {x y q : X} {l : ℝ} (hq : IsFraction l x y q) (z : X) :
    dist z q ^ 2 ≤ (1 - l) * dist z x ^ 2 + l * dist z y ^ 2 - l * (1 - l) * dist x y ^ 2 := by
  have hcomp := hX.comparison z x y q (mem_seg_of_isFraction hq)
  obtain ⟨hq1, hq2⟩ := hq
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with hzero | hpos
  · rw [← hzero, mul_zero] at hq1
    obtain rfl : x = y := dist_eq_zero.mp hzero.symm
    obtain rfl : x = q := dist_eq_zero.mp hq1
    rw [dist_self]
    apply le_of_eq
    ring
  · rw [hq1, hq2] at hcomp
    refine le_of_mul_le_mul_left ?_ hpos
    calc _ ≤ _ := hcomp
      _ = _ := by ring

end ComparisonAux

open ComparisonAux

theorem exists_fraction (hX : IsCAT0 X) (x y : X) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) : ∃ q, IsFraction l x y q := by
  obtain ⟨c, hc0, hc1, hc⟩ := hX.geodesic x y
  have hdist : 0 ≤ dist x y := dist_nonneg
  have hle : l * dist x y ≤ dist x y := mul_le_of_le_one_left hdist h1
  have hmem : l * dist x y ∈ Set.Icc 0 (dist x y) := ⟨mul_nonneg h0 hdist, hle⟩
  refine ⟨c (l * dist x y), ?_, ?_⟩
  · have hleft := hc 0 ⟨le_rfl, hdist⟩ _ hmem
    rw [hc0, zero_sub, abs_neg, abs_of_nonneg hmem.1] at hleft
    exact hleft
  · have hright := hc _ hmem (dist x y) ⟨hdist, le_rfl⟩
    rw [hc1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hright
    rw [hright]
    ring

theorem fraction_unique (hX : IsCAT0 X) {x y q q' : X} {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) (hq : IsFraction l x y q)
    (hq' : IsFraction l x y q') : q = q' := by
  have hst := stewart hX hq q'
  rw [dist_comm q' x, hq'.1, hq'.2] at hst
  have hsq : dist q' q ^ 2 ≤ 0 := by
    calc _ ≤ _ := hst
      _ = 0 := by ring
  have hzero : dist q' q = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hsq (sq_nonneg _))
  exact (dist_eq_zero.mp hzero).symm

/-- Two sides of a triangle, divided in the same ratio. -/
theorem fraction_le (hX : IsCAT0 X) {p y y' q q' : X} {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) (hq : IsFraction l p y q)
    (hq' : IsFraction l p y' q') : dist q q' ≤ l * dist y y' := by
  have hst := stewart hX hq q'
  have hst' := stewart hX hq' y
  rw [dist_comm q' p, hq'.1, dist_comm q' y, dist_comm q' q] at hst
  rw [dist_comm y p] at hst'
  have hmul := mul_le_mul_of_nonneg_left hst' h0
  refine le_of_sq_le_sq ?_ (mul_nonneg h0 dist_nonneg)
  linarith

/-- The distance of two segments is convex. -/
theorem fraction_convex (hX : IsCAT0 X) {x y x' y' q q' : X} {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1)
    (hq : IsFraction l x y q) (hq' : IsFraction l x' y' q') : dist q q' ≤ (1 - l) * dist x x' + l * dist y y' := by
  obtain ⟨m, hm⟩ := exists_fraction hX x y' h0 h1
  have hqm := fraction_le hX h0 h1 hq hm
  have hmq := fraction_le hX (sub_nonneg.mpr h1) (sub_le_self 1 h0) (isFraction_symm hm) (isFraction_symm hq')
  linarith [dist_triangle q m q']

/-- `radial_le` if `y` is not farther from `p` than `y'`. -/
theorem comp_radial_le_of_le (hX : IsCAT0 X) {p y y' q q' : X} {v : ℝ} (hq : q ∈ seg p y) (hqv : dist p q = v)
    (hq' : q' ∈ seg p y') (hqv' : dist p q' = v) (hle : dist p y ≤ dist p y') : dist q q' ≤ dist y y' := by
  change dist p q + dist q y = dist p y at hq
  change dist p q' + dist q' y' = dist p y' at hq'
  have hv : 0 ≤ v := hqv ▸ dist_nonneg
  have hva : v ≤ dist p y := by linarith [dist_nonneg (x := q) (y := y)]
  rcases (dist_nonneg (x := p) (y := y)).eq_or_lt with hzero | hapos
  · have hv0 : v = 0 := le_antisymm (hzero ▸ hva) hv
    obtain rfl : p = q := dist_eq_zero.mp (hqv.trans hv0)
    obtain rfl : p = q' := dist_eq_zero.mp (hqv'.trans hv0)
    rw [dist_self]
    exact dist_nonneg
  have hbpos : 0 < dist p y' := hapos.trans_le hle
  have ht0 : 0 ≤ dist p y / dist p y' := by positivity
  have ht1 : dist p y / dist p y' ≤ 1 := (div_le_one hbpos).mpr hle
  have hs0 : 0 ≤ v / dist p y := by positivity
  have hs1 : v / dist p y ≤ 1 := (div_le_one hapos).mpr hva
  have htb : dist p y / dist p y' * dist p y' = dist p y := div_mul_cancel₀ _ hbpos.ne'
  have hsa : v / dist p y * dist p y = v := div_mul_cancel₀ _ hapos.ne'
  -- the point of `[p, y']` at the distance `dist p y` from `p`
  obtain ⟨w, hw⟩ := exists_fraction hX p y' ht0 ht1
  have hpw : dist p w = dist p y := hw.1.trans htb
  have hwy : dist w y' = dist p y' - dist p y := by
    rw [hw.2, sub_mul, one_mul, htb]
  -- the point `q'` lies on `[p, w]`
  obtain ⟨m, hm⟩ := exists_fraction hX p w hs0 hs1
  have hpm : dist p m = v := by rw [hm.1, hpw, hsa]
  have hmw : dist m w = dist p y - v := by rw [hm.2, hpw, sub_mul, one_mul, hsa]
  have hmy : dist m y' = dist p y' - v := by
    linarith [dist_triangle m w y', dist_triangle p m y']
  obtain rfl : q' = m := fraction_unique hX (div_nonneg hv hbpos.le) ((div_le_one hbpos).mpr (hva.trans hle))
    (isFraction_of_dist hbpos.ne' rfl hqv' (by linarith)) (isFraction_of_dist hbpos.ne' rfl hpm hmy)
  have hqq := fraction_le hX hs0 hs1 (isFraction_of_dist hapos.ne' rfl hqv (by linarith)) hm
  have hyw : dist y w ≤ dist y y' := by
    have hst := stewart hX hw y
    rw [dist_comm y p] at hst
    generalize dist p y / dist p y' = t at *
    refine le_of_sq_le_sq ?_ dist_nonneg
    have hprod : 0 ≤ (1 - t) * (dist p y * (dist p y' - dist p y)) :=
      mul_nonneg (sub_nonneg.mpr ht1) (mul_nonneg hapos.le (sub_nonneg.mpr hle))
    have hsq : t * dist y y' ^ 2 ≤ dist y y' ^ 2 := mul_le_of_le_one_left (sq_nonneg _) ht1
    have hrew : t * (1 - t) * dist p y' ^ 2 = (1 - t) * (dist p y * dist p y') := by
      calc _ = (1 - t) * ((t * dist p y') * dist p y') := by ring
        _ = _ := by rw [htb]
    linarith
  calc dist q q' ≤ v / dist p y * dist y w := hqq
    _ ≤ dist y w := mul_le_of_le_one_left dist_nonneg hs1
    _ ≤ dist y y' := hyw

/-- The radial projection to the sphere of radius `v` around `p` is 1-Lipschitz outside of the ball. -/
theorem radial_le (hX : IsCAT0 X) {p y y' q q' : X} {v : ℝ} (hq : q ∈ seg p y) (hqv : dist p q = v) (hq' : q' ∈ seg p y')
    (hqv' : dist p q' = v) : dist q q' ≤ dist y y' := by
  rcases le_total (dist p y) (dist p y') with hle | hle
  · exact comp_radial_le_of_le hX hq hqv hq' hqv' hle
  · rw [dist_comm q q', dist_comm y y']
    exact comp_radial_le_of_le hX hq' hqv' hq hqv hle

/-- Between the spheres of radius `u ≤ v` around `p` the radial projection contracts by the factor `u / v`. -/
theorem radial_contract (hX : IsCAT0 X) {p r r' q q' : X} {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hr : dist p r = v)
    (hr' : dist p r' = v) (hq : q ∈ seg p r) (hqu : dist p q = u) (hq' : q' ∈ seg p r') (hqu' : dist p q' = u) :
    v * dist q q' ≤ u * dist r r' := by
  change dist p q + dist q r = dist p r at hq
  change dist p q' + dist q' r' = dist p r' at hq'
  rcases (hu.trans huv).eq_or_lt with hzero | hpos
  · rw [← hzero, zero_mul]
    exact mul_nonneg hu dist_nonneg
  have hfrac := fraction_le hX (div_nonneg hu hpos.le) ((div_le_one hpos).mpr huv)
    (isFraction_of_dist hpos.ne' hr hqu (by linarith)) (isFraction_of_dist hpos.ne' hr' hqu' (by linarith))
  calc v * dist q q' ≤ v * (u / v * dist r r') := mul_le_mul_of_nonneg_left hfrac hpos.le
    _ = u * dist r r' := by field_simp

end BaumConnesCAT0
