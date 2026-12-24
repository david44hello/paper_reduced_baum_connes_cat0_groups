-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.MedianCut
public import BaumConnesCAT0.Transport
public import BaumConnesCAT0.Proximity

/-!
# Exit labels in a polygonal complex
-/

@[expose] public section

open Filter Topology

namespace BaumConnesCAT0

namespace PolyLabelsAux

open ProximityAux

/-! ### Segments -/

section metric

variable {X : Type*} [MetricSpace X]

theorem seg_comm (x y : X) : seg x y = seg y x := by
  ext p
  change dist x p + dist p y = dist x y ↔ dist y p + dist p x = dist y x
  rw [dist_comm x p, dist_comm p y, dist_comm x y, add_comm]

theorem left_mem (x y : X) : x ∈ seg x y := by simp [seg]

theorem right_mem (x y : X) : y ∈ seg x y := by simp [seg]

theorem dist_add {p y q : X} (hq : q ∈ seg p y) : dist p q + dist q y = dist p y := hq

theorem dist_le {p y q : X} (hq : q ∈ seg p y) : dist p q ≤ dist p y := by
  linarith [dist_add hq, dist_nonneg (x := q) (y := y)]

/-- A point of the second part of a segment. -/
theorem seg_right {p y q r : X} (hq : q ∈ seg p y) (hr : r ∈ seg q y) :
    r ∈ seg p y ∧ dist p r = dist p q + dist q r := by
  have h1 := dist_add hq
  have h2 := dist_add hr
  have h3 := dist_triangle p q r
  have h4 := dist_triangle p r y
  exact ⟨show dist p r + dist r y = dist p y by linarith, by linarith⟩

/-- A point of the first part of a segment. -/
theorem seg_left {p y q r : X} (hq : q ∈ seg p y) (hr : r ∈ seg p q) : r ∈ seg p y ∧ q ∈ seg r y := by
  have h1 := dist_add hq
  have h2 := dist_add hr
  have h3 := dist_triangle p r y
  have h4 := dist_triangle r q y
  exact ⟨show dist p r + dist r y = dist p y by linarith, show dist r q + dist q y = dist r y by linarith⟩

theorem point_unique (hX : IsCAT0 X) {p y q q' : X} (hq : q ∈ seg p y) (hq' : q' ∈ seg p y) (h : dist p q = dist p q') :
    q = q' := by
  have h3 := radial_le hX hq h hq' rfl
  rw [dist_self] at h3
  exact dist_le_zero.1 h3

theorem seg_convex (hX : IsCAT0 X) {a b x y z : X} (hx : x ∈ seg a b) (hy : y ∈ seg a b) (hz : z ∈ seg x y) :
    z ∈ seg a b := by
  rcases le_total (dist a x) (dist a y) with h | h
  · exact (seg_right hx (seg_left (seg_order hX hx hy h).2 hz).1).1
  · rw [seg_comm] at hz
    exact (seg_right hy (seg_left (seg_order hX hy hx h).2 hz).1).1

/-- The end of a segment is not an inner point of a part of it. -/
theorem end_eq (hX : IsCAT0 X) {a b x y : X} (hx : x ∈ seg a b) (hy : y ∈ seg a b) (ha : a ∈ seg x y) : a = x ∨ a = y := by
  have h0 := dist_add ha
  have hxn := dist_nonneg (x := a) (y := x)
  have hyn := dist_nonneg (x := a) (y := y)
  rw [dist_comm x a] at h0
  rcases le_total (dist a x) (dist a y) with h | h
  · have h1 := dist_add (seg_order hX hx hy h).1
    exact Or.inl (dist_eq_zero.1 (by linarith))
  · have h1 := dist_add (seg_order hX hy hx h).1
    rw [dist_comm y x] at h1
    exact Or.inr (dist_eq_zero.1 (by linarith))

/-- The parametrization of a segment. -/
theorem exists_path (hX : IsCAT0 X) (v y : X) : ∃ g : ℝ → X, ContinuousOn g (Set.Icc 0 (dist v y)) ∧
    ∀ t ∈ Set.Icc 0 (dist v y), g t ∈ seg v y ∧ dist v (g t) = t := by
  obtain ⟨c, hc0, hc1, hc⟩ := hX.geodesic v y
  have hd : (0 : ℝ) ≤ dist v y := dist_nonneg
  refine ⟨c, ?_, fun t ht => ?_⟩
  · refine Metric.continuousOn_iff.2 fun b hb ε hε => ⟨ε, hε, fun a ha hab => ?_⟩
    rw [hc a ha b hb]
    exact hab
  · have h1 := hc 0 ⟨le_rfl, hd⟩ t ht
    have h2 := hc t ht _ ⟨hd, le_rfl⟩
    rw [hc0, zero_sub, abs_neg, abs_of_nonneg ht.1] at h1
    rw [hc1, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)] at h2
    exact ⟨show dist v (c t) + dist (c t) y = dist v y by rw [h1, h2]; ring, h1⟩

/-- Points between two points of a segment. -/
theorem mem_between (hX : IsCAT0 X) {v x q p z : X} (hq : q ∈ seg v x) (hp : p ∈ seg v x) (hz : z ∈ seg v x)
    (h1 : dist v q ≤ dist v p) (h2 : dist v p ≤ dist v z) : p ∈ seg q z :=
  (seg_order hX (seg_order hX hq hz (h1.trans h2)).1 (seg_order hX hp hz h2).1 h1).2

theorem dist_eq (hX : IsCAT0 X) {v x q p : X} (hq : q ∈ seg v x) (hp : p ∈ seg v x) :
    dist q p = |dist v q - dist v p| := by
  rcases le_total (dist v q) (dist v p) with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    linarith [(seg_order hX hq hp h).1]
  · rw [abs_of_nonneg (sub_nonneg.2 h), dist_comm]
    linarith [(seg_order hX hp hq h).1]

end metric

/-! ### The start of a segment -/

section start

open PolygonalComplex

universe u

variable {X : Type u} [MetricSpace X] {𝒞 : PolygonalComplex X}

theorem convex_poly (P : 𝒞.Cell) : Convex ℝ (𝒞.poly P) := by
  obtain ⟨⟨s, hs⟩, -⟩ := 𝒞.polygon P
  rw [hs]
  exact convex_convexHull ℝ _

theorem isClosed_poly (P : 𝒞.Cell) : IsClosed (𝒞.poly P) := by
  obtain ⟨⟨s, hs⟩, -⟩ := 𝒞.polygon P
  rw [hs]
  exact (s.finite_toSet.isCompact_convexHull ℝ).isClosed

theorem chart_inj {P : 𝒞.Cell} {a b : ℂ} (ha : a ∈ 𝒞.poly P) (hb : b ∈ 𝒞.poly P) (h : 𝒞.chart P a = 𝒞.chart P b) :
    a = b := by
  rw [← dist_eq_zero, ← 𝒞.isometric P a ha b hb, h, dist_self]

/-- The beginning of a segment that starts in a 2-cell. -/
theorem param (hX : IsCAT0 X) {P : 𝒞.Cell} {a u : ℂ} {q z : X} (h : 𝒞.StartsInCell P a u q z) :
    ∃ s : ℝ, 0 < s ∧ ∀ r : ℝ, 0 ≤ r → r ≤ s → a + (r : ℂ) * u ∈ 𝒞.poly P ∧ 𝒞.chart P (a + (r : ℂ) * u) ∈ seg q z ∧
      dist q (𝒞.chart P (a + (r : ℂ) * u)) = r := by
  obtain ⟨hu, ha, rfl, s, hs, hsp, hsz⟩ := h
  refine ⟨s, hs, fun r hr0 hrs => ?_⟩
  have hmem : a + (r : ℂ) * u ∈ segment ℝ a (a + (s : ℂ) * u) := by
    rw [segment_eq_image']
    refine ⟨r / s, ⟨by positivity, (div_le_one hs).2 hrs⟩, ?_⟩
    have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    simp only [Complex.real_smul]
    push_cast
    field_simp
    ring
  have hp := (convex_poly P).segment_subset ha hsp hmem
  have hz : 𝒞.chart P (a + (r : ℂ) * u) ∈ seg (𝒞.chart P a) (𝒞.chart P (a + (s : ℂ) * u)) := by
    rw [𝒞.seg_chart hX P ha hsp]
    exact ⟨_, hmem, rfl⟩
  refine ⟨hp, (seg_left hsz hz).1, ?_⟩
  rw [𝒞.isometric P a ha _ hp, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, hu, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hr0]

theorem cell_unique (hX : IsCAT0 X) {P : 𝒞.Cell} {a u a' u' : ℂ} {q z : X} (h : 𝒞.StartsInCell P a u q z)
    (h' : 𝒞.StartsInCell P a' u' q z) : a = a' ∧ u = u' := by
  obtain rfl : a = a' := chart_inj h.2.1 h'.2.1 (h.2.2.1.trans h'.2.2.1.symm)
  obtain ⟨s, hs, hsp⟩ := param hX h
  obtain ⟨s', hs', hsp'⟩ := param hX h'
  have hr : 0 < min s s' := lt_min hs hs'
  obtain ⟨h1, h2, h3⟩ := hsp _ hr.le (min_le_left _ _)
  obtain ⟨h1', h2', h3'⟩ := hsp' _ hr.le (min_le_right _ _)
  have h4 := chart_inj h1 h1' (point_unique hX h2 h2' (h3.trans h3'.symm))
  have h5 : ((min s s' : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  exact ⟨rfl, mul_left_cancel₀ h5 (add_left_cancel h4)⟩

theorem cell_unique' [ProperSpace X] (hX : IsCAT0 X) {P P' : 𝒞.Cell} {a u a' u' : ℂ} {q z : X}
    (h : 𝒞.StartsInCell P a u q z) (h' : 𝒞.StartsInCell P' a' u' q z) (he : ∀ e, ¬ 𝒞.StartsInEdge e q z) :
    P' = P ∧ a = a' ∧ u = u' := by
  have hP : P' = P := by
    by_contra hne
    obtain ⟨-, e, -, he'⟩ := 𝒞.flatDir_of_starts hX h (Or.inr ⟨P', a', u', hne, h'⟩)
    exact he e he'
  subst hP
  exact ⟨rfl, cell_unique hX h h'⟩

theorem edge_germ (hX : IsCAT0 X) {e : 𝒞.Edge} {q z z' : X} (hz' : z' ∈ seg q z) (hne : z' ≠ q) :
    𝒞.StartsInEdge e q z ↔ 𝒞.StartsInEdge e q z' := by
  constructor
  · rintro ⟨hq, w, hw, hwq, hwz⟩
    rcases le_total (dist q w) (dist q z') with h | h
    · exact ⟨hq, w, hw, hwq, (seg_order hX hwz hz' h).1⟩
    · exact ⟨hq, z', seg_convex hX hq hw (seg_order hX hz' hwz h).1, hne, right_mem _ _⟩
  · rintro ⟨hq, w, hw, hwq, hwz⟩
    exact ⟨hq, w, hw, hwq, (seg_left hz' hwz).1⟩

theorem cell_germ (hX : IsCAT0 X) {P : 𝒞.Cell} {a u : ℂ} {q z z' : X} (hz' : z' ∈ seg q z) (hne : z' ≠ q) :
    𝒞.StartsInCell P a u q z ↔ 𝒞.StartsInCell P a u q z' := by
  constructor
  · intro h
    obtain ⟨s, hs, hsp⟩ := param hX h
    have hd : 0 < dist q z' := dist_pos.2 hne.symm
    have hr : 0 < min s (dist q z') := lt_min hs hd
    obtain ⟨h1, h2, h3⟩ := hsp _ hr.le (min_le_left _ _)
    exact ⟨h.1, h.2.1, h.2.2.1, _, hr, h1, (seg_order hX h2 hz' (h3.le.trans (min_le_right _ _))).1⟩
  · rintro ⟨hu, ha, hq, s, hs, hsp, hsz⟩
    exact ⟨hu, ha, hq, s, hs, hsp, (seg_left hz' hsz).1⟩

theorem germ (hX : IsCAT0 X) {q z z' : X} (hz' : z' ∈ seg q z) (hne : z' ≠ q) :
    𝒞.StartsChosen q z ↔ 𝒞.StartsChosen q z' := by
  simp only [StartsChosen, edge_germ hX hz' hne, cell_germ hX hz' hne]

/-- A segment that starts in a chosen direction stays chosen for a while. -/
theorem chosen_next (hX : IsCAT0 X) {q x : X} (h : 𝒞.StartsChosen q x) :
    ∃ z ∈ seg q x, z ≠ q ∧ ∀ q' ∈ seg q z, q' ≠ z → 𝒞.StartsChosen q' x := by
  rcases h with ⟨e, hq, z, hz, hzq, hzx⟩ | ⟨P, a, u, h, hu⟩
  · exact ⟨z, hzx, hzq, fun q' hq' hne =>
      Or.inl ⟨e, seg_convex hX hq hz hq', z, hz, hne.symm, (seg_left hzx hq').2⟩⟩
  · obtain ⟨s, hs, hsp⟩ := param hX h
    obtain ⟨h1, h2, h3⟩ := hsp s hs.le le_rfl
    refine ⟨_, h2, fun h0 => ?_, fun q' hq' hne => ?_⟩
    · rw [h0, dist_self] at h3
      exact hs.ne h3
    · have hle := dist_le hq'
      rw [h3] at hle
      obtain ⟨h4, h5, h6⟩ := hsp (dist q q') dist_nonneg hle
      have h7 := point_unique hX (seg_left h2 hq').1 h5 h6.symm
      have hlt : dist q q' < s := by
        refine lt_of_le_of_ne hle fun h0 => hne ?_
        rw [h7, h0]
      refine Or.inr ⟨P, _, u, ⟨h.1, h4, h7.symm, s - dist q q', sub_pos.2 hlt, ?_, ?_⟩, hu⟩
      · convert h1 using 1
        push_cast
        ring
      · have h8 : a + ((dist q q' : ℝ) : ℂ) * u + ((s - dist q q' : ℝ) : ℂ) * u = a + (s : ℂ) * u := by
          push_cast
          ring
        rw [h8]
        exact (seg_left h2 hq').2

/-! ### Segments with a nearby end -/

/-- The direction of a segment is determined by two nearby points, up to a small error. -/
theorem two_point [ProperSpace X] (hX : IsCAT0 X) {P : 𝒞.Cell} {v y y₁ y₂ : X} {b₁ b₂ c₁ c₂ u : ℂ} {l κ η : ℝ}
    (hy₁ : y₁ ∈ seg v y) (hy₂ : y₂ ∈ seg v y) (hl : 0 < l) (hd : dist v y₂ = dist v y₁ + l)
    (hb₁ : b₁ ∈ 𝒞.poly P) (hb₂ : b₂ ∈ 𝒞.poly P) (h₁ : 𝒞.chart P b₁ = y₁) (h₂ : 𝒞.chart P b₂ = y₂)
    (hc : c₂ - c₁ = (l : ℂ) * u) (hk₁ : ‖b₁ - c₁‖ ≤ κ) (hk₂ : ‖b₂ - c₂‖ ≤ κ) (hη : 𝒞.HasDefect y₁ y η) :
    |η - Metric.infDist u {u' | 𝒞.ChosenDir P u'}| ≤ 2 * κ / l := by
  have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  obtain ⟨h3, h4⟩ := seg_order hX hy₁ hy₂ (by linarith)
  have hbb : ‖b₂ - b₁‖ = l := by
    rw [← dist_eq_norm, dist_comm, ← 𝒞.isometric P b₁ hb₁ b₂ hb₂, h₁, h₂]
    linarith
  have hb : b₁ + (l : ℂ) * ((l : ℂ)⁻¹ * (b₂ - b₁)) = b₂ := by
    rw [mul_inv_cancel_left₀ hl']
    ring
  have hst : 𝒞.StartsInCell P b₁ ((l : ℂ)⁻¹ * (b₂ - b₁)) y₁ y := by
    refine ⟨?_, hb₁, h₁, l, hl, ?_, ?_⟩
    · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hl.le, hbb, inv_mul_cancel₀ hl.ne']
    · rwa [hb]
    · rw [hb, h₂]
      exact h4
  obtain rfl := hη.unique 𝒞 hX (Or.inr ⟨P, b₁, _, hst, rfl⟩)
  have hdist : dist ((l : ℂ)⁻¹ * (b₂ - b₁)) u ≤ 2 * κ / l := by
    have h5 : (l : ℂ)⁻¹ * (b₂ - b₁) - u = (l : ℂ)⁻¹ * ((b₂ - c₂) - (b₁ - c₁)) := by
      have h6 : u = (l : ℂ)⁻¹ * (c₂ - c₁) := by rw [hc, inv_mul_cancel_left₀ hl']
      rw [h6]
      ring
    rw [dist_eq_norm, h5, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hl.le, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hl.le)
    linarith [norm_sub_le (b₂ - c₂) (b₁ - c₁)]
  rw [abs_sub_le_iff]
  constructor
  · linarith [Metric.infDist_le_infDist_add_dist (s := {u' | 𝒞.ChosenDir P u'}) (x := (l : ℂ)⁻¹ * (b₂ - b₁)) (y := u)]
  · linarith [Metric.infDist_le_infDist_add_dist (s := {u' | 𝒞.ChosenDir P u'}) (y := (l : ℂ)⁻¹ * (b₂ - b₁)) (x := u),
      dist_comm u ((l : ℂ)⁻¹ * (b₂ - b₁))]

/-- The interior points at the beginning of a segment that starts in no 1-cell. -/
theorem inner_param [ProperSpace X] (hX : IsCAT0 X) {P : 𝒞.Cell} {a u : ℂ} {q x : X} (h : 𝒞.StartsInCell P a u q x)
    (he : ∀ e, ¬ 𝒞.StartsInEdge e q x) : ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ ≤ dist q x ∧ ∀ s, 0 < s → s < s₀ →
      a + (s : ℂ) * u ∈ interior (𝒞.poly P) ∧ 𝒞.chart P (a + (s : ℂ) * u) ∈ seg q x ∧
        dist q (𝒞.chart P (a + (s : ℂ) * u)) = s := by
  obtain ⟨s₁, hs₁, h1⟩ := 𝒞.interior_of_starts hX h he
  obtain ⟨s₂, hs₂, h2⟩ := param hX h
  obtain ⟨-, h3, h4⟩ := h2 s₂ hs₂.le le_rfl
  have h5 := dist_le h3
  rw [h4] at h5
  refine ⟨min s₁ s₂, lt_min hs₁ hs₂, (min_le_right _ _).trans h5, fun s hs hlt => ?_⟩
  obtain ⟨h6, h7⟩ := h1 s hs (hlt.trans_le (min_le_left _ _))
  exact ⟨h6, h7, (h2 s hs.le (hlt.le.trans (min_le_right _ _))).2.2⟩

/-- Near an interior point of a 2-cell. -/
theorem exists_ball [ProperSpace X] (hX : IsCAT0 X) {P : 𝒞.Cell} {b : ℂ} (hb : b ∈ interior (𝒞.poly P)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y, dist (𝒞.chart P b) y < ε → ∃ c ∈ 𝒞.poly P, 𝒞.chart P c = y ∧ ‖c - b‖ = dist (𝒞.chart P b) y := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (𝒞.isOpen_openCell hX P) _ ⟨b, hb, rfl⟩
  refine ⟨ε, hε, fun y hy => ?_⟩
  obtain ⟨c, hc, rfl⟩ := hball (show y ∈ Metric.ball _ ε by rwa [Metric.mem_ball, dist_comm])
  exact ⟨c, interior_subset hc, rfl, by
    rw [𝒞.isometric P b (interior_subset hb) c (interior_subset hc), dist_comm, dist_eq_norm]⟩

/-- A segment from `q` with a nearby end starts in the same 2-cell in a nearby direction. -/
theorem near_start [ProperSpace X] (hX : IsCAT0 X) {P : 𝒞.Cell} {a u : ℂ} {q x : X} (h : 𝒞.StartsInCell P a u q x)
    (he : ∀ e, ¬ 𝒞.StartsInEdge e q x) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ y in 𝓝 x, ∃ u', 𝒞.StartsInCell P a u' q y ∧ ‖u' - u‖ < ρ := by
  obtain ⟨s₀, hs₀, hs₀x, h1⟩ := inner_param hX h he
  obtain ⟨h2, h3, h4⟩ := h1 (s₀ / 2) (by positivity) (by linarith)
  set s := s₀ / 2 with hsdef
  have hs : 0 < s := by positivity
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  obtain ⟨ε, hε, hball⟩ := exists_ball hX h2
  have hev1 : ∀ᶠ y in 𝓝 x, dist x y < min ε (ρ * s) := by
    filter_upwards [Metric.ball_mem_nhds x (lt_min hε (mul_pos hρ hs))] with y hy
    rwa [Metric.mem_ball, dist_comm] at hy
  have hev2 : ∀ᶠ y in 𝓝 x, s < dist q y :=
    (continuous_const.dist continuous_id).continuousAt.eventually (lt_mem_nhds (show s < dist q x by linarith))
  filter_upwards [hev1, hev2] with y hy1 hy2
  obtain ⟨y', hy', hqy'⟩ := exists_radius hX hs.le hy2.le
  have h5 := radial_le hX h3 h4 hy' hqy'
  obtain ⟨c, hc, rfl, hcd⟩ := hball y' (h5.trans_lt (hy1.trans_le (min_le_left _ _)))
  have hac : a + (s : ℂ) * ((s : ℂ)⁻¹ * (c - a)) = c := by
    rw [mul_inv_cancel_left₀ hs']
    ring
  refine ⟨(s : ℂ)⁻¹ * (c - a), ⟨?_, h.2.1, h.2.2.1, s, hs, by rwa [hac], by rwa [hac]⟩, ?_⟩
  · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le, ← dist_eq_norm, dist_comm,
      ← 𝒞.isometric P a h.2.1 c hc, h.2.2.1, hqy', inv_mul_cancel₀ hs.ne']
  · have h6 : (s : ℂ)⁻¹ * (c - a) - u = (s : ℂ)⁻¹ * (c - (a + (s : ℂ) * u)) := by
      field_simp
      ring
    rw [h6, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le, hcd, inv_mul_lt_iff₀ hs, mul_comm s ρ]
    exact h5.trans_lt (hy1.trans_le (min_le_right _ _))

theorem ev_dist_lt (x : X) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ y in 𝓝 x, dist x y < ε := by
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy
  rwa [Metric.mem_ball, dist_comm] at hy

theorem ev_lt_dist {v x : X} {t : ℝ} (h : t < dist v x) : ∀ᶠ y in 𝓝 x, t < dist v y :=
  (continuous_const.dist continuous_id).continuousAt.eventually (lt_mem_nhds h)

/-- The defect after a point where the segment `[v, x]` enters an open 2-cell. -/
theorem near_cell [ProperSpace X] (hX : IsCAT0 X) {P : 𝒞.Cell} {a u : ℂ} {v q x : X} (hq : q ∈ seg v x)
    (h : 𝒞.StartsInCell P a u q x) (he : ∀ e, ¬ 𝒞.StartsInEdge e q x) {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) :
    ∃ t, dist v q < t ∧ t < dist v q + σ ∧ t < dist v x ∧ ∀ᶠ y in 𝓝 x, ∀ y' ∈ seg v y, dist v y' = t →
      ∀ η, 𝒞.HasDefect y' y η → |η - Metric.infDist u {u' | 𝒞.ChosenDir P u'}| ≤ ρ := by
  obtain ⟨s₀, hs₀, hs₀x, h1⟩ := inner_param hX h he
  obtain ⟨s, hs, hs1, hs2⟩ : ∃ s : ℝ, 0 < s ∧ s + s < s₀ ∧ s < σ := by
    refine ⟨min s₀ σ / 3, by positivity, ?_, ?_⟩
    · linarith [min_le_left s₀ σ]
    · linarith [min_le_right s₀ σ]
  have hqx := dist_add hq
  obtain ⟨h2, h3, h4⟩ := h1 s hs (by linarith)
  obtain ⟨h2', h3', h4'⟩ := h1 (s + s) (by linarith) hs1
  obtain ⟨h5, h6⟩ := seg_right hq h3
  obtain ⟨h5', h6'⟩ := seg_right hq h3'
  rw [h4] at h6
  rw [h4'] at h6'
  obtain ⟨ε, hε, hball⟩ := exists_ball hX h2
  obtain ⟨ε', hε', hball'⟩ := exists_ball hX h2'
  refine ⟨dist v q + s, by linarith, by linarith, by linarith, ?_⟩
  filter_upwards [ev_dist_lt x hε, ev_dist_lt x hε', ev_dist_lt x (show 0 < ρ * s / 2 by positivity),
    ev_lt_dist (show dist v q + (s + s) < dist v x by linarith)] with y hy1 hy2 hy3 hy4 y₁ hy₁ hvy₁ η hη
  obtain ⟨y₂, hy₂, hvy₂⟩ := exists_radius hX (r := dist v q + (s + s)) (by positivity) hy4.le
  have h7 := radial_le hX h5 h6 hy₁ hvy₁
  have h7' := radial_le hX h5' h6' hy₂ hvy₂
  obtain ⟨c, hc, hcy, hcd⟩ := hball _ (h7.trans_lt hy1)
  obtain ⟨c', hc', hcy', hcd'⟩ := hball' _ (h7'.trans_lt hy2)
  refine (two_point hX (u := u) hy₁ hy₂ hs (by linarith) hc hc' hcy hcy' ?_ (hcd.le.trans h7) (hcd'.le.trans h7') hη).trans ?_
  · push_cast
    ring
  · rw [div_le_iff₀ hs]
    linarith

/-- The points with a parameter in `[α, β]` on a segment that meets no vertex and no 1-cell there lie in one 2-cell. -/
theorem same_cell [ProperSpace X] (hX : IsCAT0 X) {g : ℝ → X} {α β : ℝ} (hαβ : α ≤ β)
    (hg : ContinuousOn g (Set.Icc α β)) (hvert : ∀ t ∈ Set.Icc α β, g t ∉ 𝒞.vertex)
    (hedge : ∀ t ∈ Set.Icc α β, ∀ e, g t ∉ 𝒞.edgeSet e) : ∃ Q : 𝒞.Cell, ∀ t ∈ Set.Icc α β, g t ∈ 𝒞.cellSet Q := by
  have hopen : ∀ t ∈ Set.Icc α β, ∃ Q, g t ∈ 𝒞.chart Q '' interior (𝒞.poly Q) := by
    intro t ht
    rcases 𝒞.covers (g t) with h | ⟨e, h⟩ | ⟨Q, z, hz, hzt⟩
    · exact absurd h (hvert t ht)
    · exact absurd h (hedge t ht e)
    · refine ⟨Q, z, ?_, hzt⟩
      by_contra hint
      have hfr : g t ∈ 𝒞.chart Q '' frontier (𝒞.poly Q) := ⟨z, by rw [(isClosed_poly Q).frontier_eq]; exact ⟨hz, hint⟩, hzt⟩
      rw [𝒞.boundary Q] at hfr
      simp only [Set.mem_iUnion] at hfr
      obtain ⟨e, -, he⟩ := hfr
      exact hedge t ht e he
  have hα : α ∈ Set.Icc α β := ⟨le_rfl, hαβ⟩
  obtain ⟨Q, hQ⟩ := hopen α hα
  refine ⟨Q, fun t ht => ?_⟩
  have hsub : g '' Set.Icc α β ⊆ 𝒞.chart Q '' interior (𝒞.poly Q) := by
    refine IsPreconnected.subset_left_of_subset_union (𝒞.isOpen_openCell hX Q)
      (v := ⋃ (Q' : 𝒞.Cell) (_ : Q' ≠ Q), 𝒞.chart Q' '' interior (𝒞.poly Q'))
      (isOpen_iUnion fun Q' => isOpen_iUnion fun _ => 𝒞.isOpen_openCell hX Q') ?_ ?_ ⟨g α, ⟨α, hα, rfl⟩, hQ⟩
      (isPreconnected_Icc.image g hg)
    · rw [Set.disjoint_left]
      intro z hz hz'
      simp only [Set.mem_iUnion] at hz'
      obtain ⟨Q', hne, hz'⟩ := hz'
      exact hne ((𝒞.open_cell Q z hz).2.2 Q' (Set.image_mono interior_subset hz'))
    · rintro _ ⟨r, hr, rfl⟩
      obtain ⟨Q', hQ'⟩ := hopen r hr
      by_cases hne : Q' = Q
      · exact Or.inl (hne ▸ hQ')
      · exact Or.inr (Set.mem_iUnion.2 ⟨Q', Set.mem_iUnion.2 ⟨hne, hQ'⟩⟩)
  exact Set.image_mono interior_subset (hsub ⟨t, ht, rfl⟩)

/-- The defect after a point where the segment `[v, x]` enters a 1-cell. -/
theorem near_edge [ProperSpace X] (hX : IsCAT0 X) {e : 𝒞.Edge} {v q x : X} (hq : q ∈ seg v x)
    (h : 𝒞.StartsInEdge e q x) {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) :
    ∃ t, dist v q < t ∧ t < dist v q + σ ∧ t < dist v x ∧ ∀ᶠ y in 𝓝 x, ∀ y' ∈ seg v y, dist v y' = t →
      ∀ η, 𝒞.HasDefect y' y η → η ≤ ρ := by
  obtain ⟨hqe, z, hze, hzq, hzx⟩ := h
  have hD : 0 < dist q z := dist_pos.2 hzq.symm
  obtain ⟨hzv, hvz⟩ := seg_right hq hzx
  have hzx' := dist_le hzv
  -- an inner point `m` of the 1-cell
  obtain ⟨r, hr, hrσ, hrD⟩ : ∃ r : ℝ, 0 < r ∧ r < σ ∧ r + r ≤ dist q z :=
    ⟨min σ (dist q z) / 2, by positivity, by linarith [min_le_left σ (dist q z)], by linarith [min_le_right σ (dist q z)]⟩
  obtain ⟨m, hm, hqm⟩ := exists_radius hX hr.le (show r ≤ dist q z by linarith)
  have hme : m ∈ 𝒞.edgeSet e := seg_convex hX hqe hze hm
  have hmq : m ≠ q := fun h0 => by rw [h0, dist_self] at hqm; linarith
  have hmz : m ≠ z := fun h0 => by rw [h0] at hqm; linarith
  have hm1 : m ≠ 𝒞.fst e := fun h0 => by
    rcases end_eq hX hqe hze (h0 ▸ hm) with h1 | h1
    · exact hmq (h0.trans h1)
    · exact hmz (h0.trans h1)
  have hm2 : m ≠ 𝒞.snd e := fun h0 => by
    have hqe' := hqe
    have hze' := hze
    rw [edgeSet, seg_comm] at hqe' hze'
    rcases end_eq hX hqe' hze' (h0 ▸ hm) with h1 | h1
    · exact hmq (h0.trans h1)
    · exact hmz (h0.trans h1)
  obtain ⟨hmv, hmuniq⟩ := 𝒞.open_edge e m hme hm1 hm2
  obtain ⟨hmx, hvm⟩ := seg_right hq (seg_left hzx hm).1
  rw [hqm] at hvm
  obtain ⟨ε, hε, hstar⟩ := 𝒞.exists_star hX m
  -- the window
  obtain ⟨δ, hδ, hδε, hδr⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε / 2 ∧ δ ≤ r / 2 :=
    ⟨min (ε / 2) (r / 2), by positivity, min_le_left _ _, min_le_right _ _⟩
  have hq0 : 0 ≤ dist v q := dist_nonneg
  refine ⟨dist v m - δ, by linarith, by linarith, by linarith, ?_⟩
  filter_upwards [ev_dist_lt x (show 0 < ε / 2 by positivity), ev_dist_lt x (show 0 < ρ * δ / 4 by positivity),
    ev_lt_dist (show dist v m + δ < dist v x by linarith)] with y hy1 hy2 hy3 y' hy' hvy' η hη
  obtain ⟨g, hgc, hg⟩ := exists_path hX v y
  have hW : ∀ t ∈ Set.Icc (dist v m - δ) (dist v m + δ), t ∈ Set.Icc 0 (dist v y) := fun t ht =>
    ⟨by linarith [ht.1], ht.2.trans hy3.le⟩
  -- the points of the window are near `m`
  have hx : ∀ t ∈ Set.Icc (dist v m - δ) (dist v m + δ), ∃ p ∈ seg v x, dist v p = t ∧ p ∈ 𝒞.edgeSet e ∧
      dist p (g t) ≤ dist x y ∧ dist m p ≤ δ := by
    intro t ht
    obtain ⟨p, hp, hvp⟩ := exists_radius hX (p := v) (y := x) (hW t ht).1 (by linarith [ht.2])
    refine ⟨p, hp, hvp, ?_, ?_, ?_⟩
    · exact seg_convex hX hqe hze (mem_between hX hq hp hzv (by linarith [ht.1]) (by linarith [ht.2]))
    · exact radial_le hX hp hvp (hg t (hW t ht)).1 (hg t (hW t ht)).2
    · rw [dist_eq hX hmx hp, hvp, abs_le]
      constructor <;> linarith [ht.1, ht.2]
  have hnear : ∀ t ∈ Set.Icc (dist v m - δ) (dist v m + δ), dist m (g t) < ε := by
    intro t ht
    obtain ⟨p, -, -, -, h1, h2⟩ := hx t ht
    linarith [dist_triangle m p (g t)]
  have hvert : ∀ t ∈ Set.Icc (dist v m - δ) (dist v m + δ), g t ∉ 𝒞.vertex := fun t ht h0 =>
    hmv ((hstar _ (hnear t ht)).1 h0 ▸ h0)
  have hedge : ∀ t ∈ Set.Icc (dist v m - δ) (dist v m + δ), ∀ e', g t ∈ 𝒞.edgeSet e' → e' = e := fun t ht e' h0 =>
    hmuniq e' ((hstar _ (hnear t ht)).2.1 e' h0)
  have hy'0 : dist v m - δ ∈ Set.Icc (dist v m - δ) (dist v m + δ) := ⟨le_rfl, by linarith⟩
  -- the defect is constant in the window
  have hconst : ∀ t ∈ Set.Icc (dist v m - δ) (dist v m + δ), ∀ η', 𝒞.HasDefect (g t) y η' → η = η' := by
    intro t ht η' hη'
    obtain ⟨h1, h2⟩ := hg t (hW t ht)
    refine hη.transport 𝒞 hX hy' h1 (fun h0 => ?_) (by rw [hvy', h2]; exact ht.1) (fun q' hq' h3 h4 => ?_) hη'
    · rw [h0] at h2
      linarith [ht.2]
    · rw [hvy'] at h3
      rw [h2] at h4
      have h5 : dist v q' ∈ Set.Icc (dist v m - δ) (dist v m + δ) := ⟨h3.le, h4.trans ht.2⟩
      obtain ⟨h6, h7⟩ := hg _ (hW _ h5)
      rw [point_unique hX hq' h6 h7.symm]
      exact hvert _ h5
  by_contra hcon
  push Not at hcon
  have hno : ∀ t ∈ Set.Icc (dist v m - δ) (dist v m + δ), ∀ e', ¬ 𝒞.StartsInEdge e' (g t) y := fun t ht e' h0 => by
    have := hconst t ht 0 (Or.inl ⟨⟨e', h0⟩, rfl⟩)
    linarith
  have htwo : ∀ t ∈ Set.Icc (dist v m - δ) (dist v m + δ), ∀ t' ∈ Set.Icc (dist v m - δ) (dist v m + δ), t < t' →
      g t ∈ 𝒞.edgeSet e → g t' ∈ 𝒞.edgeSet e → False := by
    intro t ht t' ht' htt h1 h2
    obtain ⟨h3, h4⟩ := hg t (hW t ht)
    obtain ⟨h5, h6⟩ := hg t' (hW t' ht')
    refine hno t ht e ⟨h1, g t', h2, fun h0 => ?_, (seg_order hX h3 h5 (by rw [h4, h6]; exact htt.le)).2 |> fun h7 => h7⟩
    rw [h0, h4] at h6
    linarith
  -- one half of the window does not meet the 1-cell
  obtain ⟨α, hα, hαe⟩ : ∃ α, (∀ t ∈ Set.Icc α (α + δ / 2), t ∈ Set.Icc (dist v m - δ) (dist v m + δ)) ∧
      ∀ t ∈ Set.Icc α (α + δ / 2), g t ∉ 𝒞.edgeSet e := by
    by_cases hc : ∃ t ∈ Set.Icc (dist v m - δ) (dist v m - δ + δ / 2), g t ∈ 𝒞.edgeSet e
    · obtain ⟨t, ht, hte⟩ := hc
      have hsub : ∀ t ∈ Set.Icc (dist v m + δ / 2) (dist v m + δ / 2 + δ / 2),
          t ∈ Set.Icc (dist v m - δ) (dist v m + δ) := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact ⟨dist v m + δ / 2, hsub, fun t' ht' h0 =>
        htwo t ⟨ht.1, by linarith [ht.2]⟩ t' (hsub t' ht') (by linarith [ht.2, ht'.1]) hte h0⟩
    · push Not at hc
      exact ⟨dist v m - δ, fun t ht => ⟨ht.1, by linarith [ht.2]⟩, hc⟩
  have hδ2 : 0 < δ / 2 := by positivity
  obtain ⟨Q, hQ⟩ := same_cell hX (𝒞 := 𝒞) (g := g) (α := α) (β := α + δ / 2) (by linarith)
    (hgc.mono fun t ht => hW t (hα t ht)) (fun t ht => hvert t (hα t ht))
    (fun t ht e' h0 => hαe t ht (hedge t (hα t ht) e' h0 ▸ h0))
  have h1 : α ∈ Set.Icc α (α + δ / 2) := ⟨le_rfl, by linarith⟩
  have h2 : α + δ / 2 ∈ Set.Icc α (α + δ / 2) := ⟨by linarith, le_rfl⟩
  -- the 1-cell is in the boundary of `Q`
  have hbd : e ∈ 𝒞.bd Q := by
    obtain ⟨c, hc, hcm⟩ := (hstar _ (hnear α (hα α h1))).2.2 Q (hQ α h1)
    have hfr : m ∈ 𝒞.chart Q '' frontier (𝒞.poly Q) := by
      refine ⟨c, ?_, hcm⟩
      rw [(isClosed_poly Q).frontier_eq]
      exact ⟨hc, fun hint => (𝒞.open_cell Q m ⟨c, hint, hcm⟩).2.1 e hme⟩
    rw [𝒞.boundary Q] at hfr
    simp only [Set.mem_iUnion] at hfr
    obtain ⟨e', he', hme'⟩ := hfr
    exact hmuniq e' hme' ▸ he'
  have hsub : ∀ p ∈ 𝒞.edgeSet e, ∃ c ∈ 𝒞.poly Q, 𝒞.chart Q c = p := by
    intro p hp
    have hfr : p ∈ 𝒞.chart Q '' frontier (𝒞.poly Q) := by
      rw [𝒞.boundary Q]
      simp only [Set.mem_iUnion]
      exact ⟨e, hbd, hp⟩
    obtain ⟨c, hc, hcp⟩ := hfr
    exact ⟨c, (isClosed_poly Q).frontier_subset hc, hcp⟩
  obtain ⟨p₁, hp₁, hvp₁, hpe₁, hpg₁, -⟩ := hx α (hα α h1)
  obtain ⟨p₂, hp₂, hvp₂, hpe₂, hpg₂, -⟩ := hx _ (hα _ h2)
  obtain ⟨c₁, hc₁, hcp₁⟩ := hsub p₁ hpe₁
  obtain ⟨c₂, hc₂, hcp₂⟩ := hsub p₂ hpe₂
  obtain ⟨b₁, hb₁, hbg₁⟩ := hQ α h1
  obtain ⟨b₂, hb₂, hbg₂⟩ := hQ _ h2
  obtain ⟨hg₁, hvg₁⟩ := hg α (hW _ (hα _ h1))
  obtain ⟨hg₂, hvg₂⟩ := hg _ (hW _ (hα _ h2))
  have hcc : ‖c₂ - c₁‖ = δ / 2 := by
    rw [← dist_eq_norm, dist_comm, ← 𝒞.isometric Q c₁ hc₁ c₂ hc₂, hcp₁, hcp₂, dist_eq hX hp₁ hp₂, hvp₁, hvp₂,
      abs_sub_comm, abs_of_nonneg] <;> linarith
  have hflat : 𝒞.FlatDir Q ((‖c₂ - c₁‖⁻¹ : ℝ) • (c₂ - c₁)) := by
    refine FlatDir.edge Q e c₁ c₂ hbd hc₁ hc₂ (fun h0 => ?_) (hcp₁ ▸ hpe₁) (hcp₂ ▸ hpe₂)
    rw [h0, sub_self, norm_zero] at hcc
    linarith
  have hgy : g α ≠ y := fun h0 => by
    rw [h0] at hvg₁
    linarith [(hα α h1).2]
  obtain ⟨η', hη'⟩ := 𝒞.exists_hasDefect hX hgy
  have h3 := two_point hX (l := δ / 2) (κ := dist x y) (u := (‖c₂ - c₁‖⁻¹ : ℝ) • (c₂ - c₁)) (c₁ := c₁) (c₂ := c₂) hg₁ hg₂
    hδ2 (by rw [hvg₁, hvg₂]) hb₁ hb₂ hbg₁ hbg₂ ?_ ?_ ?_ hη'
  · rw [Metric.infDist_zero_of_mem (show _ ∈ {u' | 𝒞.ChosenDir Q u'} from hflat.chosen), sub_zero,
      ← hconst α (hα α h1) η' hη', le_div_iff₀ hδ2] at h3
    have h4 := mul_le_mul_of_nonneg_right (le_abs_self η) hδ2.le
    have h5 := mul_lt_mul_of_pos_right hcon hδ2
    linarith
  · rw [hcc, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hδ2.ne', Complex.ofReal_one, one_mul]
  · rw [← dist_eq_norm, dist_comm, ← 𝒞.isometric Q c₁ hc₁ b₁ hb₁, hcp₁, hbg₁]
    exact hpg₁
  · rw [← dist_eq_norm, dist_comm, ← 𝒞.isometric Q c₂ hc₂ b₂ hb₂, hcp₂, hbg₂]
    exact hpg₂

/-- The defect after a point where the segment `[v, x]` runs in a chosen direction. -/
theorem near_chosen [ProperSpace X] (hX : IsCAT0 X) {v q x : X} (hq : q ∈ seg v x)
    (h : 𝒞.StartsChosen q x) {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) :
    ∃ t, dist v q < t ∧ t < dist v q + σ ∧ t < dist v x ∧ ∀ᶠ y in 𝓝 x, ∀ y' ∈ seg v y, dist v y' = t →
      ∀ η, 𝒞.HasDefect y' y η → η ≤ ρ := by
  by_cases he : ∃ e, 𝒞.StartsInEdge e q x
  · obtain ⟨e, he⟩ := he
    exact near_edge hX hq he hρ hσ
  · rcases h with h | ⟨P, a, u, h, hu⟩
    · exact absurd h he
    push Not at he
    obtain ⟨t, h1, h2, h3, h4⟩ := near_cell hX hq h he hρ hσ
    refine ⟨t, h1, h2, h3, ?_⟩
    filter_upwards [h4] with y hy y' hy' hvy' η hη
    have h5 := hy y' hy' hvy' η hη
    rw [Metric.infDist_zero_of_mem (show u ∈ {u' | 𝒞.ChosenDir P u'} from hu), sub_zero] at h5
    exact (le_abs_self η).trans h5

/-- If `[v, x]` changes at `w` from chosen directions to the direction `u` that is not chosen, then all segments from `v` with an
end near `x` pass through `w`. -/
theorem through [ProperSpace X] (hX : IsCAT0 X) (hfin : 𝒞.HasFiniteHolonomy) {P : 𝒞.Cell} {a u : ℂ} {v w x : X}
    (hw : w ∈ seg v x) (hwv : w ≠ v) (h : 𝒞.StartsInCell P a u w x) (he : ¬ 𝒞.StartsChosen w x)
    (hbefore : ∀ q ∈ seg v x, dist v q < dist v w → 𝒞.StartsChosen q x) : ∀ᶠ y in 𝓝 x, w ∈ seg v y := by
  have hτ : 0 < dist v w := dist_pos.2 hwv.symm
  have hdef : 𝒞.HasDefect w x (Metric.infDist u {u' | 𝒞.ChosenDir P u'}) := Or.inr ⟨P, a, u, h, rfl⟩
  have hη₀ : 0 < Metric.infDist u {u' | 𝒞.ChosenDir P u'} :=
    lt_of_le_of_ne Metric.infDist_nonneg fun h0 => he ((hdef.eq_zero_iff 𝒞 hX hfin).1 h0.symm)
  set η₀ := Metric.infDist u {u' | 𝒞.ChosenDir P u'}
  obtain ⟨ε, hε, hstar⟩ := 𝒞.exists_star hX w
  obtain ⟨σ, hσ, hσε, hστ⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ≤ ε / 2 ∧ σ ≤ dist v w :=
    ⟨min (ε / 2) (dist v w), by positivity, min_le_left _ _, min_le_right _ _⟩
  have hρ : 0 < η₀ / 3 := by positivity
  have hwx := dist_le hw
  obtain ⟨q, hq, hvq⟩ := exists_radius hX (p := v) (y := x) (r := dist v w - σ) (by linarith) (by linarith)
  obtain ⟨t₁, h1, h2, h3, h4⟩ := near_chosen hX hq (hbefore q hq (by linarith)) hρ hσ
  obtain ⟨t₂, h5, h6, h7, h8⟩ := near_cell hX hw h (fun e h0 => he (Or.inl ⟨e, h0⟩)) hρ hσ
  have ht₁ : 0 ≤ t₁ := dist_nonneg.trans h1.le
  have ht₂ : 0 ≤ t₂ := dist_nonneg.trans h5.le
  filter_upwards [h4, h8, ev_dist_lt x (show 0 < ε / 2 by positivity), ev_lt_dist h3, ev_lt_dist h7] with y hy1 hy2 hy3 hy4 hy5
  by_contra hcon
  obtain ⟨y₁, hy₁, hvy₁⟩ := exists_radius hX ht₁ hy4.le
  obtain ⟨y₂, hy₂, hvy₂⟩ := exists_radius hX ht₂ hy5.le
  have hne₁ : y₁ ≠ y := fun h0 => by rw [h0] at hvy₁; linarith
  have hne₂ : y₂ ≠ y := fun h0 => by rw [h0] at hvy₂; linarith
  obtain ⟨η₁, hη₁⟩ := 𝒞.exists_hasDefect hX hne₁
  obtain ⟨η₂, hη₂⟩ := 𝒞.exists_hasDefect hX hne₂
  have h9 : η₁ = η₂ := by
    refine hη₁.transport 𝒞 hX hy₁ hy₂ hne₂ (by linarith) (fun q' hq' h10 h11 h12 => hcon ?_) hη₂
    obtain ⟨p, hp, hvp⟩ := exists_radius hX (p := v) (y := x) (r := dist v q') dist_nonneg (by linarith)
    have h13 := radial_le hX hp hvp hq' rfl
    have h14 : dist w p ≤ σ := by
      rw [dist_eq hX hw hp, hvp, abs_le]
      constructor <;> linarith
    have h15 : q' = w := (hstar q' (by linarith [dist_triangle w p q'])).1 h12
    exact h15 ▸ hq'
  have h10 := hy1 y₁ hy₁ hvy₁ η₁ hη₁
  have h11 := (abs_le.1 (hy2 y₂ hy₂ hvy₂ η₂ hη₂)).1
  linarith

/-! ### Sectors of 45 degrees -/

/-- The open sector of 45 degrees that contains `c`, for `c` on none of the eight boundary rays. -/
noncomputable def oct (c : ℂ) : Prop × Prop × Prop := (0 < c.re, 0 < c.im, |c.im| < |c.re|)

/-- `c` is on none of the eight boundary rays. -/
def Generic (c : ℂ) : Prop := c.re ≠ 0 ∧ c.im ≠ 0 ∧ |c.im| ≠ |c.re|

theorem sq_add_sq {c : ℂ} (hc : ‖c‖ = 1) : c.re ^ 2 + c.im ^ 2 = 1 := by
  have h := Complex.sq_norm c
  rw [hc, Complex.normSq_apply] at h
  linarith

theorem sector_aux {p q p' q' : ℝ} (hp : 0 < p) (hq : 0 < q) (hp' : 0 < p') (hq' : 0 < q') (h : p ^ 2 + q ^ 2 = 1)
    (h' : p' ^ 2 + q' ^ 2 = 1) (hqp : q < p) (hqp' : q' < p') : 7 / 10 ≤ p * p' + q * q' := by
  have h1 : 0 ≤ (p * p' + q * q') - (p * q' - q * p') := by
    have : 0 ≤ p * (p' - q') := mul_nonneg hp.le (by linarith)
    have : 0 ≤ q * (q' + p') := by positivity
    linarith
  have h2 : 0 ≤ (p * p' + q * q') + (p * q' - q * p') := by
    have : 0 ≤ p' * (p - q) := mul_nonneg hp'.le (by linarith)
    have : 0 ≤ q' * (q + p) := by positivity
    linarith
  have h3 := mul_nonneg h1 h2
  have h4 : (p * p' + q * q') ^ 2 + (p * q' - q * p') ^ 2 = 1 := by
    calc _ = (p ^ 2 + q ^ 2) * (p' ^ 2 + q' ^ 2) := by ring
      _ = 1 := by rw [h, h', one_mul]
  have h5 : 0 ≤ p * p' + q * q' := by positivity
  nlinarith

theorem mul_eq_abs {x x' : ℝ} (hx : x ≠ 0) (hx' : x' ≠ 0) (h : 0 < x ↔ 0 < x') : x * x' = |x| * |x'| := by
  rcases hx.lt_or_gt with h1 | h1
  · have h2 : x' < 0 := lt_of_le_of_ne (not_lt.1 fun h3 => absurd (h.2 h3) h1.not_gt) hx'
    rw [abs_of_neg h1, abs_of_neg h2]
    ring
  · rw [abs_of_pos h1, abs_of_pos (h.1 h1)]

/-- Two unit vectors in one sector. -/
theorem inner_oct {c c' : ℂ} (hc : ‖c‖ = 1) (hc' : ‖c'‖ = 1) (hg : Generic c) (hg' : Generic c') (h : oct c = oct c') :
    7 / 10 ≤ c.re * c'.re + c.im * c'.im := by
  simp only [oct, Prod.mk.injEq, eq_iff_iff] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h4 := sq_add_sq hc
  have h5 := sq_add_sq hc'
  rw [← sq_abs c.re, ← sq_abs c.im] at h4
  rw [← sq_abs c'.re, ← sq_abs c'.im] at h5
  rw [mul_eq_abs hg.1 hg'.1 h1, mul_eq_abs hg.2.1 hg'.2.1 h2]
  have p1 := abs_pos.2 hg.1
  have p2 := abs_pos.2 hg.2.1
  have p3 := abs_pos.2 hg'.1
  have p4 := abs_pos.2 hg'.2.1
  rcases hg.2.2.lt_or_gt with h6 | h6
  · exact sector_aux p1 p2 p3 p4 h4 h5 h6 (h3.1 h6)
  · have h7 : |c'.re| < |c'.im| := lt_of_le_of_ne (not_lt.1 fun h8 => absurd (h3.2 h8) h6.not_gt) hg'.2.2.symm
    have h8 := sector_aux p2 p1 p4 p3 (by linarith) (by linarith) h6 h7
    linarith

/-- The unit vectors on the boundary rays are the powers of the rotation by 45 degrees. -/
theorem eq_rot_pow {c : ℂ} (hc : ‖c‖ = 1) (hg : ¬ Generic c) : ∃ k < 8, rot ^ k = c := by
  have hrot : IsPrimitiveRoot rot 8 := by
    have h := Complex.isPrimitiveRoot_exp 8 (by norm_num)
    have h2 : rot = Complex.exp (2 * Real.pi * Complex.I / (8 : ℕ)) := by
      rw [rot]
      congr 1
      push_cast
      ring
    rwa [h2]
  refine hrot.eq_pow_of_pow_eq_one ?_
  have h1 := sq_add_sq hc
  have h2 : c ^ 2 = ((c.re ^ 2 - c.im ^ 2 : ℝ) : ℂ) + ((2 * (c.re * c.im) : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im c]
    push_cast
    linear_combination (c.im : ℂ) ^ 2 * Complex.I_sq
  have h3 : c ^ 4 = 1 ∨ c ^ 4 = -1 := by
    have h4 : c ^ 4 = (c ^ 2) ^ 2 := by ring
    rw [h4, h2]
    simp only [Generic, not_and_or, not_not] at hg
    rcases hg with h | h | h
    · left
      have h5 : c.im ^ 2 = 1 := by rw [h] at h1; linarith
      rw [h, h5]
      norm_num
    · left
      have h5 : c.re ^ 2 = 1 := by rw [h] at h1; linarith
      rw [h, h5]
      norm_num
    · right
      have h5 : c.im ^ 2 = c.re ^ 2 := (sq_eq_sq_iff_abs_eq_abs _ _).2 h
      have h6 : (2 * (c.re * c.im)) ^ 2 = 1 := by
        have h7 : c.re ^ 2 = 1 / 2 := by linarith
        calc _ = 4 * (c.re ^ 2 * c.im ^ 2) := by ring
          _ = 1 := by rw [h5, h7]; norm_num
      rw [h5, sub_self, Complex.ofReal_zero, zero_add, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, h6]
      norm_num
  have h4 : c ^ 8 = (c ^ 4) ^ 2 := by ring
  rw [h4]
  rcases h3 with h | h <;> rw [h] <;> norm_num

theorem ev_oct {c : ℂ} (hg : Generic c) : ∀ᶠ c' in 𝓝 c, Generic c' ∧ oct c' = oct c := by
  have hsgn : ∀ {f : ℂ → ℝ}, Continuous f → f c ≠ 0 → ∀ᶠ c' in 𝓝 c, f c' ≠ 0 ∧ (0 < f c' ↔ 0 < f c) := by
    intro f hf h0
    rcases h0.lt_or_gt with h | h
    · filter_upwards [hf.continuousAt.eventually (gt_mem_nhds h)] with c' hc'
      exact ⟨hc'.ne, iff_of_false hc'.not_gt h.not_gt⟩
    · filter_upwards [hf.continuousAt.eventually (lt_mem_nhds h)] with c' hc'
      exact ⟨hc'.ne', iff_of_true hc' h⟩
  filter_upwards [hsgn Complex.continuous_re hg.1, hsgn Complex.continuous_im hg.2.1,
    hsgn (f := fun c' => |c'.re| - |c'.im|) (by fun_prop) (sub_ne_zero.2 hg.2.2.symm)] with c' h1 h2 h3
  refine ⟨⟨h1.1, h2.1, (sub_ne_zero.1 h3.1).symm⟩, ?_⟩
  have h4 := h3.2
  simp only [sub_pos] at h4
  simp only [oct, h1.2, h2.2, h4]

/-! ### The labels -/

/-- A flat direction of every 2-cell. -/
noncomputable def base (P : 𝒞.Cell) : ℂ := Classical.choose (𝒞.exists_flatDir P)

theorem base_flat (P : 𝒞.Cell) : 𝒞.FlatDir P (base P) := Classical.choose_spec (𝒞.exists_flatDir P)

theorem norm_base (P : 𝒞.Cell) : ‖base P‖ = 1 := (base_flat P).chosen.norm_eq

/-- The direction `u` relative to the base direction. -/
noncomputable def rel (P : 𝒞.Cell) (u : ℂ) : ℂ := u * (starRingEnd ℂ) (base P)

theorem norm_rel (P : 𝒞.Cell) {u : ℂ} (hu : ‖u‖ = 1) : ‖rel P u‖ = 1 := by
  rw [rel, norm_mul, RCLike.norm_conj, norm_base, hu, one_mul]

theorem generic_rel {P : 𝒞.Cell} {u : ℂ} (hu : ‖u‖ = 1) (h : ¬ 𝒞.ChosenDir P u) : Generic (rel P u) := by
  by_contra hg
  obtain ⟨k, -, hk⟩ := eq_rot_pow (norm_rel P hu) hg
  refine h ?_
  have h1 : u = rot ^ k * base P := by
    rw [hk, rel, mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_base]
    norm_num
  rw [h1]
  exact (base_flat P).chosen.rot 𝒞 k

theorem inner_rel (P : 𝒞.Cell) (u u' : ℂ) :
    (rel P u).re * (rel P u').re + (rel P u).im * (rel P u').im = u.re * u'.re + u.im * u'.im := by
  have h := sq_add_sq (norm_base P)
  simp only [rel, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  linear_combination (u.re * u'.re + u.im * u'.im) * h

/-- `[v, x]` runs in chosen directions up to `q`, and not at `q`. -/
def Exit (𝒞 : PolygonalComplex X) (v x q : X) : Prop :=
  q ∈ seg v x ∧ q ≠ x ∧ ¬ 𝒞.StartsChosen q x ∧ ∀ q' ∈ seg v x, dist v q' < dist v q → 𝒞.StartsChosen q' x

theorem Exit.unique (hX : IsCAT0 X) {v x q q' : X} (h : Exit 𝒞 v x q) (h' : Exit 𝒞 v x q') : q = q' := by
  rcases lt_trichotomy (dist v q) (dist v q') with h1 | h1 | h1
  · exact absurd (h'.2.2.2 q h.1 h1) h.2.2.1
  · exact point_unique hX h.1 h'.1 h1
  · exact absurd (h.2.2.2 q' h'.1 h1) h'.2.2.1

theorem exists_exit (hX : IsCAT0 X) {v x : X} (hx : x ∉ dirTree 𝒞.StartsChosen v) : ∃ q, Exit 𝒞 v x q := by
  have hx' : ∃ q ∈ seg v x, q ≠ x ∧ ¬ 𝒞.StartsChosen q x := by
    by_contra hcon
    push Not at hcon
    exact hx hcon
  obtain ⟨q₀, hq₀, hq₀x, hq₀c⟩ := hx'
  set B : Set ℝ := {t | ∃ q ∈ seg v x, q ≠ x ∧ ¬ 𝒞.StartsChosen q x ∧ dist v q = t} with hB
  have hne : B.Nonempty := ⟨_, q₀, hq₀, hq₀x, hq₀c, rfl⟩
  have hbdd : BddBelow B := ⟨0, by rintro _ ⟨q, -, -, -, rfl⟩; exact dist_nonneg⟩
  have h0 : 0 ≤ sInf B := le_csInf hne (by rintro _ ⟨q, -, -, -, rfl⟩; exact dist_nonneg)
  have h1 : sInf B ≤ dist v q₀ := csInf_le hbdd ⟨q₀, hq₀, hq₀x, hq₀c, rfl⟩
  have h2 : dist v q₀ < dist v x := by
    have h3 := dist_add hq₀
    have h4 : 0 < dist q₀ x := dist_pos.2 hq₀x
    linarith
  obtain ⟨q, hq, hvq⟩ := exists_radius hX h0 (h1.trans h2.le)
  refine ⟨q, hq, fun h3 => ?_, fun h3 => ?_, fun q' hq' h3 => ?_⟩
  · rw [h3] at hvq
    linarith
  · obtain ⟨z, hz, hzq, hzc⟩ := chosen_next hX h3
    have hqz : 0 < dist q z := dist_pos.2 hzq.symm
    obtain ⟨hzv, hvz⟩ := seg_right hq hz
    have h4 : sInf B + dist q z ≤ sInf B := by
      refine le_csInf hne ?_
      rintro _ ⟨q', hq', hq'x, hq'c, rfl⟩
      by_contra hcon
      push Not at hcon
      have h5 : sInf B ≤ dist v q' := csInf_le hbdd ⟨q', hq', hq'x, hq'c, rfl⟩
      refine hq'c (hzc q' (mem_between hX hq hq' hzv (by rwa [hvq]) (by linarith)) fun h6 => ?_)
      rw [h6] at hcon
      linarith
    linarith
  · by_contra hcon
    have h4 : dist v q' ∈ B := by
      refine ⟨q', hq', fun h5 => ?_, hcon, rfl⟩
      rw [h5] at h3
      linarith
    linarith [csInf_le hbdd h4]

theorem starts_ne (hX : IsCAT0 X) {P : 𝒞.Cell} {a u : ℂ} {q z : X} (h : 𝒞.StartsInCell P a u q z) : q ≠ z := by
  rintro rfl
  obtain ⟨s, hs, hsp⟩ := param hX h
  obtain ⟨-, h1, h2⟩ := hsp s hs.le le_rfl
  have h3 := dist_le h1
  rw [h2, dist_self] at h3
  linarith

/-- The start of a segment that does not start in a chosen direction. -/
theorem start_of_not_chosen [ProperSpace X] (hX : IsCAT0 X) {q x : X} (hne : q ≠ x) (h : ¬ 𝒞.StartsChosen q x) :
    ∃ P a u, 𝒞.StartsInCell P a u q x ∧ (∀ e, ¬ 𝒞.StartsInEdge e q x) ∧ ¬ 𝒞.ChosenDir P u := by
  have he : ∀ e, ¬ 𝒞.StartsInEdge e q x := fun e h0 => h (Or.inl ⟨e, h0⟩)
  rcases 𝒞.exists_start hX hne with ⟨e, h0⟩ | ⟨P, a, u, h0⟩
  · exact absurd h0 (he e)
  · exact ⟨P, a, u, h0, he, fun hu => h (Or.inr ⟨P, a, u, h0, hu⟩)⟩

theorem not_chosen_of_start [ProperSpace X] (hX : IsCAT0 X) {P : 𝒞.Cell} {a u : ℂ} {q x : X}
    (h : 𝒞.StartsInCell P a u q x) (hu : ¬ 𝒞.ChosenDir P u) : ¬ 𝒞.StartsChosen q x := by
  have he : ∀ e, ¬ 𝒞.StartsInEdge e q x := fun e h0 => hu (𝒞.flatDir_of_starts hX h (Or.inl ⟨e, h0⟩)).1.chosen
  rintro (⟨e, h0⟩ | ⟨P', a', u', h', hu'⟩)
  · exact he e h0
  · obtain ⟨rfl, -, rfl⟩ := cell_unique' hX h h' he
    exact hu hu'

/-- The start in a direction that is not chosen is stable. -/
theorem near_start' [ProperSpace X] (hX : IsCAT0 X) (hfin : 𝒞.HasFiniteHolonomy) {P : 𝒞.Cell} {a u : ℂ} {q x : X}
    (h : 𝒞.StartsInCell P a u q x) (hu : ¬ 𝒞.ChosenDir P u) :
    ∀ᶠ y in 𝓝 x, ∃ u', 𝒞.StartsInCell P a u' q y ∧ ¬ 𝒞.ChosenDir P u' ∧ oct (rel P u') = oct (rel P u) := by
  have he : ∀ e, ¬ 𝒞.StartsInEdge e q x := fun e h0 => hu (𝒞.flatDir_of_starts hX h (Or.inl ⟨e, h0⟩)).1.chosen
  have h1 : ∀ᶠ u' in 𝓝 u, ¬ 𝒞.ChosenDir P u' := (𝒞.finite_chosenDir hfin P).isClosed.isOpen_compl.mem_nhds hu
  have hcont : Continuous fun u' : ℂ => rel P u' := continuous_id.mul continuous_const
  have h2 : ∀ᶠ u' in 𝓝 u, oct (rel P u') = oct (rel P u) :=
    (hcont.continuousAt.eventually (ev_oct (generic_rel h.1 hu))).mono fun _ h3 => h3.2
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  filter_upwards [near_start hX h he hρ] with y ⟨u', h3, h4⟩
  obtain ⟨h5, h6⟩ := hball (show dist u' u < ρ by rwa [dist_eq_norm])
  exact ⟨u', h3, h5, h6⟩

/-- `i` is a label of `x`: the exit point if it is not `v`, and otherwise the 2-cell and the sector of the direction. -/
def IsLabel (𝒞 : PolygonalComplex X) (v x : X) (i : X × Option (𝒞.Cell × (Prop × Prop × Prop))) : Prop :=
  (∃ q, q ≠ v ∧ Exit 𝒞 v x q ∧ i = (q, none)) ∨
    ∃ P a u, 𝒞.StartsInCell P a u v x ∧ ¬ 𝒞.ChosenDir P u ∧ i = (v, some (P, oct (rel P u)))

theorem exists_isLabel [ProperSpace X] (hX : IsCAT0 X) {v x : X} (hx : x ∉ dirTree 𝒞.StartsChosen v) :
    ∃ i, IsLabel 𝒞 v x i := by
  obtain ⟨q, hq⟩ := exists_exit hX hx
  by_cases hqv : q = v
  · subst hqv
    obtain ⟨P, a, u, h, -, hu⟩ := start_of_not_chosen hX hq.2.1 hq.2.2.1
    exact ⟨_, Or.inr ⟨P, a, u, h, hu, rfl⟩⟩
  · exact ⟨_, Or.inl ⟨q, hqv, hq, rfl⟩⟩

theorem IsLabel.notMem [ProperSpace X] (hX : IsCAT0 X) {v x : X} {i} (h : IsLabel 𝒞 v x i) :
    x ∉ dirTree 𝒞.StartsChosen v := by
  intro hx
  rcases h with ⟨q, -, hq, -⟩ | ⟨P, a, u, h, hu, -⟩
  · exact hq.2.2.1 (hx q hq.1 hq.2.1)
  · exact not_chosen_of_start hX h hu (hx v (left_mem _ _) (starts_ne hX h))

theorem IsLabel.unique [ProperSpace X] (hX : IsCAT0 X) {v x : X} {i j} (h : IsLabel 𝒞 v x i) (h' : IsLabel 𝒞 v x j) :
    i = j := by
  have hmix : ∀ {q P a u}, q ≠ v → Exit 𝒞 v x q → 𝒞.StartsInCell P a u v x → ¬ 𝒞.ChosenDir P u → False :=
    fun hqv hq h hu => not_chosen_of_start hX h hu
      (hq.2.2.2 v (left_mem _ _) (by rw [dist_self]; exact dist_pos.2 hqv.symm))
  rcases h with ⟨q, hqv, hq, rfl⟩ | ⟨P, a, u, h, hu, rfl⟩ <;> rcases h' with ⟨q', hqv', hq', rfl⟩ | ⟨P', a', u', h', hu', rfl⟩
  · rw [hq.unique hX hq']
  · exact (hmix hqv hq h' hu').elim
  · exact (hmix hqv' hq' h hu).elim
  · obtain ⟨rfl, -, rfl⟩ := cell_unique' hX h h' fun e h0 => not_chosen_of_start hX h hu (Or.inl ⟨e, h0⟩)
    rfl

theorem IsLabel.eventually [ProperSpace X] (hX : IsCAT0 X) (hfin : 𝒞.HasFiniteHolonomy) {v x : X} {i}
    (h : IsLabel 𝒞 v x i) : ∀ᶠ y in 𝓝 x, IsLabel 𝒞 v y i := by
  rcases h with ⟨w, hwv, ⟨hw, hwx, hwc, hbefore⟩, rfl⟩ | ⟨P, a, u, h, hu, rfl⟩
  · obtain ⟨P, a, u, h, -, hu⟩ := start_of_not_chosen hX hwx hwc
    filter_upwards [through hX hfin hw hwv h hwc hbefore, near_start' hX hfin h hu] with y hy ⟨u', h1, h2, _⟩
    refine Or.inl ⟨w, hwv, ⟨hy, starts_ne hX h1, not_chosen_of_start hX h1 h2, fun q hq hlt => ?_⟩, rfl⟩
    obtain ⟨h3, h4⟩ := seg_order hX hq hy hlt.le
    obtain ⟨h5, h6⟩ := seg_left hw h3
    have hne : w ≠ q := fun h0 => by rw [h0] at hlt; exact lt_irrefl _ hlt
    exact (germ hX h4 hne).2 ((germ hX h6 hne).1 (hbefore q h5 hlt))
  · filter_upwards [near_start' hX hfin h hu] with y ⟨u', h1, h2, h3⟩
    exact Or.inr ⟨P, a, u', h1, h2, by rw [h3]⟩

/-- For finitely many points with the same label some move of `v` decreases all distances. -/
theorem exists_move [ProperSpace X] (hX : IsCAT0 X) {v : X} {i} (S : Finset X) (hS : ∀ y ∈ S, IsLabel 𝒞 v y i) :
    ∃ (v' : X) (t : ℝ), 0 < t ∧ dist v v' ≤ t ∧ ∀ y ∈ S, dist v' y ≤ dist v y - 2 / 3 * t := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨v, 1, one_pos, by simp, by simp⟩
  rcases hS y₀ hy₀ with ⟨q, hqv, hq, rfl⟩ | ⟨P, a, u, h, hu, rfl⟩
  · have hpos : 0 < dist v q := dist_pos.2 hqv.symm
    refine ⟨q, dist v q, hpos, le_rfl, fun y hy => ?_⟩
    have hqy : q ∈ seg v y := by
      rcases hS y hy with ⟨q', -, hq', h1⟩ | ⟨P, a, u, -, -, h1⟩
      · obtain rfl : q = q' := congrArg Prod.fst h1
        exact hq'.1
      · exact absurd (congrArg Prod.snd h1) (by simp)
    linarith [dist_add hqy]
  · have hall : ∀ y ∈ S, ∃ u', 𝒞.StartsInCell P a u' v y ∧ 7 / 10 ≤ u.re * u'.re + u.im * u'.im := by
      intro y hy
      rcases hS y hy with ⟨q', -, -, h1⟩ | ⟨P', a', u', h', hu', h1⟩
      · exact absurd (congrArg Prod.snd h1) (by simp)
      · have h2 := congrArg Prod.snd h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h2
        obtain ⟨rfl, h3⟩ := h2
        obtain rfl : a = a' := chart_inj h.2.1 h'.2.1 (h.2.2.1.trans h'.2.2.1.symm)
        refine ⟨u', h', ?_⟩
        rw [← inner_rel P u u']
        exact inner_oct (norm_rel P h.1) (norm_rel P h'.1) (generic_rel h.1 hu) (generic_rel h'.1 hu') h3
    have hev : ∀ y ∈ S, ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), ∃ u' : ℂ, ‖u'‖ = 1 ∧ 7 / 10 ≤ u.re * u'.re + u.im * u'.im ∧
        a + (s : ℂ) * u' ∈ 𝒞.poly P ∧ 𝒞.chart P (a + (s : ℂ) * u') ∈ seg v y ∧
          dist v (𝒞.chart P (a + (s : ℂ) * u')) = s := by
      intro y hy
      obtain ⟨u', h', hin⟩ := hall y hy
      obtain ⟨s₀, hs₀, hsp⟩ := param hX h'
      filter_upwards [Ioo_mem_nhdsGT hs₀] with s hs
      exact ⟨u', h'.1, hin, hsp s hs.1.le hs.2.le⟩
    obtain ⟨s, hs, hspos⟩ := (((Filter.eventually_all_finset S).2 hev).and self_mem_nhdsWithin).exists
    replace hspos : 0 < s := hspos
    obtain ⟨s₀, hs₀, hsp⟩ := param hX h
    obtain ⟨t, ht, hts, hts₀⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ s / 20 ∧ t ≤ s₀ :=
      ⟨min (s / 20) s₀, by positivity, min_le_left _ _, min_le_right _ _⟩
    obtain ⟨h1, -, h2⟩ := hsp t ht.le hts₀
    refine ⟨𝒞.chart P (a + (t : ℂ) * u), t, ht, h2.le, fun y hy => ?_⟩
    obtain ⟨u', hu1, hin, h3, h4, h5⟩ := hs y hy
    have h6 := dist_add h4
    rw [h5] at h6
    have h7 : dist (𝒞.chart P (a + (t : ℂ) * u)) (𝒞.chart P (a + (s : ℂ) * u')) ≤ s - 2 / 3 * t := by
      rw [𝒞.isometric P _ h1 _ h3, dist_eq_norm]
      refine le_of_sq_le_sq ?_ (by linarith)
      have h8 := sq_add_sq h.1
      have h9 := sq_add_sq hu1
      have h10 : ‖a + (t : ℂ) * u - (a + (s : ℂ) * u')‖ ^ 2 = t ^ 2 - 2 * s * t * (u.re * u'.re + u.im * u'.im) + s ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
          Complex.im_ofReal_mul]
        linear_combination t ^ 2 * h8 + s ^ 2 * h9
      rw [h10]
      have h11 := mul_le_mul_of_nonneg_left hin (show 0 ≤ 2 * s * t by positivity)
      have h12 := mul_le_mul_of_nonneg_left hts ht.le
      nlinarith [mul_pos hspos ht]
    linarith [dist_triangle (𝒞.chart P (a + (t : ℂ) * u)) (𝒞.chart P (a + (s : ℂ) * u')) y]

end start

end PolyLabelsAux

namespace PolygonalComplex

universe u

variable {X : Type u} [MetricSpace X] (𝒞 : PolygonalComplex X)

theorem hasExitLabels_startsChosen [ProperSpace X] (hX : IsCAT0 X) (hfin : 𝒞.HasFiniteHolonomy) (v : X) :
    HasExitLabels 𝒞.StartsChosen v := by
  classical
  have hspec : ∀ x ∉ dirTree 𝒞.StartsChosen v, ∃ i, PolyLabelsAux.IsLabel 𝒞 v x i := fun x hx =>
    PolyLabelsAux.exists_isLabel hX hx
  let lab : X → X × Option (𝒞.Cell × (Prop × Prop × Prop)) := fun x =>
    if hx : ∃ i, PolyLabelsAux.IsLabel 𝒞 v x i then hx.choose else (v, none)
  have hlab : ∀ x i, PolyLabelsAux.IsLabel 𝒞 v x i → lab x = i := by
    intro x i hi
    have hx : ∃ i, PolyLabelsAux.IsLabel 𝒞 v x i := ⟨i, hi⟩
    have h1 : lab x = hx.choose := by
      simp only [lab]
      exact dite_eq_left hx
    rw [h1]
    exact hx.choose_spec.unique hX hi
  refine ⟨_, lab, fun x hx => ?_, fun i S hS => ?_⟩
  · obtain ⟨i, hi⟩ := hspec x hx
    filter_upwards [hi.eventually hX hfin] with y hy
    exact ⟨hy.notMem hX, by rw [hlab y i hy, hlab x i hi]⟩
  · refine PolyLabelsAux.exists_move (𝒞 := 𝒞) hX (i := i) S fun y hy => ?_
    obtain ⟨h1, h2⟩ := hS y hy
    obtain ⟨j, hj⟩ := hspec y h1
    rwa [← h2, hlab y j hj]

end PolygonalComplex

end BaumConnesCAT0
