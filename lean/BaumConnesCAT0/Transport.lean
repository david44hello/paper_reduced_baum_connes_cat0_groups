-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.EdgeCrossing
public import BaumConnesCAT0.FlatGap
public import BaumConnesCAT0.Proximity

/-!
# The direction of a geodesic changes only at vertices
-/

@[expose] public section

namespace BaumConnesCAT0.PolygonalComplex

universe u

variable {X : Type u} [MetricSpace X] (𝒞 : PolygonalComplex X)

/-- The segment `[q, z]` starts at `q` in a chosen direction, or in a 1-cell. -/
def StartsChosen (q z : X) : Prop :=
  (∃ e, 𝒞.StartsInEdge e q z) ∨ ∃ P a u, 𝒞.StartsInCell P a u q z ∧ 𝒞.ChosenDir P u

/-- `η` is the distance of the direction in which `[q, z]` starts at `q` from the chosen directions. -/
def HasDefect (q z : X) (η : ℝ) : Prop :=
  ((∃ e, 𝒞.StartsInEdge e q z) ∧ η = 0) ∨
    ∃ P a u, 𝒞.StartsInCell P a u q z ∧ η = Metric.infDist u {u' | 𝒞.ChosenDir P u'}

/-! ### Segments -/

omit 𝒞 in
theorem transport_seg_comm {x y q : X} (h : q ∈ seg x y) : q ∈ seg y x := by
  change dist y q + dist q x = dist y x
  have h1 : dist x q + dist q y = dist x y := h
  rw [dist_comm y q, dist_comm q x, dist_comm y x]
  linarith

omit 𝒞 in
/-- Segments are convex. -/
theorem transport_seg_convex (hX : IsCAT0 X) {p q x y w : X} (hx : x ∈ seg p q) (hy : y ∈ seg p q) (hw : w ∈ seg x y) :
    w ∈ seg p q := by
  wlog hle : dist p x ≤ dist p y generalizing x y
  · exact this hy hx (transport_seg_comm hw) (le_of_not_ge hle)
  obtain ⟨h1, -⟩ := ProximityAux.seg_order hX hx hy hle
  have h2 : dist x w + dist w y = dist x y := hw
  have h3 : dist p y + dist y q = dist p q := hy
  refine le_antisymm ?_ (dist_triangle _ _ _)
  linarith [dist_triangle p x w, dist_triangle w y q]

/-! ### Cells and edges -/

theorem transport_chart_inj {P : 𝒞.Cell} {a b : ℂ} (ha : a ∈ 𝒞.poly P) (hb : b ∈ 𝒞.poly P)
    (h : 𝒞.chart P a = 𝒞.chart P b) : a = b := by
  have h1 := 𝒞.isometric P a ha b hb
  rw [h, dist_self] at h1
  exact dist_eq_zero.1 h1.symm

theorem transport_isClosed_poly (P : 𝒞.Cell) : IsClosed (𝒞.poly P) := by
  obtain ⟨⟨s, hs⟩, -⟩ := 𝒞.polygon P
  rw [hs]
  exact (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed

theorem transport_convex_poly (P : 𝒞.Cell) : Convex ℝ (𝒞.poly P) := by
  obtain ⟨⟨s, hs⟩, -⟩ := 𝒞.polygon P
  rw [hs]
  exact convex_convexHull ℝ _

theorem transport_edge_subset {P : 𝒞.Cell} {e : 𝒞.Edge} (he : e ∈ 𝒞.bd P) : 𝒞.edgeSet e ⊆ 𝒞.cellSet P := by
  intro x hx
  have h1 : x ∈ 𝒞.chart P '' frontier (𝒞.poly P) := by
    rw [𝒞.boundary P]
    exact Set.mem_biUnion he hx
  obtain ⟨a, ha, rfl⟩ := h1
  exact ⟨a, (𝒞.transport_isClosed_poly P).frontier_subset ha, rfl⟩

/-- A point of a closed 2-cell that is no vertex and not in the open 2-cell lies on a boundary 1-cell. -/
theorem transport_exists_bd {P : 𝒞.Cell} {x : X} (hx : x ∈ 𝒞.cellSet P) (hx' : x ∉ 𝒞.chart P '' interior (𝒞.poly P)) :
    ∃ e ∈ 𝒞.bd P, x ∈ 𝒞.edgeSet e := by
  obtain ⟨a, ha, rfl⟩ := hx
  have h1 : 𝒞.chart P a ∈ 𝒞.chart P '' frontier (𝒞.poly P) := by
    refine ⟨a, ?_, rfl⟩
    rw [(𝒞.transport_isClosed_poly P).frontier_eq]
    exact ⟨ha, fun h => hx' ⟨a, h, rfl⟩⟩
  rw [𝒞.boundary P] at h1
  obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.1 h1
  exact ⟨e, he, hxe⟩

theorem transport_edge_unique {x : X} (hv : x ∉ 𝒞.vertex) {e e' : 𝒞.Edge} (he : x ∈ 𝒞.edgeSet e) (he' : x ∈ 𝒞.edgeSet e') :
    e' = e :=
  (𝒞.open_edge e x he (fun h => hv (h ▸ 𝒞.fst_mem e)) (fun h => hv (h ▸ 𝒞.snd_mem e))).2 e' he'

theorem transport_mem_bd {P : 𝒞.Cell} {e : 𝒞.Edge} {x : X} (hx : x ∈ 𝒞.cellSet P) (hv : x ∉ 𝒞.vertex)
    (he : x ∈ 𝒞.edgeSet e) : e ∈ 𝒞.bd P := by
  obtain ⟨e', he', hx'⟩ := 𝒞.transport_exists_bd hx fun h => (𝒞.open_cell P x h).2.1 e he
  rwa [𝒞.transport_edge_unique hv he hx'] at he'

/-! ### Directions in the plane -/

omit [MetricSpace X] 𝒞 in
/-- Two unit vectors on the two sides of a point of a segment are opposite. -/
theorem transport_opposite {a u u' : ℂ} {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1)
    (h : dist (a + s * u) a + dist a (a + s' * u') = dist (a + s * u) (a + s' * u')) : u' = -u := by
  have h1 := (dist_add_dist_eq_iff.1 h).sameRay_vsub.norm_smul_eq
  simp only [vsub_eq_sub, sub_add_cancel_left, add_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real, hu, hu',
    Real.norm_eq_abs, abs_of_pos hs, abs_of_pos hs', mul_one, Complex.real_smul] at h1
  have h2 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h3 : (s' : ℂ) ≠ 0 := by exact_mod_cast hs'.ne'
  have h4 : ((s : ℂ) * s') * (u' + u) = 0 := by linear_combination h1
  have h5 := (mul_eq_zero.1 h4).resolve_left (mul_ne_zero h2 h3)
  linear_combination h5

/-- The point at which `[q, z]` leaves its start is not `q`. -/
theorem transport_ne {P : 𝒞.Cell} {a u : ℂ} {s : ℝ} (hu : ‖u‖ = 1) (hs : 0 < s) (ha : a ∈ 𝒞.poly P)
    (has : a + (s : ℂ) * u ∈ 𝒞.poly P) : 𝒞.chart P (a + (s : ℂ) * u) ≠ 𝒞.chart P a := by
  intro h
  have h1 := 𝒞.transport_chart_inj has ha h
  have h2 : (s : ℂ) * u = 0 := by linear_combination h1
  have h3 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h4 := (mul_eq_zero.1 h2).resolve_left h3
  rw [h4, norm_zero] at hu
  exact zero_ne_one hu

/-- The direction in a given 2-cell is unique. -/
theorem transport_start_unique (hX : IsCAT0 X) {P : 𝒞.Cell} {a a' u u' : ℂ} {q z : X} (h : 𝒞.StartsInCell P a u q z)
    (h' : 𝒞.StartsInCell P a' u' q z) : a = a' ∧ u = u' := by
  obtain ⟨hu, ha, haq, s, hs, hsP, hsz⟩ := h
  obtain ⟨hu', ha', haq', s', hs', hsP', hsz'⟩ := h'
  obtain rfl : a = a' := 𝒞.transport_chart_inj ha ha' (haq.trans haq'.symm)
  refine ⟨rfl, ?_⟩
  subst haq
  clear haq'
  wlog hle : dist (𝒞.chart P a) (𝒞.chart P (a + (s : ℂ) * u)) ≤ dist (𝒞.chart P a) (𝒞.chart P (a + (s' : ℂ) * u'))
    generalizing u u' s s'
  · exact (this hu' s' hs' hsP' hu s hs hsP hsz' hsz (le_of_not_ge hle)).symm
  have h1 : 𝒞.chart P (a + (s : ℂ) * u) ∈ seg (𝒞.chart P a) (𝒞.chart P (a + (s' : ℂ) * u')) :=
    (ProximityAux.seg_order hX hsz hsz' hle).1
  rw [𝒞.seg_chart hX P ha hsP', segment_eq_image'] at h1
  obtain ⟨b, ⟨r, ⟨hr0, hr1⟩, rfl⟩, hb⟩ := h1
  have hbP : a + r • (a + (s' : ℂ) * u' - a) ∈ 𝒞.poly P :=
    (𝒞.transport_convex_poly P).add_smul_sub_mem ha hsP' ⟨hr0, hr1⟩
  have h2 := 𝒞.transport_chart_inj hbP hsP hb
  rw [Complex.real_smul] at h2
  have h3 : ((r * s' : ℝ) : ℂ) * u' = (s : ℂ) * u := by
    push_cast
    linear_combination h2
  have h4 := congrArg norm h3
  rw [norm_mul, norm_mul, hu, hu', Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hr0 hs'.le),
    Real.norm_of_nonneg hs.le, mul_one, mul_one] at h4
  rw [h4] at h3
  exact (mul_left_cancel₀ (by exact_mod_cast hs.ne') h3).symm

/-- A segment that starts in a 1-cell at a point of a 2-cell that is no vertex starts in this 2-cell. -/
theorem transport_cell_of_edge {P : 𝒞.Cell} {e : 𝒞.Edge} {x y : X} (hx : x ∈ 𝒞.cellSet P) (hv : x ∉ 𝒞.vertex)
    (h : 𝒞.StartsInEdge e x y) : ∃ a u, 𝒞.StartsInCell P a u x y := by
  obtain ⟨hxe, y', hy'e, hne, hy'⟩ := h
  obtain ⟨b, hb, rfl⟩ := 𝒞.transport_edge_subset (𝒞.transport_mem_bd hx hv hxe) hy'e
  obtain ⟨a, ha, rfl⟩ := hx
  have hab : b - a ≠ 0 := fun h => hne (by rw [sub_eq_zero.1 h])
  have hpos : 0 < ‖b - a‖ := norm_pos_iff.2 hab
  have hc : ((‖b - a‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hb' : a + ((‖b - a‖ : ℝ) : ℂ) * ((b - a) / ((‖b - a‖ : ℝ) : ℂ)) = b := by
    field_simp
    ring
  refine ⟨a, (b - a) / ((‖b - a‖ : ℝ) : ℂ), ?_, ha, rfl, ‖b - a‖, hpos, ?_, ?_⟩
  · rw [norm_div, Complex.norm_real, norm_norm, div_self hpos.ne']
  · rwa [hb']
  · rwa [hb']

/-- A geodesic that starts from an inner point to both sides in the same 2-cell is straight. -/
theorem transport_straight {P : 𝒞.Cell} {a a' u u' : ℂ} {x y z : X} (h : 𝒞.StartsInCell P a u x y)
    (h' : 𝒞.StartsInCell P a' u' x z) (hx : x ∈ seg y z) :
    ∃ y' ∈ seg y x, y' ≠ x ∧ ∃ b, 𝒞.StartsInCell P b u' y' z := by
  obtain ⟨hu, ha, haq, s, hs, hsP, hsz⟩ := h
  obtain ⟨hu', ha', haq', s', hs', hsP', hsz'⟩ := h'
  obtain rfl : a = a' := 𝒞.transport_chart_inj ha ha' (haq.trans haq'.symm)
  subst haq
  have h1 : dist y (𝒞.chart P a) + dist (𝒞.chart P a) z = dist y z := hx
  have h2 : dist (𝒞.chart P a) (𝒞.chart P (a + (s : ℂ) * u)) + dist (𝒞.chart P (a + (s : ℂ) * u)) y =
    dist (𝒞.chart P a) y := hsz
  have h3 : dist (𝒞.chart P a) (𝒞.chart P (a + (s' : ℂ) * u')) + dist (𝒞.chart P (a + (s' : ℂ) * u')) z =
    dist (𝒞.chart P a) z := hsz'
  rw [dist_comm (𝒞.chart P a) y, dist_comm _ y, dist_comm (𝒞.chart P a)] at h2
  have h4 := dist_triangle4 y (𝒞.chart P (a + (s : ℂ) * u)) (𝒞.chart P (a + (s' : ℂ) * u')) z
  have h5 := dist_triangle (𝒞.chart P (a + (s : ℂ) * u)) (𝒞.chart P a) (𝒞.chart P (a + (s' : ℂ) * u'))
  have h6 := dist_triangle y (𝒞.chart P (a + (s : ℂ) * u)) z
  have h7 := dist_triangle (𝒞.chart P (a + (s : ℂ) * u)) (𝒞.chart P a) z
  have h8 : dist (a + (s : ℂ) * u) a + dist a (a + (s' : ℂ) * u') = dist (a + (s : ℂ) * u) (a + (s' : ℂ) * u') := by
    rw [← 𝒞.isometric P _ hsP _ ha, ← 𝒞.isometric P _ ha _ hsP', ← 𝒞.isometric P _ hsP _ hsP']
    linarith
  obtain rfl := transport_opposite hs hs' hu hu' h8
  have h9 : a + (s : ℂ) * u + (s : ℂ) * -u = a := by ring
  refine ⟨_, transport_seg_comm hsz, 𝒞.transport_ne hu hs ha hsP, a + (s : ℂ) * u, hu', hsP, rfl, s, hs, ?_, ?_⟩
  · rwa [h9]
  · rw [h9]
    change _ + _ = _
    linarith

/-- A geodesic that crosses an edge from one 2-cell to another one is straight in an unfolding. -/
theorem transport_cross (hX : IsCAT0 X) {P P' : 𝒞.Cell} (hP : P ≠ P') {e : 𝒞.Edge} (he : e ∈ 𝒞.bd P) (he' : e ∈ 𝒞.bd P')
    {a a' u u' : ℂ} {x y z : X} (hxe : x ∈ 𝒞.edgeSet e) (hv : x ∉ 𝒞.vertex) (h : 𝒞.StartsInCell P a u x y)
    (h' : 𝒞.StartsInCell P' a' u' x z) (hx : x ∈ seg y z) (hy : ∀ e, ¬ 𝒞.StartsInEdge e x y)
    (hz : ∀ e, ¬ 𝒞.StartsInEdge e x z) :
    ∃ y' ∈ seg y x, y' ≠ x ∧ ∃ b φ, 𝒞.IsUnfolding P P' e φ ∧ 𝒞.StartsInCell P b (-u) y' z ∧
      u' = φ.linearIsometryEquiv (-u) := by
  obtain ⟨hu, ha, haq, s, hs, hsP, hsz⟩ := h
  obtain ⟨hu', ha', haq', s', hs', hsP', hsz'⟩ := h'
  subst haq
  have hne := 𝒞.transport_ne hu hs ha hsP
  have hne' := 𝒞.transport_ne hu' hs' ha' hsP'
  rw [haq'] at hne'
  have h1 : dist y (𝒞.chart P a) + dist (𝒞.chart P a) z = dist y z := hx
  have h2 : dist (𝒞.chart P a) (𝒞.chart P (a + (s : ℂ) * u)) + dist (𝒞.chart P (a + (s : ℂ) * u)) y =
    dist (𝒞.chart P a) y := hsz
  have h3 : dist (𝒞.chart P a) (𝒞.chart P' (a' + (s' : ℂ) * u')) + dist (𝒞.chart P' (a' + (s' : ℂ) * u')) z =
    dist (𝒞.chart P a) z := hsz'
  rw [dist_comm (𝒞.chart P a) y, dist_comm _ y, dist_comm (𝒞.chart P a)] at h2
  have h4 := dist_triangle4 y (𝒞.chart P (a + (s : ℂ) * u)) (𝒞.chart P' (a' + (s' : ℂ) * u')) z
  have h5 := dist_triangle (𝒞.chart P (a + (s : ℂ) * u)) (𝒞.chart P a) (𝒞.chart P' (a' + (s' : ℂ) * u'))
  have h6 := dist_triangle y (𝒞.chart P (a + (s : ℂ) * u)) z
  have h7 := dist_triangle (𝒞.chart P (a + (s : ℂ) * u)) (𝒞.chart P a) z
  obtain ⟨φ, hφ, hφa, hφs⟩ := 𝒞.exists_unfolding_straight hX hP he he' hsP ha hsP' ha' haq'.symm hxe hv
    (fun h => hy e ⟨hxe, _, h, hne, hsz⟩) (fun h => hz e ⟨hxe, _, h, hne', hsz'⟩)
    (show _ + _ = _ by linarith)
  have hφu : φ (a + (s : ℂ) * u) = a' + (s : ℂ) * φ.linearIsometryEquiv u := by
    have h8 := φ.map_vadd a ((s : ℂ) * u)
    rw [vadd_eq_add, vadd_eq_add, hφa, ← Complex.real_smul, map_smul, Complex.real_smul, Complex.real_smul] at h8
    rw [add_comm a, h8, add_comm]
  rw [hφu, mem_segment_iff_wbtw] at hφs
  have h8 := transport_opposite hs hs' ((φ.linearIsometryEquiv.norm_map u).trans hu) hu' (dist_add_dist_eq_iff.2 hφs)
  have h9 : a + (s : ℂ) * u + (s : ℂ) * -u = a := by ring
  refine ⟨_, transport_seg_comm hsz, hne, a + (s : ℂ) * u, φ, hφ,
    ⟨by rwa [norm_neg], hsP, rfl, s, hs, ?_, ?_⟩, by rw [h8, map_neg]⟩
  · rwa [h9]
  · rw [h9]
    change _ + _ = _
    linarith

/-- Unfoldings preserve the distance to the chosen directions. -/
theorem transport_infDist {P P' : 𝒞.Cell} {e : 𝒞.Edge} {φ : ℂ ≃ᵃⁱ[ℝ] ℂ} (hφ : 𝒞.IsUnfolding P P' e φ) (u : ℂ) :
    Metric.infDist (φ.linearIsometryEquiv u) {u' | 𝒞.ChosenDir P' u'} = Metric.infDist u {u' | 𝒞.ChosenDir P u'} := by
  have h1 : {u' | 𝒞.ChosenDir P' u'} = φ.linearIsometryEquiv '' {u' | 𝒞.ChosenDir P u'} := by
    ext w
    constructor
    · intro hw
      refine ⟨φ.symm.linearIsometryEquiv w, ChosenDir.unfold 𝒞 (IsUnfolding.symm 𝒞 hφ) hw, ?_⟩
      exact φ.linearIsometryEquiv.apply_symm_apply w
    · rintro ⟨w', hw', rfl⟩
      exact ChosenDir.unfold 𝒞 hφ hw'
  rw [h1]
  exact Metric.infDist_image φ.linearIsometryEquiv.isometry

/-! ### The defect near a point of a segment -/

/-- The defect does not change to the right. -/
theorem transport_right [ProperSpace X] (hX : IsCAT0 X) {x z : X} (hxz : x ≠ z) :
    ∃ y ∈ seg x z, y ≠ x ∧ ∃ η, ∀ w ∈ seg x y, w ≠ y → 𝒞.HasDefect w z η := by
  have hsub : ∀ y ∈ seg x z, ∀ w ∈ seg x y, y ∈ seg w z := by
    intro y hy w hw
    have h1 : dist x y + dist y z = dist x z := hy
    have h2 : dist x w + dist w y = dist x y := hw
    refine le_antisymm ?_ (dist_triangle _ _ _)
    linarith [dist_triangle x w z]
  rcases 𝒞.exists_start hX hxz with ⟨e, hxe, y, hye, hne, hy⟩ | ⟨P, a, u, hu, ha, rfl, s, hs, hsP, hsz⟩
  · exact ⟨y, hy, hne, 0, fun w hw hwy =>
      Or.inl ⟨⟨e, transport_seg_convex hX hxe hye hw, y, hye, hwy.symm, hsub y hy w hw⟩, rfl⟩⟩
  · refine ⟨_, hsz, 𝒞.transport_ne hu hs ha hsP, Metric.infDist u {u' | 𝒞.ChosenDir P u'}, fun w hw hwy =>
      Or.inr ⟨P, ?_⟩⟩
    have hw' := hsub _ hsz w hw
    rw [𝒞.seg_chart hX P ha hsP, segment_eq_image'] at hw
    obtain ⟨b, ⟨r, ⟨hr0, hr1⟩, rfl⟩, rfl⟩ := hw
    have hbP : a + r • (a + (s : ℂ) * u - a) ∈ 𝒞.poly P :=
      (𝒞.transport_convex_poly P).add_smul_sub_mem ha hsP ⟨hr0, hr1⟩
    have hr : r < 1 := by
      refine lt_of_le_of_ne hr1 fun h => hwy ?_
      simp only [h, one_smul, add_sub_cancel]
    have h1 : a + r • (a + (s : ℂ) * u - a) + (((1 - r) * s : ℝ) : ℂ) * u = a + (s : ℂ) * u := by
      rw [Complex.real_smul]
      push_cast
      ring
    exact ⟨_, u, ⟨hu, hbP, rfl, (1 - r) * s, mul_pos (by linarith) hs, by rwa [h1], by rwa [h1]⟩, rfl⟩

/-- The defect does not change to the left of a point that is no vertex. -/
theorem transport_left [ProperSpace X] (hX : IsCAT0 X) {x y z : X} (hx : x ∈ seg y z) (hxy : x ≠ y) (hxz : x ≠ z)
    (hv : x ∉ 𝒞.vertex) : ∃ y' ∈ seg y x, y' ≠ x ∧ ∃ η, 𝒞.HasDefect y' z η ∧ 𝒞.HasDefect x z η := by
  have hcell : ∀ P a u a' u', 𝒞.StartsInCell P a u x y → 𝒞.StartsInCell P a' u' x z →
      ∃ y' ∈ seg y x, y' ≠ x ∧ ∃ η, 𝒞.HasDefect y' z η ∧ 𝒞.HasDefect x z η := by
    intro P a u a' u' h h'
    obtain ⟨y', hy', hne, b, hb⟩ := 𝒞.transport_straight h h' hx
    exact ⟨y', hy', hne, _, Or.inr ⟨P, b, u', hb, rfl⟩, Or.inr ⟨P, a', u', h', rfl⟩⟩
  have hmem : ∀ {P a u w}, 𝒞.StartsInCell P a u x w → x ∈ 𝒞.cellSet P := fun h => ⟨_, h.2.1, h.2.2.1⟩
  by_cases hey : ∃ e, 𝒞.StartsInEdge e x y
  · obtain ⟨e, he⟩ := hey
    rcases 𝒞.exists_start hX hxz with hz | ⟨P', a', u', h'⟩
    · obtain ⟨hxe, y', hye, hne, hy'⟩ := he
      refine ⟨y', transport_seg_comm hy', hne, 0, Or.inl ⟨⟨e, hye, x, hxe, hne.symm, ?_⟩, rfl⟩, Or.inl ⟨hz, rfl⟩⟩
      have h1 : dist y x + dist x z = dist y z := hx
      have h2 : dist y y' + dist y' x = dist y x := transport_seg_comm hy'
      refine le_antisymm ?_ (dist_triangle _ _ _)
      linarith [dist_triangle y y' z]
    · obtain ⟨a, u, h⟩ := 𝒞.transport_cell_of_edge (hmem h') hv he
      exact hcell P' a u a' u' h h'
  · obtain ⟨P, a, u, h⟩ := (𝒞.exists_start hX hxy).resolve_left hey
    by_cases hez : ∃ e, 𝒞.StartsInEdge e x z
    · obtain ⟨e, he⟩ := hez
      obtain ⟨a', u', h'⟩ := 𝒞.transport_cell_of_edge (hmem h) hv he
      exact hcell P a u a' u' h h'
    · obtain ⟨P', a', u', h'⟩ := (𝒞.exists_start hX hxz).resolve_left hez
      by_cases hP : P = P'
      · subst hP
        exact hcell P a u a' u' h h'
      · obtain ⟨e, he, hxe⟩ := 𝒞.transport_exists_bd (hmem h) fun hi =>
          hP ((𝒞.open_cell P x hi).2.2 P' (hmem h')).symm
        obtain ⟨y', hy', hne, b, φ, hφ, hb, hu'⟩ := 𝒞.transport_cross hX hP he (𝒞.transport_mem_bd (hmem h') hv hxe)
          hxe hv h h' hx (fun e he => hey ⟨e, he⟩) (fun e he => hez ⟨e, he⟩)
        refine ⟨y', hy', hne, _, Or.inr ⟨P, b, -u, hb, rfl⟩, Or.inr ⟨P', a', u', h', ?_⟩⟩
        rw [hu', 𝒞.transport_infDist hφ]

theorem exists_hasDefect [ProperSpace X] (hX : IsCAT0 X) {q z : X} (h : q ≠ z) : ∃ η, 𝒞.HasDefect q z η := by
  rcases 𝒞.exists_start hX h with he | ⟨P, a, u, hP⟩
  · exact ⟨0, Or.inl ⟨he, rfl⟩⟩
  · exact ⟨_, Or.inr ⟨P, a, u, hP, rfl⟩⟩

theorem HasDefect.unique [ProperSpace X] (hX : IsCAT0 X) {q z : X} {η η' : ℝ} (h : 𝒞.HasDefect q z η)
    (h' : 𝒞.HasDefect q z η') : η = η' := by
  have hflat : ∀ {P : 𝒞.Cell} {u : ℂ}, 𝒞.FlatDir P u → Metric.infDist u {u' | 𝒞.ChosenDir P u'} = 0 := fun hu =>
    Metric.infDist_zero_of_mem (FlatDir.chosen 𝒞 hu)
  rcases h with ⟨he, rfl⟩ | ⟨P, a, u, hP, rfl⟩
  · rcases h' with ⟨-, rfl⟩ | ⟨P', a', u', hP', rfl⟩
    · rfl
    · exact (hflat (𝒞.flatDir_of_starts hX hP' (Or.inl he)).1).symm
  · rcases h' with ⟨he', rfl⟩ | ⟨P', a', u', hP', rfl⟩
    · exact hflat (𝒞.flatDir_of_starts hX hP (Or.inl he')).1
    · by_cases hPP : P = P'
      · subst hPP
        rw [(𝒞.transport_start_unique hX hP hP').2]
      · rw [hflat (𝒞.flatDir_of_starts hX hP (Or.inr ⟨P', a', u', Ne.symm hPP, hP'⟩)).1,
          hflat (𝒞.flatDir_of_starts hX hP' (Or.inr ⟨P, a, u, hPP, hP⟩)).1]

/-- The defect is zero exactly for the chosen directions. -/
theorem HasDefect.eq_zero_iff [ProperSpace X] (hX : IsCAT0 X) (hfin : 𝒞.HasFiniteHolonomy) {q z : X} {η : ℝ}
    (h : 𝒞.HasDefect q z η) : η = 0 ↔ 𝒞.StartsChosen q z := by
  constructor
  · intro h0
    rcases h with ⟨he, -⟩ | ⟨P, a, u, hP, rfl⟩
    · exact Or.inl he
    · obtain ⟨w, hw⟩ := 𝒞.exists_flatDir P
      exact Or.inr ⟨P, a, u, hP, ((𝒞.finite_chosenDir hfin P).isClosed.mem_iff_infDist_zero
        ⟨w, FlatDir.chosen 𝒞 hw⟩).2 h0⟩
  · rintro (he | ⟨P, a, u, hP, hu⟩)
    · exact HasDefect.unique 𝒞 hX h (Or.inl ⟨he, rfl⟩)
    · exact HasDefect.unique 𝒞 hX h (Or.inr ⟨P, a, u, hP, (Metric.infDist_zero_of_mem (s := {u' | 𝒞.ChosenDir P u'}) hu).symm⟩)

/-- **Transport.** If the segment `[v, z]` meets no vertex after `q₁` up to `q₂`, then its defects at `q₁` and `q₂` agree. -/
theorem HasDefect.transport [ProperSpace X] (hX : IsCAT0 X) {v z q₁ q₂ : X} (h₁ : q₁ ∈ seg v z) (h₂ : q₂ ∈ seg v z)
    (h₂z : q₂ ≠ z) (h12 : dist v q₁ ≤ dist v q₂)
    (hvert : ∀ q ∈ seg v z, dist v q₁ < dist v q → dist v q ≤ dist v q₂ → q ∉ 𝒞.vertex) {η₁ η₂ : ℝ}
    (hη₁ : 𝒞.HasDefect q₁ z η₁) (hη₂ : 𝒞.HasDefect q₂ z η₂) : η₁ = η₂ := by
  obtain ⟨c, hc0, hc1, hc⟩ := hX.geodesic v z
  -- the geodesic `c` from `v` to `z`
  have hq₂ : dist v q₂ < dist v z := by
    have h1 : dist v q₂ + dist q₂ z = dist v z := h₂
    linarith [dist_pos.2 h₂z]
  have hcv : ∀ t, 0 ≤ t → t ≤ dist v z → dist v (c t) = t := fun t h0 h1 => by
    have h2 := hc 0 ⟨le_rfl, dist_nonneg⟩ t ⟨h0, h1⟩
    rwa [hc0, zero_sub, abs_neg, abs_of_nonneg h0] at h2
  have hcd : ∀ r t, 0 ≤ r → r ≤ t → t ≤ dist v z → dist (c r) (c t) = t - r := fun r t h0 h1 h2 => by
    rw [hc r ⟨h0, h1.trans h2⟩ t ⟨h0.trans h1, h2⟩, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1)]
  have hcz : ∀ t, 0 ≤ t → t ≤ dist v z → dist (c t) z = dist v z - t := fun t h0 h1 => by
    have h2 := hcd t _ h0 h1 le_rfl
    rwa [hc1] at h2
  have hcs : ∀ t, 0 ≤ t → t ≤ dist v z → c t ∈ seg v z := fun t h0 h1 => by
    change _ + _ = _
    rw [hcv t h0 h1, hcz t h0 h1]
    ring
  have hle : ∀ q ∈ seg v z, dist v q ≤ dist v z := fun q hq => by
    have h1 : dist v q + dist q z = dist v z := hq
    linarith [dist_nonneg (x := q) (y := z)]
  have hcq : ∀ q ∈ seg v z, c (dist v q) = q := fun q hq => by
    have h1 := (ProximityAux.seg_order hX hq (hcs _ dist_nonneg (hle q hq)) (hcv _ dist_nonneg (hle q hq)).ge).1
    rw [hcv _ dist_nonneg (hle q hq)] at h1
    exact (dist_eq_zero.1 (by linarith)).symm
  have h01 : 0 ≤ dist v q₁ := dist_nonneg
  -- the largest `τ` such that the defect is constant on `[q₁, c τ]`
  set S : Set ℝ := {t | dist v q₁ ≤ t ∧ t ≤ dist v q₂ ∧ ∀ r, dist v q₁ ≤ r → r ≤ t → 𝒞.HasDefect (c r) z η₁} with hS
  have hS1 : dist v q₁ ∈ S := ⟨le_rfl, h12, fun r h1 h2 => by rwa [le_antisymm h2 h1, hcq q₁ h₁]⟩
  have hSb : BddAbove S := ⟨dist v q₂, fun t ht => ht.2.1⟩
  set τ := sSup S with hτdef
  have hτ1 : dist v q₁ ≤ τ := le_csSup hSb hS1
  have hτ2 : τ ≤ dist v q₂ := csSup_le ⟨_, hS1⟩ fun t ht => ht.2.1
  have hτ0 : 0 ≤ τ := h01.trans hτ1
  have hτz : τ < dist v z := hτ2.trans_lt hq₂
  have hbelow : ∀ r, dist v q₁ ≤ r → r < τ → 𝒞.HasDefect (c r) z η₁ := fun r h1 h2 => by
    obtain ⟨t, ht, hrt⟩ := exists_lt_of_lt_csSup ⟨_, hS1⟩ h2
    exact ht.2.2 r h1 hrt.le
  have hne : c τ ≠ z := fun h => by
    have h1 := hcz τ hτ0 hτz.le
    rw [h, dist_self] at h1
    linarith
  have hτ : 𝒞.HasDefect (c τ) z η₁ := by
    rcases hτ1.eq_or_lt with h | h
    · exact hS1.2.2 τ hτ1 h.ge
    have hd := hcd (dist v q₁) τ h01 hτ1 hτz.le
    have hmem : c τ ∈ seg (c (dist v q₁)) z := by
      change _ + _ = _
      rw [hd, hcz _ hτ0 hτz.le, hcz _ h01 (hτ1.trans hτz.le)]
      ring
    have hvτ := hcv τ hτ0 hτz.le
    obtain ⟨y', hy', hne', η, hη, hη'⟩ := 𝒞.transport_left hX hmem
      (fun h' => by rw [h', dist_self] at hd; linarith) hne
      (hvert _ (hcs τ hτ0 hτz.le) (by rwa [hvτ]) (by rwa [hvτ]))
    have hy'' := transport_seg_convex hX (hcs _ h01 (hτ1.trans hτz.le)) (hcs τ hτ0 hτz.le) hy'
    have h1 : dist (c (dist v q₁)) y' + dist y' (c τ) = dist (c (dist v q₁)) (c τ) := hy'
    have h2 := dist_pos.2 hne'
    have h3 := dist_triangle v (c (dist v q₁)) y'
    have h4 := dist_triangle v y' (c τ)
    rw [hcv _ h01 (hτ1.trans hτz.le)] at h3
    have h5 := hbelow (dist v y') (by linarith [dist_nonneg (x := c (dist v q₁)) (y := y')]) (by linarith)
    rw [hcq y' hy''] at h5
    rwa [HasDefect.unique 𝒞 hX h5 hη]
  rcases hτ2.eq_or_lt with h | h
  · rw [h, hcq q₂ h₂] at hτ
    exact HasDefect.unique 𝒞 hX hτ hη₂
  · exfalso
    obtain ⟨y, hy, hyne, η, hη⟩ := 𝒞.transport_right hX hne
    have hηη : η₁ = η := HasDefect.unique 𝒞 hX hτ (hη _ (by simp [seg]) hyne.symm)
    have h1 : dist (c τ) y + dist y z = dist (c τ) z := hy
    have h2 := dist_pos.2 hyne
    have hyz : y ∈ seg v z := transport_seg_convex hX (hcs τ hτ0 hτz.le) (by simp [seg]) hy
    have h3 := dist_triangle v y z
    have h4 := hcz τ hτ0 hτz.le
    rw [dist_comm] at h2
    have hy1 : τ < dist v y := by linarith
    have hy2 := hle y hyz
    have hmem : min (dist v q₂) ((τ + dist v y) / 2) ∈ S := by
      refine ⟨le_min h12 (by linarith), min_le_left _ _, fun r hr1 hr2 => ?_⟩
      rcases lt_or_ge r τ with hr | hr
      · exact hbelow r hr1 hr
      have hr3 : r < dist v y := (hr2.trans (min_le_right _ _)).trans_lt (by linarith)
      have h5 := hcd τ r hτ0 hr (hr3.le.trans hy2)
      have h6 := hcd r _ (hτ0.trans hr) hr3.le hy2
      have h7 := hcd τ _ hτ0 hy1.le hy2
      rw [hcq y hyz] at h6 h7
      rw [hηη]
      refine hη _ ?_ fun h' => ?_
      · change _ + _ = _
        linarith
      · rw [h', dist_self] at h6
        linarith
    have h8 := le_csSup hSb hmem
    have h9 : τ < min (dist v q₂) ((τ + dist v y) / 2) := lt_min h (by linarith)
    linarith

end BaumConnesCAT0.PolygonalComplex
