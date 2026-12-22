-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Comparison
public import BaumConnesCAT0.Polygonal

/-!
# Stars of points in a polygonal complex
-/

@[expose] public section

namespace BaumConnesCAT0

namespace StarsAux

open Filter Topology

variable {X : Type*} [MetricSpace X]

theorem seg_mono {q z z' x : X} (hz : z' ∈ seg q z) (hx : x ∈ seg q z') : x ∈ seg q z := by
  change dist q z' + dist z' z = dist q z at hz
  change dist q x + dist x z' = dist q z' at hx
  change dist q x + dist x z = dist q z
  linarith [dist_triangle x z' z, dist_triangle q x z]

theorem seg_symm {x y p : X} (h : p ∈ seg x y) : p ∈ seg y x := by
  change dist x p + dist p y = dist x y at h
  change dist y p + dist p x = dist y x
  rw [dist_comm y p, dist_comm p x, dist_comm y x]
  linarith

/-- The points of a segment are determined by their distance from the first end. -/
theorem seg_unique (hX : IsCAT0 X) {q z x x' : X} (hx : x ∈ seg q z) (hx' : x' ∈ seg q z) (h : dist q x = dist q x') :
    x = x' := by
  have hle := radial_le hX hx h hx' rfl
  rw [dist_self] at hle
  exact dist_le_zero.mp hle

theorem dist_le_of_mem_seg {q z x : X} (hx : x ∈ seg q z) : dist q x ≤ dist q z := by
  change dist q x + dist x z = dist q z at hx
  linarith [dist_nonneg (x := x) (y := z)]

theorem exists_mem_seg (hX : IsCAT0 X) (q z : X) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ dist q z) :
    ∃ x ∈ seg q z, dist q x = t := by
  rcases (dist_nonneg (x := q) (y := z)).eq_or_lt with hzero | hpos
  · refine ⟨q, ?_, ?_⟩
    · change dist q q + dist q z = dist q z
      rw [dist_self, zero_add]
    · rw [dist_self]
      linarith
  · obtain ⟨x, hx⟩ := exists_fraction hX q z (div_nonneg h0 hpos.le) ((div_le_one hpos).mpr h1)
    exact ⟨x, ComparisonAux.mem_seg_of_isFraction hx, hx.1.trans (div_mul_cancel₀ _ hpos.ne')⟩

theorem mem_seg_of_dist_le (hX : IsCAT0 X) {q z z' x : X} (hz : z' ∈ seg q z) (hx : x ∈ seg q z)
    (h : dist q x ≤ dist q z') : x ∈ seg q z' := by
  obtain ⟨x', hx', hd⟩ := exists_mem_seg hX q z' dist_nonneg h
  rwa [seg_unique hX hx (seg_mono hz hx') hd.symm]

theorem seg_subset_seg (hX : IsCAT0 X) {x y q z : X} (hq : q ∈ seg x y) (hz : z ∈ seg x y) : seg q z ⊆ seg x y := by
  intro p hp
  rcases le_total (dist x q) (dist x z) with hle | hle
  · have hqz := mem_seg_of_dist_le hX hz hq hle
    exact seg_mono hz (seg_symm (seg_mono (seg_symm hqz) (seg_symm hp)))
  · have hzq := mem_seg_of_dist_le hX hq hz hle
    exact seg_mono hq (seg_symm (seg_mono (seg_symm hzq) hp))

theorem isClosed_seg (x y : X) : IsClosed (seg x y) :=
  isClosed_eq ((continuous_const.dist continuous_id).add (continuous_id.dist continuous_const)) continuous_const

theorem left_mem_seg (x y : X) : x ∈ seg x y := by
  change dist x x + dist x y = dist x y
  rw [dist_self, zero_add]

end StarsAux

end BaumConnesCAT0

namespace BaumConnesCAT0.PolygonalComplex

universe u

variable {X : Type u} [MetricSpace X] (𝒞 : PolygonalComplex X)

open StarsAux Filter Topology

theorem stars_isCompact_poly (P : 𝒞.Cell) : IsCompact (𝒞.poly P) := by
  obtain ⟨⟨s, hs⟩, -⟩ := 𝒞.polygon P
  rw [hs]
  exact s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)

theorem stars_convex_poly (P : 𝒞.Cell) : Convex ℝ (𝒞.poly P) := by
  obtain ⟨⟨s, hs⟩, -⟩ := 𝒞.polygon P
  rw [hs]
  exact convex_convexHull ℝ _

theorem stars_isCompact_cellSet (P : 𝒞.Cell) : IsCompact (𝒞.cellSet P) := by
  refine (𝒞.stars_isCompact_poly P).image_of_continuousOn ?_
  refine LipschitzOnWith.continuousOn (K := 1) (LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_)
  rw [𝒞.isometric P z hz w hw, NNReal.coe_one, one_mul]

theorem stars_isClosed_edgeSet (e : 𝒞.Edge) : IsClosed (𝒞.edgeSet e) := isClosed_seg _ _

theorem stars_frontier_subset (P : 𝒞.Cell) : frontier (𝒞.poly P) ⊆ 𝒞.poly P :=
  (𝒞.stars_isCompact_poly P).isClosed.frontier_subset

/-- A point of the polygon in the frontier lies on a boundary 1-cell. -/
theorem stars_frontier_edge (P : 𝒞.Cell) {w : ℂ} (hw : w ∈ frontier (𝒞.poly P)) :
    ∃ e ∈ 𝒞.bd P, 𝒞.chart P w ∈ 𝒞.edgeSet e := by
  have hmem : 𝒞.chart P w ∈ 𝒞.chart P '' frontier (𝒞.poly P) := ⟨w, hw, rfl⟩
  rw [𝒞.boundary P] at hmem
  obtain ⟨e, he, hwe⟩ := Set.mem_iUnion₂.mp hmem
  exact ⟨e, he, hwe⟩

theorem stars_interior_or_frontier (P : 𝒞.Cell) {w : ℂ} (hw : w ∈ 𝒞.poly P) :
    w ∈ interior (𝒞.poly P) ∨ w ∈ frontier (𝒞.poly P) := by
  by_cases hint : w ∈ interior (𝒞.poly P)
  · exact Or.inl hint
  · exact Or.inr ⟨subset_closure hw, hint⟩

theorem stars_finite_bd (P : 𝒞.Cell) : (𝒞.bd P).Finite := by
  refine (𝒞.locally_finite _ (𝒞.stars_isCompact_cellSet P)).2.1.subset fun e he => ?_
  have hmem : 𝒞.fst e ∈ 𝒞.chart P '' frontier (𝒞.poly P) := by
    rw [𝒞.boundary P]
    exact Set.mem_iUnion₂.mpr ⟨e, he, left_mem_seg _ _⟩
  exact ⟨𝒞.fst e, Set.image_mono (𝒞.stars_frontier_subset P) hmem, left_mem_seg _ _⟩

/-- Near a point `q` there are only cells that contain `q`. -/
theorem exists_star [ProperSpace X] (hX : IsCAT0 X) (q : X) : ∃ ε : ℝ, 0 < ε ∧ ∀ x, dist q x < ε →
    (x ∈ 𝒞.vertex → x = q) ∧ (∀ e, x ∈ 𝒞.edgeSet e → q ∈ 𝒞.edgeSet e) ∧ ∀ P, x ∈ 𝒞.cellSet P → q ∈ 𝒞.cellSet P := by
  obtain ⟨hV, hE, hC⟩ := 𝒞.locally_finite _ (isCompact_closedBall q 1)
  set badV : Set X := (Metric.closedBall q 1 ∩ 𝒞.vertex) \ {q} with hbadV
  set badE : Set X := ⋃ e ∈ {e | (Metric.closedBall q 1 ∩ seg (𝒞.fst e) (𝒞.snd e)).Nonempty} ∩ {e | q ∉ 𝒞.edgeSet e},
    𝒞.edgeSet e with hbadE
  set badC : Set X := ⋃ P ∈ {P | (Metric.closedBall q 1 ∩ 𝒞.chart P '' 𝒞.poly P).Nonempty} ∩ {P | q ∉ 𝒞.cellSet P},
    𝒞.cellSet P with hbadC
  have hclosed : IsClosed (badV ∪ badE ∪ badC) := by
    refine ((hV.subset Set.sdiff_subset).isClosed.union ?_).union ?_
    · exact (hE.subset Set.inter_subset_left).isClosed_biUnion fun e _ => 𝒞.stars_isClosed_edgeSet e
    · exact (hC.subset Set.inter_subset_left).isClosed_biUnion fun P _ => (𝒞.stars_isCompact_cellSet P).isClosed
  have hq : q ∈ (badV ∪ badE ∪ badC)ᶜ := by
    rintro ((hmem | hmem) | hmem)
    · exact hmem.2 rfl
    · obtain ⟨e, he, hqe⟩ := Set.mem_iUnion₂.mp hmem
      exact he.2 hqe
    · obtain ⟨P, hP, hqP⟩ := Set.mem_iUnion₂.mp hmem
      exact hP.2 hqP
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl q hq
  refine ⟨min 1 ε, lt_min one_pos hε, fun x hx => ?_⟩
  have hx1 : x ∈ Metric.closedBall q 1 := by
    rw [Metric.mem_closedBall, dist_comm]
    exact (hx.trans_le (min_le_left _ _)).le
  have hxbad : x ∉ badV ∪ badE ∪ badC := hball (by
    rw [Metric.mem_ball, dist_comm]
    exact hx.trans_le (min_le_right _ _))
  refine ⟨fun hxV => ?_, fun e hxe => ?_, fun P hxP => ?_⟩
  · by_contra hne
    exact hxbad (Or.inl (Or.inl ⟨⟨hx1, hxV⟩, hne⟩))
  · by_contra hne
    exact hxbad (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨e, ⟨⟨x, hx1, hxe⟩, hne⟩, hxe⟩)))
  · by_contra hne
    exact hxbad (Or.inr (Set.mem_iUnion₂.mpr ⟨P, ⟨⟨x, hx1, hxP⟩, hne⟩, hxP⟩))

/-- Open 2-cells are open. -/
theorem isOpen_openCell [ProperSpace X] (hX : IsCAT0 X) (P : 𝒞.Cell) : IsOpen (𝒞.chart P '' interior (𝒞.poly P)) := by
  refine Metric.isOpen_iff.mpr fun x hx => ?_
  obtain ⟨hxV, hxE, hxC⟩ := 𝒞.open_cell P x hx
  obtain ⟨ε, hε, hstar⟩ := 𝒞.exists_star hX x
  refine ⟨ε, hε, fun y hy => ?_⟩
  rw [Metric.mem_ball, dist_comm] at hy
  obtain ⟨hyV, hyE, hyC⟩ := hstar y hy
  have hyE' : ∀ e, y ∉ 𝒞.edgeSet e := fun e hye => hxE e (hyE e hye)
  rcases 𝒞.covers y with hyv | ⟨e, hye⟩ | ⟨P', hyP⟩
  · exact absurd (hyV hyv ▸ hyv) hxV
  · exact absurd hye (hyE' e)
  · obtain rfl : P' = P := hxC P' (hyC P' hyP)
    obtain ⟨w, hw, rfl⟩ := hyP
    rcases 𝒞.stars_interior_or_frontier P' hw with hint | hfr
    · exact ⟨w, hint, rfl⟩
    · obtain ⟨e, -, hwe⟩ := 𝒞.stars_frontier_edge P' hfr
      exact absurd hwe (hyE' e)

/-- The chart of a 2-cell maps segments to segments. -/
theorem seg_chart (hX : IsCAT0 X) (P : 𝒞.Cell) {z w : ℂ} (hz : z ∈ 𝒞.poly P) (hw : w ∈ 𝒞.poly P) :
    seg (𝒞.chart P z) (𝒞.chart P w) = 𝒞.chart P '' segment ℝ z w := by
  have hsub : 𝒞.chart P '' segment ℝ z w ⊆ seg (𝒞.chart P z) (𝒞.chart P w) := by
    rintro _ ⟨p, hp, rfl⟩
    have hpP := (𝒞.stars_convex_poly P).segment_subset hz hw hp
    change dist _ _ + dist _ _ = dist _ _
    rw [𝒞.isometric P z hz p hpP, 𝒞.isometric P p hpP w hw, 𝒞.isometric P z hz w hw]
    exact dist_add_dist_of_mem_segment hp
  refine Set.Subset.antisymm (fun x hx => ?_) hsub
  have hle := dist_le_of_mem_seg hx
  rw [𝒞.isometric P z hz w hw] at hle
  set t := dist (𝒞.chart P z) x with ht
  have ht0 : 0 ≤ t := dist_nonneg
  have hcd : t / dist z w * dist z w = t := by
    rcases (dist_nonneg (x := z) (y := w)).eq_or_lt with hzero | hpos
    · rw [← hzero, mul_zero]
      linarith
    · exact div_mul_cancel₀ _ hpos.ne'
  have hc0 : 0 ≤ t / dist z w := div_nonneg ht0 dist_nonneg
  have hp : AffineMap.lineMap z w (t / dist z w) ∈ segment ℝ z w := by
    rw [segment_eq_image_lineMap]
    exact ⟨_, ⟨hc0, div_le_one_of_le₀ hle dist_nonneg⟩, rfl⟩
  refine ⟨_, hp, seg_unique hX (hsub ⟨_, hp, rfl⟩) hx ?_⟩
  rw [𝒞.isometric P z hz _ ((𝒞.stars_convex_poly P).segment_subset hz hw hp), dist_left_lineMap, Real.norm_of_nonneg hc0,
    hcd]

/-- The segment `[q, z]` starts in the 1-cell `e`. -/
def StartsInEdge (e : 𝒞.Edge) (q z : X) : Prop := q ∈ 𝒞.edgeSet e ∧ ∃ z' ∈ 𝒞.edgeSet e, z' ≠ q ∧ z' ∈ seg q z

/-- The segment `[q, z]` starts in the 2-cell `P` in the direction of the unit vector `u`, at the point `a` of the plane. -/
def StartsInCell (P : 𝒞.Cell) (a u : ℂ) (q z : X) : Prop :=
  ‖u‖ = 1 ∧ a ∈ 𝒞.poly P ∧ 𝒞.chart P a = q ∧
    ∃ s : ℝ, 0 < s ∧ a + (s : ℂ) * u ∈ 𝒞.poly P ∧ 𝒞.chart P (a + (s : ℂ) * u) ∈ seg q z

/-- Every segment starts in a 1-cell or in a 2-cell. -/
theorem exists_start [ProperSpace X] (hX : IsCAT0 X) {q z : X} (h : q ≠ z) :
    (∃ e, 𝒞.StartsInEdge e q z) ∨ ∃ P a u, 𝒞.StartsInCell P a u q z := by
  obtain ⟨ε, hε, hstar⟩ := 𝒞.exists_star hX q
  have hd : 0 < dist q z := dist_pos.mpr h
  have hm : 0 < min ε (dist q z) := lt_min hε hd
  obtain ⟨x, hx, hqx⟩ := exists_mem_seg hX q z (t := min ε (dist q z) / 2) (by linarith)
    (by linarith [min_le_right ε (dist q z)])
  have hpos : 0 < dist q x := by linarith
  have hxq : x ≠ q := (dist_pos.mp hpos).symm
  obtain ⟨hV, hE, hC⟩ := hstar x (by linarith [min_le_left ε (dist q z)])
  rcases 𝒞.covers x with hv | ⟨e, he⟩ | ⟨P, hP⟩
  · exact absurd (hV hv) hxq
  · exact Or.inl ⟨e, hE e he, x, he, hxq, hx⟩
  · obtain ⟨a, ha, haq⟩ := hC P hP
    obtain ⟨b, hb, rfl⟩ := hP
    have hab : ‖b - a‖ = dist q (𝒞.chart P b) := by
      rw [← haq, 𝒞.isometric P a ha b hb, dist_comm, dist_eq_norm]
    have hnorm : 0 < ‖b - a‖ := hab ▸ hpos
    have hbeq : a + ((‖b - a‖ : ℝ) : ℂ) * ((‖b - a‖⁻¹ : ℝ) • (b - a)) = b := by
      rw [← Complex.real_smul, smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul]
      ring
    refine Or.inr ⟨P, a, (‖b - a‖⁻¹ : ℝ) • (b - a), ?_, ha, haq, ‖b - a‖, hnorm, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm.ne']
    · rwa [hbeq]
    · rwa [hbeq]

/-- The points of the initial part of a segment that starts in a 2-cell. -/
theorem stars_cell_points (hX : IsCAT0 X) {P : 𝒞.Cell} {a u : ℂ} {q z : X} (h : 𝒞.StartsInCell P a u q z) :
    ∃ s : ℝ, 0 < s ∧ ∀ t : ℝ, 0 ≤ t → t ≤ s → a + (t : ℂ) * u ∈ 𝒞.poly P ∧ 𝒞.chart P (a + (t : ℂ) * u) ∈ seg q z ∧
      dist q (𝒞.chart P (a + (t : ℂ) * u)) = t := by
  obtain ⟨hu, ha, rfl, s, hs, hsP, hsz⟩ := h
  refine ⟨s, hs, fun t ht hts => ?_⟩
  have hmem : a + (t : ℂ) * u ∈ segment ℝ a (a + (s : ℂ) * u) := by
    rw [segment_eq_image_lineMap]
    refine ⟨t / s, ⟨div_nonneg ht hs.le, (div_le_one hs).mpr hts⟩, ?_⟩
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_left, ← Complex.real_smul, smul_smul, div_mul_cancel₀ _ hs.ne',
      Complex.real_smul, add_comm]
  have hpoly := (𝒞.stars_convex_poly P).segment_subset ha hsP hmem
  refine ⟨hpoly, seg_mono hsz ?_, ?_⟩
  · rw [𝒞.seg_chart hX P ha hsP]
    exact ⟨_, hmem, rfl⟩
  · rw [𝒞.isometric P a ha _ hpoly, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, hu, mul_one, Complex.norm_real,
      Real.norm_of_nonneg ht]

/-- If the segment meets the frontier of the 2-cell arbitrarily close to its start, then it starts in a boundary 1-cell. -/
theorem stars_of_frequently (hX : IsCAT0 X) {P : 𝒞.Cell} {a u : ℂ} {q z : X} (h : 𝒞.StartsInCell P a u q z)
    (hfr : ∃ᶠ t : ℝ in 𝓝[>] 0, a + (t : ℂ) * u ∈ frontier (𝒞.poly P)) :
    𝒞.FlatDir P u ∧ ∃ e ∈ 𝒞.bd P, 𝒞.StartsInEdge e q z := by
  obtain ⟨s, hs, hP⟩ := 𝒞.stars_cell_points hX h
  obtain ⟨hu, ha, haq, -⟩ := h
  have hexists : ∃ e ∈ 𝒞.bd P, ∃ᶠ t : ℝ in 𝓝[>] 0, 𝒞.chart P (a + (t : ℂ) * u) ∈ 𝒞.edgeSet e := by
    by_contra hcon
    have hall : ∀ e ∈ 𝒞.bd P, ∀ᶠ t : ℝ in 𝓝[>] 0, 𝒞.chart P (a + (t : ℂ) * u) ∉ 𝒞.edgeSet e := fun e he => by
      by_contra hnot
      exact hcon ⟨e, he, fun hev => hnot hev⟩
    refine hfr (((eventually_all_finite (𝒞.stars_finite_bd P)).mpr hall).mono fun t ht hmem => ?_)
    obtain ⟨e, he, hte⟩ := 𝒞.stars_frontier_edge P hmem
    exact ht e he hte
  obtain ⟨e, he, hfreq⟩ := hexists
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo 0 s := Ioo_mem_nhdsGT hs
  have hqe : q ∈ 𝒞.edgeSet e := by
    refine (𝒞.stars_isClosed_edgeSet e).mem_of_frequently_of_tendsto hfreq ?_
    rw [tendsto_iff_dist_tendsto_zero]
    have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    refine hid.congr' (hsmall.mono fun t ht => ?_)
    exact (hP t ht.1.le ht.2.le).2.2.symm.trans (dist_comm _ _)
  obtain ⟨t, hte, ht⟩ := (hfreq.and_eventually hsmall).exists
  obtain ⟨hpoly, hseg, hdist⟩ := hP t ht.1.le ht.2.le
  have hnorm : ‖(t : ℂ) * u‖ = t := by
    rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
  refine ⟨?_, e, he, hqe, _, hte, ?_, hseg⟩
  · have hne : a ≠ a + (t : ℂ) * u := fun heq => by
      have hzero : (t : ℂ) * u = 0 := by linear_combination -heq
      rw [hzero, norm_zero] at hnorm
      exact ht.1.ne hnorm
    have hflat := FlatDir.edge P e a (a + (t : ℂ) * u) he ha hpoly hne (haq.symm ▸ hqe) hte
    rwa [add_sub_cancel_left, hnorm, ← Complex.real_smul, smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul] at hflat
  · refine (dist_pos.mp ?_).symm
    rw [hdist]
    exact ht.1

/-- A segment that starts in the 2-cell `P` in the direction `u`, and also in a 1-cell or in another 2-cell, starts in a
boundary 1-cell of `P`, and `u` is a flat direction. -/
theorem flatDir_of_starts [ProperSpace X] (hX : IsCAT0 X) {P : 𝒞.Cell} {a u : ℂ} {q z : X} (h : 𝒞.StartsInCell P a u q z)
    (h' : (∃ e, 𝒞.StartsInEdge e q z) ∨ ∃ P' a' u', P' ≠ P ∧ 𝒞.StartsInCell P' a' u' q z) :
    𝒞.FlatDir P u ∧ ∃ e ∈ 𝒞.bd P, 𝒞.StartsInEdge e q z := by
  refine 𝒞.stars_of_frequently hX h (Eventually.frequently ?_)
  obtain ⟨s, hs, hP⟩ := 𝒞.stars_cell_points hX h
  have hmain : ∃ s' : ℝ, 0 < s' ∧ ∀ t, 0 < t → t < s' → t ≤ s → a + (t : ℂ) * u ∉ interior (𝒞.poly P) := by
    rcases h' with ⟨e, hqe, z', hz'e, hz'q, hz'⟩ | ⟨P', a', u', hne, h'⟩
    · refine ⟨dist q z', dist_pos.mpr hz'q.symm, fun t ht hts' hts hint => ?_⟩
      obtain ⟨-, hseg, hdist⟩ := hP t ht.le hts
      have hmem := mem_seg_of_dist_le hX hz' hseg (hdist.trans_le hts'.le)
      exact (𝒞.open_cell P _ ⟨_, hint, rfl⟩).2.1 e (seg_subset_seg hX hqe hz'e hmem)
    · obtain ⟨s', hs', hP'⟩ := 𝒞.stars_cell_points hX h'
      refine ⟨s', hs', fun t ht hts' hts hint => hne ?_⟩
      obtain ⟨-, hseg, hdist⟩ := hP t ht.le hts
      obtain ⟨hpoly', hseg', hdist'⟩ := hP' t ht.le hts'.le
      refine (𝒞.open_cell P _ ⟨_, hint, rfl⟩).2.2 P' ⟨_, hpoly', ?_⟩
      exact seg_unique hX hseg' hseg (hdist'.trans hdist.symm)
  obtain ⟨s', hs', hnot⟩ := hmain
  filter_upwards [Ioo_mem_nhdsGT (lt_min hs hs')] with t ht
  have hts : t ≤ s := (ht.2.trans_le (min_le_left _ _)).le
  exact (𝒞.stars_interior_or_frontier P (hP t ht.1.le hts).1).resolve_left
    (hnot t ht.1 (ht.2.trans_le (min_le_right _ _)) hts)

/-- A segment that starts in the 2-cell `P` and in no 1-cell starts in the interior of `P`. -/
theorem interior_of_starts [ProperSpace X] (hX : IsCAT0 X) {P : 𝒞.Cell} {a u : ℂ} {q z : X} (h : 𝒞.StartsInCell P a u q z)
    (h' : ∀ e, ¬ 𝒞.StartsInEdge e q z) : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s, 0 < s → s < s₀ →
      a + (s : ℂ) * u ∈ interior (𝒞.poly P) ∧ 𝒞.chart P (a + (s : ℂ) * u) ∈ seg q z := by
  obtain ⟨s, hs, hP⟩ := 𝒞.stars_cell_points hX h
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, a + (t : ℂ) * u ∉ frontier (𝒞.poly P) := by
    by_contra hcon
    obtain ⟨-, e, -, he⟩ := 𝒞.stars_of_frequently hX h (fun hall => hcon hall)
    exact h' e he
  obtain ⟨s₁, hs₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  refine ⟨min s s₁, lt_min hs hs₁, fun t ht hts => ?_⟩
  obtain ⟨hpoly, hseg, -⟩ := hP t ht.le (hts.trans_le (min_le_left _ _)).le
  exact ⟨(𝒞.stars_interior_or_frontier P hpoly).resolve_right (hsub ⟨ht, hts.trans_le (min_le_right _ _)⟩), hseg⟩

end BaumConnesCAT0.PolygonalComplex
