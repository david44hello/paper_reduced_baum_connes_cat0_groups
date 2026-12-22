-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.DirectionTree
public import BaumConnesCAT0.Proximity
public import BaumConnesCAT0.Transport

/-!
# Segments in different chosen directions diverge
-/

@[expose] public section

namespace BaumConnesCAT0

namespace PolyDivergeAux

/-! ### Segments -/

variable {X : Type*} [MetricSpace X]

theorem right_mem (x y : X) : y ∈ seg x y := by simp [seg]

theorem left_mem (x y : X) : x ∈ seg x y := by simp [seg]

theorem mem_comm {x y q : X} (h : q ∈ seg x y) : q ∈ seg y x := by
  change dist y q + dist q x = dist y x
  have h1 : dist x q + dist q y = dist x y := h
  rw [dist_comm y q, dist_comm q x, dist_comm y x]
  linarith

theorem mem_trans {q z z' x : X} (hz : z' ∈ seg q z) (hx : x ∈ seg q z') : x ∈ seg q z := by
  have h1 : dist q z' + dist z' z = dist q z := hz
  have h2 : dist q x + dist x z' = dist q z' := hx
  refine le_antisymm ?_ (dist_triangle _ _ _)
  linarith [dist_triangle x z' z]

theorem mem_of_dist_le (hX : IsCAT0 X) {q z z' x : X} (hz : z' ∈ seg q z) (hx : x ∈ seg q z) (h : dist q x ≤ dist q z') :
    x ∈ seg q z' :=
  (ProximityAux.seg_order hX hx hz h).1

/-- Segments are convex. -/
theorem seg_convex (hX : IsCAT0 X) {p q x y w : X} (hx : x ∈ seg p q) (hy : y ∈ seg p q) (hw : w ∈ seg x y) :
    w ∈ seg p q := by
  wlog hle : dist p x ≤ dist p y generalizing x y
  · exact this hy hx (mem_comm hw) (le_of_not_ge hle)
  obtain ⟨h1, -⟩ := ProximityAux.seg_order hX hx hy hle
  have h2 : dist x w + dist w y = dist x y := hw
  have h3 : dist p y + dist y q = dist p q := hy
  refine le_antisymm ?_ (dist_triangle _ _ _)
  linarith [dist_triangle p x w, dist_triangle w y q]

/-- One of three points of a segment lies between the two others. -/
theorem between (hX : IsCAT0 X) {x y b p p' : X} (hb : b ∈ seg x y) (hp : p ∈ seg x y) (hp' : p' ∈ seg x y) :
    b ∈ seg p p' ∨ p ∈ seg b p' ∨ p' ∈ seg b p := by
  have key : ∀ q ∈ seg x y, ∀ q' ∈ seg x y, dist x q ≤ dist x q' → dist q q' = dist x q' - dist x q ∧
      dist q' q = dist x q' - dist x q := fun q hq q' hq' h => by
    have h1 := (ProximityAux.seg_order hX hq hq' h).1
    rw [dist_comm q' q]
    constructor <;> linarith
  change dist p b + dist b p' = dist p p' ∨ dist b p + dist p p' = dist b p' ∨ dist b p' + dist p' p = dist b p
  rcases le_total (dist x b) (dist x p) with h1 | h1 <;> rcases le_total (dist x b) (dist x p') with h2 | h2 <;>
    rcases le_total (dist x p) (dist x p') with h3 | h3
  · have := key _ hb _ hp h1; have := key _ hb _ hp' h2; have := key _ hp _ hp' h3
    right; left; linarith
  · have := key _ hb _ hp h1; have := key _ hb _ hp' h2; have := key _ hp' _ hp h3
    right; right; linarith
  · have := key _ hb _ hp h1; have := key _ hp' _ hb h2; have := key _ hp _ hp' h3
    left; linarith
  · have := key _ hb _ hp h1; have := key _ hp' _ hb h2; have := key _ hp' _ hp h3
    left; linarith
  · have := key _ hp _ hb h1; have := key _ hb _ hp' h2; have := key _ hp _ hp' h3
    left; linarith
  · have := key _ hp _ hb h1; have := key _ hb _ hp' h2; have := key _ hp' _ hp h3
    left; linarith
  · have := key _ hp _ hb h1; have := key _ hp' _ hb h2; have := key _ hp _ hp' h3
    right; right; linarith
  · have := key _ hp _ hb h1; have := key _ hp' _ hb h2; have := key _ hp' _ hp h3
    right; left; linarith

theorem isClosed_seg (x y : X) : IsClosed (seg x y) :=
  isClosed_eq ((continuous_const.dist continuous_id).add (continuous_id.dist continuous_const)) continuous_const

/-- The last point of a segment in a closed set. -/
theorem exists_last [ProperSpace X] {S : Set X} (hS : IsClosed S) {p p' : X} (hp : p ∈ S) :
    ∃ m ∈ S, m ∈ seg p p' ∧ ∀ x ∈ S, x ∈ seg p p' → dist p x ≤ dist p m := by
  have hK : IsCompact (S ∩ seg p p') := by
    refine (isCompact_closedBall p (dist p p')).of_isClosed_subset (hS.inter (isClosed_seg p p')) fun x hx => ?_
    have h1 : dist p x + dist x p' = dist p p' := hx.2
    rw [Metric.mem_closedBall, dist_comm]
    linarith [dist_nonneg (x := x) (y := p')]
  obtain ⟨m, hm, hmax⟩ := hK.exists_isMaxOn ⟨p, hp, left_mem p p'⟩
    (f := fun x => dist p x) (continuous_const.dist continuous_id).continuousOn
  exact ⟨m, hm.1, hm.2, fun x hx hx' => hmax ⟨hx, hx'⟩⟩

/-- The last point of a segment in a closed set is not in the interior, unless it is the end of the segment. -/
theorem last_notMem (hX : IsCAT0 X) {S O : Set X} (hO : IsOpen O) (hOS : O ⊆ S) {p p' m : X} (hm : m ∈ seg p p')
    (hmp : m ≠ p') (hlast : ∀ x ∈ S, x ∈ seg p p' → dist p x ≤ dist p m) : m ∉ O := by
  intro hmO
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO m hmO
  have h1 : dist p m + dist m p' = dist p p' := hm
  have h2 := dist_pos.2 hmp
  have h3 : 0 < min (ε / 2) (dist m p') := lt_min (by linarith) h2
  obtain ⟨x, hx, hpx⟩ := ProximityAux.exists_radius hX (p := p) (y := p') (r := dist p m + min (ε / 2) (dist m p'))
    (by linarith [dist_nonneg (x := p) (y := m)]) (by linarith [min_le_right (ε / 2) (dist m p')])
  have h4 := (ProximityAux.seg_order hX hm hx (by linarith)).1
  have h5 : x ∈ O := hball (by
    rw [Metric.mem_ball, dist_comm]
    linarith [min_le_left (ε / 2) (dist m p')])
  linarith [hlast x (hOS h5) hx]

/-! ### The plane -/

/-- Two rays in different directions. -/
theorem two_rays {u u' : ℂ} {r r' δ : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1)
    (hδ : δ ≤ ‖u - u'‖) : δ / 4 * (r + r') ≤ ‖r • u - r' • u'‖ := by
  have h1 : |r - r'| ≤ ‖r • u - r' • u'‖ := by
    have h := abs_norm_sub_norm_le (r • u) (r' • u')
    rwa [norm_smul, norm_smul, hu, hu', mul_one, mul_one, Real.norm_of_nonneg hr, Real.norm_of_nonneg hr'] at h
  have h2 : r' * ‖u - u'‖ ≤ |r - r'| + ‖r • u - r' • u'‖ := by
    calc r' * ‖u - u'‖ = ‖r' • (u - u')‖ := by rw [norm_smul, Real.norm_of_nonneg hr']
      _ = ‖(r' - r) • u + (r • u - r' • u')‖ := by congr 1; module
      _ ≤ ‖(r' - r) • u‖ + ‖r • u - r' • u'‖ := norm_add_le _ _
      _ = _ := by rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_sub_comm]
  have h3 : r * ‖u - u'‖ ≤ |r - r'| + ‖r • u - r' • u'‖ := by
    calc r * ‖u - u'‖ = ‖r • (u - u')‖ := by rw [norm_smul, Real.norm_of_nonneg hr]
      _ = ‖(r' - r) • u' + (r • u - r' • u')‖ := by congr 1; module
      _ ≤ ‖(r' - r) • u'‖ + ‖r • u - r' • u'‖ := norm_add_le _ _
      _ = _ := by rw [norm_smul, hu', mul_one, Real.norm_eq_abs, abs_sub_comm]
  have h4 := mul_le_mul_of_nonneg_left hδ hr
  have h5 := mul_le_mul_of_nonneg_left hδ hr'
  linarith

end PolyDivergeAux

namespace PolygonalComplex

open PolyDivergeAux

universe u

variable {X : Type u} [MetricSpace X] (𝒞 : PolygonalComplex X)

/-! ### Cells and edges -/

theorem diverge_chart_inj {P : 𝒞.Cell} {a b : ℂ} (ha : a ∈ 𝒞.poly P) (hb : b ∈ 𝒞.poly P)
    (h : 𝒞.chart P a = 𝒞.chart P b) : a = b := by
  have h1 := 𝒞.isometric P a ha b hb
  rw [h, dist_self] at h1
  exact dist_eq_zero.1 h1.symm

theorem diverge_isCompact_poly (P : 𝒞.Cell) : IsCompact (𝒞.poly P) := by
  obtain ⟨⟨s, hs⟩, -⟩ := 𝒞.polygon P
  rw [hs]
  exact s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)

theorem diverge_convex_poly (P : 𝒞.Cell) : Convex ℝ (𝒞.poly P) := by
  obtain ⟨⟨s, hs⟩, -⟩ := 𝒞.polygon P
  rw [hs]
  exact convex_convexHull ℝ _

theorem diverge_isClosed_cellSet (P : 𝒞.Cell) : IsClosed (𝒞.cellSet P) := by
  refine ((𝒞.diverge_isCompact_poly P).image_of_continuousOn ?_).isClosed
  refine LipschitzOnWith.continuousOn (K := 1) (LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_)
  rw [𝒞.isometric P z hz w hw, NNReal.coe_one, one_mul]

theorem diverge_edge_subset {P : 𝒞.Cell} {e : 𝒞.Edge} (he : e ∈ 𝒞.bd P) : 𝒞.edgeSet e ⊆ 𝒞.cellSet P := by
  intro x hx
  have h1 : x ∈ 𝒞.chart P '' frontier (𝒞.poly P) := by
    rw [𝒞.boundary P]
    exact Set.mem_biUnion he hx
  obtain ⟨a, ha, rfl⟩ := h1
  exact ⟨a, (𝒞.diverge_isCompact_poly P).isClosed.frontier_subset ha, rfl⟩

/-- A point of a closed 2-cell that is not in the open 2-cell lies on a boundary 1-cell. -/
theorem diverge_exists_bd {P : 𝒞.Cell} {x : X} (hx : x ∈ 𝒞.cellSet P) (hx' : x ∉ 𝒞.chart P '' interior (𝒞.poly P)) :
    ∃ e ∈ 𝒞.bd P, x ∈ 𝒞.edgeSet e := by
  obtain ⟨a, ha, rfl⟩ := hx
  have h1 : 𝒞.chart P a ∈ 𝒞.chart P '' frontier (𝒞.poly P) := by
    refine ⟨a, ?_, rfl⟩
    rw [(𝒞.diverge_isCompact_poly P).isClosed.frontier_eq]
    exact ⟨ha, fun h => hx' ⟨a, h, rfl⟩⟩
  rw [𝒞.boundary P] at h1
  obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.1 h1
  exact ⟨e, he, hxe⟩

theorem diverge_edge_unique {x : X} (hv : x ∉ 𝒞.vertex) {e e' : 𝒞.Edge} (he : x ∈ 𝒞.edgeSet e) (he' : x ∈ 𝒞.edgeSet e') :
    e' = e :=
  (𝒞.open_edge e x he (fun h => hv (h ▸ 𝒞.fst_mem e)) (fun h => hv (h ▸ 𝒞.snd_mem e))).2 e' he'

theorem diverge_mem_bd {P : 𝒞.Cell} {e : 𝒞.Edge} {x : X} (hx : x ∈ 𝒞.cellSet P) (hv : x ∉ 𝒞.vertex)
    (he : x ∈ 𝒞.edgeSet e) : e ∈ 𝒞.bd P := by
  obtain ⟨e', he', hx'⟩ := 𝒞.diverge_exists_bd hx fun h => (𝒞.open_cell P x h).2.1 e he
  rwa [𝒞.diverge_edge_unique hv he hx'] at he'

/-! ### The beginning of a segment -/

theorem diverge_starts_iff (hX : IsCAT0 X) {q z z' : X} (hz : z' ∈ seg q z) (hne : z' ≠ q) :
    𝒞.StartsChosen q z ↔ 𝒞.StartsChosen q z' := by
  constructor
  · rintro (⟨e, hq, y, hy, hyq, hyz⟩ | ⟨P, a, u, ⟨hu, ha, rfl, s, hs, hsP, hsz⟩, hch⟩)
    · rcases le_total (dist q y) (dist q z') with h | h
      · exact Or.inl ⟨e, hq, y, hy, hyq, mem_of_dist_le hX hz hyz h⟩
      · exact Or.inl ⟨e, hq, z', seg_convex hX hq hy (mem_of_dist_le hX hyz hz h), hne, right_mem _ _⟩
    · rcases le_total (dist (𝒞.chart P a) (𝒞.chart P (a + (s : ℂ) * u))) (dist (𝒞.chart P a) z') with h | h
      · exact Or.inr ⟨P, a, u, ⟨hu, ha, rfl, s, hs, hsP, mem_of_dist_le hX hz hsz h⟩, hch⟩
      · have h1 := mem_of_dist_le hX hsz hz h
        rw [𝒞.seg_chart hX P ha hsP, segment_eq_image'] at h1
        obtain ⟨b, ⟨r, ⟨hr0, hr1⟩, rfl⟩, rfl⟩ := h1
        have hbP : a + r • (a + (s : ℂ) * u - a) ∈ 𝒞.poly P :=
          (𝒞.diverge_convex_poly P).add_smul_sub_mem ha hsP ⟨hr0, hr1⟩
        have hr : r ≠ 0 := by
          rintro rfl
          simp at hne
        have h2 : a + ((r * s : ℝ) : ℂ) * u = a + r • (a + (s : ℂ) * u - a) := by
          rw [Complex.real_smul]
          push_cast
          ring
        refine Or.inr ⟨P, a, u, ⟨hu, ha, rfl, r * s, mul_pos (lt_of_le_of_ne hr0 hr.symm) hs, ?_, ?_⟩, hch⟩
        · rwa [h2]
        · rw [h2]
          exact right_mem _ _
  · rintro (⟨e, hq, y, hy, hyq, hyz⟩ | ⟨P, a, u, ⟨hu, ha, haq, s, hs, hsP, hsz⟩, hch⟩)
    · exact Or.inl ⟨e, hq, y, hy, hyq, mem_trans hz hyz⟩
    · exact Or.inr ⟨P, a, u, ⟨hu, ha, haq, s, hs, hsP, mem_trans hz hsz⟩, hch⟩

theorem isGerm_startsChosen [ProperSpace X] (hX : IsCAT0 X) : IsGerm 𝒞.StartsChosen :=
  fun _ _ _ hz hne => 𝒞.diverge_starts_iff hX hz hne

/-- The direction of a segment that lies in a 2-cell and starts in a chosen direction. -/
theorem diverge_chosenDir [ProperSpace X] (hX : IsCAT0 X) {P : 𝒞.Cell} {a w : ℂ} (ha : a ∈ 𝒞.poly P) (hw : w ∈ 𝒞.poly P)
    (haw : w ≠ a) (h : 𝒞.StartsChosen (𝒞.chart P a) (𝒞.chart P w)) : 𝒞.ChosenDir P ((‖w - a‖⁻¹ : ℝ) • (w - a)) := by
  have hpos : 0 < ‖w - a‖ := norm_pos_iff.2 (sub_ne_zero.2 haw)
  have hs : a + ((‖w - a‖ : ℝ) : ℂ) * ((‖w - a‖⁻¹ : ℝ) • (w - a)) = w := by
    rw [← Complex.real_smul, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    ring
  have hst : 𝒞.StartsInCell P a ((‖w - a‖⁻¹ : ℝ) • (w - a)) (𝒞.chart P a) (𝒞.chart P w) := by
    refine ⟨?_, ha, rfl, ‖w - a‖, hpos, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
    · rwa [hs]
    · rw [hs]
      exact right_mem _ _
  rcases h with he | ⟨P', a', u', h', hch⟩
  · exact FlatDir.chosen 𝒞 (𝒞.flatDir_of_starts hX hst (Or.inl he)).1
  · by_cases hP : P' = P
    · subst hP
      obtain ⟨hu', ha', haq', s', hs', hsP', hsz'⟩ := h'
      obtain rfl : a' = a := 𝒞.diverge_chart_inj ha' ha haq'
      rw [𝒞.seg_chart hX P' ha' hw, segment_eq_image'] at hsz'
      obtain ⟨b, ⟨r, ⟨hr0, hr1⟩, rfl⟩, hb⟩ := hsz'
      have h2 := 𝒞.diverge_chart_inj ((𝒞.diverge_convex_poly P').add_smul_sub_mem ha' hw ⟨hr0, hr1⟩) hsP' hb
      have h3 : r • (w - a') = s' • u' := by
        rw [Complex.real_smul (x := s')]
        exact add_left_cancel h2
      have h4 := congrArg norm h3
      rw [norm_smul, norm_smul, hu', mul_one, Real.norm_of_nonneg hr0, Real.norm_of_nonneg hs'.le] at h4
      have h5 : (‖w - a'‖⁻¹ : ℝ) • (w - a') = u' := by
        have hr : r ≠ 0 := by
          rintro rfl
          rw [zero_mul] at h4
          exact hs'.ne h4
        have h6 : u' = (s'⁻¹ : ℝ) • (r • (w - a')) := by
          rw [h3, smul_smul, inv_mul_cancel₀ hs'.ne', one_smul]
        rw [h6, ← h4, smul_smul]
        congr 1
        field_simp
      rwa [h5]
    · exact FlatDir.chosen 𝒞 (𝒞.flatDir_of_starts hX hst (Or.inr ⟨P', a', u', hP, h'⟩)).1

/-- Two segments in one 2-cell that start at the same point in chosen directions. -/
theorem diverge_in_cell [ProperSpace X] (hX : IsCAT0 X) {δ : ℝ}
    (hgap : ∀ P u u', 𝒞.ChosenDir P u → 𝒞.ChosenDir P u' → u ≠ u' → δ ≤ ‖u - u'‖) {P : 𝒞.Cell} {b p p' : X}
    (hb : b ∈ 𝒞.cellSet P) (hp : p ∈ 𝒞.cellSet P) (hp' : p' ∈ 𝒞.cellSet P) (hpb : p ≠ b) (hpb' : p' ≠ b)
    (h : 𝒞.StartsChosen b p) (h' : 𝒞.StartsChosen b p') :
    δ / 4 * (dist b p + dist b p') ≤ dist p p' ∨ p ∈ seg b p' ∨ p' ∈ seg b p := by
  obtain ⟨a, ha, rfl⟩ := hb
  obtain ⟨w, hw, rfl⟩ := hp
  obtain ⟨w', hw', rfl⟩ := hp'
  have hwa : w ≠ a := fun h => hpb (by rw [h])
  have hwa' : w' ≠ a := fun h => hpb' (by rw [h])
  have hch := 𝒞.diverge_chosenDir hX ha hw hwa h
  have hch' := 𝒞.diverge_chosenDir hX ha hw' hwa' h'
  have hpos : 0 < ‖w - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hwa)
  have hpos' : 0 < ‖w' - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hwa')
  have hd : dist (𝒞.chart P a) (𝒞.chart P w) = ‖w - a‖ := by
    rw [𝒞.isometric P a ha w hw, dist_comm, dist_eq_norm]
  have hd' : dist (𝒞.chart P a) (𝒞.chart P w') = ‖w' - a‖ := by
    rw [𝒞.isometric P a ha w' hw', dist_comm, dist_eq_norm]
  have hdd : dist (𝒞.chart P w) (𝒞.chart P w') = ‖w - w'‖ := by rw [𝒞.isometric P w hw w' hw', dist_eq_norm]
  have hsub : w - w' = ‖w - a‖ • ((‖w - a‖⁻¹ : ℝ) • (w - a)) - ‖w' - a‖ • ((‖w' - a‖⁻¹ : ℝ) • (w' - a)) := by
    rw [smul_smul, smul_smul, mul_inv_cancel₀ hpos.ne', mul_inv_cancel₀ hpos'.ne', one_smul, one_smul]
    ring
  by_cases heq : (‖w - a‖⁻¹ : ℝ) • (w - a) = (‖w' - a‖⁻¹ : ℝ) • (w' - a)
  · right
    have h1 : ‖w - w'‖ = |‖w - a‖ - ‖w' - a‖| := by
      rw [hsub, ← heq, ← sub_smul, norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne', mul_one,
        Real.norm_eq_abs]
    rcases le_total ‖w - a‖ ‖w' - a‖ with hle | hle
    · left
      change _ + _ = _
      rw [hd, hd', hdd, h1, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
      ring
    · right
      change _ + _ = _
      rw [dist_comm (𝒞.chart P w'), hd, hd', hdd, h1, abs_of_nonneg (sub_nonneg.2 hle)]
      ring
  · left
    rw [hd, hd', hdd, hsub]
    exact two_rays hpos.le hpos'.le (ChosenDir.norm_eq 𝒞 hch) (ChosenDir.norm_eq 𝒞 hch') (hgap P _ _ hch hch' heq)

/-- If a point of the open 2-cell `P` is joined to a point `b` of `P`, then all points of the segment except `b` are in the
open 2-cell. -/
theorem diverge_mem_interior (hX : IsCAT0 X) {P : 𝒞.Cell} {b p m : X} (hb : b ∈ 𝒞.cellSet P)
    (hp : p ∈ 𝒞.chart P '' interior (𝒞.poly P)) (hm : m ∈ seg b p) (hmb : m ≠ b) :
    m ∈ 𝒞.chart P '' interior (𝒞.poly P) := by
  obtain ⟨a, ha, rfl⟩ := hb
  obtain ⟨w, hw, rfl⟩ := hp
  rw [𝒞.seg_chart hX P ha (interior_subset hw), segment_eq_image'] at hm
  obtain ⟨c, ⟨r, ⟨hr0, hr1⟩, rfl⟩, rfl⟩ := hm
  have hr : r ≠ 0 := by
    rintro rfl
    simp at hmb
  exact ⟨_, (𝒞.diverge_convex_poly P).add_smul_sub_mem_interior ha hw ⟨lt_of_le_of_ne hr0 hr.symm, hr1⟩, rfl⟩

/-! ### Two segments near their common start -/

/-- A 2-cell `Q` that contains `p`, such that no 1-cell contains `p` and the last point of `[p, p']` in `Q`. -/
theorem diverge_exists_cell [ProperSpace X] (hX : IsCAT0 X) {p p' : X}
    (hv : ∀ x ∈ seg p p', x ∉ 𝒞.vertex) (hedge : ∀ e, p ∈ 𝒞.edgeSet e → p' ∉ 𝒞.edgeSet e) :
    ∃ Q, p ∈ 𝒞.cellSet Q ∧ ∀ m ∈ seg p p', (∀ x ∈ 𝒞.cellSet Q, x ∈ seg p p' → dist p x ≤ dist p m) →
      ∀ e, p ∈ 𝒞.edgeSet e → m ∉ 𝒞.edgeSet e := by
  by_cases hpe : ∃ e, p ∈ 𝒞.edgeSet e
  · obtain ⟨e, hpe⟩ := hpe
    obtain ⟨m, hme, hm, hlast⟩ := exists_last (p' := p') (isClosed_seg (𝒞.fst e) (𝒞.snd e)) hpe
    have hmp : m ≠ p' := fun h => hedge e hpe (h ▸ hme)
    have hmv := hv m hm
    -- a point of `[m, p']` other than `m` is farther from `p` than `m`
    have hfar : ∀ y ∈ seg m p', y ≠ m → y ∈ seg p p' ∧ dist p m < dist p y := fun y hy hne => by
      have h1 : dist m y + dist y p' = dist m p' := hy
      have h2 : dist p m + dist m p' = dist p p' := hm
      have h3 := dist_pos.2 hne.symm
      exact ⟨seg_convex hX hm (right_mem p p') hy, by linarith [dist_triangle p y p']⟩
    rcases 𝒞.exists_start hX hmp with ⟨e', hme', y, hye', hne, hy⟩ | ⟨Q, a, u, hu, ha, haq, s, hs, hsP, hsz⟩
    · obtain rfl := 𝒞.diverge_edge_unique hmv hme hme'
      obtain ⟨h1, h2⟩ := hfar y hy hne
      exact absurd (hlast y hye' h1) (not_le.2 h2)
    · have hmQ : m ∈ 𝒞.cellSet Q := ⟨a, ha, haq⟩
      have hne : 𝒞.chart Q (a + (s : ℂ) * u) ≠ m := by
        rw [← haq]
        intro h
        have h1 := 𝒞.diverge_chart_inj hsP ha h
        have h2 : (s : ℂ) * u = 0 := by linear_combination h1
        have h3 := congrArg norm h2
        rw [norm_mul, hu, mul_one, Complex.norm_real, norm_zero, Real.norm_of_nonneg hs.le] at h3
        exact hs.ne' h3
      obtain ⟨h1, h2⟩ := hfar _ hsz hne
      refine ⟨Q, 𝒞.diverge_edge_subset (𝒞.diverge_mem_bd hmQ hmv hme) hpe, fun m' hm' hlast' e' hpe' hme' => ?_⟩
      obtain rfl := 𝒞.diverge_edge_unique (hv p (left_mem p p')) hpe hpe'
      exact absurd (hlast m' hme' hm') (not_le.2 (h2.trans_le (hlast' _ ⟨_, hsP, rfl⟩ h1)))
  · rcases 𝒞.covers p with h | ⟨e, he⟩ | ⟨Q, hQ⟩
    · exact absurd h (hv p (left_mem p p'))
    · exact absurd ⟨e, he⟩ hpe
    · exact ⟨Q, hQ, fun _ _ _ e he => absurd ⟨e, he⟩ hpe⟩

/-- One half of the estimate for two segments near their common start `b`. -/
theorem diverge_half [ProperSpace X] (hX : IsCAT0 X) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ P u u', 𝒞.ChosenDir P u → 𝒞.ChosenDir P u' → u ≠ u' → δ ≤ ‖u - u'‖) {b p p' : X}
    (hstar : ∀ x ∈ seg p p', (x ∈ 𝒞.vertex → x = b) ∧ (∀ e, x ∈ 𝒞.edgeSet e → b ∈ 𝒞.edgeSet e) ∧
      ∀ P, x ∈ 𝒞.cellSet P → b ∈ 𝒞.cellSet P)
    (h : 𝒞.StartsChosen b p) (h' : 𝒞.StartsChosen b p') (hb : b ∉ seg p p') (h1 : p ∉ seg b p') (h2 : p' ∉ seg b p) :
    δ / 4 * dist b p ≤ dist p p' := by
  have hne : ∀ x ∈ seg p p', x ≠ b := fun x hx hxb => hb (hxb ▸ hx)
  have hv : ∀ x ∈ seg p p', x ∉ 𝒞.vertex := fun x hx hxv => hne x hx ((hstar x hx).1 hxv)
  have hp := left_mem p p'
  have hp' := right_mem p p'
  have hfin : ∀ m, δ / 4 * (dist b p + dist b m) ≤ dist p m → m ∈ seg p p' → δ / 4 * dist b p ≤ dist p p' := by
    intro m hm hms
    have h3 : dist p m + dist m p' = dist p p' := hms
    have h4 : 0 ≤ δ / 4 * dist b m := mul_nonneg (by linarith) dist_nonneg
    linarith [dist_nonneg (x := m) (y := p')]
  obtain ⟨Q, hpQ, hQ⟩ := 𝒞.diverge_exists_cell hX hv fun e he he' => by
    rcases between hX ((hstar p hp).2.1 e he) he he' with h3 | h3 | h3
    exacts [hb h3, h1 h3, h2 h3]
  have hbQ := (hstar p hp).2.2 Q hpQ
  obtain ⟨m, hmQ, hm, hlast⟩ := exists_last (p' := p') (𝒞.diverge_isClosed_cellSet Q) hpQ
  by_cases hmp : m = p'
  · subst hmp
    rcases 𝒞.diverge_in_cell hX hgap hbQ hpQ hmQ (hne p hp) (hne m hm) h h' with h3 | h3 | h3
    exacts [hfin m h3 hm, absurd h3 h1, absurd h3 h2]
  have hmO := last_notMem hX (𝒞.isOpen_openCell hX Q) (Set.image_mono interior_subset) hm hmp hlast
  obtain ⟨e, he, hme⟩ := 𝒞.diverge_exists_bd hmQ hmO
  have hbe := (hstar m hm).2.1 e hme
  have hmch : 𝒞.StartsChosen b m := Or.inl ⟨e, hbe, m, hme, hne m hm, right_mem b m⟩
  rcases 𝒞.diverge_in_cell hX hgap hbQ hpQ hmQ (hne p hp) (hne m hm) h hmch with h3 | h3 | h3
  · exact hfin m h3 hm
  · exact absurd hme (hQ m hm hlast e (seg_convex hX hbe hme h3))
  · obtain ⟨e', he', hpe'⟩ := 𝒞.diverge_exists_bd hpQ fun hpO =>
      hmO (𝒞.diverge_mem_interior hX hbQ hpO h3 (hne m hm))
    exact absurd (seg_convex hX ((hstar p hp).2.1 e' hpe') hpe' h3) (hQ m hm hlast e' hpe')

theorem diverges_startsChosen [ProperSpace X] (hX : IsCAT0 X) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ P u u', 𝒞.ChosenDir P u → 𝒞.ChosenDir P u' → u ≠ u' → δ ≤ ‖u - u'‖) :
    ∃ c : ℝ, 0 < c ∧ Diverges 𝒞.StartsChosen c := by
  refine ⟨min (δ / 8) 1, lt_min (by linarith) one_pos, fun b z z' hz hz' hA hA' hcom => ?_⟩
  obtain ⟨ε, hε, hstar⟩ := 𝒞.exists_star hX b
  have hr := dist_pos.2 hz.symm
  have hr' := dist_pos.2 hz'.symm
  -- the points `p` and `p'` at the fraction `t` of the two segments
  obtain ⟨t, ht0, ht1, htε⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t * (dist b z + dist b z') < ε := by
    have h1 : 0 < ε / (2 * (dist b z + dist b z')) := by positivity
    refine ⟨min 1 (ε / (2 * (dist b z + dist b z'))), lt_min one_pos h1, min_le_left _ _, ?_⟩
    calc _ ≤ ε / (2 * (dist b z + dist b z')) * (dist b z + dist b z') :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  obtain ⟨p, hp⟩ := exists_fraction hX b z ht0.le ht1
  obtain ⟨p', hp'⟩ := exists_fraction hX b z' ht0.le ht1
  have hpz := ComparisonAux.mem_seg_of_isFraction hp
  have hpz' := ComparisonAux.mem_seg_of_isFraction hp'
  have hle := fraction_le hX ht0.le ht1 hp hp'
  have hpb : p ≠ b := (dist_pos.1 (by rw [hp.1]; positivity)).symm
  have hpb' : p' ≠ b := (dist_pos.1 (by rw [hp'.1]; positivity)).symm
  have hch := (𝒞.diverge_starts_iff hX hpz hpb).1 hA
  have hch' := (𝒞.diverge_starts_iff hX hpz' hpb').1 hA'
  suffices hmain : min (δ / 8) 1 * (dist b p + dist b p') ≤ dist p p' by
    rw [hp.1, hp'.1] at hmain
    refine le_of_mul_le_mul_left ?_ ht0
    linarith
  have hnear : ∀ x ∈ seg p p', dist b x < ε := fun x hx => by
    have h1 : dist p x + dist x p' = dist p p' := hx
    have h2 := dist_triangle b p x
    have h3 := dist_triangle b p' x
    have h4 := dist_triangle p b p'
    rw [dist_comm p' x] at h3
    rw [dist_comm p b] at h4
    have h5 := hp.1
    have h6 := hp'.1
    linarith
  have hsum : 0 ≤ dist b p + dist b p' := add_nonneg dist_nonneg dist_nonneg
  by_cases hb : b ∈ seg p p'
  · have h1 : dist p b + dist b p' = dist p p' := hb
    rw [dist_comm p b] at h1
    calc _ ≤ 1 * (dist b p + dist b p') := mul_le_mul_of_nonneg_right (min_le_right _ _) hsum
      _ = _ := by rw [one_mul, h1]
  · have h1 : p ∉ seg b p' := fun h => hpb (hcom p hpz (mem_trans hpz' h))
    have h2 : p' ∉ seg b p := fun h => hpb' (hcom p' (mem_trans hpz h) hpz')
    have h3 := 𝒞.diverge_half hX hδ hgap (fun x hx => hstar x (hnear x hx)) hch hch' hb h1 h2
    have h4 := 𝒞.diverge_half hX hδ hgap (fun x hx => hstar x (hnear x (mem_comm hx))) hch' hch
      (fun h => hb (mem_comm h)) h2 h1
    rw [dist_comm p' p] at h4
    calc _ ≤ δ / 8 * (dist b p + dist b p') := mul_le_mul_of_nonneg_right (min_le_left _ _) hsum
      _ ≤ _ := by linarith

end PolygonalComplex

end BaumConnesCAT0
