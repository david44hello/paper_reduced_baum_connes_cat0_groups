-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Stars

/-!
# Geodesics cross an edge straight
-/

@[expose] public section

namespace BaumConnesCAT0.PolygonalComplex

universe u

variable {X : Type u} [MetricSpace X] (𝒞 : PolygonalComplex X)

/-- A convex set with interior points that has the segment `[p, q]` in its boundary lies in the upper half plane, in suitable
coordinates in which `[p, q]` is the segment `[0, dist p q]` of the real axis. -/
theorem edge_normal_form {K : Set ℂ} (hK : Convex ℝ K) (hint : (interior K).Nonempty) {p q : ℂ} (hp : p ∈ K) (hq : q ∈ K)
    (hpq : p ≠ q) (hm : midpoint ℝ p q ∉ interior K) :
    ∃ α : ℂ ≃ᵃⁱ[ℝ] ℂ, α 0 = p ∧ α (dist p q : ℝ) = q ∧ ∀ z ∈ K, 0 ≤ (α.symm z).im := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hK.interior isOpen_interior hm
  have hle : ∀ z ∈ K, f z ≤ f (midpoint ℝ p q) := by
    intro z hz
    have hcl : z ∈ closure (interior K) := by
      rw [hK.closure_interior_eq_closure_of_nonempty_interior hint]
      exact subset_closure hz
    exact closure_minimal (fun w hw => (hf w hw).le) (isClosed_le f.continuous continuous_const) hcl
  have hmid : f (midpoint ℝ p q) = (f p + f q) / 2 := by
    rw [midpoint_eq_smul_add, map_smul, map_add, smul_eq_mul, invOf_eq_inv]
    ring
  have hfpq : f p = f q := by linarith [hle p hp, hle q hq]
  have hfm : f (midpoint ℝ p q) = f p := by rw [hmid, ← hfpq]; ring
  have hL : 0 < dist p q := dist_pos.mpr hpq
  set c : Circle := Circle.exp (Complex.arg (q - p)) with hc
  have hcq : (c : ℂ) * (dist p q : ℝ) = q - p := by
    rw [hc, Circle.coe_exp, dist_comm, dist_eq_norm, mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I _
  let β : ℂ ≃ᵃⁱ[ℝ] ℂ := (rotation c).toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ ℂ p)
  have hβ : ∀ z, β z = p + c * z := fun z => rfl
  have hfc : f c = 0 := by
    have hmul : f ((dist p q : ℝ) • (c : ℂ)) = 0 := by
      rw [Complex.real_smul, mul_comm, hcq, map_sub, hfpq, sub_self]
    rw [map_smul, smul_eq_mul] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hL.ne'
  have hfβ : ∀ z, f (β z) = f p + z.im * f (c * Complex.I) := by
    intro z
    have hz : β z = p + (z.re • (c : ℂ) + z.im • ((c : ℂ) * Complex.I)) := by
      rw [hβ, Complex.real_smul, Complex.real_smul]
      conv_lhs => rw [← Complex.re_add_im z]
      ring
    rw [hz, map_add, map_add, map_smul, map_smul, hfc, smul_zero, zero_add, smul_eq_mul]
  have hfs : ∀ z, f z = f p + (β.symm z).im * f (c * Complex.I) := by
    intro z
    rw [← hfβ, β.apply_symm_apply]
  have hβq : β (dist p q : ℝ) = q := by rw [hβ, hcq]; ring
  have hβp : β 0 = p := by rw [hβ]; ring
  rcases lt_trichotomy (f (c * Complex.I)) 0 with hneg | hzero | hpos
  · refine ⟨β, hβp, hβq, fun z hz => ?_⟩
    have hz' := hle z hz
    rw [hfm, hfs z] at hz'
    by_contra hcon
    push Not at hcon
    linarith [mul_pos_of_neg_of_neg hcon hneg]
  · obtain ⟨z, hz⟩ := hint
    have hz' := hf z hz
    rw [hfm, hfs z, hzero, mul_zero, add_zero] at hz'
    exact absurd hz' (lt_irrefl _)
  · refine ⟨Complex.conjLIE.toAffineIsometryEquiv.trans β, ?_, ?_, fun z hz => ?_⟩
    · change β (Complex.conjLIE 0) = p
      rw [map_zero, hβp]
    · change β (Complex.conjLIE (dist p q : ℝ)) = q
      rw [Complex.conjLIE_apply, Complex.conj_ofReal, hβq]
    · change 0 ≤ (Complex.conjLIE.symm (β.symm z)).im
      rw [Complex.conjLIE_symm, Complex.conjLIE_apply, Complex.conj_im]
      have hz' := hle z hz
      rw [hfm, hfs z] at hz'
      by_contra hcon
      push Not at hcon
      have hpos' : 0 < (β.symm z).im := by linarith
      linarith [mul_pos hpos' hpos]

/-- The coordinates of a 2-cell `P` at its boundary 1-cell `e`: the 1-cell is a segment of the real axis, and the polygon lies in
the upper half plane. -/
theorem edge_coords (hX : IsCAT0 X) {P : 𝒞.Cell} {e : 𝒞.Edge} (he : e ∈ 𝒞.bd P) :
    ∃ α : ℂ ≃ᵃⁱ[ℝ] ℂ, (∀ t : ℝ, 0 ≤ t → t ≤ dist (𝒞.fst e) (𝒞.snd e) → α t ∈ 𝒞.poly P ∧
        IsFraction (t / dist (𝒞.fst e) (𝒞.snd e)) (𝒞.fst e) (𝒞.snd e) (𝒞.chart P (α t))) ∧
      (∀ z ∈ 𝒞.poly P, 𝒞.chart P z ∈ 𝒞.edgeSet e → ∃ t : ℝ, 0 ≤ t ∧ t ≤ dist (𝒞.fst e) (𝒞.snd e) ∧ z = α t) ∧
      ∀ z ∈ 𝒞.poly P, 0 ≤ (α.symm z).im := by
  obtain ⟨⟨s, hs⟩, hint⟩ := 𝒞.polygon P
  have hK : Convex ℝ (𝒞.poly P) := hs ▸ convex_convexHull ℝ _
  have hcl : IsClosed (𝒞.poly P) := hs ▸ s.finite_toSet.isClosed_convexHull ℝ
  have hsub : 𝒞.edgeSet e ⊆ 𝒞.chart P '' 𝒞.poly P := by
    intro x hx
    have hx' : x ∈ 𝒞.chart P '' frontier (𝒞.poly P) := by
      rw [𝒞.boundary P]
      exact Set.mem_biUnion he hx
    exact Set.image_mono hcl.frontier_subset hx'
  have hfst : 𝒞.fst e ∈ 𝒞.edgeSet e := by
    change dist _ _ + dist _ _ = dist _ _
    rw [dist_self, zero_add]
  have hsnd : 𝒞.snd e ∈ 𝒞.edgeSet e := by
    change dist _ _ + dist _ _ = dist _ _
    rw [dist_self, add_zero]
  obtain ⟨p, hp, hpe⟩ := hsub hfst
  obtain ⟨q, hq, hqe⟩ := hsub hsnd
  have hseg : 𝒞.edgeSet e = 𝒞.chart P '' segment ℝ p q := by
    rw [← 𝒞.seg_chart hX P hp hq, hpe, hqe]
    rfl
  have hdist : dist p q = dist (𝒞.fst e) (𝒞.snd e) := by rw [← hpe, ← hqe, 𝒞.isometric P p hp q hq]
  have hpq : p ≠ q := by
    rintro rfl
    exact 𝒞.fst_ne_snd e (hpe.symm.trans hqe)
  have hm : midpoint ℝ p q ∉ interior (𝒞.poly P) := by
    intro hmem
    refine (𝒞.open_cell P _ (Set.mem_image_of_mem _ hmem)).2.1 e ?_
    change _ ∈ 𝒞.edgeSet e
    rw [hseg]
    exact Set.mem_image_of_mem _ (midpoint_mem_segment p q)
  obtain ⟨α, hα0, hαL, hα⟩ := edge_normal_form hK hint hp hq hpq hm
  rw [hdist] at hαL
  have hL : 0 < dist (𝒞.fst e) (𝒞.snd e) := dist_pos.mpr (𝒞.fst_ne_snd e)
  refine ⟨α, fun t ht0 htL => ?_, fun z hz hze => ?_, hα⟩
  · have h0 : dist p (α t) = t := by
      rw [← hα0, α.dist_map, dist_zero_left, Complex.norm_real, Real.norm_of_nonneg ht0]
    have h1 : dist (α t) q = dist (𝒞.fst e) (𝒞.snd e) - t := by
      rw [← hαL, α.dist_map, Complex.dist_of_im_eq (by simp), Complex.ofReal_re, Complex.ofReal_re, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr htL)]
    have hmem : α t ∈ 𝒞.poly P := by
      refine hK.segment_subset hp hq (mem_segment_iff_wbtw.mpr (dist_add_dist_eq_iff.mp ?_))
      rw [h0, h1, hdist]
      ring
    refine ⟨hmem, ComparisonAux.isFraction_of_dist hL.ne' rfl ?_ ?_⟩
    · rw [← hpe, 𝒞.isometric P p hp _ hmem, h0]
    · rw [← hqe, 𝒞.isometric P _ hmem q hq, h1, hqe]
  · rw [hseg] at hze
    obtain ⟨w, hw, hwz⟩ := hze
    have hwK : w ∈ 𝒞.poly P := hK.segment_subset hp hq hw
    obtain rfl : w = z := by rw [← dist_eq_zero, ← 𝒞.isometric P w hwK z hz, hwz, dist_self]
    rw [segment_eq_image_lineMap] at hw
    obtain ⟨r, ⟨hr0, hr1⟩, rfl⟩ := hw
    refine ⟨r * dist (𝒞.fst e) (𝒞.snd e), mul_nonneg hr0 hL.le, mul_le_of_le_one_left hL.le hr1, ?_⟩
    have hline := α.toAffineEquiv.apply_lineMap (0 : ℂ) ((dist (𝒞.fst e) (𝒞.snd e) : ℝ) : ℂ) r
    change α _ = AffineMap.lineMap (α 0) (α _) r at hline
    rw [hα0, hαL] at hline
    rw [← hline, AffineMap.lineMap_apply_module', sub_zero, add_zero, Complex.real_smul, Complex.ofReal_mul]

/-- The same coordinates, with the polygon in the lower half plane. -/
theorem edge_coords_lower (hX : IsCAT0 X) {P : 𝒞.Cell} {e : 𝒞.Edge} (he : e ∈ 𝒞.bd P) :
    ∃ α : ℂ ≃ᵃⁱ[ℝ] ℂ, (∀ t : ℝ, 0 ≤ t → t ≤ dist (𝒞.fst e) (𝒞.snd e) → α t ∈ 𝒞.poly P ∧
        IsFraction (t / dist (𝒞.fst e) (𝒞.snd e)) (𝒞.fst e) (𝒞.snd e) (𝒞.chart P (α t))) ∧
      (∀ z ∈ 𝒞.poly P, 𝒞.chart P z ∈ 𝒞.edgeSet e → ∃ t : ℝ, 0 ≤ t ∧ t ≤ dist (𝒞.fst e) (𝒞.snd e) ∧ z = α t) ∧
      ∀ z ∈ 𝒞.poly P, (α.symm z).im ≤ 0 := by
  obtain ⟨α, h1, h2, h3⟩ := 𝒞.edge_coords hX he
  have hreal : ∀ t : ℝ, (Complex.conjLIE.toAffineIsometryEquiv.trans α) t = α t := by
    intro t
    change α (Complex.conjLIE t) = α t
    rw [Complex.conjLIE_apply, Complex.conj_ofReal]
  refine ⟨Complex.conjLIE.toAffineIsometryEquiv.trans α, fun t => ?_, fun z hz hze => ?_, fun z hz => ?_⟩
  · rw [hreal]
    exact h1 t
  · obtain ⟨t, ht0, htL, rfl⟩ := h2 z hz hze
    exact ⟨t, ht0, htL, (hreal t).symm⟩
  · change (Complex.conjLIE.symm (α.symm z)).im ≤ 0
    rw [Complex.conjLIE_symm, Complex.conjLIE_apply, Complex.conj_im]
    linarith [h3 z hz]

/-- A segment from the closed upper to the closed lower half plane meets the real axis. -/
theorem edge_exists_real {z w : ℂ} (hz : 0 ≤ z.im) (hw : w.im ≤ 0) : ∃ x : ℝ, dist z x + dist (x : ℂ) w = dist z w := by
  obtain ⟨m, hm, him⟩ : ∃ m ∈ segment ℝ z w, m.im = 0 := by
    rcases hz.eq_or_lt with hzero | hpos
    · exact ⟨z, left_mem_segment ℝ z w, hzero.symm⟩
    · have hd : 0 < z.im - w.im := by linarith
      refine ⟨AffineMap.lineMap z w (z.im / (z.im - w.im)), ?_, ?_⟩
      · rw [segment_eq_image_lineMap]
        exact Set.mem_image_of_mem _ ⟨by positivity, (div_le_one hd).mpr (by linarith)⟩
      · rw [AffineMap.lineMap_apply_module', Complex.add_im, Complex.smul_im, Complex.sub_im, smul_eq_mul]
        field_simp
        ring
  refine ⟨m.re, ?_⟩
  have hre : ((m.re : ℝ) : ℂ) = m := Complex.ext (by simp) (by simp [him])
  rw [hre]
  exact dist_add_dist_of_mem_segment hm

theorem edge_dist_lineMap (x y z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    dist (AffineMap.lineMap x y r : ℂ) (AffineMap.lineMap x z r) = r * dist y z := by
  rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module', dist_add_right, dist_smul₀, dist_sub_right,
    Real.norm_of_nonneg hr]

/-- The first variation, in coordinates: `x` is the crossing point on the real axis. -/
theorem edge_straight {Y : Type*} [MetricSpace Y] {K K' : Set ℂ} (hK : Convex ℝ K) (hK' : Convex ℝ K') {f f' : ℂ → Y}
    (hf : ∀ z ∈ K, ∀ w ∈ K, dist (f z) (f w) = dist z w) (hf' : ∀ z ∈ K', ∀ w ∈ K', dist (f' z) (f' w) = dist z w)
    {L x : ℝ} (hx0 : 0 < x) (hxL : x < L) (hglue : ∀ t : ℝ, 0 ≤ t → t ≤ L → (t : ℂ) ∈ K ∧ (t : ℂ) ∈ K' ∧ f t = f' t)
    {a a' : ℂ} (ha : a ∈ K) (ha' : a' ∈ K') (him : 0 ≤ a.im) (him' : a'.im ≤ 0) (hseg : f x ∈ seg (f a) (f' a')) :
    dist a x + dist (x : ℂ) a' = dist a a' := by
  refine le_antisymm ?_ (dist_triangle _ _ _)
  obtain ⟨m, hm⟩ := edge_exists_real him him'
  obtain ⟨hxK, hxK', hfx⟩ := hglue x hx0.le hxL.le
  change dist (f a) (f x) + dist (f x) (f' a') = dist (f a) (f' a') at hseg
  rw [hf a ha x hxK, hfx, hf' x hxK' a' ha'] at hseg
  -- a small ratio `r`
  obtain ⟨r, hr0, hr1, hrm0, hrmL⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 ≤ r * (m - x) + x ∧ r * (m - x) + x ≤ L := by
    have hd : 0 < |m - x| + 1 := by positivity
    have hmin : 0 < min x (L - x) := lt_min hx0 (by linarith)
    have hr : 0 < min 1 (min x (L - x) / (|m - x| + 1)) := lt_min one_pos (div_pos hmin hd)
    have habs : |min 1 (min x (L - x) / (|m - x| + 1)) * (m - x)| ≤ min x (L - x) := by
      rw [abs_mul, abs_of_pos hr]
      calc _ ≤ min x (L - x) / (|m - x| + 1) * (|m - x| + 1) :=
            mul_le_mul (min_le_right _ _) (by linarith) (abs_nonneg _) (div_pos hmin hd).le
        _ = _ := div_mul_cancel₀ _ hd.ne'
    obtain ⟨hlow, hup⟩ := abs_le.mp habs
    exact ⟨_, hr, min_le_left _ _, by linarith [min_le_left x (L - x)], by linarith [min_le_right x (L - x)]⟩
  have hmr : ((r * (m - x) + x : ℝ) : ℂ) = AffineMap.lineMap (x : ℂ) (m : ℂ) r := by
    rw [AffineMap.lineMap_apply_module', Complex.real_smul]
    push_cast
    ring
  obtain ⟨hmK, hmK', hfm⟩ := hglue _ hrm0 hrmL
  rw [hmr] at hmK hmK' hfm
  have haK : AffineMap.lineMap (x : ℂ) a r ∈ K := hK.lineMap_mem hxK ha ⟨hr0.le, hr1⟩
  have haK' : AffineMap.lineMap (x : ℂ) a' r ∈ K' := hK'.lineMap_mem hxK' ha' ⟨hr0.le, hr1⟩
  have h1 : dist (f a) (f (AffineMap.lineMap (x : ℂ) a r)) = (1 - r) * dist a x := by
    rw [hf a ha _ haK, dist_right_lineMap, Real.norm_of_nonneg (sub_nonneg.mpr hr1), dist_comm]
  have h2 : dist (f (AffineMap.lineMap (x : ℂ) a r)) (f (AffineMap.lineMap (x : ℂ) (m : ℂ) r)) = r * dist a m := by
    rw [hf _ haK _ hmK, edge_dist_lineMap _ _ _ hr0.le]
  have h3 : dist (f (AffineMap.lineMap (x : ℂ) (m : ℂ) r)) (f' (AffineMap.lineMap (x : ℂ) a' r)) = r * dist (m : ℂ) a' := by
    rw [hfm, hf' _ hmK' _ haK', edge_dist_lineMap _ _ _ hr0.le]
  have h4 : dist (f' (AffineMap.lineMap (x : ℂ) a' r)) (f' a') = (1 - r) * dist (x : ℂ) a' := by
    rw [hf' _ haK' a' ha', dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.mpr hr1)]
  have htri := dist_triangle4 (f a) (f (AffineMap.lineMap (x : ℂ) a r)) (f (AffineMap.lineMap (x : ℂ) (m : ℂ) r))
    (f' (AffineMap.lineMap (x : ℂ) a' r))
  have htri' := dist_triangle (f a) (f' (AffineMap.lineMap (x : ℂ) a' r)) (f' a')
  rw [h1, h2, h3] at htri
  rw [h4, ← hseg] at htri'
  refine le_of_mul_le_mul_left ?_ hr0
  rw [← hm]
  linarith

/-- **First variation at an edge.** A geodesic goes from the 2-cell `P` through a point of the open 1-cell `e` into another
2-cell `P'`. Then it is straight in the unfolding of `P` across `e` into the plane of `P'`. -/
theorem exists_unfolding_straight (hX : IsCAT0 X) {P P' : 𝒞.Cell} (hP : P ≠ P') {e : 𝒞.Edge} (he : e ∈ 𝒞.bd P)
    (he' : e ∈ 𝒞.bd P') {a b a' b' : ℂ} (ha : a ∈ 𝒞.poly P) (hb : b ∈ 𝒞.poly P) (ha' : a' ∈ 𝒞.poly P')
    (hb' : b' ∈ 𝒞.poly P') (hbb' : 𝒞.chart P b = 𝒞.chart P' b') (hbe : 𝒞.chart P b ∈ 𝒞.edgeSet e)
    (hbv : 𝒞.chart P b ∉ 𝒞.vertex) (hae : 𝒞.chart P a ∉ 𝒞.edgeSet e) (hae' : 𝒞.chart P' a' ∉ 𝒞.edgeSet e)
    (hseg : 𝒞.chart P b ∈ seg (𝒞.chart P a) (𝒞.chart P' a')) :
    ∃ φ : ℂ ≃ᵃⁱ[ℝ] ℂ, 𝒞.IsUnfolding P P' e φ ∧ φ b = b' ∧ b' ∈ segment ℝ (φ a) a' := by
  obtain ⟨α, hα, hαe, hαim⟩ := 𝒞.edge_coords hX he
  obtain ⟨α', hα', hαe', hαim'⟩ := 𝒞.edge_coords_lower hX he'
  have hL : 0 < dist (𝒞.fst e) (𝒞.snd e) := dist_pos.mpr (𝒞.fst_ne_snd e)
  have hglue : ∀ t : ℝ, 0 ≤ t → t ≤ dist (𝒞.fst e) (𝒞.snd e) → 𝒞.chart P (α t) = 𝒞.chart P' (α' t) := fun t ht0 htL =>
    fraction_unique hX (div_nonneg ht0 hL.le) ((div_le_one hL).mpr htL) (hα t ht0 htL).2 (hα' t ht0 htL).2
  have hφ : ∀ z, (α.symm.trans α') (α z) = α' z := by
    intro z
    change α' (α.symm (α z)) = α' z
    rw [α.symm_apply_apply]
  -- the crossing point
  obtain ⟨x, hx0, hxL, rfl⟩ := hαe b hb hbe
  have hbx : b' = α' x := by
    rw [← dist_eq_zero, ← 𝒞.isometric P' b' hb' _ (hα' x hx0 hxL).1, ← hbb', hglue x hx0 hxL, dist_self]
  have hx0' : 0 < x := by
    refine hx0.lt_of_ne ?_
    rintro rfl
    apply hbv
    have hfr := (hα 0 le_rfl hL.le).2.1
    rw [zero_div, zero_mul, dist_eq_zero] at hfr
    exact hfr ▸ 𝒞.fst_mem e
  have hxL' : x < dist (𝒞.fst e) (𝒞.snd e) := by
    refine hxL.lt_of_ne fun hxe => ?_
    apply hbv
    have hfr := (hα x hx0 hxL).2.2
    rw [hxe, div_self hL.ne', sub_self, zero_mul, dist_eq_zero, ← hxe] at hfr
    exact hfr ▸ 𝒞.snd_mem e
  have hconv : ∀ Q : 𝒞.Cell, Convex ℝ (𝒞.poly Q) := by
    intro Q
    obtain ⟨⟨s, hs⟩, -⟩ := 𝒞.polygon Q
    exact hs ▸ convex_convexHull ℝ _
  refine ⟨α.symm.trans α', ⟨hP, he, he', ?_, ?_⟩, ?_, ?_⟩
  · intro z hz hze
    obtain ⟨t, ht0, htL, rfl⟩ := hαe z hz hze
    rw [hφ]
    exact ⟨(hα' t ht0 htL).1, (hglue t ht0 htL).symm⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hz'
    -- the interiors lie strictly above and strictly below the real axis
    have hup : 0 < (α.symm z).im := by
      have hsub : α ⁻¹' interior (𝒞.poly P) ⊆ interior {w : ℂ | 0 ≤ w.im} := by
        refine interior_maximal (fun w hw => ?_) (isOpen_interior.preimage α.continuous)
        have := hαim _ (interior_subset hw)
        rwa [α.symm_apply_apply] at this
      rw [Complex.interior_setOfPred_le_im] at hsub
      exact hsub (show α (α.symm z) ∈ _ by rwa [α.apply_symm_apply])
    have hdown : (α.symm z).im ≤ 0 := by
      have := hαim' _ (interior_subset hz')
      change (α'.symm (α' (α.symm z))).im ≤ 0 at this
      rwa [α'.symm_apply_apply] at this
    linarith
  · rw [hφ, hbx]
  · have hstr := edge_straight ((hconv P).affine_preimage α.toAffineEquiv.toAffineMap)
      ((hconv P').affine_preimage α'.toAffineEquiv.toAffineMap) (f := fun z => 𝒞.chart P (α z))
      (f' := fun z => 𝒞.chart P' (α' z)) (fun z hz w hw => (𝒞.isometric P _ hz _ hw).trans (α.dist_map z w))
      (fun z hz w hw => (𝒞.isometric P' _ hz _ hw).trans (α'.dist_map z w)) hx0' hxL'
      (fun t ht0 htL => ⟨(hα t ht0 htL).1, (hα' t ht0 htL).1, hglue t ht0 htL⟩) (a := α.symm a) (a' := α'.symm a')
      (show α (α.symm a) ∈ _ by rwa [α.apply_symm_apply]) (show α' (α'.symm a') ∈ _ by rwa [α'.apply_symm_apply])
      (hαim a ha) (hαim' a' ha') (by simpa only [α.apply_symm_apply, α'.apply_symm_apply] using hseg)
    rw [mem_segment_iff_wbtw, ← dist_add_dist_eq_iff, hbx]
    change dist (α' (α.symm a)) (α' x) + dist (α' x) a' = dist (α' (α.symm a)) a'
    rw [← α'.dist_map (α.symm a) x, ← α'.dist_map x, ← α'.dist_map (α.symm a) (α'.symm a'), α'.apply_symm_apply] at hstr
    exact hstr

/-- The inverse of an unfolding is an unfolding. -/
theorem IsUnfolding.symm {P P' : 𝒞.Cell} {e : 𝒞.Edge} {φ : ℂ ≃ᵃⁱ[ℝ] ℂ} (h : 𝒞.IsUnfolding P P' e φ) :
    𝒞.IsUnfolding P' P e φ.symm := by
  obtain ⟨hP, he, he', hglue, hdisj⟩ := h
  refine ⟨hP.symm, he', he, fun z' hz' hze => ?_, ?_⟩
  · obtain ⟨⟨s, hs⟩, -⟩ := 𝒞.polygon P
    have hcl : IsClosed (𝒞.poly P) := hs ▸ s.finite_toSet.isClosed_convexHull ℝ
    have hfr : 𝒞.chart P' z' ∈ 𝒞.chart P '' frontier (𝒞.poly P) := by
      rw [𝒞.boundary P]
      exact Set.mem_biUnion he hze
    obtain ⟨z, hz, hzz⟩ := hfr
    have hzP : z ∈ 𝒞.poly P := hcl.frontier_subset hz
    obtain ⟨hφ, hφe⟩ := hglue z hzP (hzz ▸ hze)
    obtain rfl : φ z = z' := by rw [← dist_eq_zero, ← 𝒞.isometric P' _ hφ _ hz', hφe, hzz, dist_self]
    rw [φ.symm_apply_apply]
    exact ⟨hzP, hzz⟩
  · rw [Set.disjoint_left] at hdisj ⊢
    rintro _ ⟨z', hz', rfl⟩ hz
    exact hdisj ⟨φ.symm z', hz, φ.apply_symm_apply z'⟩ hz'

end BaumConnesCAT0.PolygonalComplex
