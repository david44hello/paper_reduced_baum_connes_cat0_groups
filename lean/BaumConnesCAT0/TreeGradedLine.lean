-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.ConeSpace
public import BaumConnesCAT0.CrossSection
public import BaumConnesCAT0.TreeGraded

/-!
# Lines with a large parallel set lie in a piece of a tree-graded cone
-/

@[expose] public section

open Filter Topology

namespace BaumConnesCAT0

namespace TreeGradedLineAux

open CrossSectionAux ComparisonAux

section cat0
variable {Q : Type*} [MetricSpace Q] {γ c : ℝ → Q}

theorem isParallelLine_self {Z : Type*} [PseudoMetricSpace Z] {γ : ℝ → Z} (hγ : Isometry γ) : IsParallelLine γ γ :=
  ⟨hγ, 0, fun _ => (dist_self _).le⟩

/-- The points of a line divide it in the ratio of the parameters. -/
theorem isFraction_line (hc : Isometry c) (s : ℝ) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    IsFraction l (c s) (c 0) (c ((1 - l) * s)) := by
  refine ⟨?_, ?_⟩
  · rw [hc.dist_eq, hc.dist_eq, Real.dist_eq, Real.dist_eq, show s - (1 - l) * s = l * (s - 0) by ring, abs_mul,
      abs_of_nonneg h0]
  · rw [hc.dist_eq, hc.dist_eq, Real.dist_eq, Real.dist_eq, show (1 - l) * s - 0 = (1 - l) * (s - 0) by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr h1)]

/-- Every point of `c` has distance at least `lineDist γ c` from every point of `γ`. -/
theorem lineDist_le_dist (hQ : IsCAT0 Q) (hγ : Isometry γ) (hc : IsParallelLine γ c) (t u : ℝ) :
    lineDist γ c ≤ dist (γ t) (c u) := by
  have h1 := dist_shift hQ hγ (isParallelLine_self hγ) hc (u - t) 0 t
  rw [add_sub_cancel] at h1
  exact (lineDist_le γ c _).trans_eq h1

/-- The point at fraction `l` of `[γ s, c 0]` has distance at least `l * lineDist γ c` from `γ`. -/
theorem fraction_far (hQ : IsCAT0 Q) (hγ : Isometry γ) (hc : IsParallelLine γ c) {l s : ℝ} {p : Q} (h0 : 0 ≤ l)
    (h1 : l ≤ 1) (hp : IsFraction l (γ s) (c 0) p) (t : ℝ) : l * lineDist γ c ≤ dist p (γ t) := by
  refine le_of_forall_pos_lt_add fun η hη => ?_
  obtain ⟨s₀, hs₀⟩ := exists_shift (lt_add_of_pos_right (lineDist γ c) hη)
  have h2 := dist_shift hQ hγ (isParallelLine_self hγ) hc s₀ 0 s
  rw [zero_add] at h2
  have h3 := fraction_convex hQ h0 h1 hp (isFraction_line hc.1 (s + s₀) h0 h1)
  rw [dist_self, mul_zero, add_zero, ← h2] at h3
  have h4 := lineDist_le_dist hQ hγ hc t ((1 - l) * (s + s₀))
  have h5 := dist_triangle_left (γ t) (c ((1 - l) * (s + s₀))) p
  have h6 : (1 - l) * dist (γ 0) (c s₀) ≤ (1 - l) * (lineDist γ c + η) :=
    mul_le_mul_of_nonneg_left hs₀.le (sub_nonneg.mpr h1)
  have h7 : 0 ≤ l * η := mul_nonneg h0 hη.le
  rcases h0.eq_or_lt with rfl | hl
  · rw [zero_mul]
    exact add_pos_of_nonneg_of_pos dist_nonneg hη
  · have h8 : 0 < l * η := mul_pos hl hη
    linarith

/-- The point at fraction `l` of `[γ s, c 0]` has distance about `l * lineDist γ c` from `γ`. -/
theorem fraction_near (hQ : IsCAT0 Q) (hγ : Isometry γ) (hc : IsParallelLine γ c) {l s : ℝ} {p : Q} (h0 : 0 ≤ l)
    (h1 : l ≤ 1) (hp : IsFraction l (γ s) (c 0) p) {η : ℝ} (hη : 0 < η) :
    ∃ t, dist p (γ t) ≤ l * (lineDist γ c + η) := by
  obtain ⟨s₀, hs₀⟩ := exists_shift (lt_add_of_pos_right (lineDist γ c) hη)
  have h2 := dist_shift hQ hγ (isParallelLine_self hγ) hc s₀ 0 (-s₀)
  rw [zero_add, neg_add_cancel] at h2
  have hline : IsFraction l (γ s) (γ (-s₀)) (γ (s + l * (-s₀ - s))) := by
    refine ⟨?_, ?_⟩
    · rw [hγ.dist_eq, hγ.dist_eq, Real.dist_eq, Real.dist_eq,
        show s - (s + l * (-s₀ - s)) = l * (s - -s₀) by ring, abs_mul, abs_of_nonneg h0]
    · rw [hγ.dist_eq, hγ.dist_eq, Real.dist_eq, Real.dist_eq,
        show s + l * (-s₀ - s) - -s₀ = (1 - l) * (s - -s₀) by ring, abs_mul, abs_of_nonneg (sub_nonneg.mpr h1)]
  refine ⟨_, (fraction_le hQ h0 h1 hp hline).trans (mul_le_mul_of_nonneg_left ?_ h0)⟩
  rw [dist_comm, ← h2]
  exact hs₀.le

/-- The fraction of a common point is determined. -/
theorem fraction_eq_le (hQ : IsCAT0 Q) (hγ : Isometry γ) (hc : IsParallelLine γ c) (hpos : 0 < lineDist γ c)
    {l l' s s' : ℝ} {p : Q} (h0 : 0 ≤ l) (h1 : l ≤ 1) (h0' : 0 ≤ l') (h1' : l' ≤ 1) (hp : IsFraction l (γ s) (c 0) p)
    (hp' : IsFraction l' (γ s') (c 0) p) : l ≤ l' := by
  refine le_of_mul_le_mul_right ?_ hpos
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨t, ht⟩ := fraction_near hQ hγ hc h0' h1' hp' hη
  have h2 := fraction_far hQ hγ hc h0 h1 hp t
  have h3 : l' * η ≤ η := mul_le_of_le_one_left hη.le h1'
  linarith

/-- The points at fraction `l` of `[γ s, c 0]` and `[γ s', c 0]` have distance at least `(1 - l) * |s' - s|`. -/
theorem fraction_spread (hQ : IsCAT0 Q) (hγ : Isometry γ) (hc : IsParallelLine γ c) {l s s' : ℝ} {p p' : Q}
    (h0 : 0 ≤ l) (h1 : l ≤ 1) (hp : IsFraction l (γ s) (c 0) p) (hp' : IsFraction l (γ s') (c 0) p') :
    (1 - l) * |s' - s| ≤ dist p p' := by
  choose m hm using fun τ => exists_fraction hQ (γ (τ + s)) (c τ) h0 h1
  have hconst : ∀ τ, dist (γ (τ + s)) (c τ) = dist (γ s) (c 0) := fun τ => by
    have h2 := dist_shift hQ hγ hc (isParallelLine_self hγ) s τ 0
    rwa [zero_add, dist_comm, dist_comm (c 0)] at h2
  have hiso : Isometry m := isometry_fraction hQ (c := fun τ => γ (τ + s)) (c' := c)
    (Isometry.of_dist_eq fun a b => by rw [hγ.dist_eq, dist_add_right]) hc.1 h0 h1 hconst hm
  have hm0 := hm 0
  rw [zero_add] at hm0
  have hmT := hm (s' - s)
  rw [sub_add_cancel] at hmT
  obtain rfl := fraction_unique hQ h0 h1 hp hm0
  have h3 := fraction_le hQ h0 h1 hp' hmT
  have h4 := hiso.dist_eq 0 (s' - s)
  rw [hc.1.dist_eq, Real.dist_eq, zero_sub, abs_neg] at h3
  rw [Real.dist_eq, zero_sub, abs_neg] at h4
  linarith [dist_triangle (m 0) p' (m (s' - s))]

/-- A point of a geodesic divides it in the ratio of the distances. -/
theorem exists_isFraction_path {a b : Q} {β : ℝ → Q} (hβ : IsGeodesicPath a b β) (hab : 0 < dist a b) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (dist a b)) : ∃ l, 0 ≤ l ∧ l ≤ 1 ∧ IsFraction l a b (β t) := by
  obtain ⟨hβ0, hβ1, hβd⟩ := hβ
  refine ⟨t / dist a b, div_nonneg ht.1 hab.le, (div_le_one hab).mpr ht.2, isFraction_of_dist hab.ne' rfl ?_ ?_⟩
  · have h2 := hβd 0 ⟨le_rfl, hab.le⟩ t ht
    rwa [dist_eq_zero.mp hβ0, zero_sub, abs_neg, abs_of_nonneg ht.1] at h2
  · have h2 := hβd t ht _ ⟨hab.le, le_rfl⟩
    rwa [dist_eq_zero.mp hβ1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)] at h2

/-- The triangle with the vertices `γ s`, `γ s'` and `c 0` is simple. -/
theorem isSimpleTriangle_line (hQ : IsCAT0 Q) (hγ : Isometry γ) (hc : IsParallelLine γ c) (hpos : 0 < lineDist γ c)
    {s s' : ℝ} (hs : s ≠ s') {β δ : ℝ → Q} (hβ : IsGeodesicPath (γ s') (c 0) β) (hδ : IsGeodesicPath (c 0) (γ s) δ) :
    IsSimpleTriangle (γ s) (γ s') (c 0) (fun t => γ (t + s)) β δ := by
  have hd' : 0 < dist (γ s') (c 0) := hpos.trans_le (lineDist_le_dist hQ hγ hc _ _)
  have hd : 0 < dist (c 0) (γ s) := dist_comm (γ s) (c 0) ▸ hpos.trans_le (lineDist_le_dist hQ hγ hc _ _)
  have hzero : ∀ {l u t : ℝ} {p : Q}, 0 ≤ l → l ≤ 1 → IsFraction l (γ u) (c 0) p → dist p (γ t) = 0 →
      dist p (γ u) = 0 := by
    intro l u t p h0 h1 hp hpt
    have h2 := fraction_far hQ hγ hc h0 h1 hp t
    rw [hpt] at h2
    have h3 : l = 0 := le_antisymm (nonpos_of_mul_nonpos_left h2 hpos) h0
    rw [dist_comm, hp.1, h3, zero_mul]
  refine ⟨fun u _ t ht hut => ?_, fun t ht u hu htu => ?_, fun u hu t _ hut => ?_⟩
  · obtain ⟨l, h0, h1, hl⟩ := exists_isFraction_path hβ hd' ht
    change dist (γ (u + s)) (β t) = 0 at hut
    change dist (γ (u + s)) (γ s') = 0
    have h2 := hzero h0 h1 hl ((dist_comm _ _).trans hut)
    rwa [← dist_eq_zero.mp hut] at h2
  · obtain ⟨l, h0, h1, hl⟩ := exists_isFraction_path hβ hd' ht
    obtain ⟨k, k0, k1, hk⟩ := exists_isFraction_path hδ hd hu
    have hk' := isFraction_symm hk
    rw [← dist_eq_zero.mp htu] at hk'
    have k0' : 0 ≤ 1 - k := sub_nonneg.mpr k1
    have k1' : 1 - k ≤ 1 := sub_le_self 1 k0
    have hlk : l = 1 - k := le_antisymm (fraction_eq_le hQ hγ hc hpos h0 h1 k0' k1' hl hk')
      (fraction_eq_le hQ hγ hc hpos k0' k1' h0 h1 hk' hl)
    rw [← hlk] at hk'
    have h2 := fraction_spread hQ hγ hc h0 h1 hk' hl
    rw [dist_self] at h2
    have h3 : 1 - l ≤ 0 := nonpos_of_mul_nonpos_left h2 (abs_pos.mpr (sub_ne_zero.mpr hs.symm))
    rw [hl.2, le_antisymm h3 (sub_nonneg.mpr h1), zero_mul]
  · obtain ⟨k, k0, k1, hk⟩ := exists_isFraction_path hδ hd hu
    exact hzero (sub_nonneg.mpr k1) (sub_le_self 1 k0) (isFraction_symm hk) hut

end cat0

section lift
variable {Z : Type*} [PseudoMetricSpace Z]

local notation "mk" => SeparationQuotient.mk

theorem isGeodesicPath_mk {a b : Z} {c : ℝ → Z} :
    IsGeodesicPath (mk a) (mk b) (fun t => mk (c t)) ↔ IsGeodesicPath a b c := by
  simp only [IsGeodesicPath, SeparationQuotient.dist_mk]

theorem isSimpleTriangle_mk {a b c : Z} {α β δ : ℝ → Z} :
    IsSimpleTriangle (mk a) (mk b) (mk c) (fun t => mk (α t)) (fun t => mk (β t)) (fun t => mk (δ t)) ↔
      IsSimpleTriangle a b c α β δ := by
  simp only [IsSimpleTriangle, SeparationQuotient.dist_mk]

theorem isometry_mk {c : ℝ → Z} : Isometry (fun t => mk (c t)) ↔ Isometry c := by
  simp only [isometry_iff_dist_eq, SeparationQuotient.dist_mk]

theorem isParallelLine_mk {γ c : ℝ → Z} :
    IsParallelLine (fun t => mk (γ t)) (fun t => mk (c t)) ↔ IsParallelLine γ c := by
  simp only [IsParallelLine, isometry_iff_dist_eq, SeparationQuotient.dist_mk]

theorem lineDist_mk (c c' : ℝ → Z) : lineDist (fun t => mk (c t)) (fun t => mk (c' t)) = lineDist c c' := by
  simp only [lineDist, SeparationQuotient.dist_mk]

theorem exists_geodesicPath (hQ : IsCAT0 (SeparationQuotient Z)) (a b : Z) : ∃ β : ℝ → Z, IsGeodesicPath a b β := by
  obtain ⟨c, hc0, hc1, hc⟩ := hQ.geodesic (mk a) (mk b)
  choose β hβ using fun t => SeparationQuotient.surjective_mk (c t)
  obtain rfl : (fun t => mk (β t)) = c := funext hβ
  exact ⟨β, isGeodesicPath_mk.mp ⟨by rw [hc0, dist_self], by rw [hc1, dist_self], hc⟩⟩

/-- If the cross-section is not locally compact, then there is a second parallel line. -/
theorem exists_second_line (hQ : IsCAT0 (SeparationQuotient Z)) {γ : ℝ → Z} (hγ : Isometry γ)
    (h : ¬ HasLocallyCompactCrossSection γ) : ∃ c, IsParallelLine γ c ∧ 0 < lineDist γ c := by
  by_contra hno
  push Not at hno
  refine h fun c _ => ⟨1, one_pos, fun u hu => ⟨γ, isParallelLine_self hγ, id, strictMono_id, ?_⟩⟩
  have hzero : ∀ k, lineDist (u (id k)) γ = 0 := fun k => by
    have h1 := lineDist_le_swap hQ (isometry_mk.mpr hγ) (isParallelLine_mk.mpr (hu k).1)
      (isParallelLine_mk.mpr (isParallelLine_self hγ))
    rw [lineDist_mk, lineDist_mk] at h1
    exact le_antisymm (h1.trans (hno _ (hu k).1)) (Real.iInf_nonneg fun _ => dist_nonneg)
  simp only [hzero]
  exact tendsto_const_nhds

/-- Every segment of `γ` lies in a piece. -/
theorem exists_piece (hQ : IsCAT0 (SeparationQuotient Z)) {pieces : Set (Set Z)} (hT : IsTreeGraded pieces)
    {γ c : ℝ → Z} (hγ : Isometry γ) (hc : IsParallelLine γ c) (hpos : 0 < lineDist γ c) {s s' : ℝ} (hs : s < s') :
    ∃ M ∈ pieces, ∀ t ∈ Set.Icc s s', γ t ∈ M := by
  obtain ⟨β, hβ⟩ := exists_geodesicPath hQ (γ s') (c 0)
  obtain ⟨δ, hδ⟩ := exists_geodesicPath hQ (c 0) (γ s)
  have hdist : dist (γ s) (γ s') = s' - s := by
    rw [hγ.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hs)]
  have hα : IsGeodesicPath (γ s) (γ s') (fun t => γ (t + s)) := by
    refine ⟨?_, ?_, fun a _ b _ => ?_⟩
    · simp only [zero_add, dist_self]
    · simp only [hdist, sub_add_cancel, dist_self]
    · rw [hγ.dist_eq, dist_add_right, Real.dist_eq]
  have hsimple := isSimpleTriangle_mk.mp (isSimpleTriangle_line hQ (isometry_mk.mpr hγ) (isParallelLine_mk.mpr hc)
    (by rwa [lineDist_mk]) hs.ne (isGeodesicPath_mk.mpr hβ) (isGeodesicPath_mk.mpr hδ))
  obtain ⟨M, hM, hMα, -, -⟩ := hT.triangle _ _ _ _ _ _ hα hβ hδ hsimple
  refine ⟨M, hM, fun t ht => ?_⟩
  have h1 := hMα (t - s) ⟨sub_nonneg.mpr ht.1, by rw [hdist]; exact sub_le_sub_right ht.2 s⟩
  simpa only [sub_add_cancel] using h1

/-- The whole line lies in one piece. -/
theorem exists_piece_line (hQ : IsCAT0 (SeparationQuotient Z)) {pieces : Set (Set Z)} (hT : IsTreeGraded pieces)
    {γ : ℝ → Z} (hγ : Isometry γ) (h : ¬ HasLocallyCompactCrossSection γ) : ∃ M ∈ pieces, ∀ t, γ t ∈ M := by
  obtain ⟨c, hc, hpos⟩ := exists_second_line hQ hγ h
  obtain ⟨M, hM, hMγ⟩ := exists_piece hQ hT hγ hc hpos (zero_lt_one' ℝ)
  refine ⟨M, hM, fun t => ?_⟩
  obtain ⟨N, hN, hNγ⟩ := exists_piece hQ hT hγ hc hpos (s := -(|t| + 1)) (s' := |t| + 1)
    (by linarith [abs_nonneg t])
  have h0 := abs_nonneg t
  obtain rfl : M = N := by
    by_contra hne
    have h1 := hT.one_point M hM N hN hne (γ 0) ⟨hMγ 0 (by simp), hNγ 0 ⟨by linarith, by linarith⟩⟩ (γ 1)
      ⟨hMγ 1 (by simp), hNγ 1 ⟨by linarith, by linarith⟩⟩
    rw [hγ.dist_eq, Real.dist_eq] at h1
    norm_num at h1
  exact hNγ t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩

end lift

end TreeGradedLineAux

open TreeGradedLineAux

/-- **Property (P3) of an asymptotically tree-graded `CAT(0)` space.** -/
theorem coneLocalization_of_treeGraded {X I : Type*} [MetricSpace X] (hX : IsCAT0 X) {A : I → Set X}
    (h : IsAsympTreeGraded A) : ConeLocalization A := by
  intro D γ hγ hcross
  obtain ⟨M, ⟨i, rfl, -⟩, hM⟩ := exists_piece_line (cone_isCAT0 hX D) (h D).1 hγ hcross
  exact ⟨i, hM⟩

end BaumConnesCAT0
