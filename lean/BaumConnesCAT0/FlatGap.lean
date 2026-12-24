-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Polygonal

/-!
# Chosen directions: flat directions and their rotations by multiples of 45 degrees
-/

@[expose] public section

namespace BaumConnesCAT0.PolygonalComplex

universe u v

variable {X : Type u} [MetricSpace X] (𝒞 : PolygonalComplex X)

/-- The rotation by 45 degrees. -/
noncomputable def rot : ℂ := Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)

/-- The chosen directions of a 2-cell: the flat directions and their rotations by multiples of 45 degrees. -/
def ChosenDir (P : 𝒞.Cell) (u : ℂ) : Prop := ∃ k : ℕ, k < 8 ∧ 𝒞.FlatDir P (rot ^ k * u)

theorem FlatDir.chosen {P : 𝒞.Cell} {u : ℂ} (h : 𝒞.FlatDir P u) : 𝒞.ChosenDir P u := ⟨0, by norm_num, by simpa using h⟩

/-! ### Powers of the rotation -/

theorem gap_rot_four : rot ^ 4 = -1 := by
  rw [rot, ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

theorem gap_rot_eight : rot ^ 8 = 1 := by
  rw [show (8 : ℕ) = 4 * 2 from rfl, pow_mul, gap_rot_four]
  norm_num

theorem gap_norm_rot : ‖rot‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem gap_conj_rot : (starRingEnd ℂ) rot = rot ^ 7 := by
  have h1 : rot * (starRingEnd ℂ) rot = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, gap_norm_rot]
    norm_num
  have h2 : rot * rot ^ 7 = 1 := by rw [← pow_succ']; exact gap_rot_eight
  have h0 : rot ≠ 0 := by
    intro h0
    have := gap_norm_rot
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  exact mul_left_cancel₀ h0 (h1.trans h2.symm)

variable {𝒞} in
theorem gap_chosen_of_pow {P : 𝒞.Cell} {u : ℂ} (k : ℕ) (h : 𝒞.FlatDir P (rot ^ k * u)) : 𝒞.ChosenDir P u := by
  refine ⟨k % 8, Nat.mod_lt _ (by norm_num), ?_⟩
  have h1 : rot ^ k = rot ^ (k % 8) := by
    conv_lhs => rw [← Nat.mod_add_div k 8, pow_add, pow_mul, gap_rot_eight, one_pow, mul_one]
  rwa [← h1]

variable {𝒞} in
theorem gap_norm_flat {P : 𝒞.Cell} {u : ℂ} (h : 𝒞.FlatDir P u) : ‖u‖ = 1 := by
  induction h with
  | edge P e z w he hz hw hzw _ _ =>
    have h0 : ‖w - z‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hzw.symm)
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
  | unfold P P' e φ u _ _ ih => rw [LinearIsometryEquiv.norm_map, ih]

/-- A linear isometry that maps flat directions to flat directions maps chosen directions to chosen directions. -/
theorem gap_chosen_map {P P' : 𝒞.Cell} (L : ℂ ≃ₗᵢ[ℝ] ℂ) (hL : ∀ v, 𝒞.FlatDir P v → 𝒞.FlatDir P' (L v)) {u : ℂ}
    (h : 𝒞.ChosenDir P u) : 𝒞.ChosenDir P' (L u) := by
  obtain ⟨k, _, hk⟩ := h
  have h1 := hL _ hk
  obtain ⟨a, ha | ha⟩ := linear_isometry_complex L
  · refine gap_chosen_of_pow k ?_
    have h2 : L (rot ^ k * u) = rot ^ k * L u := by
      rw [ha, rotation_apply, rotation_apply]
      ring
    rwa [← h2]
  · refine gap_chosen_of_pow (7 * k) ?_
    have h2 : L (rot ^ k * u) = rot ^ (7 * k) * L u := by
      rw [ha, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, rotation_apply, rotation_apply,
        Complex.conjLIE_apply, Complex.conjLIE_apply, map_mul, map_pow, gap_conj_rot, ← pow_mul]
      ring
    rwa [← h2]

/-! ### Edges and cells -/

theorem gap_isClosed_poly (P : 𝒞.Cell) : IsClosed (𝒞.poly P) := by
  obtain ⟨⟨s, hs⟩, _⟩ := 𝒞.polygon P
  rw [hs]
  exact (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed

theorem gap_isCompact_poly (P : 𝒞.Cell) : IsCompact (𝒞.poly P) := by
  obtain ⟨⟨s, hs⟩, _⟩ := 𝒞.polygon P
  rw [hs]
  exact s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)

theorem gap_convex_poly (P : 𝒞.Cell) : Convex ℝ (𝒞.poly P) := by
  obtain ⟨⟨s, hs⟩, _⟩ := 𝒞.polygon P
  rw [hs]
  exact convex_convexHull ℝ _

theorem gap_fst_mem (e : 𝒞.Edge) : 𝒞.fst e ∈ 𝒞.edgeSet e := by
  change dist _ _ + dist _ _ = dist _ _
  rw [dist_self, zero_add]

theorem gap_snd_mem (e : 𝒞.Edge) : 𝒞.snd e ∈ 𝒞.edgeSet e := by
  change dist _ _ + dist _ _ = dist _ _
  rw [dist_self, add_zero]

/-- A point of a boundary edge comes from the polygon. -/
theorem gap_edge_preimage {P : 𝒞.Cell} {e : 𝒞.Edge} (he : e ∈ 𝒞.bd P) {x : X} (hx : x ∈ 𝒞.edgeSet e) :
    ∃ z ∈ 𝒞.poly P, 𝒞.chart P z = x := by
  have h1 : x ∈ 𝒞.chart P '' frontier (𝒞.poly P) := by
    rw [𝒞.boundary P]
    exact Set.mem_iUnion₂.2 ⟨e, he, hx⟩
  obtain ⟨z, hz, rfl⟩ := h1
  exact ⟨z, (𝒞.gap_isClosed_poly P).frontier_subset hz, rfl⟩

/-- A boundary edge of a 2-cell has a point that is no vertex. -/
theorem gap_exists_mid {P : 𝒞.Cell} {e : 𝒞.Edge} (he : e ∈ 𝒞.bd P) :
    ∃ m ∈ 𝒞.poly P, 𝒞.chart P m ∈ 𝒞.edgeSet e ∧ 𝒞.chart P m ∉ 𝒞.vertex := by
  obtain ⟨z, hz, hz'⟩ := 𝒞.gap_edge_preimage he (𝒞.gap_fst_mem e)
  obtain ⟨w, hw, hw'⟩ := 𝒞.gap_edge_preimage he (𝒞.gap_snd_mem e)
  have hzw : 0 < dist z w := by
    refine dist_pos.2 fun h => 𝒞.fst_ne_snd e ?_
    rw [← hz', ← hw', h]
  have hm : midpoint ℝ z w ∈ 𝒞.poly P := (𝒞.gap_convex_poly P).midpoint_mem hz hw
  have h1 : dist (𝒞.fst e) (𝒞.chart P (midpoint ℝ z w)) = dist z w / 2 := by
    rw [← hz', 𝒞.isometric P z hz _ hm, dist_left_midpoint, Real.norm_ofNat]
    ring
  have h2 : dist (𝒞.chart P (midpoint ℝ z w)) (𝒞.snd e) = dist z w / 2 := by
    rw [← hw', 𝒞.isometric P _ hm w hw, dist_midpoint_right, Real.norm_ofNat]
    ring
  have h3 : dist (𝒞.fst e) (𝒞.snd e) = dist z w := by rw [← hz', ← hw', 𝒞.isometric P z hz w hw]
  have hx : 𝒞.chart P (midpoint ℝ z w) ∈ seg (𝒞.fst e) (𝒞.snd e) := by
    change dist _ _ + dist _ _ = dist _ _
    rw [h1, h2, h3]
    ring
  refine ⟨_, hm, hx, (𝒞.open_edge e _ hx ?_ ?_).1⟩
  · intro h
    rw [h, dist_self] at h1
    linarith
  · intro h
    rw [h, dist_self] at h2
    linarith

section action
variable {Γ : Type v} [Group Γ] [MulAction Γ X]

/-- `g` maps the 2-cell `P` to the 2-cell `P'`, and it is `ψ` in the charts. -/
def GapMaps (g : Γ) (P P' : 𝒞.Cell) (ψ : ℂ ≃ᵃⁱ[ℝ] ℂ) : Prop :=
  ψ '' 𝒞.poly P = 𝒞.poly P' ∧ ∀ z ∈ 𝒞.poly P, g • 𝒞.chart P z = 𝒞.chart P' (ψ z)

theorem gap_image_interior (ψ : ℂ ≃ᵃⁱ[ℝ] ℂ) (s : Set ℂ) : ψ '' interior s = interior (ψ '' s) :=
  ψ.toHomeomorph.image_interior s

theorem gap_bd (hcell : 𝒞.IsCellular Γ) {g : Γ} {P P' : 𝒞.Cell} {ψ : ℂ ≃ᵃⁱ[ℝ] ℂ} (hψ : 𝒞.GapMaps g P P' ψ)
    {e e' : 𝒞.Edge} (he : e ∈ 𝒞.bd P) (hee : (fun x => g • x) '' 𝒞.edgeSet e = 𝒞.edgeSet e') : e' ∈ 𝒞.bd P' := by
  obtain ⟨m, hm, hme, hmv⟩ := 𝒞.gap_exists_mid he
  have h1 : g • 𝒞.chart P m ∈ 𝒞.edgeSet e' := hee ▸ ⟨_, hme, rfl⟩
  have h2 : g • 𝒞.chart P m ∉ 𝒞.vertex := by
    intro h
    have h3 := hcell.vertex g⁻¹ _ h
    rw [inv_smul_smul] at h3
    exact hmv h3
  have h3 : ψ m ∈ 𝒞.poly P' := hψ.1 ▸ ⟨m, hm, rfl⟩
  have h4 : ψ m ∈ frontier (𝒞.poly P') := by
    rw [(𝒞.gap_isClosed_poly P').frontier_eq]
    refine ⟨h3, fun h => (𝒞.open_cell P' (𝒞.chart P' (ψ m)) ⟨_, h, rfl⟩).2.1 e' ?_⟩
    rw [← hψ.2 m hm]
    exact h1
  have h5 : g • 𝒞.chart P m ∈ ⋃ e ∈ 𝒞.bd P', seg (𝒞.fst e) (𝒞.snd e) := by
    rw [← 𝒞.boundary P', hψ.2 m hm]
    exact ⟨_, h4, rfl⟩
  obtain ⟨e'', he'', h6⟩ := Set.mem_iUnion₂.1 h5
  have h7 := (𝒞.open_edge e' _ h1 (fun h => h2 (h ▸ 𝒞.fst_mem e')) (fun h => h2 (h ▸ 𝒞.snd_mem e'))).2 e'' h6
  exact h7 ▸ he''

theorem gap_unfolding (hcell : 𝒞.IsCellular Γ) {g : Γ} {P Q P' Q' : 𝒞.Cell} {ψ χ : ℂ ≃ᵃⁱ[ℝ] ℂ}
    (hψ : 𝒞.GapMaps g P P' ψ) (hχ : 𝒞.GapMaps g Q Q' χ) {e e' : 𝒞.Edge}
    (hee : (fun x => g • x) '' 𝒞.edgeSet e = 𝒞.edgeSet e') {φ : ℂ ≃ᵃⁱ[ℝ] ℂ} (hφ : 𝒞.IsUnfolding P Q e φ) :
    𝒞.IsUnfolding P' Q' e' ((ψ.symm.trans φ).trans χ) := by
  obtain ⟨hne, heP, heQ, hglue, hdis⟩ := hφ
  have hinj : Function.Injective (fun x : X => g • x) := MulAction.injective g
  refine ⟨?_, 𝒞.gap_bd hcell hψ heP hee, 𝒞.gap_bd hcell hχ heQ hee, ?_, ?_⟩
  · rintro rfl
    obtain ⟨z, hz⟩ := (𝒞.polygon P).2
    have hzP := interior_subset hz
    have h1 : ψ z ∈ χ '' 𝒞.poly Q := by
      rw [hχ.1, ← hψ.1]
      exact ⟨z, hzP, rfl⟩
    obtain ⟨w, hw, hwz⟩ := h1
    have h2 : 𝒞.chart Q w = 𝒞.chart P z := by
      apply hinj
      change g • _ = g • _
      rw [hχ.2 w hw, hwz, hψ.2 z hzP]
    exact hne ((𝒞.open_cell P _ ⟨z, hz, rfl⟩).2.2 Q ⟨w, hw, h2⟩).symm
  · intro z' hz' hze
    rw [← hψ.1] at hz'
    obtain ⟨z, hz, rfl⟩ := hz'
    rw [← hψ.2 z hz, ← hee] at hze
    obtain ⟨x, hx, hxz⟩ := hze
    have hx' : x = 𝒞.chart P z := hinj hxz
    obtain ⟨h1, h2⟩ := hglue z hz (hx' ▸ hx)
    have h3 : ((ψ.symm.trans φ).trans χ) (ψ z) = χ (φ z) := by simp
    rw [h3]
    refine ⟨hχ.1 ▸ ⟨_, h1, rfl⟩, ?_⟩
    rw [← hχ.2 _ h1, h2, hψ.2 z hz]
  · rw [← hψ.1, ← hχ.1, ← gap_image_interior, ← gap_image_interior, Set.image_image]
    have h1 : (fun x => ((ψ.symm.trans φ).trans χ) (ψ x)) '' interior (𝒞.poly P) = χ '' (φ '' interior (𝒞.poly P)) := by
      rw [Set.image_image]
      refine Set.image_congr fun x _ => ?_
      simp
    rw [h1]
    exact (Set.disjoint_image_iff χ.injective).2 hdis

/-- Flat directions are equivariant. -/
theorem gap_flat_map (hcell : 𝒞.IsCellular Γ) (g : Γ) {P : 𝒞.Cell} {u : ℂ} (h : 𝒞.FlatDir P u) :
    ∀ (P' : 𝒞.Cell) (ψ : ℂ ≃ᵃⁱ[ℝ] ℂ), 𝒞.GapMaps g P P' ψ → 𝒞.FlatDir P' (ψ.linearIsometryEquiv u) := by
  induction h with
  | edge P e z w he hz hw hzw hze hwe =>
    intro P' ψ hψ
    obtain ⟨e', hee⟩ := hcell.edge g e
    have h1 : ∀ y ∈ 𝒞.poly P, 𝒞.chart P y ∈ 𝒞.edgeSet e → 𝒞.chart P' (ψ y) ∈ 𝒞.edgeSet e' := by
      intro y hy hye
      rw [← hψ.2 y hy, ← hee]
      exact ⟨_, hye, rfl⟩
    have h2 := FlatDir.edge P' e' (ψ z) (ψ w) (𝒞.gap_bd hcell hψ he hee) (hψ.1 ▸ ⟨z, hz, rfl⟩)
      (hψ.1 ▸ ⟨w, hw, rfl⟩) (ψ.injective.ne hzw) (h1 z hz hze) (h1 w hw hwe)
    have h3 : ψ w - ψ z = ψ.linearIsometryEquiv (w - z) := by
      have := ψ.map_vsub w z
      simpa using this.symm
    rw [h3, LinearIsometryEquiv.norm_map] at h2
    rw [map_smul]
    exact h2
  | unfold P Q e φ u hφ _ ih =>
    intro Q' χ hχ
    obtain ⟨P', ψ, hψ⟩ := hcell.cell g P
    obtain ⟨e', hee⟩ := hcell.edge g e
    have h1 := FlatDir.unfold P' Q' e' _ _ (𝒞.gap_unfolding hcell hψ hχ hee hφ) (ih P' ψ hψ)
    have h2 : ((ψ.symm.trans φ).trans χ).linearIsometryEquiv (ψ.linearIsometryEquiv u) =
        χ.linearIsometryEquiv (φ.linearIsometryEquiv u) := by
      change χ.linearIsometryEquiv (φ.linearIsometryEquiv (ψ.linearIsometryEquiv.symm (ψ.linearIsometryEquiv u))) = _
      rw [LinearIsometryEquiv.symm_apply_apply]
    rwa [h2] at h1

end action

/-- Different points of a finite set have a distance that is bounded below. -/
theorem gap_finite_sep {S : Set ℂ} (hS : S.Finite) : ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ S, ∀ u' ∈ S, u ≠ u' → δ ≤ ‖u - u'‖ := by
  have hT : S.offDiag.Finite := hS.offDiag
  rcases S.offDiag.eq_empty_or_nonempty with h0 | h0
  · refine ⟨1, one_pos, fun u hu u' hu' hne => ?_⟩
    have h1 : (u, u') ∈ S.offDiag := ⟨hu, hu', hne⟩
    rw [h0] at h1
    exact h1.elim
  · obtain ⟨p, hp, hmin⟩ := Set.exists_min_image _ (fun p : ℂ × ℂ => ‖p.1 - p.2‖) hT h0
    exact ⟨‖p.1 - p.2‖, norm_pos_iff.2 (sub_ne_zero.2 hp.2.2), fun u hu u' hu' hne => hmin (u, u') ⟨hu, hu', hne⟩⟩

/-- Chosen directions are unit vectors. -/
theorem ChosenDir.norm_eq {P : 𝒞.Cell} {u : ℂ} (h : 𝒞.ChosenDir P u) : ‖u‖ = 1 := by
  obtain ⟨k, _, hk⟩ := h
  have h1 := gap_norm_flat hk
  rwa [norm_mul, norm_pow, gap_norm_rot, one_pow, one_mul] at h1

theorem ChosenDir.neg {P : 𝒞.Cell} {u : ℂ} (h : 𝒞.ChosenDir P u) : 𝒞.ChosenDir P (-u) := by
  obtain ⟨k, _, hk⟩ := h
  refine gap_chosen_of_pow (k + 4) ?_
  rwa [pow_add, gap_rot_four, mul_neg_one, neg_mul_neg]

theorem ChosenDir.rot {P : 𝒞.Cell} {u : ℂ} (h : 𝒞.ChosenDir P u) (k : ℕ) : 𝒞.ChosenDir P (rot ^ k * u) := by
  obtain ⟨j, _, hj⟩ := h
  refine gap_chosen_of_pow (j + 7 * k) ?_
  rw [← mul_assoc, ← pow_add, show j + 7 * k + k = j + 8 * k by ring, pow_add, pow_mul, gap_rot_eight, one_pow, mul_one]
  exact hj

/-- Chosen directions are invariant under unfoldings. -/
theorem ChosenDir.unfold {P P' : 𝒞.Cell} {e : 𝒞.Edge} {φ : ℂ ≃ᵃⁱ[ℝ] ℂ} (hφ : 𝒞.IsUnfolding P P' e φ) {u : ℂ}
    (h : 𝒞.ChosenDir P u) : 𝒞.ChosenDir P' (φ.linearIsometryEquiv u) := by
  exact 𝒞.gap_chosen_map _ (fun _ hv => FlatDir.unfold _ _ _ _ _ hφ hv) h

/-- Every 2-cell has a flat direction. -/
theorem exists_flatDir (P : 𝒞.Cell) : ∃ u, 𝒞.FlatDir P u := by
  have h1 : (frontier (𝒞.poly P)).Nonempty := by
    rw [nonempty_frontier_iff]
    exact ⟨(𝒞.polygon P).2.mono interior_subset, (𝒞.gap_isCompact_poly P).ne_univ⟩
  obtain ⟨z₀, hz₀⟩ := h1
  have h2 : 𝒞.chart P z₀ ∈ ⋃ e ∈ 𝒞.bd P, seg (𝒞.fst e) (𝒞.snd e) := by
    rw [← 𝒞.boundary P]
    exact ⟨_, hz₀, rfl⟩
  obtain ⟨e, he, _⟩ := Set.mem_iUnion₂.1 h2
  obtain ⟨z, hz, hz'⟩ := 𝒞.gap_edge_preimage he (𝒞.gap_fst_mem e)
  obtain ⟨w, hw, hw'⟩ := 𝒞.gap_edge_preimage he (𝒞.gap_snd_mem e)
  refine ⟨_, FlatDir.edge P e z w he hz hw ?_ (hz' ▸ 𝒞.gap_fst_mem e) (hw' ▸ 𝒞.gap_snd_mem e)⟩
  intro h
  exact 𝒞.fst_ne_snd e (by rw [← hz', ← hw', h])

theorem finite_chosenDir (h : 𝒞.HasFiniteHolonomy) (P : 𝒞.Cell) : {u | 𝒞.ChosenDir P u}.Finite := by
  have h0 : ∀ k : ℕ, rot ^ k ≠ 0 := by
    intro k h0
    have h1 : ‖rot ^ k‖ = 1 := by rw [norm_pow, gap_norm_rot, one_pow]
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  have h1 : (⋃ k ∈ Set.Iio 8, (fun u : ℂ => rot ^ k * u) ⁻¹' {u | 𝒞.FlatDir P u}).Finite :=
    (Set.finite_Iio 8).biUnion fun k _ => (h P).preimage (mul_right_injective₀ (h0 k)).injOn
  refine h1.subset ?_
  rintro u ⟨k, hk, hu⟩
  exact Set.mem_iUnion₂.2 ⟨k, hk, hu⟩

/-- Different chosen directions of one 2-cell have a distance that is bounded below, uniformly for all 2-cells. -/
theorem exists_gap {Γ : Type v} [Group Γ] [MulAction Γ X] (hact : IsGeometricAction Γ X) (hcell : 𝒞.IsCellular Γ)
    (h : 𝒞.HasFiniteHolonomy) : ∃ δ : ℝ, 0 < δ ∧ ∀ P u u', 𝒞.ChosenDir P u → 𝒞.ChosenDir P u' → u ≠ u' → δ ≤ ‖u - u'‖ := by
  obtain ⟨K, hK, hcov⟩ := hact.cocompact
  obtain ⟨δ, hδ, hsep⟩ := gap_finite_sep ((𝒞.locally_finite K hK).2.2.biUnion fun P _ => 𝒞.finite_chosenDir h P)
  refine ⟨δ, hδ, fun P u u' hu hu' hne => ?_⟩
  obtain ⟨z, hz⟩ := (𝒞.polygon P).2
  have hzP := interior_subset hz
  obtain ⟨g, k, hk, hgk⟩ := hcov (𝒞.chart P z)
  obtain ⟨P', ψ, hψ⟩ := hcell.cell g⁻¹ P
  have h1 : P' ∈ {P | (K ∩ 𝒞.chart P '' 𝒞.poly P).Nonempty} := by
    refine ⟨k, hk, ψ z, hψ.1 ▸ ⟨z, hzP, rfl⟩, ?_⟩
    rw [← hψ.2 z hzP, hgk, inv_smul_smul]
  have h2 : ∀ v, 𝒞.ChosenDir P v → 𝒞.ChosenDir P' (ψ.linearIsometryEquiv v) := fun v hv =>
    𝒞.gap_chosen_map _ (fun _ hw => 𝒞.gap_flat_map hcell g⁻¹ hw P' ψ hψ) hv
  have h3 := hsep _ (Set.mem_iUnion₂.2 ⟨P', h1, h2 u hu⟩) _ (Set.mem_iUnion₂.2 ⟨P', h1, h2 u' hu'⟩)
    (ψ.linearIsometryEquiv.injective.ne hne)
  rwa [← map_sub, LinearIsometryEquiv.norm_map] at h3

end BaumConnesCAT0.PolygonalComplex
