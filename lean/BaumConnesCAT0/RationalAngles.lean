-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.FlatGap
public import BaumConnesCAT0.Stars

/-!
# Rational angles give finite flat-edge holonomy (Definition 5.1)
-/

@[expose] public section

namespace BaumConnesCAT0.RationalAnglesAux

/-- Two unit vectors whose angle is a rational multiple of `π` have a common power. -/
theorem pow_eq_of_angle {u u' : ℂ} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) {q : ℚ}
    (h : InnerProductGeometry.angle u u' = q * Real.pi) : ∃ n : ℕ, 0 < n ∧ u ^ n = u' ^ n := by
  have h0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
  have h0' : u' ≠ 0 := norm_ne_zero_iff.1 (by rw [hu']; exact one_ne_zero)
  rw [Complex.angle_eq_abs_arg h0 h0'] at h
  have h1 : ∃ r : ℚ, (u / u').arg = r * Real.pi := by
    rcases abs_choice (u / u').arg with h2 | h2
    · exact ⟨q, by rw [← h, h2]⟩
    · exact ⟨-q, by rw [Rat.cast_neg, neg_mul, ← h, h2, neg_neg]⟩
  obtain ⟨r, hr⟩ := h1
  have h2 : u / u' = Complex.exp ((r * Real.pi : ℝ) * Complex.I) := by
    have h3 := Complex.norm_mul_exp_arg_mul_I (u / u')
    rw [norm_div, hu, hu', div_one, Complex.ofReal_one, one_mul, hr] at h3
    exact h3.symm
  refine ⟨2 * r.den, Nat.mul_pos two_pos r.den_pos, ?_⟩
  have h4 : (u / u') ^ (2 * r.den) = 1 := by
    rw [h2, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨r.num, ?_⟩
    have h5 : (r : ℂ) * r.den = r.num := by exact_mod_cast Rat.mul_den_eq_num r
    push_cast
    linear_combination (2 * Real.pi * Complex.I : ℂ) * h5
  rwa [div_pow, div_eq_one_iff_eq (pow_ne_zero _ h0')] at h4

/-- The two directions of a line have the same square. -/
theorem sq_dir {t : ℝ} (ht : t ≠ 0) (v : ℂ) :
    ((‖t • v‖⁻¹ : ℝ) • (t • v)) ^ 2 = ((‖v‖⁻¹ : ℝ) • v) ^ 2 := by
  rw [smul_smul, norm_smul, Real.norm_eq_abs, smul_pow, smul_pow]
  congr 1
  rw [mul_inv, mul_pow, mul_pow, inv_pow |t|, sq_abs, mul_right_comm, inv_mul_cancel₀ (pow_ne_zero 2 ht), one_mul]

/-- One exponent for finitely many conditions. -/
theorem exists_common {α : Type*} {S : Set α} (hS : S.Finite) (p : α → ℕ → Prop) (hp : ∀ x n m, p x n → p x (n * m))
    (h : ∀ x ∈ S, ∃ n : ℕ, 0 < n ∧ p x n) : ∃ N : ℕ, 0 < N ∧ ∀ x ∈ S, p x N := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, fun x hx => hx.elim⟩
  | @insert a S _ _ ih =>
    obtain ⟨N, hN, h1⟩ := ih fun x hx => h x (Set.mem_insert_of_mem _ hx)
    obtain ⟨n, hn, h2⟩ := h a (Set.mem_insert _ _)
    refine ⟨n * N, Nat.mul_pos hn hN, fun x hx => ?_⟩
    rcases hx with rfl | hx
    · exact hp _ _ _ h2
    · rw [mul_comm]
      exact hp _ _ _ (h1 x hx)

theorem pow_eq_mul {u u' : ℂ} {n : ℕ} (h : u ^ n = u' ^ n) (m : ℕ) : u ^ (n * m) = u' ^ (n * m) := by
  rw [pow_mul, pow_mul, h]

/-- Linear isometries of the plane respect the relation. -/
theorem pow_eq_map (L : ℂ ≃ₗᵢ[ℝ] ℂ) {u u' : ℂ} {n : ℕ} (h : u ^ n = u' ^ n) : L u ^ n = L u' ^ n := by
  obtain ⟨a, ha | ha⟩ := linear_isometry_complex L
  · rw [ha, rotation_apply, rotation_apply, mul_pow, mul_pow, h]
  · rw [ha, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, rotation_apply, rotation_apply,
      Complex.conjLIE_apply, Complex.conjLIE_apply, mul_pow, mul_pow, ← map_pow, ← map_pow, h]

theorem finite_pow_eq {n : ℕ} (hn : 0 < n) (a : ℂ) : {u : ℂ | u ^ n = a}.Finite := by
  classical
  refine (Polynomial.nthRoots n a).toFinset.finite_toSet.subset fun u hu => ?_
  exact Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots hn).2 hu)

/-- The frontier of a plane convex body is connected. -/
theorem isPreconnected_frontier {s : Set ℂ} (hc : Convex ℝ s) (hne : (interior s).Nonempty) (hb : Bornology.IsBounded s) :
    IsPreconnected (frontier s) := by
  obtain ⟨h, _, _, h3⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hne hb
  rw [← h.isPreconnected_image, h3]
  refine isPreconnected_sphere ?_ 0 1
  rw [Complex.rank_real_complex]
  exact Cardinal.one_lt_two

end BaumConnesCAT0.RationalAnglesAux

namespace BaumConnesCAT0.PolygonalComplex

universe u v

variable {X : Type u} [MetricSpace X] (𝒞 : PolygonalComplex X)

/-- `u` is one of the two directions of the boundary 1-cell `e` of the 2-cell `P`, a unit vector in the plane of `P`. -/
def EdgeDir (P : 𝒞.Cell) (e : 𝒞.Edge) (u : ℂ) : Prop :=
  e ∈ 𝒞.bd P ∧ ∃ z ∈ 𝒞.poly P, ∃ w ∈ 𝒞.poly P, z ≠ w ∧ 𝒞.chart P z ∈ 𝒞.edgeSet e ∧ 𝒞.chart P w ∈ 𝒞.edgeSet e ∧
    u = (‖w - z‖⁻¹ : ℝ) • (w - z)

/-- All corner angles of all 2-cells are rational multiples of `π`: if two boundary 1-cells of a 2-cell have a common point, then
their directions form an angle `q π` with a rational number `q`. -/
def HasRationalAngles : Prop := ∀ (P : 𝒞.Cell) (e e' : 𝒞.Edge) (u u' : ℂ), 𝒞.EdgeDir P e u → 𝒞.EdgeDir P e' u' →
  (𝒞.edgeSet e ∩ 𝒞.edgeSet e').Nonempty → ∃ q : ℚ, InnerProductGeometry.angle u u' = q * Real.pi

open RationalAnglesAux

variable {𝒞}

theorem rational_norm {P : 𝒞.Cell} {e : 𝒞.Edge} {u : ℂ} (h : 𝒞.EdgeDir P e u) : ‖u‖ = 1 := by
  obtain ⟨he, z, hz, w, hw, hzw, hze, hwe, rfl⟩ := h
  exact gap_norm_flat (FlatDir.edge P e z w he hz hw hzw hze hwe)

theorem rational_exists_dir {P : 𝒞.Cell} {e : 𝒞.Edge} (he : e ∈ 𝒞.bd P) : ∃ u, 𝒞.EdgeDir P e u := by
  obtain ⟨z, hz, hz'⟩ := 𝒞.gap_edge_preimage he (𝒞.gap_fst_mem e)
  obtain ⟨w, hw, hw'⟩ := 𝒞.gap_edge_preimage he (𝒞.gap_snd_mem e)
  refine ⟨_, he, z, hz, w, hw, ?_, hz' ▸ 𝒞.gap_fst_mem e, hw' ▸ 𝒞.gap_snd_mem e, rfl⟩
  intro h
  exact 𝒞.fst_ne_snd e (by rw [← hz', ← hw', h])

/-- All directions of one boundary 1-cell have the same square. -/
theorem rational_edge_sq {P : 𝒞.Cell} {e : 𝒞.Edge} {u u' : ℂ} (h : 𝒞.EdgeDir P e u) (h' : 𝒞.EdgeDir P e u') :
    u ^ 2 = u' ^ 2 := by
  obtain ⟨p, hp, hp'⟩ := 𝒞.gap_edge_preimage h.1 (𝒞.gap_fst_mem e)
  obtain ⟨q, hq, hq'⟩ := 𝒞.gap_edge_preimage h.1 (𝒞.gap_snd_mem e)
  have h1 : ∀ z ∈ 𝒞.poly P, 𝒞.chart P z ∈ 𝒞.edgeSet e → ∃ s : ℝ, z = p + s • (q - p) := by
    intro z hz hze
    change dist (𝒞.fst e) _ + dist _ (𝒞.snd e) = dist (𝒞.fst e) (𝒞.snd e) at hze
    rw [← hp', ← hq', 𝒞.isometric P p hp z hz, 𝒞.isometric P z hz q hq, 𝒞.isometric P p hp q hq,
      dist_add_dist_eq_iff] at hze
    obtain ⟨s, _, rfl⟩ := hze
    refine ⟨s, ?_⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  have h2 : ∀ v, 𝒞.EdgeDir P e v → v ^ 2 = ((‖q - p‖⁻¹ : ℝ) • (q - p)) ^ 2 := by
    rintro v ⟨-, z, hz, w, hw, hzw, hze, hwe, rfl⟩
    obtain ⟨s, rfl⟩ := h1 z hz hze
    obtain ⟨t, rfl⟩ := h1 w hw hwe
    have h3 : p + t • (q - p) - (p + s • (q - p)) = (t - s) • (q - p) := by
      rw [add_sub_add_left_eq_sub, sub_smul]
    rw [h3]
    refine sq_dir ?_ _
    intro h4
    exact hzw (by rw [sub_eq_zero.1 h4])
  rw [h2 u h, h2 u' h']

/-- All edge directions of one 2-cell are related. -/
theorem rational_cell (h : 𝒞.HasRationalAngles) {P : 𝒞.Cell} {e e' : 𝒞.Edge} {u u' : ℂ} (hu : 𝒞.EdgeDir P e u)
    (hu' : 𝒞.EdgeDir P e' u') : ∃ n : ℕ, 0 < n ∧ u ^ n = u' ^ n := by
  by_contra hcon
  set S : Set 𝒞.Edge := {e₁ | e₁ ∈ 𝒞.bd P ∧ ∀ v, 𝒞.EdgeDir P e₁ v → ∃ n : ℕ, 0 < n ∧ u ^ n = v ^ n} with hS
  set T : Set 𝒞.Edge := {e₁ | e₁ ∈ 𝒞.bd P ∧ ∃ v, 𝒞.EdgeDir P e₁ v ∧ ¬ ∃ n : ℕ, 0 < n ∧ u ^ n = v ^ n} with hT
  have hcont : ContinuousOn (𝒞.chart P) (𝒞.poly P) := by
    have h1 : LipschitzOnWith 1 (𝒞.chart P) (𝒞.poly P) :=
      LipschitzOnWith.of_dist_le_mul fun z hz w hw => by rw [𝒞.isometric P z hz w hw, NNReal.coe_one, one_mul]
    exact h1.continuousOn
  have hcl : ∀ R : Set 𝒞.Edge, R ⊆ 𝒞.bd P → IsClosed (⋃ e₁ ∈ R, 𝒞.poly P ∩ 𝒞.chart P ⁻¹' 𝒞.edgeSet e₁) := fun R hR =>
    ((𝒞.stars_finite_bd P).subset hR).isClosed_biUnion fun e₁ _ =>
      hcont.preimage_isClosed_of_isClosed (𝒞.gap_isClosed_poly P) (𝒞.stars_isClosed_edgeSet e₁)
  have hmeet : ∀ R : Set 𝒞.Edge, R ⊆ 𝒞.bd P → R.Nonempty →
      (frontier (𝒞.poly P) ∩ ⋃ e₁ ∈ R, 𝒞.poly P ∩ 𝒞.chart P ⁻¹' 𝒞.edgeSet e₁).Nonempty := by
    rintro R hR ⟨e₁, he₁⟩
    have h1 : 𝒞.fst e₁ ∈ 𝒞.chart P '' frontier (𝒞.poly P) := by
      rw [𝒞.boundary P]
      exact Set.mem_iUnion₂.2 ⟨e₁, hR he₁, 𝒞.gap_fst_mem e₁⟩
    obtain ⟨z, hz, hz'⟩ := h1
    refine ⟨z, hz, Set.mem_iUnion₂.2 ⟨e₁, he₁, 𝒞.stars_frontier_subset P hz, ?_⟩⟩
    rw [Set.mem_preimage, hz']
    exact 𝒞.gap_fst_mem e₁
  have hSb : S ⊆ 𝒞.bd P := fun _ h1 => h1.1
  have hTb : T ⊆ 𝒞.bd P := fun _ h1 => h1.1
  have hcov : frontier (𝒞.poly P) ⊆ (⋃ e₁ ∈ S, 𝒞.poly P ∩ 𝒞.chart P ⁻¹' 𝒞.edgeSet e₁) ∪
      ⋃ e₁ ∈ T, 𝒞.poly P ∩ 𝒞.chart P ⁻¹' 𝒞.edgeSet e₁ := by
    intro z hz
    obtain ⟨e₁, he₁, hze⟩ := 𝒞.stars_frontier_edge P hz
    have hzP := 𝒞.stars_frontier_subset P hz
    by_cases h1 : ∀ v, 𝒞.EdgeDir P e₁ v → ∃ n : ℕ, 0 < n ∧ u ^ n = v ^ n
    · exact Or.inl (Set.mem_iUnion₂.2 ⟨e₁, ⟨he₁, h1⟩, hzP, hze⟩)
    · push Not at h1
      obtain ⟨v, hv, h2⟩ := h1
      refine Or.inr (Set.mem_iUnion₂.2 ⟨e₁, ⟨he₁, v, hv, ?_⟩, hzP, hze⟩)
      rintro ⟨n, hn, h3⟩
      exact h2 n hn h3
  have hconn := isPreconnected_frontier (𝒞.gap_convex_poly P) (𝒞.polygon P).2 (𝒞.gap_isCompact_poly P).isBounded
  obtain ⟨z, _, hzS, hzT⟩ := isPreconnected_closed_iff.1 hconn _ _ (hcl S hSb) (hcl T hTb) hcov
    (hmeet S hSb ⟨e, hu.1, fun v hv => ⟨2, two_pos, rational_edge_sq hu hv⟩⟩) (hmeet T hTb ⟨e', hu'.1, u', hu', hcon⟩)
  obtain ⟨e₁, he₁, _, hz₁⟩ := Set.mem_iUnion₂.1 hzS
  obtain ⟨e₂, ⟨he₂, v₂, hv₂, hn₂⟩, _, hz₂⟩ := Set.mem_iUnion₂.1 hzT
  obtain ⟨v₁, hv₁⟩ := rational_exists_dir he₁.1
  obtain ⟨q, hq⟩ := h P e₁ e₂ v₁ v₂ hv₁ hv₂ ⟨_, hz₁, hz₂⟩
  obtain ⟨n, hn, h1⟩ := he₁.2 v₁ hv₁
  obtain ⟨m, hm, h2⟩ := pow_eq_of_angle (rational_norm hv₁) (rational_norm hv₂) hq
  refine hn₂ ⟨n * m, Nat.mul_pos hn hm, ?_⟩
  rw [pow_eq_mul h1 m, mul_comm n m, pow_eq_mul h2 n]

/-- One exponent for all edge directions of one 2-cell. -/
theorem rational_cell_exponent (h : 𝒞.HasRationalAngles) (P : 𝒞.Cell) :
    ∃ N : ℕ, 0 < N ∧ ∀ e e' u u', 𝒞.EdgeDir P e u → 𝒞.EdgeDir P e' u' → u ^ N = u' ^ N := by
  have hfin : {u | ∃ e, 𝒞.EdgeDir P e u}.Finite := by
    have h1 : (⋃ e ∈ 𝒞.bd P, {u | 𝒞.EdgeDir P e u}).Finite := by
      refine (𝒞.stars_finite_bd P).biUnion fun e he => ?_
      obtain ⟨u₀, hu₀⟩ := rational_exists_dir he
      exact (finite_pow_eq two_pos (u₀ ^ 2)).subset fun u hu => rational_edge_sq hu hu₀
    refine h1.subset ?_
    rintro u ⟨e, hu⟩
    exact Set.mem_iUnion₂.2 ⟨e, hu.1, hu⟩
  obtain ⟨N, hN, h2⟩ := exists_common (hfin.prod hfin) (fun x n => x.1 ^ n = x.2 ^ n) (fun x n m hx => pow_eq_mul hx m)
    (by
      rintro ⟨u, u'⟩ ⟨⟨e, hu⟩, ⟨e', hu'⟩⟩
      exact rational_cell h hu hu')
  exact ⟨N, hN, fun e e' u u' hu hu' => h2 (u, u') ⟨⟨e, hu⟩, ⟨e', hu'⟩⟩⟩

/-- The group maps edge directions to edge directions. -/
theorem rational_map {Γ : Type v} [Group Γ] [MulAction Γ X] (hcell : 𝒞.IsCellular Γ) {g : Γ} {P P' : 𝒞.Cell}
    {ψ : ℂ ≃ᵃⁱ[ℝ] ℂ} (hψ : 𝒞.GapMaps g P P' ψ) {e : 𝒞.Edge} {u : ℂ} (hu : 𝒞.EdgeDir P e u) :
    ∃ e', 𝒞.EdgeDir P' e' (ψ.linearIsometryEquiv u) := by
  obtain ⟨he, z, hz, w, hw, hzw, hze, hwe, rfl⟩ := hu
  obtain ⟨e', hee⟩ := hcell.edge g e
  have h1 : ∀ y ∈ 𝒞.poly P, 𝒞.chart P y ∈ 𝒞.edgeSet e → 𝒞.chart P' (ψ y) ∈ 𝒞.edgeSet e' := by
    intro y hy hye
    rw [← hψ.2 y hy, ← hee]
    exact ⟨_, hye, rfl⟩
  refine ⟨e', 𝒞.gap_bd hcell hψ he hee, ψ z, hψ.1 ▸ ⟨z, hz, rfl⟩, ψ w, hψ.1 ▸ ⟨w, hw, rfl⟩, ψ.injective.ne hzw,
    h1 z hz hze, h1 w hw hwe, ?_⟩
  have h3 : ψ w - ψ z = ψ.linearIsometryEquiv (w - z) := by
    have := ψ.map_vsub w z
    simpa using this.symm
  rw [h3, LinearIsometryEquiv.norm_map, map_smul]

/-- One exponent for the edge directions of all 2-cells. -/
theorem rational_exponent {Γ : Type v} [Group Γ] [MulAction Γ X] (hact : IsGeometricAction Γ X) (hcell : 𝒞.IsCellular Γ)
    (h : 𝒞.HasRationalAngles) :
    ∃ N : ℕ, 0 < N ∧ ∀ P e e' u u', 𝒞.EdgeDir P e u → 𝒞.EdgeDir P e' u' → u ^ N = u' ^ N := by
  obtain ⟨K, hK, hcov⟩ := hact.cocompact
  obtain ⟨N, hN, hall⟩ := exists_common (𝒞.locally_finite K hK).2.2
    (fun P n => ∀ e e' u u', 𝒞.EdgeDir P e u → 𝒞.EdgeDir P e' u' → u ^ n = u' ^ n)
    (fun P n m hP e e' u u' hu hu' => pow_eq_mul (hP e e' u u' hu hu') m) (fun P _ => rational_cell_exponent h P)
  refine ⟨N, hN, fun P e e' u u' hu hu' => ?_⟩
  obtain ⟨z, hz⟩ := (𝒞.polygon P).2
  have hzP := interior_subset hz
  obtain ⟨g, k, hk, hgk⟩ := hcov (𝒞.chart P z)
  obtain ⟨P', ψ, hψ⟩ := hcell.cell g⁻¹ P
  have h1 : P' ∈ {P | (K ∩ 𝒞.chart P '' 𝒞.poly P).Nonempty} := by
    refine ⟨k, hk, ψ z, hψ.1 ▸ ⟨z, hzP, rfl⟩, ?_⟩
    rw [← hψ.2 z hzP, hgk, inv_smul_smul]
  obtain ⟨e₁, hu₁⟩ := rational_map hcell hψ hu
  obtain ⟨e₂, hu₂⟩ := rational_map hcell hψ hu'
  have h2 := pow_eq_map ψ.linearIsometryEquiv.symm (hall P' h1 _ _ _ _ hu₁ hu₂)
  rwa [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply] at h2

/-- An unfolding maps the directions of its 1-cell to directions of the same 1-cell. -/
theorem rational_unfold {P P' : 𝒞.Cell} {e : 𝒞.Edge} {φ : ℂ ≃ᵃⁱ[ℝ] ℂ} (hφ : 𝒞.IsUnfolding P P' e φ) {u : ℂ}
    (hu : 𝒞.EdgeDir P e u) : 𝒞.EdgeDir P' e (φ.linearIsometryEquiv u) := by
  obtain ⟨_, z, hz, w, hw, hzw, hze, hwe, rfl⟩ := hu
  obtain ⟨_, _, he', hglue, _⟩ := hφ
  obtain ⟨h1, h2⟩ := hglue z hz hze
  obtain ⟨h3, h4⟩ := hglue w hw hwe
  refine ⟨he', φ z, h1, φ w, h3, φ.injective.ne hzw, h2 ▸ hze, h4 ▸ hwe, ?_⟩
  have h5 : φ w - φ z = φ.linearIsometryEquiv (w - z) := by
    have := φ.map_vsub w z
    simpa using this.symm
  rw [h5, LinearIsometryEquiv.norm_map, map_smul]

/-- Every flat direction is related to every edge direction, with the same exponent. -/
theorem rational_flat {N : ℕ} (hN : ∀ P e e' u u', 𝒞.EdgeDir P e u → 𝒞.EdgeDir P e' u' → u ^ N = u' ^ N) {P : 𝒞.Cell}
    {u : ℂ} (h : 𝒞.FlatDir P u) : ∀ e u₀, 𝒞.EdgeDir P e u₀ → u ^ N = u₀ ^ N := by
  induction h with
  | edge P e z w he hz hw hzw hze hwe =>
    intro e' u₀ hu₀
    exact hN P e e' _ _ ⟨he, z, hz, w, hw, hzw, hze, hwe, rfl⟩ hu₀
  | unfold P P' e φ u hφ _ ih =>
    intro e' u₀ hu₀
    obtain ⟨u₁, hu₁⟩ := rational_exists_dir hφ.2.1
    exact (pow_eq_map φ.linearIsometryEquiv (ih e u₁ hu₁)).trans (hN P' e e' _ _ (rational_unfold hφ hu₁) hu₀)

theorem rational_exists_edge (P : 𝒞.Cell) : ∃ e u, 𝒞.EdgeDir P e u := by
  have h1 : (frontier (𝒞.poly P)).Nonempty := by
    rw [nonempty_frontier_iff]
    exact ⟨(𝒞.polygon P).2.mono interior_subset, (𝒞.gap_isCompact_poly P).ne_univ⟩
  obtain ⟨z, hz⟩ := h1
  obtain ⟨e, he, _⟩ := 𝒞.stars_frontier_edge P hz
  exact ⟨e, rational_exists_dir he⟩

variable (𝒞)

/-- A proper locally finite `CAT(0)` polygonal complex with a geometric cellular group action whose corner angles are
rational multiples of `π` has finite flat-edge holonomy. -/
theorem hasFiniteHolonomy_of_rationalAngles {Γ : Type v} [Group Γ] [MulAction Γ X] (hX : IsCAT0 X)
    (hact : IsGeometricAction Γ X) (hcell : 𝒞.IsCellular Γ) (h : 𝒞.HasRationalAngles) : 𝒞.HasFiniteHolonomy := by
  obtain ⟨N, hN, h1⟩ := rational_exponent hact hcell h
  intro P
  obtain ⟨e, u₀, hu₀⟩ := rational_exists_edge P
  exact (finite_pow_eq hN (u₀ ^ N)).subset fun u hu => rational_flat h1 hu e u₀ hu₀

end BaumConnesCAT0.PolygonalComplex
