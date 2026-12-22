-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.ConeSpace
public import BaumConnesCAT0.Contracting
public import BaumConnesCAT0.CrossSection
public import BaumConnesCAT0.Fan
public import BaumConnesCAT0.FanCone
public import BaumConnesCAT0.Layers
public import BaumConnesCAT0.Packing
public import BaumConnesCAT0.Proximity
public import BaumConnesCAT0.Recursion

/-!
# Theorem 3.3: asymptotic cones and strongly contracting pieces
-/

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace BaumConnesCAT0

/-! ### From bad points to a line in a cone -/

section cone
variable {X : Type*} [MetricSpace X]

/-- Infinitely many parallel lines at bounded distance that stay apart: the cross-section is not locally compact. -/
theorem not_crossSection_of_separated (hX : IsCAT0 X) {D : ConeData X} {γ : ℝ → Cone D} (hγ : Isometry γ)
    {c : ℕ → ℝ → Cone D} (hc : ∀ k, IsParallelLine γ (c k) ∧ lineDist γ (c k) ≤ 2)
    (hsep : ∀ k l, k ≠ l → 1 / 4 ≤ lineDist (c k) (c l)) : ¬ HasLocallyCompactCrossSection γ := by
  intro h
  have := cone_completeSpace D
  have hmk : ∀ a b : ℝ → Cone D, lineDist (fun t => SeparationQuotient.mk (a t)) (fun t => SeparationQuotient.mk (b t)) =
      lineDist a b := fun a b => by simp only [lineDist, SeparationQuotient.dist_mk]
  have hpar : ∀ k, IsParallelLine (fun t => SeparationQuotient.mk (γ t)) fun t => SeparationQuotient.mk (c k t) := by
    intro k
    obtain ⟨h1, C, hC⟩ := (hc k).1
    exact ⟨Isometry.of_dist_eq fun a b => (SeparationQuotient.dist_mk _ _).trans (h1.dist_eq a b), C, fun t => by rw [SeparationQuotient.dist_mk]; exact hC t⟩
  obtain ⟨φ, hφ, hcau⟩ := exists_cauchy_of_crossSection (cone_isCAT0 hX D)
    (γ := fun t => SeparationQuotient.mk (γ t))
    (Isometry.of_dist_eq fun a b => (SeparationQuotient.dist_mk _ _).trans (hγ.dist_eq a b)) h.mk
    (u := fun k t => SeparationQuotient.mk (c k t)) hpar (B := 2) (fun k => (hmk _ _).trans_le (hc k).2)
  obtain ⟨N, hN⟩ := hcau (1 / 4) (by norm_num)
  have h1 := hN N le_rfl (N + 1) (Nat.le_succ N)
  rw [hmk] at h1
  exact absurd (hsep _ _ (hφ (Nat.lt_succ_self N)).ne) (not_le.2 h1)

/-- A point at a given radius on a segment. -/
theorem exists_radial (hX : IsCAT0 X) {p y : X} {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ dist p y) : ∃ q ∈ seg p y, dist p q = r := by
  rcases h0.eq_or_lt with rfl | h
  · exact ⟨p, by simp [seg], dist_self p⟩
  · have hd : 0 < dist p y := h.trans_le h1
    obtain ⟨q, hq⟩ := exists_fraction hX p y (l := r / dist p y) (by positivity) ((div_le_one hd).2 h1)
    exact ⟨q, ComparisonAux.mem_seg_of_isFraction hq, by rw [hq.1, div_mul_cancel₀ _ hd.ne']⟩

/-- **From bad points to a cone.** Bad points for radii that tend to infinity give an asymptotic cone and a line in it
whose parallel set has a cross-section that is not locally compact. The line is the limit of segments `[p n, w n]` between
the radii `m R - 0.08 Δ` and `m R - 0.045 Δ`. -/
theorem exists_cone_of_bad (hX : IsCAT0 X) : ∃ R₁ : ℝ, ∀ (R Δ : ℕ → ℝ) (Y : ℕ → Set X) (p x : ℕ → X) (m : ℕ → ℕ),
    (∀ n, R₁ ≤ R n) → Tendsto R atTop atTop → (∀ n, scaleD (R n) * R n ≤ Δ n) → (∀ n, (Y n).Finite) →
    (∀ n, Δ n / 10 ≤ m n * R n) → (∀ n, x n ∈ badSet (R n) (Δ n) (Y n) (p n) (m n)) →
    ∃ (D : ConeData X) (γ : ℝ → Cone D) (w y₁ y₂ : ℕ → X) (ρ : ℕ → ℝ), Isometry γ ∧ ¬ HasLocallyCompactCrossSection γ ∧
      (∀ n, dist (x n) (w n) ≤ 4 * R n) ∧ (∀ n, dist (x n) (y₁ n) ≤ 4 * R n ∧ dist (x n) (y₂ n) ≤ 4 * R n) ∧
      (∀ n, ∀ q ∈ seg (p n) (y₁ n), ∀ q' ∈ seg (p n) (y₂ n), dist (p n) q = m n * R n - 0.08 * Δ n →
        dist (p n) q' = m n * R n - 0.08 * Δ n → D.scale n / 2 ≤ dist q q') ∧
      (∀ t, ∀ᶠ n in (D.ω : Filter ℕ), (γ t).1 n ∈ seg (p n) (w n) ∧
        dist (p n) ((γ t).1 n) = ρ n + t * D.scale n) ∧
      ∀ C : ℝ, ∀ᶠ n in atTop, m n * R n - 0.08 * Δ n ≤ ρ n - C * D.scale n ∧
        ρ n + C * D.scale n ≤ m n * R n - 0.045 * Δ n := by
  obtain ⟨N, S, R₁, hN, hS, hfan⟩ := exists_fan hX
  obtain ⟨R₂, h16, hD⟩ := exists_le_scaleD 400
  refine ⟨max R₁ R₂, fun R Δ Y p x m hR hRt hΔ hY hm hx => ?_⟩
  have hR16 : ∀ n, 16 ≤ R n := fun n => h16.trans ((le_max_right _ _).trans (hR n))
  have hΔ400 : ∀ n, 400 * R n ≤ Δ n := fun n =>
    (mul_le_mul_of_nonneg_right (hD _ ((le_max_right _ _).trans (hR n))) (by linarith [hR16 n])).trans (hΔ n)
  have hF := fun n => hfan (R n) ((le_max_left _ _).trans (hR n))
  choose s w y hs1 hs2 hxw hxy hclose hsep using fun n => (hF n).2.2 (Δ n) (hΔ n) (Y n) (hY n) (p n) (m n) (hm n) (x n) (hx n)
  have hpx : ∀ n, m n * R n ≤ dist (p n) (x n) := fun n => (hx n).2.1
  have hfar : ∀ n z, dist (x n) z ≤ 4 * R n → m n * R n - 0.08 * Δ n + 0.07 * Δ n ≤ dist (p n) z := fun n z hz => by
    have h1 := dist_triangle_right (p n) (x n) z
    norm_num
    linarith [hpx n, hΔ400 n]
  obtain ⟨D, γ, c, ρ, hDs, hγ, hc, hcsep, hγp, hρ⟩ := exists_fan_cone hX (R := R) (Δ := Δ) (s := s)
    (u := fun n => m n * R n - 0.08 * Δ n) (p := p) (x := x) (w := w) (y := y) (N := fun n => N (R n))
    (hN.comp hRt) (tendsto_atTop_mono hs1 (hS.comp hRt)) (fun n => (hF n).2.1.trans_le (hs1 n)) hs2
    (tendsto_atTop_mono (fun n => (le_div_iff₀ (by linarith [hR16 n])).2 (hΔ n)) (tendsto_scaleD.comp hRt))
    (fun n => by linarith [hR16 n, hΔ400 n]) (fun n => by norm_num; linarith [hm n, hR16 n, hΔ400 n]) hxw hxy
    (fun n => hfar n _ (hxw n)) (fun n k => hfar n _ (hxy n k)) hclose hsep
  refine ⟨D, γ, w, fun n => y n 0, fun n => y n 1, ρ, hγ, not_crossSection_of_separated hX hγ hc hcsep, hxw,
    fun n => ⟨hxy n 0, hxy n 1⟩, fun n => ?_, fun t => ?_, fun C => ?_⟩
  · rw [congrFun hDs n]; exact hsep n 0 1 Nat.zero_lt_one (hF n).1
  · filter_upwards [hγp t] with n hn
    rwa [congrFun hDs n]
  · filter_upwards [hρ C] with n hn
    rw [congrFun hDs n]
    refine ⟨hn.1, hn.2.trans (le_of_eq ?_)⟩
    ring

/-- **The proximity claim in the proof of Theorem 3.3 (2).** For large `R` every bad point `x` is within `4 R` of a piece, and
the segment `[p, x]` is within `4 R + 9 D₁` of the same piece from the radius `m R - 0.045 Δ` on. -/
theorem exists_piece_near [ProperSpace X] (hX : IsCAT0 X) {I : Type*} {P : I → Set X} (hne : ∀ i, (P i).Nonempty)
    (hclosed : ∀ i, IsClosed (P i)) {D₁ : ℝ} (hD₁ : 0 < D₁) (h2 : ∀ i, StronglyContracting D₁ (P i))
    (h3 : ConeLocalization P) : ∃ R₀ : ℝ, ∀ R, R₀ ≤ R → ∀ Δ : ℝ, scaleD R * R ≤ Δ → ∀ Y : Set X, Y.Finite →
      ∀ (p : X) (m : ℕ), Δ / 10 ≤ m * R → ∀ x ∈ badSet R Δ Y p m, ∃ i, Metric.infDist x (P i) ≤ 4 * R ∧
        ∀ v ∈ seg p x, m * R - 0.045 * Δ ≤ dist p v → Metric.infDist v (P i) ≤ 4 * R + 9 * D₁ := by
  obtain ⟨R₁, hbad⟩ := exists_cone_of_bad hX
  obtain ⟨R₂, h16, hD⟩ := exists_le_scaleD 400
  by_contra hcon
  push Not at hcon
  choose R hR Δ hΔ Y hY p m hm x hx hno using fun n : ℕ => hcon (max (max R₁ R₂) n)
  obtain ⟨D, γ, w, y₁, y₂, ρ, hγ, hnot, hxw, hy, hz, hγp, hρ⟩ := hbad R Δ Y p x m
    (fun n => ((le_max_left _ _).trans (le_max_left _ _)).trans (hR n))
    (tendsto_atTop_mono (fun n => (le_max_right _ _).trans (hR n)) tendsto_natCast_atTop_atTop) hΔ hY hm hx
  obtain ⟨i, hi⟩ := h3 D γ hγ hnot
  -- the line is near the pieces
  have hnear : ∀ t, ∀ᶠ n in (D.ω : Filter ℕ), Metric.infDist ((γ t).1 n) (P (i n)) ≤ D.scale n := by
    intro t
    obtain ⟨y, hyP, hy0⟩ := hi t
    have h1 := Cone.tendsto_dist (γ t) y
    rw [hy0] at h1
    filter_upwards [hyP, h1.eventually_lt_const zero_lt_one] with n hn1 hn2
    rw [div_lt_one (D.pos n)] at hn2
    exact (Metric.infDist_le_dist_of_mem hn1).trans hn2.le
  obtain ⟨n, hn1, hn2, hn3, hn4, hn5, hn6⟩ := ((hnear (-50)).and ((hnear 50).and ((hγp (-50)).and ((hγp 50).and
    (D.nonprincipal ((hρ 50).and (D.tendsto.eventually_ge_atTop (100 * D₁)))))))).exists
  have hRn : 16 ≤ R n := h16.trans (((le_max_right _ _).trans (le_max_left _ _)).trans (hR n))
  have hΔn : 400 * R n ≤ Δ n :=
    (mul_le_mul_of_nonneg_right (hD _ (((le_max_right _ _).trans (le_max_left _ _)).trans (hR n))) (by linarith)).trans (hΔ n)
  have hpx : m n * R n ≤ dist (p n) (x n) := (hx n).2.1
  have hu : 0 ≤ m n * R n - 0.08 * Δ n := by norm_num; linarith [hm n]
  have hfar : ∀ z, dist (x n) z ≤ 4 * R n → m n * R n - 0.08 * Δ n ≤ dist (p n) z := fun z hz => by
    have h1 := dist_triangle_right (p n) (x n) z
    norm_num
    linarith
  obtain ⟨z₁, hz₁, hpz₁⟩ := exists_radial hX hu (hfar _ (hy n).1)
  obtain ⟨z₂, hz₂, hpz₂⟩ := exists_radial hX hu (hfar _ (hy n).2)
  obtain ⟨hc1, hc2⟩ := proximity_step hX (hne (i n)) (hclosed (i n)) hD₁ (h2 (i n)) hn6 hu hn5.1 (hxw n) hn3.1 hn4.1
    (by rw [hn3.2]; ring) hn4.2 hn1 hn2 (by norm_num at hn5; linarith [hn5.2]) (hy n).1 (hy n).2 hz₁ hz₂ hpz₁ hpz₂
    (hz n z₁ hz₁ z₂ hz₂ hpz₁ hpz₂)
  obtain ⟨v, hv, hpv, hlt⟩ := hno n (i n) hc1
  exact absurd (hc2 v hv (hn5.2.trans hpv)) (not_le.2 hlt)

end cone

/-! ### The theorem -/

variable {X : Type*} [MetricSpace X] [ProperSpace X]

/-- **Theorem 3.3 (1), the bad sets are empty.** On a proper cocompact `CAT(0)` space whose asymptotic-cone parallel sets
all have locally compact cross-sections, for every `β, C₁ ≥ 1` and all sufficiently large `R`, `badSet R Δ Y p m = ∅`
whenever `scaleD R * R ≤ Δ ≤ C₁ * R ^ β`, `Y` is finite, and `Δ / 10 ≤ m * R`. -/
theorem thm_3_3_1_badSet (hX : IsCAT0 X) (hc : IsCocompactSpace X)
    (hcone : ∀ (D : ConeData X) (γ : ℝ → Cone D), Isometry γ → HasLocallyCompactCrossSection γ) (β C₁ : ℝ) (hβ : 1 ≤ β)
    (hC₁ : 1 ≤ C₁) : ∃ R₀ : ℝ, ∀ R, R₀ ≤ R → ∀ Δ : ℝ, scaleD R * R ≤ Δ → Δ ≤ C₁ * R ^ β →
      ∀ Y : Set X, Y.Finite → ∀ (p : X) (m : ℕ), Δ / 10 ≤ m * R → badSet R Δ Y p m = ∅ := by
  obtain ⟨R₁, hbad⟩ := exists_cone_of_bad hX
  by_contra hcon
  push Not at hcon
  choose R hR Δ hΔ _ Y hY p m hm hne using fun n : ℕ => hcon (max R₁ n)
  choose x hx using hne
  obtain ⟨D, γ, -, -, -, -, hγ, hnot, -⟩ := hbad R Δ Y p x m (fun n => (le_max_left _ _).trans (hR n))
    (tendsto_atTop_mono (fun n => (le_max_right _ _).trans (hR n)) tendsto_natCast_atTop_atTop) hΔ hY hm hx
  exact hnot (hcone D γ hγ)

/-- **Theorem 3.3 (1).** Under the same hypotheses `X` belongs to `C_MH`. -/
theorem thm_3_3_1_mh (hX : IsCAT0 X) (hc : IsCocompactSpace X)
    (hcone : ∀ (D : ConeData X) (γ : ℝ → Cone D), Isometry γ → HasLocallyCompactCrossSection γ) : MemMH X := by
  classical
  intro β C₁ hβ hC₁
  obtain ⟨Cp, hCp, hpack⟩ := exists_packing hX hc
  obtain ⟨C₂, R₂, hC₂, hR₂, hlay⟩ := exists_layer hX hCp hpack β C₁ hβ hC₁
  obtain ⟨R₁, hbad⟩ := thm_3_3_1_badSet hX hc hcone β C₁ hβ hC₁
  refine ⟨C₂, 1, max R₂ R₁, hC₂, le_rfl, hR₂.trans (le_max_left _ _), fun R hR Δ hΔ hΔ' Y hYne hdiam π hπ hπ1 => ?_⟩
  rw [one_mul] at hΔ
  have hR0 : 0 ≤ R := by linarith [(le_max_left R₂ R₁).trans hR]
  obtain ⟨p, hp⟩ := hYne
  have hmass : ∀ A : Set X, mass (Finset.univ : Finset Y) (fun v => π v) (Subtype.val ⁻¹' A) = mass Y π A := fun A =>
    Finset.sum_coe_sort Y fun a => A.indicator π a
  have hrange : Set.range (Subtype.val : Y → X) = (Y : Set X) := Subtype.range_coe
  rcases hlay R ((le_max_left _ _).trans hR) Δ hΔ hΔ' Y (Subtype.val : Y → X) (LipschitzWith.subtype_val _) p
    (fun v => (Metric.dist_le_diam_of_mem Y.finite_toSet.isBounded hp v.2).trans hdiam) (fun v => π v)
    (fun v => hπ v v.2) ((Finset.sum_coe_sort Y π).trans hπ1) with ⟨Z, hpos, hZ, hlight⟩ | ⟨m, hm, hheavy⟩
  · set A : Set X := Subtype.val '' Z with hA
    have hAY : A ⊆ (Y : Set X) := by rintro _ ⟨v, _, rfl⟩; exact v.2
    have hZA : Z = Subtype.val ⁻¹' A := (Set.preimage_image_eq Z Subtype.val_injective).symm
    have hnA : near (2 * R) Z = Subtype.val ⁻¹' near (2 * R) A := by
      ext v; constructor
      · rintro ⟨z, hz, hd⟩; exact ⟨z, ⟨z, hz, rfl⟩, hd⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, hd⟩; exact ⟨z, hz, hd⟩
    have hY'A : ((Y.filter (· ∈ A) : Finset X) : Set X) = A := by
      ext v; simpa using fun h => hAY h
    have hsum : ∑ v ∈ Y.filter (· ∈ A), π v = mass Y π A := (mass_eq_filter Y π A).symm
    rw [hnA, hmass, hZA, hmass] at hlight
    rw [hZA, hmass] at hpos
    refine ⟨Y.filter (· ∈ A), Finset.filter_subset _ _, by rwa [hsum], ?_, ?_⟩
    · rw [hY'A]
      have hΔ0 : 0 ≤ Δ := (mul_nonneg (scaleD_nonneg (by linarith [(le_max_left R₂ R₁).trans hR])) hR0).trans hΔ
      refine Metric.diam_le_of_forall_dist_le (by linarith) ?_
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact hZ a ha b hb
    · rw [hsum, hY'A, ← near_eq_cthickening (by linarith) (Y.finite_toSet.subset hAY)]
      convert hlight using 1
      rw [mass_eq_filter]
  · rw [hrange, hbad R ((le_max_right _ _).trans hR) Δ hΔ hΔ' _ Y.finite_toSet p m hm] at hheavy
    have h0 : mass (Finset.univ : Finset Y) (fun v => π v) (Subtype.val ⁻¹' (∅ : Set X)) = 0 := by simp [mass]
    rw [h0] at hheavy
    exact absurd hheavy (not_le.2 (Real.exp_pos _))

/-- **Theorem 3.3 (2).** Let `X` be a proper cocompact `CAT(0)` space with a family of nonempty closed subsets `P i` that
satisfies (P1*), (P2) and (P3). If the `P i`, with the restricted metric, belong uniformly to `C_ODH`, then `X` belongs to
`C_ODH`. -/
theorem thm_3_3_2 (hX : IsCAT0 X) (hc : IsCocompactSpace X) {I : Type*} (P : I → Set X) (hne : ∀ i, (P i).Nonempty)
    (hclosed : ∀ i, IsClosed (P i)) {D₁ : ℝ} (hD₁ : 0 < D₁) (h1 : FellowTravelBound D₁ P)
    (h2 : ∀ i, StronglyContracting D₁ (P i)) (h3 : ConeLocalization P) (hP : UniformODH fun i => P i) : MemODH X := by
  classical
  intro β C₁ Ccard hβ hC₁ hCc
  obtain ⟨c, d, r, hc0, hd, hr, hPb⟩ := hP β (2 * C₁) Ccard hβ (by linarith) hCc
  obtain ⟨Cp, hCp, hpack⟩ := exists_packing hX hc
  obtain ⟨C₂, R₂, hC₂, hR₂, hlay⟩ := exists_layer hX hCp hpack β C₁ hβ hC₁
  obtain ⟨C₃, R₃, hC₃, hfel⟩ := h1 β C₁ hβ hC₁
  obtain ⟨R₄, hprox⟩ := exists_piece_near hX hne hclosed hD₁ h2 h3
  obtain ⟨R₅, -, hD⟩ := exists_le_scaleD 400
  refine ⟨30 * c + C₂ + C₃, 120 * d, max (max r R₂) (max R₃ (max R₄ R₅)), by positivity, by linarith,
    hr.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro R hR Δ hΔ hΔ' W _ _ _ _ hcard ψ hψ hdiam T hT hprop
  have hRr : r ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
  have hRR₂ : R₂ ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
  have hRR₃ : R₃ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hRR₄ : R₄ ≤ R := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hR
  have hRR₅ : R₅ ≤ R := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hR
  have hR16 : 16 ≤ R := hr.trans hRr
  have hR0 : 0 ≤ R := by linarith
  have hΔ1 : scaleD R * R ≤ Δ := by
    refine le_trans ?_ hΔ
    have h4 : 0 ≤ scaleD R * R := mul_nonneg (scaleD_nonneg hR16) hR0
    nlinarith
  have hΔ400 : 400 * R ≤ Δ := (mul_le_mul_of_nonneg_right (hD R hRR₅) hR0).trans hΔ1
  have hle : ∀ a b, dist (ψ a) (ψ b) ≤ Δ := fun a b =>
    (Metric.dist_le_diam_of_mem (Set.finite_range ψ).isBounded ⟨a, rfl⟩ ⟨b, rfl⟩).trans hdiam
  have hψ1 : ∀ a b, dist (ψ a) (ψ b) ≤ dist a b := fun a b => by simpa using hψ.dist_le_mul a b
  obtain ⟨π, hπ0, hπ1, hπ⟩ := exists_perron_weight hR0 T hT hprop
  set e := R / Real.log R ^ 2 with he
  have he0 : 0 ≤ e := by positivity
  have hexp : ∀ x : ℝ, x * R / Real.log R ^ 2 = x * e := fun x => by rw [he, mul_div_assoc]
  have hsqrt : ∀ x : ℝ, 0 ≤ x → √(Real.exp (x * e)) ≤ Real.exp (x * e) := fun x hx => by
    rw [Real.sqrt_le_left (Real.exp_pos _).le]
    have : 1 ≤ Real.exp (x * e) := Real.one_le_exp (mul_nonneg hx he0)
    nlinarith
  simp only [hexp]
  set p := ψ (Classical.arbitrary W) with hp
  rcases hlay R hRR₂ Δ hΔ1 hΔ' W ψ hψ p (fun v => hle _ v) π hπ0 hπ1 with ⟨Z, hpos, hZ, hlight⟩ | ⟨m, hm, hheavy⟩
  · -- a light part of small diameter
    rw [hexp] at hlight
    have hnorm := hπ Z _ hpos hlight
    refine ⟨near (3 * R) Z, (nonempty_of_mass_pos hpos).mono (subset_near (by linarith) Z), ?_, ?_⟩
    · refine Metric.diam_le_of_forall_dist_le (by linarith) ?_
      rintro _ ⟨a, ⟨z, hz, haz⟩, rfl⟩ _ ⟨b, ⟨z', hz', hbz⟩, rfl⟩
      linarith [dist_triangle4_right (ψ a) (ψ b) (ψ z) (ψ z'), hZ z hz z' hz', hψ1 a z, hψ1 b z']
    · rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
      refine hnorm.trans (mul_le_mul_of_nonneg_right ((hsqrt _ hC₂.le).trans (Real.exp_le_exp.2 ?_)) (norm_nonneg _))
      exact mul_le_mul_of_nonneg_right (by linarith) he0
  · -- a heavy bad set
    rw [hexp] at hheavy
    set B := badSet R Δ (Set.range ψ) p m with hB
    let S : I → Set W := fun i => {v | ψ v ∈ B ∧ Metric.infDist (ψ v) (P i) ≤ 4 * R ∧
      ∀ q ∈ seg p (ψ v), m * R - 0.045 * Δ ≤ dist p q → Metric.infDist q (P i) ≤ 4 * R + 9 * D₁}
    have hm0 : 0 ≤ m * R - 0.045 * Δ := by norm_num; linarith
    -- every point is near few of the sets `S i`
    have hfew : ∀ a : W, ∃ F : Finset I, (F.card : ℝ) ≤ Real.exp (C₃ * e) ∧ ∀ i, a ∈ near (2 * R) (S i) → i ∈ F := by
      intro a
      by_cases ha : m * R - 0.005 * Δ ≤ dist p (ψ a)
      · have hr2 : 0 ≤ m * R - 0.005 * Δ := by norm_num at hm0 ⊢; linarith
        obtain ⟨q₂, hq₂, hpq₂⟩ := exists_radial hX hr2 ha
        obtain ⟨q₁, hq₁, hpq₁⟩ := exists_radial hX (p := p) (y := q₂) hm0 (by rw [hpq₂]; norm_num; linarith)
        have hq12 : dist q₁ q₂ = 0.04 * Δ := by
          have h4 : dist p q₁ + dist q₁ q₂ = dist p q₂ := hq₁
          rw [hpq₁, hpq₂] at h4; norm_num at h4 ⊢; linarith
        have hq₁' : q₁ ∈ seg p (ψ a) := by
          have h4 : dist p q₁ + dist q₁ q₂ = dist p q₂ := hq₁
          have h5 : dist p q₂ + dist q₂ (ψ a) = dist p (ψ a) := hq₂
          refine le_antisymm ?_ (dist_triangle _ _ _)
          linarith [dist_triangle q₁ q₂ (ψ a)]
        obtain ⟨hfin, hcardF⟩ := hfel R hRR₃ Δ hΔ1 hΔ' q₁ q₂ hq12
        rw [hexp] at hcardF
        refine ⟨hfin.toFinset, by rwa [← Set.ncard_eq_toFinset_card _ hfin], fun i hi => ?_⟩
        rw [Set.Finite.mem_toFinset]
        obtain ⟨v, ⟨hvB, -, hv⟩, hav⟩ := hi
        have hpv : m * R ≤ dist p (ψ v) := hvB.2.1
        have hclose : ∀ q ∈ seg p (ψ a), m * R - 0.045 * Δ ≤ dist p q → dist p q ≤ dist p (ψ v) →
            Metric.infDist q (P i) ≤ 6 * R + 9 * D₁ := by
          intro q hq hq1 hq2
          obtain ⟨q', hq', hpq'⟩ := exists_radial hX dist_nonneg hq2
          have h4 := radial_le hX hq rfl hq' hpq'
          have h5 := hv q' hq' (hq1.trans hpq'.ge)
          have h6 : Metric.infDist q (P i) ≤ Metric.infDist q' (P i) + dist q q' := Metric.infDist_le_infDist_add_dist
          linarith [hψ1 a v]
        have hΔ0 : 0 ≤ Δ := by linarith
        exact ⟨hclose q₁ hq₁' hpq₁.ge (by rw [hpq₁]; norm_num; linarith),
          hclose q₂ hq₂ (by rw [hpq₂]; norm_num; linarith) (by rw [hpq₂]; norm_num; linarith)⟩
      · refine ⟨∅, by simpa using (Real.exp_pos _).le, fun i hi => absurd ?_ ha⟩
        obtain ⟨v, ⟨hvB, -, -⟩, hav⟩ := hi
        have hpv : m * R ≤ dist p (ψ v) := hvB.2.1
        norm_num
        linarith [dist_triangle_right p (ψ v) (ψ a), dist_comm (ψ v) (ψ a), hψ1 a v, dist_triangle p (ψ a) (ψ v)]
    choose F hF hFmem using hfew
    obtain ⟨i, -, hpos, hlight⟩ := exists_light_of_multiplicity Finset.univ π (fun v _ => hπ0 v) hπ1.le
      (Finset.univ.biUnion F) (ψ ⁻¹' B) S (fun i => near (2 * R) (S i)) (Real.exp_pos _) hheavy
      (fun v _ hv => by
        obtain ⟨i, hi1, hi2⟩ := hprox R hRR₄ Δ hΔ1 _ (Set.finite_range ψ) p m hm (ψ v) hv
        have hvS : v ∈ S i := ⟨hv, hi1, hi2⟩
        exact ⟨i, Finset.mem_biUnion.2 ⟨v, Finset.mem_univ v, hFmem v i (subset_near (by linarith) _ hvS)⟩, hvS⟩)
      (K := Real.exp (C₃ * e))
      (fun v _ t _ ht => (Nat.cast_le.2 (Finset.card_le_card fun j hj => hFmem v j (ht j hj))).trans (hF v))
    rw [← Real.exp_sub, show C₃ * e - -(C₂ * e) = (C₂ + C₃) * e by ring] at hlight
    have hnorm := hπ (S i) _ hpos hlight
    obtain ⟨S', -, hne', hd', hn⟩ := (hPb i).of_near hc0.le (by linarith) (by linarith) (by linarith) (by linarith)
      (f := (Subtype.val : P i → X)) isometry_subtype_coe hRr hR16 (by linarith) hΔ hΔ' hcard hψ hT hprop
      (S := near (3 * R) (S i)) ((nonempty_of_mass_pos hpos).mono (subset_near (by linarith) _)) (fun a _ b _ => hle a b)
      (by
        rintro v ⟨z, ⟨-, hz, -⟩, hvz⟩
        obtain ⟨q, hq, hqd⟩ := (hclosed i).exists_infDist_eq_dist (hne i) (ψ z)
        refine ⟨⟨q, hq⟩, ?_⟩
        rw [hqd] at hz
        change dist (ψ v) q ≤ _
        linarith [dist_triangle (ψ v) (ψ z) q, hψ1 v z])
    refine ⟨S', hne', hd', le_trans ?_ hn⟩
    rw [hexp, show -((30 * c + C₂ + C₃) * e) = -(30 * c * e) + -((C₂ + C₃) * e) by ring, Real.exp_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    exact hnorm.trans (mul_le_mul_of_nonneg_right (hsqrt _ (by linarith)) (norm_nonneg _))

end BaumConnesCAT0
