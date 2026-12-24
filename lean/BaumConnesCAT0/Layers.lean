-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Cones
public import BaumConnesCAT0.Comparison
public import BaumConnesCAT0.Halving
public import BaumConnesCAT0.Scale

/-!
# Radial layers (Proposition 3.1)
-/

@[expose] public section

namespace BaumConnesCAT0

/-! ### Weights of unions -/

namespace LayersAux

/-- A set weighs at most as much as the sets of a cover together. -/
theorem mass_le_sum {α J : Type*} {s : Finset α} {w : α → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (I : Finset J) {A : Set α}
    {Z : J → Set α} (hcov : ∀ i ∈ s, i ∈ A → ∃ j ∈ I, i ∈ Z j) : mass s w A ≤ ∑ j ∈ I, mass s w (Z j) := by
  classical
  simp only [mass]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i hi => ?_
  have h0 : ∀ j ∈ I, 0 ≤ (Z j).indicator w i := fun j _ => Set.indicator_apply_nonneg fun _ => hw i hi
  by_cases hiA : i ∈ A
  · obtain ⟨j, hj, hij⟩ := hcov i hi hiA
    rw [Set.indicator_of_mem hiA]
    calc w i = (Z j).indicator w i := (Set.indicator_of_mem hij w).symm
      _ ≤ _ := Finset.single_le_sum (f := fun j => (Z j).indicator w i) h0 hj
  · rw [Set.indicator_of_notMem hiA]
    exact Finset.sum_nonneg h0

theorem mass_union_le {α : Type*} {s : Finset α} {w : α → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (A B : Set α) :
    mass s w (A ∪ B) ≤ mass s w A + mass s w B := by
  simp only [mass]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have h := hw i hi
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp [hA, hB, h]

/-- If every point lies in at most `K` of the sets `N j`, then these sets weigh at most `K` together. -/
theorem sum_mass_le {α J : Type*} {s : Finset α} {w : α → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i ≤ 1)
    (I : Finset J) (N : J → Set α) {K : ℝ} (hK : 0 ≤ K)
    (hmul : ∀ i ∈ s, ∀ t ⊆ I, (∀ j ∈ t, i ∈ N j) → (t.card : ℝ) ≤ K) : ∑ j ∈ I, mass s w (N j) ≤ K := by
  classical
  simp only [mass]
  rw [Finset.sum_comm]
  calc ∑ i ∈ s, ∑ j ∈ I, (N j).indicator w i ≤ ∑ i ∈ s, K * w i := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h1 : ∑ j ∈ I, (N j).indicator w i = ((I.filter fun j => i ∈ N j).card : ℝ) * w i := by
          rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
          exact Finset.sum_congr rfl fun j _ => by by_cases h : i ∈ N j <;> simp [h]
        rw [h1]
        exact mul_le_mul_of_nonneg_right
          (hmul i hi _ (Finset.filter_subset _ _) fun j hj => (Finset.mem_filter.1 hj).2) (hw i hi)
    _ = K * ∑ i ∈ s, w i := by rw [Finset.mul_sum]
    _ ≤ K := mul_le_of_le_one_right hK hw1

end LayersAux

open LayersAux

/-- **A light set from a cover of bounded multiplicity.** Sets `Z j` cover a set `A` of weight at least `a`, and every
point lies in at most `K` of the sets `N j`. Then some `Z j` has positive weight and `N j` weighs at most `K / a` times
as much. -/
theorem exists_light_of_multiplicity {α J : Type*} (s : Finset α) (w : α → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i ≤ 1) (I : Finset J) (A : Set α) (Z N : J → Set α) {a K : ℝ} (ha : 0 < a) (hA : a ≤ mass s w A)
    (hcov : ∀ i ∈ s, i ∈ A → ∃ j ∈ I, i ∈ Z j)
    (hmul : ∀ i ∈ s, ∀ t ⊆ I, (∀ j ∈ t, i ∈ N j) → (t.card : ℝ) ≤ K) :
    ∃ j ∈ I, 0 < mass s w (Z j) ∧ mass s w (N j) ≤ K / a * mass s w (Z j) := by
  classical
  have hs : ∃ i, i ∈ s := by
    by_contra hcon
    push Not at hcon
    have h0 : mass s w A = 0 := Finset.sum_eq_zero fun i hi => absurd hi (hcon i)
    linarith
  obtain ⟨i₀, hi₀⟩ := hs
  have hK : 0 ≤ K := by simpa using hmul i₀ hi₀ ∅ (Finset.empty_subset _) (by simp)
  have hZ : a ≤ ∑ j ∈ I, mass s w (Z j) := hA.trans (mass_le_sum hw I hcov)
  have hN := sum_mass_le hw hw1 I N hK hmul
  by_contra hcon
  push Not at hcon
  have hlt : ∑ j ∈ I, K / a * mass s w (Z j) < ∑ j ∈ I, mass s w (N j) := by
    refine Finset.sum_lt_sum (fun j hj => ?_) ?_
    · rcases (mass_nonneg hw (Z j)).eq_or_lt with h | h
      · rw [← h, mul_zero]
        exact mass_nonneg hw _
      · exact (hcon j hj h).le
    · obtain ⟨j, hj, h⟩ := Finset.exists_lt_of_sum_lt (s := I) (f := fun _ => (0 : ℝ)) (g := fun j => mass s w (Z j))
        (by simpa using ha.trans_le hZ)
      exact ⟨j, hj, hcon j hj h⟩
  rw [← Finset.mul_sum] at hlt
  have h1 : K / a * a ≤ K / a * ∑ j ∈ I, mass s w (Z j) := mul_le_mul_of_nonneg_left hZ (by positivity)
  rw [div_mul_cancel₀ _ ha.ne'] at h1
  linarith

/-! ### The layers -/

namespace LayersAux

/-- A maximal separated subset of a finite set. -/
theorem exists_separated {X : Type*} [MetricSpace X] {e : ℝ} (he : 0 ≤ e) (P : Finset X) :
    ∃ S ⊆ P, (∀ y ∈ S, ∀ z ∈ S, y ≠ z → e ≤ dist y z) ∧ ∀ x ∈ P, ∃ z ∈ S, dist x z ≤ e := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨∅, subset_rfl, by simp, by simp⟩
  | insert a P _ ih =>
    obtain ⟨S, hSP, hsep, hcov⟩ := ih
    by_cases h : ∃ z ∈ S, dist a z ≤ e
    · refine ⟨S, hSP.trans (Finset.subset_insert _ _), hsep, fun x hx => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact h
      · exact hcov x hx
    · push Not at h
      refine ⟨insert a S, Finset.insert_subset_insert _ hSP, fun y hy z hz hyz => ?_, fun x hx => ?_⟩
      · rcases Finset.mem_insert.1 hy with hya | hyS <;> rcases Finset.mem_insert.1 hz with hza | hzS
        · exact absurd (hya.trans hza.symm) hyz
        · rw [hya]; exact (h z hzS).le
        · rw [hza, dist_comm]; exact (h y hyS).le
        · exact hsep y hyS z hzS hyz
      · rcases Finset.mem_insert.1 hx with rfl | hx
        · exact ⟨x, Finset.mem_insert_self _ _, by simpa using he⟩
        · obtain ⟨z, hz, hd⟩ := hcov x hx
          exact ⟨z, Finset.mem_insert_of_mem hz, hd⟩

/-- Polynomials are finally at most `exp (R / (log R)²)`. -/
theorem exists_rpow_le_exp (A β : ℝ) (hA1 : 1 ≤ A) (hβ : 0 ≤ β) :
    ∃ R₀ : ℝ, 16 ≤ R₀ ∧ ∀ R, R₀ ≤ R → A * R ^ β ≤ Real.exp (R / Real.log R ^ 2) := by
  have hlim := Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero
  have hq : 0 < (Real.log A + β + 1)⁻¹ := by
    have := Real.log_nonneg hA1
    positivity
  obtain ⟨R₁, h₁⟩ := (hlim.eventually (gt_mem_nhds hq)).exists_forall_of_atTop
  refine ⟨max 16 R₁, le_max_left _ _, fun R hR => ?_⟩
  have hR16 : 16 ≤ R := (le_max_left _ _).trans hR
  have hR0 : 0 < R := by linarith
  have hlog : 1 ≤ Real.log R := by
    rw [Real.le_log_iff_exp_le hR0]; linarith [Real.exp_one_lt_d9]
  have h2 : Real.log A + β * Real.log R ≤ R / Real.log R ^ 2 := by
    have h3 := h₁ R ((le_max_right _ _).trans hR)
    rw [one_mul, add_zero, div_lt_iff₀ hR0, ← div_eq_inv_mul, lt_div_iff₀ (inv_pos.1 hq)] at h3
    rw [le_div_iff₀ (by positivity)]
    have h4 : Real.log A ≤ Real.log A * Real.log R := le_mul_of_one_le_right (Real.log_nonneg hA1) hlog
    calc (Real.log A + β * Real.log R) * Real.log R ^ 2
        ≤ (Real.log A * Real.log R + β * Real.log R) * Real.log R ^ 2 := by gcongr
      _ = Real.log R ^ 3 * (Real.log A + β) := by ring
      _ ≤ Real.log R ^ 3 * (Real.log A + β + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ R := h3.le
  calc A * R ^ β = Real.exp (Real.log A + β * Real.log R) := by
        rw [Real.exp_add, Real.exp_log (by linarith), Real.rpow_def_of_pos hR0, mul_comm β]
    _ ≤ _ := Real.exp_le_exp.2 h2

/-- A segment in a `CAT(0)` space has a point at every distance from its first end point. -/
theorem exists_mem_seg {X : Type*} [MetricSpace X] (hX : IsCAT0 X) (x y : X) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ dist x y) :
    ∃ q ∈ seg x y, dist x q = u := by
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h | h
  · refine ⟨x, ?_, ?_⟩
    · change dist x x + dist x y = dist x y
      rw [dist_self, zero_add]
    · rw [dist_self]; linarith
  · obtain ⟨q, hq⟩ := exists_fraction hX x y (div_nonneg h0 h.le) ((div_le_one h).2 h1)
    exact ⟨q, ComparisonAux.mem_seg_of_isFraction hq, by rw [hq.1, div_mul_cancel₀ _ h.ne']⟩

/-- **A good layer has a light part.** Here `G` is a set of points in the band of radii `[L, L + R)`, and the projections to
the sphere of radius `L - 0.08 Δ` of the points near one point of `G` are covered by `exp e` balls of radius `e`. -/
theorem exists_light_of_good {X : Type*} [MetricSpace X] (hX : IsCAT0 X) {C : ℝ} (hC : 0 < C)
    (hpack : ∀ (x : X) (r : ℝ), 0 ≤ r → ∀ F : Finset X, (∀ y ∈ F, dist x y ≤ r) →
      (∀ y ∈ F, ∀ z ∈ F, y ≠ z → 1 ≤ dist y z) → (F.card : ℝ) ≤ Real.exp (C * (r + 1)))
    {R e Δ L : ℝ} (he1 : 1 ≤ e) (heR : e ≤ R) (hΔ : 400 * R ≤ Δ) (hL : Δ / 10 ≤ L)
    {W : Type*} [Fintype W] [PseudoMetricSpace W] {ψ : W → X} (hψ : LipschitzWith 1 ψ) (p : X)
    {π : W → ℝ} (hπ0 : ∀ v, 0 ≤ π v) (hπ1 : ∑ v, π v = 1) {G : Set W} (hG1 : ∀ v ∈ G, L ≤ dist p (ψ v))
    (hG2 : ∀ v ∈ G, dist p (ψ v) ≤ L + R)
    (hG3 : ∀ v ∈ G, ∃ F : Finset X, (F.card : ℝ) ≤ Real.exp e ∧ ∀ y ∈ Set.range ψ, dist (ψ v) y ≤ 4 * R →
      ∀ q ∈ seg p y, dist p q = L - 0.08 * Δ → ∃ z ∈ F, dist q z ≤ e)
    {a : ℝ} (ha : 0 < a) (hGa : a ≤ mass Finset.univ π G) :
    ∃ Z : Set W, 0 < mass Finset.univ π Z ∧ (∀ v ∈ Z, ∀ v' ∈ Z, dist (ψ v) (ψ v') ≤ Δ / 4) ∧
      mass Finset.univ π (near (2 * R) Z) ≤ Real.exp ((3 * C + 1) * e) / a * mass Finset.univ π Z := by
  classical
  have hu0 : 0 ≤ L - 0.08 * Δ := by norm_num; linarith
  have hσ : ∀ v, ∃ q, v ∈ G → q ∈ seg p (ψ v) ∧ dist p q = L - 0.08 * Δ := fun v => by
    by_cases hv : v ∈ G
    · obtain ⟨q, hq, hd⟩ := exists_mem_seg hX p (ψ v) hu0 (by have := hG1 v hv; norm_num; linarith)
      exact ⟨q, fun _ => ⟨hq, hd⟩⟩
    · exact ⟨p, fun h => absurd h hv⟩
  choose σ hσ using hσ
  obtain ⟨S, -, hsep, hcov⟩ := exists_separated (by linarith : (0 : ℝ) ≤ e)
    ((Finset.univ.filter fun v => v ∈ G).image σ)
  have hdσ : ∀ v ∈ G, dist (ψ v) (σ v) ≤ R + 0.08 * Δ := fun v hv => by
    obtain ⟨h1, h2⟩ := hσ v hv
    change dist p (σ v) + dist (σ v) (ψ v) = dist p (ψ v) at h1
    rw [dist_comm]
    linarith [hG2 v hv]
  obtain ⟨z, -, hpos, hle⟩ := exists_light_of_multiplicity Finset.univ π (fun v _ => hπ0 v) hπ1.le S G
    (fun z => {v | v ∈ G ∧ dist (σ v) z ≤ e}) (fun z => near (2 * R) {v | v ∈ G ∧ dist (σ v) z ≤ e})
    (K := Real.exp ((3 * C + 1) * e)) ha hGa
    (fun v _ hv => by
      obtain ⟨z, hz, hd⟩ := hcov (σ v) (Finset.mem_image_of_mem _ (by simpa using hv))
      exact ⟨z, hz, hv, hd⟩)
    (fun b _ t ht hbt => by
      rcases t.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
      · simpa using (Real.exp_pos _).le
      obtain ⟨v₀, ⟨hv₀, -⟩, hbv₀⟩ := hbt z₀ hz₀
      obtain ⟨F, hF, hFc⟩ := hG3 v₀ hv₀
      have hsub : t ⊆ F.biUnion fun f => t.filter fun z => dist f z ≤ 2 * e := fun z hz => by
        obtain ⟨v, ⟨hv, hvz⟩, hbv⟩ := hbt z hz
        have h1 : dist (ψ v₀) (ψ v) ≤ dist v₀ v := by simpa using hψ.dist_le_mul v₀ v
        obtain ⟨f, hf, hfd⟩ := hFc (ψ v) ⟨v, rfl⟩ (by linarith [dist_triangle_left v₀ v b]) (σ v) (hσ v hv).1 (hσ v hv).2
        refine Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_filter.2 ⟨hz, ?_⟩⟩
        linarith [dist_triangle_left f z (σ v)]
      have hball : ∀ f ∈ F, ((t.filter fun z => dist f z ≤ 2 * e).card : ℝ) ≤ Real.exp (C * (2 * e + 1)) := fun f _ =>
        hpack f (2 * e) (by linarith) _ (fun y hy => (Finset.mem_filter.1 hy).2) fun y hy y' hy' hne =>
          he1.trans (hsep y (ht (Finset.mem_filter.1 hy).1) y' (ht (Finset.mem_filter.1 hy').1) hne)
      calc (t.card : ℝ) ≤ ((F.biUnion fun f => t.filter fun z => dist f z ≤ 2 * e).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ ≤ ∑ f ∈ F, ((t.filter fun z => dist f z ≤ 2 * e).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _f ∈ F, Real.exp (C * (2 * e + 1)) := Finset.sum_le_sum hball
        _ = F.card * Real.exp (C * (2 * e + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ Real.exp e * Real.exp (C * (2 * e + 1)) := mul_le_mul_of_nonneg_right hF (Real.exp_pos _).le
        _ ≤ Real.exp ((3 * C + 1) * e) := by
            rw [← Real.exp_add, Real.exp_le_exp]
            nlinarith)
  refine ⟨_, hpos, ?_, hle⟩
  rintro v ⟨hv, hvz⟩ v' ⟨hv', hvz'⟩
  have h1 := hdσ v hv
  have h2 := hdσ v' hv'
  have h3 := dist_triangle4 (ψ v) (σ v) (σ v') (ψ v')
  have h4 := dist_triangle_right (σ v) (σ v') z
  rw [dist_comm (ψ v')] at h2
  norm_num at h1 h2
  linarith

end LayersAux

/-- **Proposition 3.1 (1), for one layer.** Either some part of small diameter has a light neighbourhood, or one of the bad
sets is heavy. -/
theorem exists_layer {X : Type*} [MetricSpace X] (hX : IsCAT0 X) {C : ℝ} (hC : 0 < C)
    (hpack : ∀ (x : X) (r : ℝ), 0 ≤ r → ∀ F : Finset X, (∀ y ∈ F, dist x y ≤ r) →
      (∀ y ∈ F, ∀ z ∈ F, y ≠ z → 1 ≤ dist y z) → (F.card : ℝ) ≤ Real.exp (C * (r + 1)))
    (β C₁ : ℝ) (hβ : 1 ≤ β) (hC₁ : 1 ≤ C₁) :
    ∃ C₂ R₀ : ℝ, 0 < C₂ ∧ 16 ≤ R₀ ∧ ∀ R, R₀ ≤ R → ∀ Δ : ℝ, scaleD R * R ≤ Δ → Δ ≤ C₁ * R ^ β →
      ∀ (W : Type*) [Fintype W] [PseudoMetricSpace W] (ψ : W → X), LipschitzWith 1 ψ → ∀ p : X,
        (∀ v, dist p (ψ v) ≤ Δ) → ∀ π : W → ℝ, (∀ v, 0 ≤ π v) → ∑ v, π v = 1 →
        (∃ Z : Set W, 0 < mass Finset.univ π Z ∧ (∀ a ∈ Z, ∀ b ∈ Z, dist (ψ a) (ψ b) ≤ Δ / 4) ∧
          mass Finset.univ π (near (2 * R) Z) ≤ Real.exp (C₂ * R / Real.log R ^ 2) * mass Finset.univ π Z) ∨
        ∃ m : ℕ, Δ / 10 ≤ m * R ∧
          Real.exp (-(C₂ * R / Real.log R ^ 2)) ≤ mass Finset.univ π (ψ ⁻¹' badSet R Δ (Set.range ψ) p m) := by
  classical
  obtain ⟨r₁, hr₁, hD⟩ := exists_le_scaleD 400
  obtain ⟨r₂, hr₂, hpoly⟩ := exists_rpow_le_exp (2 * C₁ + 3) β (by linarith) (by linarith)
  obtain ⟨r₃, hloss⟩ := (tendsto_lossExp.eventually_ge_atTop 1).exists_forall_of_atTop
  refine ⟨3 * C + 2, max r₁ (max r₂ r₃), by positivity, hr₁.trans (le_max_left _ _), ?_⟩
  intro R hR Δ hΔ hΔ' W _ _ ψ hψ p hdist π hπ0 hπ1
  have hRr₁ : r₁ ≤ R := (le_max_left _ _).trans hR
  have hRr₂ : r₂ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hRr₃ : r₃ ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hR16 : 16 ≤ R := hr₁.trans hRr₁
  have hR0 : 0 < R := by linarith
  have hlog : 1 ≤ Real.log R := by
    rw [Real.le_log_iff_exp_le hR0]; linarith [Real.exp_one_lt_d9]
  have hΔ400 : 400 * R ≤ Δ := (mul_le_mul_of_nonneg_right (hD R hRr₁) hR0.le).trans hΔ
  have he1 : 1 ≤ R / Real.log R ^ 2 := hloss R hRr₃
  have heR : R / Real.log R ^ 2 ≤ R := div_le_self hR0.le (one_le_pow₀ hlog)
  have hE := hpoly R hRr₂
  rw [mul_div_assoc]
  -- the number of layers
  have hcount : 2 * (Δ / R + 1) + 1 ≤ Real.exp (R / Real.log R ^ 2) := by
    refine le_trans ?_ hE
    have h1 : 1 ≤ R ^ β := Real.one_le_rpow (by linarith) (by linarith)
    have h2 : Δ / R ≤ Δ := div_le_self (by linarith) (by linarith)
    linarith
  set e : ℝ := R / Real.log R ^ 2 with he
  have hw : ∀ v ∈ (Finset.univ : Finset W), 0 ≤ π v := fun v _ => hπ0 v
  have hCe : e ≤ (3 * C + 2) * e := by nlinarith
  set small : Set W := {v | dist p (ψ v) < Δ / 10 + R} with hsmall
  set Bad : ℕ → Set W := fun m => ψ ⁻¹' badSet R Δ (Set.range ψ) p m with hBad
  set Good : ℕ → Set W := fun m => {v | m * R ≤ dist p (ψ v) ∧ dist p (ψ v) < (m + 1) * R ∧ v ∉ Bad m} with hGood
  set M : Finset ℕ := (Finset.range (⌊Δ / R⌋₊ + 1)).filter fun m => Δ / 10 ≤ m * R with hM
  by_cases h1 : Real.exp (-e) ≤ mass Finset.univ π small
  · -- the central ball is heavy
    refine Or.inl ⟨small, (Real.exp_pos _).trans_le h1, fun v hv v' hv' => ?_, ?_⟩
    · change dist p (ψ v) < Δ / 10 + R at hv
      change dist p (ψ v') < Δ / 10 + R at hv'
      linarith [dist_triangle_left (ψ v) (ψ v') p]
    · calc mass Finset.univ π (near (2 * R) small) ≤ mass Finset.univ π Set.univ := mass_mono hw (Set.subset_univ _)
        _ = 1 := by simpa [mass] using hπ1
        _ = Real.exp e * Real.exp (-e) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ ≤ Real.exp ((3 * C + 2) * e) * mass Finset.univ π small :=
          mul_le_mul (Real.exp_le_exp.2 hCe) h1 (Real.exp_pos _).le (Real.exp_pos _).le
  by_cases h2 : ∃ m ∈ M, Real.exp (-e) ≤ mass Finset.univ π (Bad m)
  · obtain ⟨m, hm, h⟩ := h2
    exact Or.inr ⟨m, (Finset.mem_filter.1 hm).2, (Real.exp_le_exp.2 (neg_le_neg hCe)).trans h⟩
  by_cases h3 : ∃ m ∈ M, Real.exp (-e) ≤ mass Finset.univ π (Good m)
  · obtain ⟨m, hm, h⟩ := h3
    left
    obtain ⟨Z, hZ, hdZ, hle⟩ := exists_light_of_good hX hC hpack he1 heR hΔ400 (Finset.mem_filter.1 hm).2 hψ p hπ0 hπ1
      (G := Good m) (fun v hv => hv.1) (fun v hv => by linarith [hv.2.1])
      (fun v hv => by
        have h4 := hv.2.2
        by_contra hcon
        exact h4 ⟨⟨v, rfl⟩, hv.1, hv.2.1, hcon⟩) (Real.exp_pos _) h
    refine ⟨Z, hZ, hdZ, hle.trans_eq ?_⟩
    rw [← Real.exp_sub]
    congr 2
    ring
  -- all sets are light
  exfalso
  push Not at h1 h2 h3
  have hcov : mass Finset.univ π smallᶜ ≤ ∑ m ∈ M, mass Finset.univ π (Bad m ∪ Good m) := by
    refine mass_le_sum hw M fun v _ hv => ?_
    have hv1 : Δ / 10 + R ≤ dist p (ψ v) := not_lt.1 hv
    have hm1 : (⌊dist p (ψ v) / R⌋₊ : ℝ) * R ≤ dist p (ψ v) :=
      (le_div_iff₀ hR0).1 (Nat.floor_le (div_nonneg dist_nonneg hR0.le))
    have hm2 : dist p (ψ v) < (⌊dist p (ψ v) / R⌋₊ + 1 : ℝ) * R := (div_lt_iff₀ hR0).1 (Nat.lt_floor_add_one _)
    refine ⟨⌊dist p (ψ v) / R⌋₊, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (hdist v) hR0.le))), by linarith⟩, ?_⟩
    by_cases hb : v ∈ Bad ⌊dist p (ψ v) / R⌋₊
    · exact Or.inl hb
    · exact Or.inr ⟨hm1, hm2, hb⟩
  have hcard : (M.card : ℝ) ≤ Δ / R + 1 := by
    have h4 : M.card ≤ ⌊Δ / R⌋₊ + 1 := (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    have h5 : (⌊Δ / R⌋₊ : ℝ) ≤ Δ / R := Nat.floor_le (div_nonneg (by linarith) hR0.le)
    have h6 : (M.card : ℝ) ≤ ⌊Δ / R⌋₊ + 1 := by exact_mod_cast h4
    linarith
  have hsum : ∑ m ∈ M, mass Finset.univ π (Bad m ∪ Good m) ≤ M.card * (2 * Real.exp (-e)) := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun m hm => ?_
    linarith [mass_union_le hw (Bad m) (Good m), h2 m hm, h3 m hm]
  have hone : 1 ≤ mass Finset.univ π small + mass Finset.univ π smallᶜ := by
    refine le_trans ?_ (mass_union_le hw _ _)
    rw [Set.union_compl_self]
    simp [mass, hπ1]
  have hexp : Real.exp e * Real.exp (-e) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hpos := Real.exp_pos (-e)
  have h7 : (2 * (M.card : ℝ) + 1) * Real.exp (-e) ≤ Real.exp e * Real.exp (-e) :=
    mul_le_mul_of_nonneg_right (by linarith) hpos.le
  linarith

end BaumConnesCAT0
