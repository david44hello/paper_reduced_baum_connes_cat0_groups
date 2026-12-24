-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Cones
public import BaumConnesCAT0.Comparison
public import BaumConnesCAT0.ScalePigeonhole
public import BaumConnesCAT0.Scale

/-!
# A fan of segments at one scale, from a bad point
-/

@[expose] public section

open Filter Topology

namespace BaumConnesCAT0

namespace FanAux

/-- On a segment there is a point at every distance up to its length. -/
theorem exists_point {X : Type*} [MetricSpace X] (hX : IsCAT0 X) {p y : X} {u : ℝ} (hu : 0 ≤ u) (huy : u ≤ dist p y) :
    ∃ q ∈ seg p y, dist p q = u := by
  obtain ⟨q, hq⟩ := exists_fraction hX p y (div_nonneg hu dist_nonneg) (div_le_one_of_le₀ huy dist_nonneg)
  refine ⟨q, ComparisonAux.mem_seg_of_isFraction hq, ?_⟩
  rw [hq.1]
  rcases (dist_nonneg (x := p) (y := y)).eq_or_lt with h0 | h0
  · rw [← h0] at huy ⊢
    linarith
  · exact div_mul_cancel₀ _ h0.ne'

/-- The point of a segment at a given distance from its start is unique. -/
theorem point_unique {X : Type*} [MetricSpace X] (hX : IsCAT0 X) {p y q q' : X} {u : ℝ} (hq : q ∈ seg p y)
    (hqu : dist p q = u) (hq' : q' ∈ seg p y) (hqu' : dist p q' = u) : q = q' := by
  have h := radial_le hX hq hqu hq' hqu'
  rw [dist_self] at h
  exact dist_le_zero.1 h

/-- The pigeonhole for the radial projections of a finite set. -/
theorem core {X : Type*} [MetricSpace X] (hX : IsCAT0 X) {p x : X} {Y : Set X} (hY : Y.Finite) (hx : x ∈ Y)
    {u r : ℝ} (hu : 0 ≤ u) (hr : 0 < r) (hfar : ∀ y ∈ Y, u ≤ dist p y) (hball : ∀ y ∈ Y, dist x y ≤ r) (J M : ℕ)
    (hF : ¬ ∃ F : Finset X, F.card ≤ M ^ J ∧ ∀ y ∈ Y, ∀ q ∈ seg p y, dist p q = u → ∃ z ∈ F, dist q z ≤ r / 2 ^ J) :
    ∃ k < J, ∃ w ∈ Y, ∃ y : ℕ → X, (∀ i, y i ∈ Y) ∧
      (∀ i, ∀ q ∈ seg p w, ∀ q' ∈ seg p (y i), dist p q = u → dist p q' = u → dist q q' ≤ r / 2 ^ k) ∧
      ∀ i j, i < j → j ≤ M → ∀ q ∈ seg p (y i), ∀ q' ∈ seg p (y j), dist p q = u → dist p q' = u →
        r / 2 ^ (k + 1) < dist q q' := by
  classical
  have hex : ∀ y : X, ∃ q, y ∈ Y → q ∈ seg p y ∧ dist p q = u := fun y => by
    by_cases hy : y ∈ Y
    · obtain ⟨q, hq, hqu⟩ := exists_point hX hu (hfar y hy)
      exact ⟨q, fun _ => ⟨hq, hqu⟩⟩
    · exact ⟨p, fun h => absurd h hy⟩
  choose σ hσ using hex
  have huniq : ∀ y ∈ Y, ∀ q ∈ seg p y, dist p q = u → q = σ y := fun y hy q hq hqu =>
    point_unique hX hq hqu (hσ y hy).1 (hσ y hy).2
  let E : Finset X := hY.toFinset.image σ
  have hE : ∀ z, z ∈ E ↔ ∃ y ∈ Y, σ y = z := fun z => by simp [E]
  obtain ⟨k, hk, z, hz, G, hGE, hGcard, hGball, hGsep⟩ := exists_scale E ((hE _).2 ⟨x, hx, rfl⟩) hr
    (fun z hz => by
      obtain ⟨y, hy, rfl⟩ := (hE z).1 hz
      exact (radial_le hX (hσ x hx).1 (hσ x hx).2 (hσ y hy).1 (hσ y hy).2).trans (hball y hy)) J M
    (fun ⟨F, _, hFcard, hFnet⟩ => hF ⟨F, hFcard, fun y hy q hq hqu => by
      rw [huniq y hy q hq hqu]
      exact hFnet _ ((hE _).2 ⟨y, hy, rfl⟩)⟩)
  obtain ⟨w, hw, rfl⟩ := (hE z).1 hz
  let e := G.equivFinOfCardEq hGcard
  have hlift : ∀ i : ℕ, ∃ y ∈ Y, dist (σ w) (σ y) ≤ r / 2 ^ k ∧
      ∀ hi : i < M + 1, σ y = (e.symm ⟨i, hi⟩ : X) := fun i => by
    by_cases hi : i < M + 1
    · obtain ⟨y, hy, hyi⟩ := (hE _).1 (hGE (e.symm ⟨i, hi⟩).2)
      refine ⟨y, hy, ?_, fun _ => hyi⟩
      rw [hyi]
      exact hGball _ (e.symm ⟨i, hi⟩).2
    · refine ⟨w, hw, ?_, fun h => absurd h hi⟩
      rw [dist_self]
      positivity
  choose y hyY hyball hye using hlift
  refine ⟨k, hk, w, hw, y, hyY, fun i q hq q' hq' hqu hqu' => ?_, fun i j hij hj q hq q' hq' hqu hqu' => ?_⟩
  · rw [huniq w hw q hq hqu, huniq _ (hyY i) q' hq' hqu']
    exact hyball i
  · have hj' : j < M + 1 := Nat.lt_succ_of_le hj
    have hi' : i < M + 1 := hij.trans hj'
    rw [huniq _ (hyY i) q hq hqu, huniq _ (hyY j) q' hq' hqu', hye i hi', hye j hj']
    refine hGsep _ (e.symm ⟨i, hi'⟩).2 _ (e.symm ⟨j, hj'⟩).2 fun h => ?_
    have h2 := congrArg Fin.val (e.symm.injective (Subtype.ext h))
    exact hij.ne h2

/-- `R / (log R)⁴` tends to infinity. -/
theorem tendsto_div_log_four : Tendsto (fun R : ℝ => R / Real.log R ^ 4) atTop atTop := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero
  simp only [one_mul, add_zero] at h
  have h2 : Tendsto (fun R : ℝ => Real.log R ^ 4 / R) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨h, ?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
    have := Real.log_pos hR
    exact Set.mem_Ioi.2 (by positivity)
  refine (h2.inv_tendsto_nhdsGT_zero).congr fun R => ?_
  simp

/-- The number of halvings from `4 R` down to `R / (log R)²`. -/
noncomputable def steps (R : ℝ) : ℕ := Nat.clog 2 ⌈4 * Real.log R ^ 2 + 4⌉₊

theorem le_two_pow_steps (R : ℝ) : 4 * Real.log R ^ 2 + 4 ≤ 2 ^ steps R := by
  refine (Nat.le_ceil _).trans ?_
  exact_mod_cast Nat.le_pow_clog (b := 2) one_lt_two _

theorem two_pow_le {R : ℝ} {k : ℕ} (hk : k < steps R) : (2 : ℝ) ^ k ≤ 4 * Real.log R ^ 2 + 5 := by
  have h1 : 2 ^ k < ⌈4 * Real.log R ^ 2 + 4⌉₊ := (Nat.lt_clog_iff_pow_lt one_lt_two).1 hk
  have h2 : (2 : ℝ) ^ k < (⌈4 * Real.log R ^ 2 + 4⌉₊ : ℝ) := by exact_mod_cast h1
  have h3 := Nat.ceil_lt_add_one (a := 4 * Real.log R ^ 2 + 4) (by positivity)
  linarith

theorem steps_pos (R : ℝ) : 0 < steps R := by
  rcases Nat.eq_zero_or_pos (steps R) with h | h
  · have h1 := le_two_pow_steps R
    rw [h, pow_zero] at h1
    linarith [sq_nonneg (Real.log R)]
  · exact h

theorem steps_le (R : ℝ) : (steps R : ℝ) ≤ 4 * Real.log R ^ 2 + 6 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (steps_pos R).ne'
  have h1 := two_pow_le (R := R) (k := k) (by omega)
  have h2 : (k : ℝ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
  rw [hk]
  push_cast
  linarith

/-- The numbers: `M ^ J ≤ exp (R / (log R)²)`, `4 R / 2 ^ J ≤ R / (log R)²`, and `M` and `S ≤ 4 R / 2 ^ k`, `k < J`, tend
to infinity. -/
theorem numbers : ∃ (J M : ℝ → ℕ) (S : ℝ → ℝ), Tendsto M atTop atTop ∧ Tendsto S atTop atTop ∧
    ∀ᶠ R in atTop, 0 < S R ∧ 4 * R / 2 ^ J R ≤ R / Real.log R ^ 2 ∧
      (M R : ℝ) ^ J R ≤ Real.exp (R / Real.log R ^ 2) ∧ ∀ k < J R, S R ≤ 4 * R / 2 ^ k := by
  have hlog : ∀ᶠ R : ℝ in atTop, 2 ≤ Real.log R := Real.tendsto_log_atTop.eventually_ge_atTop 2
  refine ⟨steps, fun R => ⌊Real.exp (R / (Real.log R ^ 2 * steps R))⌋₊, fun R => 4 * R / (4 * Real.log R ^ 2 + 5),
    ?_, ?_, ?_⟩
  · refine tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp ?_)
    refine tendsto_atTop_mono' _ ?_ (tendsto_div_log_four.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 8))
    filter_upwards [hlog, eventually_gt_atTop (0 : ℝ)] with R hL hR
    have h1 : 4 ≤ Real.log R ^ 2 := by nlinarith
    have h2 : (0 : ℝ) < steps R := by exact_mod_cast steps_pos R
    have h3 : Real.log R ^ 2 * steps R ≤ 8 * Real.log R ^ 4 := by
      calc _ ≤ Real.log R ^ 2 * (8 * Real.log R ^ 2) := by
            refine mul_le_mul_of_nonneg_left ((steps_le R).trans ?_) (sq_nonneg _)
            linarith
        _ = _ := by ring
    calc 1 / 8 * (R / Real.log R ^ 4) = R / (8 * Real.log R ^ 4) := by
          rw [one_div_mul_eq_div, div_div, mul_comm]
      _ ≤ _ := div_le_div_of_nonneg_left hR.le (by positivity) h3
  · refine tendsto_atTop_mono' _ ?_ (tendsto_lossExp.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hlog, eventually_gt_atTop (0 : ℝ)] with R hL hR
    have h1 : 4 ≤ Real.log R ^ 2 := by nlinarith
    calc 1 / 2 * (R / Real.log R ^ 2) = 4 * R / (8 * Real.log R ^ 2) := by
          field_simp
          norm_num
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  · filter_upwards [hlog, eventually_gt_atTop (0 : ℝ)] with R hL hR
    have h1 : 4 ≤ Real.log R ^ 2 := by nlinarith
    have h2 : (0 : ℝ) < steps R := by exact_mod_cast steps_pos R
    refine ⟨by positivity, ?_, ?_, fun k hk => ?_⟩
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [le_two_pow_steps R]
    · calc _ ≤ Real.exp (R / (Real.log R ^ 2 * steps R)) ^ steps R :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.exp_pos _).le) _
        _ = _ := by
            rw [← Real.exp_nat_mul]
            congr 1
            field_simp
    · exact div_le_div_of_nonneg_left (by positivity) (by positivity) (two_pow_le hk)

end FanAux

/-- For a bad point `x` there is a scale `s ≤ 4 R`, which tends to infinity with `R`, and there are segments from `p` to
points in the ball of radius `4 R` around `x` such that at the radius `m R - 0.08 Δ` all of them are within `s` of the
first one, and many of them are `s / 2` apart. -/
theorem exists_fan {X : Type*} [MetricSpace X] (hX : IsCAT0 X) :
    ∃ (N : ℝ → ℕ) (S : ℝ → ℝ) (R₁ : ℝ), Tendsto N atTop atTop ∧ Tendsto S atTop atTop ∧
      ∀ R, R₁ ≤ R → 1 ≤ N R ∧ 0 < S R ∧ ∀ Δ : ℝ, scaleD R * R ≤ Δ → ∀ Y : Set X, Y.Finite → ∀ (p : X) (m : ℕ),
        Δ / 10 ≤ m * R → ∀ x ∈ badSet R Δ Y p m, ∃ (s : ℝ) (w : X) (y : ℕ → X), S R ≤ s ∧ s ≤ 4 * R ∧
          dist x w ≤ 4 * R ∧ (∀ k, dist x (y k) ≤ 4 * R) ∧
          (∀ k, ∀ q ∈ seg p w, ∀ q' ∈ seg p (y k), dist p q = m * R - 0.08 * Δ → dist p q' = m * R - 0.08 * Δ →
            dist q q' ≤ s) ∧
          ∀ k l, k < l → l ≤ N R → ∀ q ∈ seg p (y k), ∀ q' ∈ seg p (y l), dist p q = m * R - 0.08 * Δ →
            dist p q' = m * R - 0.08 * Δ → s / 2 ≤ dist q q' := by
  obtain ⟨J, M, S, hM, hS, hev⟩ := FanAux.numbers
  obtain ⟨R₁, hR₁⟩ := (hev.and ((hM.eventually_ge_atTop 1).and
    ((tendsto_scaleD.eventually_ge_atTop 50).and (eventually_gt_atTop (0 : ℝ))))).exists_forall_of_atTop
  refine ⟨M, S, R₁, hM, hS, fun R hR => ?_⟩
  obtain ⟨⟨hSpos, hrad, hcard, hSle⟩, hM1, hD, hR0⟩ := hR₁ R hR
  refine ⟨hM1, hSpos, fun Δ hΔ Y hY p m hm x hx => ?_⟩
  obtain ⟨hxY, hxm, -, hbad⟩ := hx
  have hΔR : 50 * R ≤ Δ := (mul_le_mul_of_nonneg_right hD hR0.le).trans hΔ
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = m * R - 0.08 * Δ := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by
    rw [hu]
    norm_num
    linarith
  have hu4 : u ≤ m * R - 4 * R := by
    rw [hu]
    norm_num
    linarith
  simp only [← hu] at hbad ⊢
  obtain ⟨k, hk, w, hw, y, hy, hnear, hsep⟩ := FanAux.core hX (p := p) (x := x) (Y := {y | y ∈ Y ∧ dist x y ≤ 4 * R})
    (u := u) (r := 4 * R) (hY.subset fun _ h => h.1) ⟨hxY, by rw [dist_self]; positivity⟩ hu0 (by positivity)
    (fun y hy => by
      have h1 := dist_triangle p y x
      rw [dist_comm y x] at h1
      linarith [hy.2]) (fun y hy => hy.2) (J R) (M R) (fun ⟨F, hFc, hF⟩ => by
      refine hbad ⟨F, le_trans ?_ hcard, fun y hy hxy q hq hqu => ?_⟩
      · exact_mod_cast hFc
      · obtain ⟨z, hz, hqz⟩ := hF y ⟨hy, hxy⟩ q hq hqu
        exact ⟨z, hz, hqz.trans hrad⟩)
  refine ⟨4 * R / 2 ^ k, w, y, hSle k hk, div_le_self (by positivity) (one_le_pow₀ one_le_two), hw.2,
    fun i => (hy i).2, hnear, fun i j hij hj q hq q' hq' hqu hqu' => ?_⟩
  have h := hsep i j hij hj q hq q' hq' hqu hqu'
  rw [pow_succ, ← div_div] at h
  exact h.le

end BaumConnesCAT0
