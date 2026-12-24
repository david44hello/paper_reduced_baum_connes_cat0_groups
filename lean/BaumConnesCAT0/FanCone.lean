-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Cones
public import BaumConnesCAT0.Comparison

/-!
# Parallel lines in a cone, from fans of segments
-/

@[expose] public section

open Filter Topology

namespace BaumConnesCAT0

namespace FanConeAux

/-- Points on the segments from `p` to `y`, given by their distance from `p`. -/
theorem fan_ray {X : Type*} [MetricSpace X] (hX : IsCAT0 X) : ∃ σ : X → X → ℝ → X,
    (∀ p y r r', dist (σ p y r) (σ p y r') ≤ |r - r'|) ∧
    (∀ p y r r', 0 ≤ r → r ≤ dist p y → 0 ≤ r' → r' ≤ dist p y → dist (σ p y r) (σ p y r') = |r - r'|) ∧
    (∀ p y r, 0 ≤ r → r ≤ dist p y → σ p y r ∈ seg p y ∧ dist p (σ p y r) = r) := by
  choose g hg0 hg1 hg using hX.geodesic
  have hproj : ∀ p y : X, ∀ r, 0 ≤ r → r ≤ dist p y → (Set.projIcc 0 (dist p y) dist_nonneg r : ℝ) = r :=
    fun p y r h0 h1 => congrArg Subtype.val (Set.projIcc_of_mem dist_nonneg ⟨h0, h1⟩)
  refine ⟨fun p y r => g p y (Set.projIcc 0 (dist p y) dist_nonneg r), fun p y r r' => ?_,
    fun p y r r' h0 h1 h0' h1' => ?_, fun p y r h0 h1 => ?_⟩
  · rw [hg p y _ (Subtype.prop _) _ (Subtype.prop _)]
    exact Set.abs_projIcc_sub_projIcc dist_nonneg
  · beta_reduce
    rw [hproj p y r h0 h1, hproj p y r' h0' h1']
    exact hg p y _ ⟨h0, h1⟩ _ ⟨h0', h1'⟩
  · beta_reduce
    rw [hproj p y r h0 h1]
    have h2 := hg p y 0 ⟨le_rfl, dist_nonneg⟩ r ⟨h0, h1⟩
    have h3 := hg p y r ⟨h0, h1⟩ (dist p y) ⟨dist_nonneg, le_rfl⟩
    rw [hg0, zero_sub, abs_neg, abs_of_nonneg h0] at h2
    rw [hg1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)] at h3
    refine ⟨?_, h2⟩
    change dist p _ + dist _ y = dist p y
    rw [h2, h3]
    ring

/-- Two segments that are close at one end stay close for a short time. -/
theorem fancone_close {X : Type*} [MetricSpace X] (hX : IsCAT0 X) {a a' b b' q q' : X} {e h s K : ℝ} (hh : 0 < h)
    (he : 0 ≤ e) (heh : e ≤ h) (hab : dist a b = h) (haq : dist a q = e) (hqb : dist q b = h - e)
    (hab' : dist a' b' = h) (haq' : dist a' q' = e) (hqb' : dist q' b' = h - e) (haa : dist a a' ≤ s)
    (hbb : dist b b' ≤ K) (heK : e * K ≤ h * s) : dist q q' ≤ 2 * s := by
  have h0 : 0 ≤ e / h := div_nonneg he hh.le
  have h1 : e / h ≤ 1 := (div_le_one hh).mpr heh
  have hconv := fraction_convex hX h0 h1 (ComparisonAux.isFraction_of_dist hh.ne' hab haq hqb)
    (ComparisonAux.isFraction_of_dist hh.ne' hab' haq' hqb')
  have h2 : (1 - e / h) * dist a a' ≤ s :=
    (mul_le_of_le_one_left dist_nonneg (by linarith)).trans haa
  have h3 : e / h * dist b b' ≤ s := by
    refine (mul_le_mul_of_nonneg_left hbb h0).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hh]
    linarith
  linarith

theorem fancone_dist_le {X : Type*} [MetricSpace X] {D : ConeData X} (y z : Cone D) {a : ℝ}
    (h : ∀ᶠ n in atTop, dist (y.1 n) (z.1 n) ≤ a * D.scale n) : dist y z ≤ a :=
  le_of_tendsto (y.tendsto_dist z) ((h.filter_mono D.nonprincipal).mono fun n hn => (div_le_iff₀ (D.pos n)).2 hn)

theorem fancone_le_dist {X : Type*} [MetricSpace X] {D : ConeData X} (y z : Cone D) {a : ℝ}
    (h : ∀ᶠ n in atTop, a * D.scale n ≤ dist (y.1 n) (z.1 n)) : a ≤ dist y z :=
  ge_of_tendsto (y.tendsto_dist z) ((h.filter_mono D.nonprincipal).mono fun n hn => (le_div_iff₀ (D.pos n)).2 hn)

/-- The numbers of the construction: `T n` is the length of the part of the segments that is used. -/
theorem fancone_numbers {R Δ s u : ℕ → ℝ} (hs0 : ∀ n, 0 < s n) (hsR : ∀ n, s n ≤ 4 * R n)
    (hΔR : Tendsto (fun n => Δ n / R n) atTop atTop) (hΔ : ∀ n, 0 < Δ n) : ∃ T : ℕ → ℝ, (∀ n, 0 < T n) ∧
      (∀ n, T n ≤ 0.035 * Δ n) ∧ (∀ n, T n * (8 * R n) = 0.07 * Δ n * s n) ∧
      ∀ C : ℝ, ∀ᶠ n in atTop, u n ≤ u n + T n / 2 - C * s n ∧ u n + T n / 2 + C * s n ≤ u n + T n := by
  have hR : ∀ n, 0 < R n := fun n => by linarith [hs0 n, hsR n]
  have hT : ∀ n, 0.07 * Δ n * s n / (8 * R n) * (8 * R n) = 0.07 * Δ n * s n := fun n =>
    div_mul_cancel₀ _ (by linarith [hR n])
  refine ⟨fun n => 0.07 * Δ n * s n / (8 * R n), fun n => ?_, fun n => ?_, hT, fun C => ?_⟩
  · have := hR n; have := hs0 n; have := hΔ n
    positivity
  · beta_reduce
    rw [div_le_iff₀ (by linarith [hR n])]
    have h1 := mul_le_mul_of_nonneg_left (hsR n) (hΔ n).le
    norm_num
    linarith
  · filter_upwards [hΔR.eventually_ge_atTop (2 * C * (8 / 0.07))] with n hn
    have h1 : C * s n ≤ 0.07 * Δ n * s n / (8 * R n) / 2 := by
      rw [le_div_iff₀ (hR n)] at hn
      rw [div_div, le_div_iff₀ (by linarith [hR n])]
      have h2 := mul_le_mul_of_nonneg_right hn (hs0 n).le
      norm_num at h2 ⊢
      linarith
    constructor <;> linarith

end FanConeAux

open FanConeAux

/-- A sequence of fans of segments gives a line in an asymptotic cone and infinitely many lines parallel to it, within
distance `2` of it and at least `1/4` apart. -/
theorem exists_fan_cone {X : Type*} [MetricSpace X] (hX : IsCAT0 X) {R Δ s u : ℕ → ℝ} {p x w : ℕ → X} {y : ℕ → ℕ → X}
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hs : Tendsto s atTop atTop) (hs0 : ∀ n, 0 < s n)
    (hsR : ∀ n, s n ≤ 4 * R n) (hΔR : Tendsto (fun n => Δ n / R n) atTop atTop) (hΔ : ∀ n, 0 < Δ n) (hu : ∀ n, 0 < u n)
    (hxw : ∀ n, dist (x n) (w n) ≤ 4 * R n) (hxy : ∀ n k, dist (x n) (y n k) ≤ 4 * R n)
    (hw : ∀ n, u n + 0.07 * Δ n ≤ dist (p n) (w n)) (hy : ∀ n k, u n + 0.07 * Δ n ≤ dist (p n) (y n k))
    (hclose : ∀ n k, ∀ q ∈ seg (p n) (w n), ∀ q' ∈ seg (p n) (y n k), dist (p n) q = u n → dist (p n) q' = u n →
      dist q q' ≤ s n)
    (hsep : ∀ n k l, k < l → l ≤ N n → ∀ q ∈ seg (p n) (y n k), ∀ q' ∈ seg (p n) (y n l), dist (p n) q = u n →
      dist (p n) q' = u n → s n / 2 ≤ dist q q') :
    ∃ (D : ConeData X) (γ : ℝ → Cone D) (c : ℕ → ℝ → Cone D) (ρ : ℕ → ℝ), D.scale = s ∧ Isometry γ ∧
      (∀ k, IsParallelLine γ (c k) ∧ lineDist γ (c k) ≤ 2) ∧ (∀ k l, k ≠ l → 1 / 4 ≤ lineDist (c k) (c l)) ∧
      (∀ t, ∀ᶠ n in (D.ω : Filter ℕ), (γ t).1 n ∈ seg (p n) (w n) ∧ dist (p n) ((γ t).1 n) = ρ n + t * s n) ∧
      ∀ C : ℝ, ∀ᶠ n in atTop, u n ≤ ρ n - C * s n ∧ ρ n + C * s n ≤ u n + 0.035 * Δ n := by
  obtain ⟨σ, hlip, hiso, hmem⟩ := fan_ray hX
  obtain ⟨T, hT0, hTΔ, hTR, hev⟩ := fancone_numbers (u := u) hs0 hsR hΔR hΔ
  -- radii in the range
  have hrw : ∀ n r, u n ≤ r → r ≤ u n + 0.07 * Δ n → 0 ≤ r ∧ r ≤ dist (p n) (w n) := fun n r h1 h2 =>
    ⟨(hu n).le.trans h1, h2.trans (hw n)⟩
  have hry : ∀ n k r, u n ≤ r → r ≤ u n + 0.07 * Δ n → 0 ≤ r ∧ r ≤ dist (p n) (y n k) := fun n k r h1 h2 =>
    ⟨(hu n).le.trans h1, h2.trans (hy n k)⟩
  have hTΔ' : ∀ n, u n + T n ≤ u n + 0.07 * Δ n := fun n => by
    have h1 := hTΔ n
    have h2 := hΔ n
    norm_num at h1 ⊢
    linarith
  have huu : ∀ n, u n ≤ u n + 0.07 * Δ n := fun n => by linarith [hTΔ' n, hT0 n]
  -- the rays stay close
  have hnear : ∀ n k r, u n ≤ r → r ≤ u n + T n → dist (σ (p n) (w n) r) (σ (p n) (y n k) r) ≤ 2 * s n := by
    intro n k r h1 h2
    have h3 := h2.trans (hTΔ' n)
    obtain ⟨hw1, hw2⟩ := hrw n r h1 h3
    obtain ⟨hy1, hy2⟩ := hry n k r h1 h3
    obtain ⟨hw3, hw4⟩ := hrw n _ le_rfl (huu n)
    obtain ⟨hy3, hy4⟩ := hry n k _ le_rfl (huu n)
    obtain ⟨hw5, hw6⟩ := hrw n _ (huu n) le_rfl
    obtain ⟨hy5, hy6⟩ := hry n k _ (huu n) le_rfl
    have hwu := hmem (p n) (w n) _ hw3 hw4
    have hyu := hmem (p n) (y n k) _ hy3 hy4
    have hwh := hmem (p n) (w n) _ hw5 hw6
    have hyh := hmem (p n) (y n k) _ hy5 hy6
    refine fancone_close hX (e := r - u n) (h := 0.07 * Δ n) (K := 8 * R n) (a := σ (p n) (w n) (u n))
      (a' := σ (p n) (y n k) (u n)) (b := σ (p n) (w n) (u n + 0.07 * Δ n)) (b' := σ (p n) (y n k) (u n + 0.07 * Δ n))
      (mul_pos (by norm_num) (hΔ n)) (by linarith) (by linarith) ?_ ?_ ?_ ?_ ?_ ?_
      (hclose n k _ hwu.1 _ hyu.1 hwu.2 hyu.2) ?_ ?_
    · rw [hiso _ _ _ _ hw3 hw4 hw5 hw6, abs_sub_comm, abs_of_nonneg (by linarith [huu n])]; ring
    · rw [hiso _ _ _ _ hw3 hw4 hw1 hw2, abs_sub_comm, abs_of_nonneg (by linarith)]
    · rw [hiso _ _ _ _ hw1 hw2 hw5 hw6, abs_sub_comm, abs_of_nonneg (by linarith)]; ring
    · rw [hiso _ _ _ _ hy3 hy4 hy5 hy6, abs_sub_comm, abs_of_nonneg (by linarith [huu n])]; ring
    · rw [hiso _ _ _ _ hy3 hy4 hy1 hy2, abs_sub_comm, abs_of_nonneg (by linarith)]
    · rw [hiso _ _ _ _ hy1 hy2 hy5 hy6, abs_sub_comm, abs_of_nonneg (by linarith)]; ring
    · have h4 := radial_le hX hwh.1 hwh.2 hyh.1 hyh.2
      linarith [dist_triangle_left (w n) (y n k) (x n), hxw n, hxy n k]
    · rw [← hTR n]
      have hR : 0 < R n := by linarith [hs0 n, hsR n]
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  -- the rays stay apart
  have hfar : ∀ n k l r, k < l → l ≤ N n → u n ≤ r → r ≤ u n + T n →
      s n / 2 ≤ dist (σ (p n) (y n k) r) (σ (p n) (y n l) r) := by
    intro n k l r hkl hl h1 h2
    have h3 := h2.trans (hTΔ' n)
    have hseg : ∀ j, σ (p n) (y n j) (u n) ∈ seg (p n) (σ (p n) (y n j) r) := fun j => by
      obtain ⟨hy1, hy2⟩ := hry n j r h1 h3
      obtain ⟨hy3, hy4⟩ := hry n j _ le_rfl (huu n)
      change dist _ _ + dist _ _ = dist _ _
      rw [(hmem _ _ _ hy1 hy2).2, (hmem _ _ _ hy3 hy4).2, hiso _ _ _ _ hy3 hy4 hy1 hy2, abs_sub_comm,
        abs_of_nonneg (by linarith)]
      ring
    have hm : ∀ j, _ := fun j => hmem (p n) (y n j) _ (hry n j _ le_rfl (huu n)).1 (hry n j _ le_rfl (huu n)).2
    exact (hsep n k l hkl hl _ (hm k).1 _ (hm l).1 (hm k).2 (hm l).2).trans
      (radial_le hX (hseg k) (hm k).2 (hseg l) (hm l).2)
  -- the radii of the points of the lines
  have hrad : ∀ t : ℝ, ∀ᶠ n in atTop, u n ≤ u n + T n / 2 + t * s n ∧ u n + T n / 2 + t * s n ≤ u n + T n := by
    intro t
    filter_upwards [hev |t|] with n hn
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self t) (hs0 n).le
    have h2 := mul_le_mul_of_nonneg_right (neg_abs_le t) (hs0 n).le
    constructor <;> linarith [hn.1, hn.2]
  have hshift : ∀ n (a t : ℝ), |a + t * s n - a| = |t| * s n := fun n a t => by
    rw [add_sub_cancel_left, abs_mul, abs_of_pos (hs0 n)]
  have hshift' : ∀ n (a t t' : ℝ), |a + t * s n - (a + t' * s n)| = |t - t'| * s n := fun n a t t' => by
    rw [add_sub_add_left_eq_sub, ← sub_mul, abs_mul, abs_of_pos (hs0 n)]
  -- the cone and the lines
  let D : ConeData X :=
    { ω := hyperfilter ℕ
      nonprincipal := by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
      base := fun n => σ (p n) (w n) (u n + T n / 2)
      scale := s
      pos := hs0
      tendsto := hs }
  let γ : ℝ → Cone D := fun t => ⟨fun n => σ (p n) (w n) (u n + T n / 2 + t * s n), |t|, fun n => by
    refine (hlip _ _ _ _).trans ?_
    rw [abs_sub_comm, hshift]⟩
  let c : ℕ → ℝ → Cone D := fun k t => ⟨fun n => σ (p n) (y n k) (u n + T n / 2 + t * s n), 2 + |t|, fun n => by
    have h1 := hnear n k (u n + T n / 2) (by linarith [hT0 n]) (by linarith [hT0 n])
    have h2 := hlip (p n) (y n k) (u n + T n / 2) (u n + T n / 2 + t * s n)
    rw [abs_sub_comm, hshift] at h2
    change dist (σ (p n) (w n) (u n + T n / 2)) _ ≤ (2 + |t|) * s n
    linarith [dist_triangle (σ (p n) (w n) (u n + T n / 2)) (σ (p n) (y n k) (u n + T n / 2))
      (σ (p n) (y n k) (u n + T n / 2 + t * s n))]⟩
  have hγ : Isometry γ := by
    refine Isometry.of_dist_eq fun t t' => ?_
    have h1 : ∀ᶠ n in atTop, dist ((γ t).1 n) ((γ t').1 n) = |t - t'| * s n := by
      filter_upwards [hrad t, hrad t'] with n h1 h2
      have h3 := hrw n _ h1.1 (h1.2.trans (hTΔ' n))
      have h4 := hrw n _ h2.1 (h2.2.trans (hTΔ' n))
      exact (hiso _ _ _ _ h3.1 h3.2 h4.1 h4.2).trans (hshift' _ _ _ _)
    exact le_antisymm (fancone_dist_le _ _ (h1.mono fun n hn => hn.le))
      (fancone_le_dist _ _ (h1.mono fun n hn => hn.ge))
  have hc : ∀ k, Isometry (c k) := by
    refine fun k => Isometry.of_dist_eq fun t t' => ?_
    have h1 : ∀ᶠ n in atTop, dist ((c k t).1 n) ((c k t').1 n) = |t - t'| * s n := by
      filter_upwards [hrad t, hrad t'] with n h1 h2
      have h3 := hry n k _ h1.1 (h1.2.trans (hTΔ' n))
      have h4 := hry n k _ h2.1 (h2.2.trans (hTΔ' n))
      exact (hiso _ _ _ _ h3.1 h3.2 h4.1 h4.2).trans (hshift' _ _ _ _)
    exact le_antisymm (fancone_dist_le _ _ (h1.mono fun n hn => hn.le))
      (fancone_le_dist _ _ (h1.mono fun n hn => hn.ge))
  have hcγ : ∀ k t, dist (c k t) (γ t) ≤ 2 := by
    intro k t
    refine fancone_dist_le _ _ ?_
    filter_upwards [hrad t] with n hn
    rw [dist_comm]
    exact hnear n k _ hn.1 hn.2
  have hbdd : ∀ (f g : ℝ → Cone D), BddBelow (Set.range fun τ : ℝ => dist (f 0) (g τ)) := fun f g =>
    ⟨0, by rintro _ ⟨τ, rfl⟩; exact dist_nonneg⟩
  have hhalf : ∀ k l, k < l → 1 / 2 ≤ dist (c k 0) (c l 0) := by
    intro k l hkl
    refine fancone_le_dist _ _ ?_
    filter_upwards [hrad 0, hN.eventually_ge_atTop l] with n h1 h2
    have h3 := hfar n k l _ hkl h2 h1.1 h1.2
    change 1 / 2 * s n ≤ _
    refine le_trans (by linarith) h3
  have hshiftdist : ∀ k l τ, |τ| ≤ dist (c k 0) (c l τ) := by
    intro k l τ
    refine fancone_le_dist _ _ ?_
    filter_upwards [hrad 0, hrad τ] with n h1 h2
    have h3 := hry n k _ h1.1 (h1.2.trans (hTΔ' n))
    have h4 := hry n l _ h2.1 (h2.2.trans (hTΔ' n))
    have h5 := (hmem _ _ _ h3.1 h3.2).2
    have h6 := (hmem _ _ _ h4.1 h4.2).2
    have h7 := abs_dist_sub_le (σ (p n) (y n k) (u n + T n / 2 + 0 * s n))
      (σ (p n) (y n l) (u n + T n / 2 + τ * s n)) (p n)
    rw [dist_comm _ (p n), dist_comm _ (p n), h5, h6, hshift', zero_sub, abs_neg] at h7
    exact h7
  refine ⟨D, γ, c, fun n => u n + T n / 2, rfl, hγ, fun k => ⟨⟨hc k, 2, hcγ k⟩, ?_⟩, fun k l hkl => ?_, fun t => ?_,
    fun C => ?_⟩
  · refine (ciInf_le (hbdd γ (c k)) 0).trans ?_
    rw [dist_comm]
    exact hcγ k 0
  · refine le_ciInf fun τ => ?_
    have h1 : 1 / 2 ≤ dist (c k 0) (c l 0) := by
      rcases lt_or_gt_of_ne hkl with h | h
      · exact hhalf k l h
      · rw [dist_comm]; exact hhalf l k h
    have h2 := hshiftdist k l τ
    have h3 := dist_triangle_right (c k 0) (c l 0) (c l τ)
    rw [(hc l).dist_eq, Real.dist_eq, zero_sub, abs_neg] at h3
    linarith
  · refine Filter.Eventually.filter_mono D.nonprincipal ?_
    filter_upwards [hrad t] with n hn
    have h1 := hrw n _ hn.1 (hn.2.trans (hTΔ' n))
    exact hmem _ _ _ h1.1 h1.2
  · filter_upwards [hev C] with n hn
    exact ⟨hn.1, hn.2.trans (by linarith [hTΔ n])⟩

end BaumConnesCAT0
