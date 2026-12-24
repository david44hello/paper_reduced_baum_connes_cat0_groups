-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Cones
public import BaumConnesCAT0.Comparison

/-!
# Asymptotic cones of `CAT(0)` spaces are complete `CAT(0)` spaces
-/

@[expose] public section

open Filter Topology

namespace BaumConnesCAT0

namespace ConeSpaceAux

section aux
variable {X : Type*} [MetricSpace X] {D : ConeData X}

theorem gap_triangle (x y z : Cone D) (n : ℕ) : x.gap z n ≤ x.gap y n + y.gap z n := by
  rw [Cone.gap, Cone.gap, Cone.gap, ← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle _ _ _) (D.pos n).le

/-- A sequence at bounded rescaled distance from a point of the cone is a point of the cone. -/
theorem mem_cone (a : Cone D) (z : ℕ → X) {C : ℝ} (hz : ∀ n, dist (a.1 n) (z n) / D.scale n ≤ C) :
    ∃ C' : ℝ, ∀ n, dist (D.base n) (z n) ≤ C' * D.scale n := by
  obtain ⟨C₀, hC₀⟩ := a.2
  refine ⟨C₀ + C, fun n => ?_⟩
  rw [add_mul]
  exact (dist_triangle _ (a.1 n) _).trans (add_le_add (hC₀ n) ((div_le_iff₀ (D.pos n)).mp (hz n)))

/-- Telescoping: if the first `m` steps are short at `n`, then `y k` and `y m` are close at `n`. -/
theorem gap_telescope (y : ℕ → Cone D) (n k m : ℕ) (hkm : k ≤ m)
    (h : ∀ j < m, (y j).gap (y (j + 1)) n < (1 / 2 : ℝ) ^ j) :
    (y k).gap (y m) n ≤ 2 * (1 / 2 : ℝ) ^ k - 2 * (1 / 2 : ℝ) ^ m := by
  induction m, hkm using Nat.le_induction with
  | base => rw [Cone.gap, dist_self, zero_div, sub_self]
  | succ m hkm ih =>
    have h1 := ih fun j hj => h j (hj.trans (Nat.lt_succ_self m))
    have h2 := h m (Nat.lt_succ_self m)
    have h3 := gap_triangle (y k) (y m) (y (m + 1)) n
    have h4 : (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m / 2 := by rw [pow_succ]; ring
    rw [h4]
    linarith

/-- The points that divide the segments `[q n, r n]` in the ratio `l : 1 - l` form a point of the cone, with the inequality
of Stewart. -/
theorem exists_fraction_cone (hX : IsCAT0 X) (q r : Cone D) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    ∃ x' : Cone D, ∀ v : Cone D,
      dist v x' ^ 2 ≤ (1 - l) * dist v q ^ 2 + l * dist v r ^ 2 - l * (1 - l) * dist q r ^ 2 := by
  choose f hf using fun n => exists_fraction hX (q.1 n) (r.1 n) h0 h1
  obtain ⟨C, hC⟩ := q.exists_gap_le r
  have hmem : ∀ n, dist (q.1 n) (f n) / D.scale n ≤ C := fun n => by
    refine le_trans ?_ (hC n)
    rw [(hf n).1]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left dist_nonneg h1) (D.pos n).le
  refine ⟨⟨f, mem_cone q f hmem⟩, fun v => ?_⟩
  refine le_of_tendsto_of_tendsto' ((Cone.tendsto_dist v ⟨f, mem_cone q f hmem⟩).pow 2)
    ((((Cone.tendsto_dist v q).pow 2).const_mul (1 - l)).add (((Cone.tendsto_dist v r).pow 2).const_mul l) |>.sub
      (((Cone.tendsto_dist q r).pow 2).const_mul (l * (1 - l)))) fun n => ?_
  have hst := ComparisonAux.stewart hX (hf n) (v.1 n)
  have hpos : 0 < D.scale n ^ 2 := pow_pos (D.pos n) 2
  have hdiv := div_le_div_of_nonneg_right hst hpos.le
  calc _ = dist (v.1 n) (f n) ^ 2 / D.scale n ^ 2 := div_pow _ _ _
    _ ≤ _ := hdiv
    _ = _ := by simp only [div_pow]; ring

/-- Geodesics in the cone. -/
theorem exists_geodesic_cone (hX : IsCAT0 X) (a b : Cone D) (hd : 0 < dist a b) :
    ∃ c : ℝ → Cone D, dist (c 0) a = 0 ∧ dist (c (dist a b)) b = 0 ∧
      ∀ s ∈ Set.Icc 0 (dist a b), ∀ t ∈ Set.Icc 0 (dist a b), dist (c s) (c t) = |s - t| := by
  choose g hg0 hg1 hg using fun n => hX.geodesic (a.1 n) (b.1 n)
  obtain ⟨C, hC⟩ := a.exists_gap_le b
  let p : ℝ → ℝ := fun t => max 0 (min 1 (t / dist a b))
  have hp0 : ∀ t, 0 ≤ p t := fun t => le_max_left _ _
  have hp1 : ∀ t, p t ≤ 1 := fun t => max_le zero_le_one (min_le_left _ _)
  have hpt : ∀ t ∈ Set.Icc 0 (dist a b), p t = t / dist a b := fun t ht => by
    change max 0 (min 1 (t / dist a b)) = _
    rw [min_eq_right ((div_le_one hd).mpr ht.2), max_eq_right (div_nonneg ht.1 hd.le)]
  have hmem : ∀ t n, p t * dist (a.1 n) (b.1 n) ∈ Set.Icc 0 (dist (a.1 n) (b.1 n)) := fun t n =>
    ⟨mul_nonneg (hp0 t) dist_nonneg, mul_le_of_le_one_left dist_nonneg (hp1 t)⟩
  have hgd : ∀ s t n, dist (g n (p s * dist (a.1 n) (b.1 n))) (g n (p t * dist (a.1 n) (b.1 n))) =
      |p s - p t| * dist (a.1 n) (b.1 n) := fun s t n => by
    rw [hg n _ (hmem s n) _ (hmem t n), ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg]
  have hz : p 0 = 0 := by rw [hpt 0 ⟨le_rfl, hd.le⟩, zero_div]
  have ho : p (dist a b) = 1 := by rw [hpt _ ⟨hd.le, le_rfl⟩, div_self hd.ne']
  have hbd : ∀ t n, dist (a.1 n) (g n (p t * dist (a.1 n) (b.1 n))) / D.scale n ≤ C := fun t n => by
    refine le_trans ?_ (hC n)
    refine div_le_div_of_nonneg_right ?_ (D.pos n).le
    have h1 := hgd 0 t n
    rw [hz, zero_mul, hg0, zero_sub, abs_neg, abs_of_nonneg (hp0 t)] at h1
    rw [h1]
    exact (hmem t n).2
  let c : ℝ → Cone D := fun t => ⟨fun n => g n (p t * dist (a.1 n) (b.1 n)), mem_cone a _ (hbd t)⟩
  refine ⟨c, ?_, ?_, fun s hs t ht => ?_⟩
  · have h : c 0 = a := Subtype.ext (funext fun n => by
      change g n (p 0 * dist (a.1 n) (b.1 n)) = a.1 n
      rw [hz, zero_mul, hg0])
    rw [h, dist_self]
  · have h : c (dist a b) = b := Subtype.ext (funext fun n => by
      change g n (p (dist a b) * dist (a.1 n) (b.1 n)) = b.1 n
      rw [ho, one_mul, hg1])
    rw [h, dist_self]
  · have h : dist (c s) (c t) = |p s - p t| * dist a b := by
      refine tendsto_nhds_unique (Cone.tendsto_dist (c s) (c t)) ?_
      refine ((Cone.tendsto_dist a b).const_mul |p s - p t|).congr fun n => ?_
      change _ = dist (g n (p s * dist (a.1 n) (b.1 n))) (g n (p t * dist (a.1 n) (b.1 n))) / D.scale n
      rw [hgd, mul_div_assoc]
    rw [h, hpt s hs, hpt t ht, ← sub_div, abs_div, abs_of_pos hd, div_mul_cancel₀ _ hd.ne']

/-- The comparison inequality in the cone. -/
theorem comparison_cone (hX : IsCAT0 X) (p q r x : Cone D) (hx : dist q x + dist x r = dist q r) :
    dist q r * dist p x ^ 2 ≤
      dist x r * dist p q ^ 2 + dist q x * dist p r ^ 2 - dist q x * dist x r * dist q r := by
  have hqx : 0 ≤ dist q x := dist_nonneg
  have hxr : 0 ≤ dist x r := dist_nonneg
  rcases (dist_nonneg (x := q) (y := r)).eq_or_lt with hzero | hd
  · have h1 : dist q x = 0 := by linarith
    have h2 : dist x r = 0 := by linarith
    rw [← hzero, h1, h2]
    apply le_of_eq
    ring
  obtain ⟨l, hl⟩ : ∃ l, l = dist q x / dist q r := ⟨_, rfl⟩
  have hl1 : dist q x = l * dist q r := by rw [hl, div_mul_cancel₀ _ hd.ne']
  have hl2 : dist x r = (1 - l) * dist q r := by linarith
  have h0 : 0 ≤ l := hl ▸ div_nonneg hqx hd.le
  have h1 : l ≤ 1 := hl ▸ (div_le_one hd).mpr (by linarith)
  obtain ⟨x', hx'⟩ := exists_fraction_cone hX q r h0 h1
  have hxx : dist x x' = 0 := by
    have h := hx' x
    rw [dist_comm x q, hl1, hl2] at h
    have hsq : dist x x' ^ 2 ≤ 0 := h.trans (le_of_eq (by ring))
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hsq (sq_nonneg _))
  have hpx : dist p x = dist p x' :=
    le_antisymm (by linarith [dist_triangle p x' x, dist_comm x x']) (by linarith [dist_triangle p x x'])
  rw [hpx, hl1, hl2]
  calc _ ≤ _ := mul_le_mul_of_nonneg_left (hx' p) hd.le
    _ = _ := by ring

end aux

end ConeSpaceAux

open ConeSpaceAux

/-- Asymptotic cones are complete. -/
theorem cone_completeSpace {X : Type*} [MetricSpace X] (D : ConeData X) : CompleteSpace (Cone D) := by
  classical
  refine Metric.complete_of_convergent_controlled_sequences (fun n => (1 / 2 : ℝ) ^ n) (fun n => by positivity)
    fun y hy => ?_
  let P : ℕ → ℕ → Prop := fun n k => ∀ j < k, (y j).gap (y (j + 1)) n < (1 / 2 : ℝ) ^ j
  let κ : ℕ → ℕ := fun n => Nat.findGreatest (P n) n
  have hP0 : ∀ n, P n 0 := fun n j hj => absurd hj (Nat.not_lt_zero j)
  have key : ∀ k n, k ≤ n → P n k → dist ((y k).1 n) ((y (κ n)).1 n) / D.scale n ≤ 2 * (1 / 2 : ℝ) ^ k := by
    intro k n hkn hk
    have h1 : k ≤ κ n := Nat.le_findGreatest hkn hk
    have h2 : P n (κ n) := Nat.findGreatest_spec hkn hk
    have h3 := gap_telescope y n k (κ n) h1 h2
    have h4 : (0 : ℝ) < (1 / 2 : ℝ) ^ κ n := by positivity
    change (y k).gap (y (κ n)) n ≤ _
    linarith
  let z : Cone D := ⟨fun n => (y (κ n)).1 n, mem_cone (y 0) _ fun n => key 0 n (Nat.zero_le n) (hP0 n)⟩
  refine ⟨z, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  refine squeeze_zero (g := fun k => 2 * (1 / 2 : ℝ) ^ k) (fun _ => dist_nonneg) (fun k => ?_) ?_
  · refine le_of_tendsto (Cone.tendsto_dist (y k) z) ?_
    have h1 : ∀ᶠ n in (D.ω : Filter ℕ), k ≤ n := D.nonprincipal (eventually_ge_atTop k)
    have h2 : ∀ᶠ n in (D.ω : Filter ℕ), ∀ j ∈ Finset.range k, (y j).gap (y (j + 1)) n < (1 / 2 : ℝ) ^ j := by
      rw [Filter.eventually_all_finset]
      intro j _
      exact (Cone.tendsto_dist (y j) (y (j + 1))).eventually_lt_const (hy j j (j + 1) le_rfl (Nat.le_succ j))
    filter_upwards [h1, h2] with n hn1 hn2
    exact key k n hn1 fun j hj => hn2 j (Finset.mem_range.mpr hj)
  · have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul 2
    rwa [mul_zero] at h

/-- The asymptotic cone of a `CAT(0)` space, with points at distance zero identified, is a `CAT(0)` space. -/
theorem cone_isCAT0 {X : Type*} [MetricSpace X] (hX : IsCAT0 X) (D : ConeData X) :
    IsCAT0 (SeparationQuotient (Cone D)) := by
  refine ⟨fun x y => ?_, fun p q r x hx => ?_⟩
  · obtain ⟨a, rfl⟩ := SeparationQuotient.surjective_mk x
    obtain ⟨b, rfl⟩ := SeparationQuotient.surjective_mk y
    rw [SeparationQuotient.dist_mk]
    rcases (dist_nonneg (x := a) (y := b)).eq_or_lt with hzero | hd
    · refine ⟨fun _ => SeparationQuotient.mk a, rfl, ?_, fun s hs t ht => ?_⟩
      · exact SeparationQuotient.mk_eq_mk.mpr (Metric.inseparable_iff.mpr hzero.symm)
      · rw [← hzero] at hs ht
        rw [le_antisymm hs.2 hs.1, le_antisymm ht.2 ht.1, dist_self, sub_self, abs_zero]
    · obtain ⟨c, hc0, hc1, hc⟩ := exists_geodesic_cone hX a b hd
      refine ⟨fun t => SeparationQuotient.mk (c t), ?_, ?_, fun s hs t ht => ?_⟩
      · exact SeparationQuotient.mk_eq_mk.mpr (Metric.inseparable_iff.mpr hc0)
      · exact SeparationQuotient.mk_eq_mk.mpr (Metric.inseparable_iff.mpr hc1)
      · rw [SeparationQuotient.dist_mk]
        exact hc s hs t ht
  · obtain ⟨p, rfl⟩ := SeparationQuotient.surjective_mk p
    obtain ⟨q, rfl⟩ := SeparationQuotient.surjective_mk q
    obtain ⟨r, rfl⟩ := SeparationQuotient.surjective_mk r
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk x
    change dist _ _ + dist _ _ = dist _ _ at hx
    simp only [SeparationQuotient.dist_mk] at hx ⊢
    exact comparison_cone hX p q r x hx

/-- The condition on the cross-section passes to the space in which points at distance zero are identified. -/
theorem HasLocallyCompactCrossSection.mk {Z : Type*} [PseudoMetricSpace Z] {γ : ℝ → Z}
    (h : HasLocallyCompactCrossSection γ) :
    HasLocallyCompactCrossSection fun t => SeparationQuotient.mk (γ t) := by
  have hlift : ∀ c : ℝ → SeparationQuotient Z, ∃ c' : ℝ → Z, c = fun t => SeparationQuotient.mk (c' t) := fun c => by
    choose c' hc' using fun t => SeparationQuotient.surjective_mk (c t)
    exact ⟨c', funext fun t => (hc' t).symm⟩
  have hpar : ∀ c : ℝ → Z, IsParallelLine (fun t => SeparationQuotient.mk (γ t)) (fun t => SeparationQuotient.mk (c t)) ↔
      IsParallelLine γ c := fun c => by
    simp only [IsParallelLine, isometry_iff_dist_eq, SeparationQuotient.dist_mk]
  have hline : ∀ c c' : ℝ → Z, lineDist (fun t => SeparationQuotient.mk (c t)) (fun t => SeparationQuotient.mk (c' t)) =
      lineDist c c' := fun c c' => by
    simp only [lineDist, SeparationQuotient.dist_mk]
  intro c hc
  obtain ⟨c, rfl⟩ := hlift c
  obtain ⟨ε, hε, hu⟩ := h c ((hpar c).mp hc)
  refine ⟨ε, hε, fun u huk => ?_⟩
  choose v hv using fun k => hlift (u k)
  obtain rfl : u = fun k t => SeparationQuotient.mk (v k t) := funext hv
  obtain ⟨c', hc', φ, hφ, hlim⟩ := hu v fun k => ⟨(hpar _).mp (huk k).1, (hline _ _).symm.trans_le (huk k).2⟩
  refine ⟨fun t => SeparationQuotient.mk (c' t), (hpar c').mpr hc', φ, hφ, ?_⟩
  simp only [hline]
  exact hlim

end BaumConnesCAT0
