-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Cones
public import BaumConnesCAT0.Comparison
public import BaumConnesCAT0.HopfRinow

/-!
# Lines parallel to a line in a complete `CAT(0)` space
-/

@[expose] public section

open Filter Topology

namespace BaumConnesCAT0

namespace CrossSectionAux

section lines
variable {Q : Type*} [MetricSpace Q]

theorem lineDist_nonneg (c c' : ℝ → Q) : 0 ≤ lineDist c c' := Real.iInf_nonneg fun _ => dist_nonneg

theorem lineDist_le (c c' : ℝ → Q) (s : ℝ) : lineDist c c' ≤ dist (c 0) (c' s) :=
  ciInf_le ⟨0, by rintro _ ⟨r, rfl⟩; exact dist_nonneg⟩ s

theorem exists_shift {c c' : ℝ → Q} {r : ℝ} (h : lineDist c c' < r) : ∃ s, dist (c 0) (c' s) < r :=
  exists_lt_of_ciInf_lt h

/-- The points of a line are midpoints. -/
theorem isFraction_mid {c : ℝ → Q} (hc : Isometry c) (t h : ℝ) :
    IsFraction (1 / 2) (c (t - h)) (c (t + h)) (c t) := by
  have h1 : |t - h - (t + h)| = 2 * |h| := by
    rw [show t - h - (t + h) = -(2 * h) by ring, abs_neg, abs_mul, abs_two]
  refine ⟨?_, ?_⟩
  · rw [hc.dist_eq, hc.dist_eq, Real.dist_eq, Real.dist_eq, h1, show t - h - t = -h by ring, abs_neg]
    ring
  · rw [hc.dist_eq, hc.dist_eq, Real.dist_eq, Real.dist_eq, h1, show t - (t + h) = -h by ring, abs_neg]
    ring

/-- A bounded midpoint convex function on the real line is constant. -/
theorem le_of_midpoint_convex {F : ℝ → ℝ} {K : ℝ} (hK : ∀ t, F t ≤ K)
    (hF : ∀ t h, 2 * F t ≤ F (t - h) + F (t + h)) (a b : ℝ) : F b ≤ F a := by
  by_contra hlt
  push Not at hlt
  have hstep : ∀ n : ℕ, F b - F a ≤ F (a + (n + 1) * (b - a)) - F (a + n * (b - a)) := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_add, one_mul, zero_mul, add_zero, add_sub_cancel]
    | succ n ih =>
      have h1 := hF (a + (n + 1) * (b - a)) (b - a)
      rw [show a + (n + 1) * (b - a) - (b - a) = a + n * (b - a) by ring,
        show a + (n + 1) * (b - a) + (b - a) = a + (n + 1 + 1) * (b - a) by ring] at h1
      push_cast
      linarith
  have hgrow : ∀ n : ℕ, F a + n * (F b - F a) ≤ F (a + n * (b - a)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hstep n
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((K - F a) / (F b - F a))
  rw [div_lt_iff₀ (sub_pos.mpr hlt)] at hn
  linarith [hgrow n, hK (a + n * (b - a))]

/-- Parallel lines have constant distance. -/
theorem dist_shift (hQ : IsCAT0 Q) {γ c c' : ℝ → Q} (hγ : Isometry γ) (hc : IsParallelLine γ c)
    (hc' : IsParallelLine γ c') (s a b : ℝ) : dist (c a) (c' (a + s)) = dist (c b) (c' (b + s)) := by
  obtain ⟨C, hC⟩ := hc.2
  obtain ⟨C', hC'⟩ := hc'.2
  have hK : ∀ t, dist (c t) (c' (t + s)) ≤ C + |s| + C' := by
    intro t
    have h1 : dist (γ t) (γ (t + s)) = |s| := by
      rw [hγ.dist_eq, Real.dist_eq, show t - (t + s) = -s by ring, abs_neg]
    have h2 := hC' (t + s)
    rw [dist_comm] at h2
    linarith [hC t, dist_triangle (c t) (γ t) (c' (t + s)), dist_triangle (γ t) (γ (t + s)) (c' (t + s))]
  have hF : ∀ t h, 2 * dist (c t) (c' (t + s)) ≤
      dist (c (t - h)) (c' (t - h + s)) + dist (c (t + h)) (c' (t + h + s)) := by
    intro t h
    have h1 := isFraction_mid hc'.1 (t + s) h
    rw [show t + s - h = t - h + s by ring, show t + s + h = t + h + s by ring] at h1
    have h2 := fraction_convex hQ (by norm_num) (by norm_num) (isFraction_mid hc.1 t h) h1
    linarith
  exact le_antisymm (le_of_midpoint_convex (F := fun t => dist (c t) (c' (t + s))) hK hF b a)
    (le_of_midpoint_convex (F := fun t => dist (c t) (c' (t + s))) hK hF a b)

theorem lineDist_self (c : ℝ → Q) : lineDist c c = 0 :=
  le_antisymm ((lineDist_le c c 0).trans_eq (dist_self _)) (lineDist_nonneg c c)

theorem lineDist_le_swap (hQ : IsCAT0 Q) {γ c c' : ℝ → Q} (hγ : Isometry γ) (hc : IsParallelLine γ c)
    (hc' : IsParallelLine γ c') : lineDist c c' ≤ lineDist c' c := by
  refine le_ciInf fun s => ?_
  have h1 := dist_shift hQ hγ hc hc' (-s) 0 s
  rw [add_neg_cancel, zero_add, dist_comm (c s)] at h1
  exact (lineDist_le c c' (-s)).trans_eq h1

theorem lineDist_triangle (hQ : IsCAT0 Q) {γ c c' c'' : ℝ → Q} (hγ : Isometry γ)
    (hc' : IsParallelLine γ c') (hc'' : IsParallelLine γ c'') :
    lineDist c c'' ≤ lineDist c c' + lineDist c' c'' := by
  refine le_of_forall_pos_lt_add fun η hη => ?_
  obtain ⟨s, hs⟩ := exists_shift (lt_add_of_pos_right (lineDist c c') (half_pos hη))
  obtain ⟨s', hs'⟩ := exists_shift (lt_add_of_pos_right (lineDist c' c'') (half_pos hη))
  have h1 := dist_shift hQ hγ hc' hc'' s' 0 s
  rw [zero_add] at h1
  linarith [lineDist_le c c'' (s + s'), dist_triangle (c 0) (c' s) (c'' (s + s'))]

/-- The lines parallel to `γ`. The hypotheses are arguments, because the metric depends on them. -/
def Lines {γ : ℝ → Q} (_ : IsCAT0 Q) (_ : Isometry γ) : Type _ := {c : ℝ → Q // IsParallelLine γ c}

variable {γ : ℝ → Q}

noncomputable instance (hQ : IsCAT0 Q) (hγ : Isometry γ) : PseudoMetricSpace (Lines hQ hγ) where
  dist c c' := lineDist c.1 c'.1
  dist_self c := lineDist_self c.1
  dist_comm c c' := le_antisymm (lineDist_le_swap hQ hγ c.2 c'.2) (lineDist_le_swap hQ hγ c'.2 c.2)
  dist_triangle _ c' c'' := lineDist_triangle hQ hγ c'.2 c''.2

/-- The space of parallel lines is complete. -/
theorem completeSpace_lines [CompleteSpace Q] (hQ : IsCAT0 Q) (hγ : Isometry γ) : CompleteSpace (Lines hQ hγ) := by
  refine Metric.complete_of_convergent_controlled_sequences (fun n => (1 / 2 : ℝ) ^ n) (fun n => by positivity) ?_
  intro c hc
  have h1 : ∀ n, ∃ σ, dist ((c n).1 0) ((c (n + 1)).1 σ) < (1 / 2 : ℝ) ^ n :=
    fun n => exists_shift (hc n n (n + 1) le_rfl n.le_succ)
  choose σ hσ using h1
  let s : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, σ i
  have hs : ∀ n, s (n + 1) = s n + σ n := fun n => Finset.sum_range_succ _ _
  have hstep : ∀ t n, dist ((c n).1 (t + s n)) ((c (n + 1)).1 (t + s (n + 1))) ≤ 1 * (1 / 2 : ℝ) ^ n := by
    intro t n
    have h2 := dist_shift hQ hγ (c n).2 (c (n + 1)).2 (σ n) 0 (t + s n)
    rw [zero_add] at h2
    rw [hs, ← add_assoc, ← h2, one_mul]
    exact (hσ n).le
  have hlim : ∀ t, ∃ q, Tendsto (fun n => (c n).1 (t + s n)) atTop (𝓝 q) := fun t =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) (hstep t))
  choose c' hc' using hlim
  have hdist : ∀ t n, dist ((c n).1 (t + s n)) (c' t) ≤ 1 * (1 / 2 : ℝ) ^ n / (1 - 1 / 2) := fun t n =>
    dist_le_of_le_geometric_of_tendsto (1 / 2) 1 (by norm_num) (hstep t) (hc' t) n
  have hiso : Isometry c' := by
    refine Isometry.of_dist_eq fun t t' => ?_
    refine tendsto_nhds_unique ((hc' t).dist (hc' t')) ?_
    have h2 : (fun n => dist ((c n).1 (t + s n)) ((c n).1 (t' + s n))) = fun _ => dist t t' := by
      funext n
      rw [(c n).2.1.dist_eq, dist_add_right]
    rw [h2]
    exact tendsto_const_nhds
  have hpar : IsParallelLine γ c' := by
    obtain ⟨C, hC⟩ := (c 0).2.2
    refine ⟨hiso, 2 + C, fun t => ?_⟩
    have h2 := hdist t 0
    have h3 : s 0 = 0 := Finset.sum_range_zero _
    rw [h3, add_zero, dist_comm] at h2
    norm_num at h2
    linarith [hC t, dist_triangle (c' t) ((c 0).1 t) (γ t)]
  have hzero : Tendsto (fun n : ℕ => 1 * (1 / 2 : ℝ) ^ n / (1 - 1 / 2)) atTop (𝓝 0) := by
    have h2 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul
      1).div_const (1 - 1 / 2)
    rwa [mul_zero, zero_div] at h2
  refine ⟨(⟨c', hpar⟩ : Lines hQ hγ), tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hzero)⟩
  have h2 := hdist (-(s n)) n
  rw [neg_add_cancel] at h2
  exact (lineDist_le (c n).1 c' (-(s n))).trans h2

/-- The points that divide the segments between two parallel lines in a fixed ratio form a line. -/
theorem isometry_fraction (hQ : IsCAT0 Q) {c c' m : ℝ → Q} {l δ : ℝ} (hc : Isometry c) (hc' : Isometry c')
    (h0 : 0 ≤ l) (h1 : l ≤ 1) (hδ : ∀ t, dist (c t) (c' t) = δ) (hm : ∀ t, IsFraction l (c t) (c' t) (m t)) :
    Isometry m := by
  have hδ0 : 0 ≤ δ := hδ 0 ▸ dist_nonneg
  have hcm : ∀ t, dist (c t) (m t) = l * δ := fun t => by rw [(hm t).1, hδ]
  have hmc : ∀ t, dist (m t) (c' t) = (1 - l) * δ := fun t => by rw [(hm t).2, hδ]
  have hle : ∀ t t', dist (m t) (m t') ≤ dist t t' := by
    intro t t'
    have h2 := fraction_convex hQ h0 h1 (hm t) (hm t')
    rw [hc.dist_eq, hc'.dist_eq] at h2
    linarith
  -- midpoints go to midpoints
  have hmid : ∀ t h, IsFraction (1 / 2) (m (t - h)) (m (t + h)) (m t) := by
    intro t h
    obtain ⟨μ, hμ⟩ := exists_fraction hQ (m (t - h)) (m (t + h)) (l := 1 / 2) (by norm_num) (by norm_num)
    have h2 := fraction_convex hQ (by norm_num) (by norm_num) (isFraction_mid hc t h) hμ
    have h3 := fraction_convex hQ (by norm_num) (by norm_num) hμ (isFraction_mid hc' t h)
    rw [hcm, hcm] at h2
    rw [hmc, hmc] at h3
    have h4 := dist_triangle (c t) μ (c' t)
    rw [hδ] at h4
    have h5 : IsFraction l (c t) (c' t) μ := by
      refine ⟨?_, ?_⟩ <;> rw [hδ] <;> linarith
    rwa [fraction_unique hQ h0 h1 (hm t) h5]
  have hdouble : ∀ (t : ℝ) (n : ℕ) (h : ℝ), dist (m t) (m (t + 2 ^ n * h)) = 2 ^ n * dist (m t) (m (t + h)) := by
    intro t n h
    induction n with
    | zero => rw [pow_zero, one_mul, one_mul]
    | succ n ih =>
      have h2 := (hmid (t + 2 ^ n * h) (2 ^ n * h)).1
      rw [add_sub_cancel_right, show t + 2 ^ n * h + 2 ^ n * h = t + 2 ^ (n + 1) * h by ring, ih] at h2
      have h3 : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by ring
      rw [h3] at h2 ⊢
      linarith
  refine Isometry.of_dist_eq fun t t' => le_antisymm (hle t t') ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * δ / (dist t t' - dist (m t) (m t'))) (one_lt_two (α := ℝ))
  rw [div_lt_iff₀ (sub_pos.mpr hlt)] at hn
  have h2 := hdouble t n (t' - t)
  rw [add_sub_cancel] at h2
  have h3 : dist (c t) (c (t + 2 ^ n * (t' - t))) = 2 ^ n * dist t t' := by
    rw [hc.dist_eq, Real.dist_eq, Real.dist_eq, show t - (t + 2 ^ n * (t' - t)) = 2 ^ n * (t - t') by ring, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
  have h4 := dist_triangle4 (c t) (m t) (m (t + 2 ^ n * (t' - t))) (c (t + 2 ^ n * (t' - t)))
  rw [h3, h2, hcm, dist_comm _ (c (t + 2 ^ n * (t' - t))), hcm] at h4
  have h5 : l * δ ≤ δ := mul_le_of_le_one_left hδ0 h1
  linarith

/-- Distances in the space of parallel lines can be divided. -/
theorem lines_length (hQ : IsCAT0 Q) (hγ : Isometry γ) (x y : Lines hQ hγ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hxy : dist x y ≤ a + b) (η : ℝ) (hη : 0 < η) : ∃ z, dist x z ≤ a + η ∧ dist z y ≤ b + η := by
  obtain ⟨s, hs⟩ := exists_shift (show lineDist x.1 y.1 < a + b + 2 * η from lt_of_le_of_lt hxy (by linarith))
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = dist (x.1 0) (y.1 s) := ⟨_, rfl⟩
  rw [← hδ] at hs
  have hconst : ∀ t, dist (x.1 t) (y.1 (t + s)) = δ := by
    intro t
    rw [hδ, dist_shift hQ hγ x.2 y.2 s t 0, zero_add]
  have hpos : 0 < a + b + 2 * η := by linarith
  obtain ⟨l, hl⟩ : ∃ l, l = (a + η) / (a + b + 2 * η) := ⟨_, rfl⟩
  have hl0 : 0 ≤ l := hl ▸ div_nonneg (by linarith) hpos.le
  have hl1 : l ≤ 1 := hl ▸ (div_le_one hpos).mpr (by linarith)
  have hmul : l * (a + b + 2 * η) = a + η := by rw [hl, div_mul_cancel₀ _ hpos.ne']
  have hla : l * δ ≤ a + η := hmul ▸ mul_le_mul_of_nonneg_left hs.le hl0
  have hlb : (1 - l) * δ ≤ b + η := by
    have h1 := mul_le_mul_of_nonneg_left hs.le (sub_nonneg.mpr hl1)
    linarith
  choose m hm using fun t => exists_fraction hQ (x.1 t) (y.1 (t + s)) hl0 hl1
  have hiso : Isometry m := isometry_fraction hQ (c' := fun t => y.1 (t + s)) x.2.1
    (Isometry.of_dist_eq fun t t' => by rw [y.2.1.dist_eq, dist_add_right]) hl0 hl1 hconst hm
  have hpar : IsParallelLine γ m := by
    obtain ⟨C, hC⟩ := x.2.2
    refine ⟨hiso, a + η + C, fun t => ?_⟩
    have h1 := (hm t).1
    rw [hconst, dist_comm] at h1
    linarith [hC t, dist_triangle (m t) (x.1 t) (γ t)]
  refine ⟨⟨m, hpar⟩, ?_, ?_⟩
  · refine (lineDist_le x.1 m 0).trans ?_
    rw [(hm 0).1, hconst]
    exact hla
  · refine (lineDist_le m y.1 (0 + s)).trans ?_
    rw [(hm 0).2, hconst]
    exact hlb

/-- The space of parallel lines is locally compact. -/
theorem lines_locallyCompact (hQ : IsCAT0 Q) (hγ : Isometry γ) (h : HasLocallyCompactCrossSection γ)
    (x : Lines hQ hγ) : ∃ ε : ℝ, 0 < ε ∧ IsCompact (Metric.closedBall x ε) := by
  obtain ⟨ε, hε, hseq⟩ := h x.1 x.2
  refine ⟨ε, hε, IsSeqCompact.isCompact fun u hu => ?_⟩
  obtain ⟨c', hc', φ, hφ, hlim⟩ := hseq (fun k => (u k).1) fun k =>
    ⟨(u k).2, by have h1 := hu k; rwa [Metric.mem_closedBall, dist_comm] at h1⟩
  have hlim' : Tendsto (u ∘ φ) atTop (𝓝 (⟨c', hc'⟩ : Lines hQ hγ)) := tendsto_iff_dist_tendsto_zero.mpr hlim
  exact ⟨⟨c', hc'⟩, Metric.isClosed_closedBall.mem_of_tendsto hlim' (Eventually.of_forall fun k => hu (φ k)), φ, hφ,
    hlim'⟩

end lines

end CrossSectionAux

open CrossSectionAux in
/-- In a complete `CAT(0)` space let the cross-section of the parallel set of `γ` be locally compact. Then every sequence
of lines parallel to `γ` at bounded distance has a Cauchy subsequence. -/
theorem exists_cauchy_of_crossSection {Q : Type*} [MetricSpace Q] [CompleteSpace Q] (hQ : IsCAT0 Q) {γ : ℝ → Q}
    (hγ : Isometry γ) (h : HasLocallyCompactCrossSection γ) {u : ℕ → ℝ → Q} (hu : ∀ k, IsParallelLine γ (u k)) {B : ℝ}
    (hB : ∀ k, lineDist γ (u k) ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε : ℝ, 0 < ε → ∃ N, ∀ k, N ≤ k → ∀ l, N ≤ l → lineDist (u (φ k)) (u (φ l)) < ε := by
  have := completeSpace_lines hQ hγ
  have : ProperSpace (Lines hQ hγ) := properSpace_of_length (lines_length hQ hγ) (lines_locallyCompact hQ hγ h)
  let x : Lines hQ hγ := ⟨γ, hγ, 0, fun t => (dist_self _).le⟩
  let v : ℕ → Lines hQ hγ := fun k => ⟨u k, hu k⟩
  have hv : ∀ k, v k ∈ Metric.closedBall x B := fun k => by
    rw [Metric.mem_closedBall, dist_comm]
    exact hB k
  obtain ⟨_, _, φ, hφ, hlim⟩ := (isCompact_closedBall x B).tendsto_subseq hv
  exact ⟨φ, hφ, fun ε hε => (Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε).imp fun _ hN k hk l hl => hN k hk l hl⟩

end BaumConnesCAT0
