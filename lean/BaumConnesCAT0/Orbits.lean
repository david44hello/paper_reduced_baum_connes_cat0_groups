-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Paths

/-!
# Orbits of geometric actions, and midpoints

The word length and the orbit length `d(o, g o)` agree up to constants (the lemma of Milnor and Švarc), and a
`CAT(0)` space has a midpoint map that commutes with isometric actions.
-/

@[expose] public section

namespace BaumConnesCAT0

namespace OrbitsAux

/-- The orbit map is Lipschitz. -/
theorem exists_orbit_lipschitz {Γ ι X : Type*} [Group Γ] [Finite ι] (P : Group.Generators Γ ι) [MetricSpace X]
    [MulAction Γ X] (hiso : ∀ (g : Γ) (x y : X), dist (g • x) (g • y) = dist x y) (o : X) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ g : Γ, dist o (g • o) ≤ M * P.wordLength g := by
  classical
  have _ := Fintype.ofFinite ι
  set M : ℝ := 1 + ∑ i, dist o (P.val i • o) with hM
  have hsum : 0 ≤ ∑ i, dist o (P.val i • o) := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hgen : ∀ i, dist o (P.val i • o) ≤ M := fun i => by
    have := Finset.single_le_sum (f := fun i => dist o (P.val i • o)) (fun _ _ => dist_nonneg) (Finset.mem_univ i)
    linarith
  have hinv : ∀ g : Γ, dist o (g⁻¹ • o) = dist o (g • o) := fun g => by
    rw [← hiso g o (g⁻¹ • o), smul_inv_smul, dist_comm]
  have hmul : ∀ g h : Γ, dist o ((g * h) • o) ≤ dist o (g • o) + dist o (h • o) := fun g h => by
    rw [mul_smul, ← hiso g o (h • o)]
    exact dist_triangle _ _ _
  have hword : ∀ l : List (ι × Bool), dist o (P.wordProd l • o) ≤ M * l.length := by
    intro l
    induction l with
    | nil => simp [Group.Generators.wordProd_nil]
    | cons a l ih =>
      obtain ⟨i, b⟩ := a
      rw [Group.Generators.wordProd_cons, List.length_cons]
      refine (hmul _ _).trans ?_
      push_cast
      have h2 : M * (l.length + 1) = M + M * l.length := by ring
      rw [h2]
      refine add_le_add ?_ ih
      cases b
      · simpa [hinv] using hgen i
      · simpa using hgen i
  refine ⟨M, by linarith, fun g => ?_⟩
  obtain ⟨l, hl, rfl⟩ := P.exists_isGeodesic g
  rw [hl.eq]; exact hword l

end OrbitsAux

/-- Orbit length and word length of a proper cocompact action, and a map that sends every point to a group
element with nearby orbit point. -/
theorem exists_orbit_constants {Γ ι X : Type*} [Group Γ] [Finite ι] (P : Group.Generators Γ ι) [MetricSpace X]
    [ProperSpace X] [MulAction Γ X] (hX : IsCAT0 X) (hact : IsGeometricAction Γ X) (o : X) :
    ∃ M a b b₀ : ℝ, 1 ≤ M ∧ 1 ≤ a ∧ 0 ≤ b ∧ 0 ≤ b₀ ∧ (∀ g : Γ, dist o (g • o) ≤ M * P.wordLength g) ∧
      (∀ g : Γ, (P.wordLength g : ℝ) ≤ a * dist o (g • o) + b) ∧ ∃ r : X → Γ, ∀ x, dist x (r x • o) ≤ b₀ := by
  classical
  obtain ⟨M, hM1, hM⟩ := OrbitsAux.exists_orbit_lipschitz P hact.isometric o
  -- the constant of cocompactness
  obtain ⟨K, hK, hcov⟩ := hact.cocompact
  obtain ⟨b₁, hb₁⟩ := hK.isBounded.subset_closedBall o
  set b₀ : ℝ := max b₁ 0 with hb₀
  have hb₀0 : 0 ≤ b₀ := le_max_right _ _
  have hr : ∀ x : X, ∃ g : Γ, dist x (g • o) ≤ b₀ := fun x => by
    obtain ⟨g, k, hk, rfl⟩ := hcov x
    refine ⟨g, ?_⟩
    rw [hact.isometric]
    exact (Metric.mem_closedBall.1 (hb₁ hk)).trans (le_max_left _ _)
  choose r hr using hr
  -- finitely many elements move `o` by at most `2 b₀ + 1`
  have hfin : {h : Γ | dist o (h • o) ≤ 2 * b₀ + 1}.Finite := by
    refine (hact.proper _ (isCompact_closedBall o (2 * b₀ + 1))).subset fun h hh => ?_
    refine ⟨h • o, ⟨o, Metric.mem_closedBall_self (by linarith), rfl⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_comm]
    exact hh
  set m : ℕ := 1 + hfin.toFinset.sup fun h => P.wordLength h with hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hmF : ∀ h : Γ, dist o (h • o) ≤ 2 * b₀ + 1 → P.wordLength h ≤ m := fun h hh => by
    have := Finset.le_sup (f := fun h => P.wordLength h) (hfin.mem_toFinset.2 hh)
    omega
  refine ⟨M, m, 2 * m, b₀, hM1, hm1, by positivity, hb₀0, hM, fun g => ?_, r, hr⟩
  set d : ℝ := dist o (g • o) with hd
  have hd0 : 0 ≤ d := dist_nonneg
  obtain ⟨c, hc0, hcd, hc⟩ := hX.geodesic o (g • o)
  have hstep : ∀ i : ℕ, dist (c (min (i : ℝ) d)) (c (min ((i + 1 : ℕ) : ℝ) d)) ≤ 1 := fun i => by
    rw [hc _ ⟨le_min (Nat.cast_nonneg _) hd0, min_le_right _ _⟩ _
      ⟨le_min (Nat.cast_nonneg _) hd0, min_le_right _ _⟩]
    have h1 := abs_min_sub_min_le_max (i : ℝ) d ((i + 1 : ℕ) : ℝ) d
    refine h1.trans ?_
    push_cast
    simp
  have hdiff : ∀ x y : Γ, dist o ((x⁻¹ * y) • o) = dist (x • o) (y • o) := fun x y => by
    rw [mul_smul, ← hact.isometric x o, smul_inv_smul]
  have hchain : ∀ i : ℕ, ∃ x : Γ, dist (c (min (i : ℝ) d)) (x • o) ≤ b₀ ∧ P.wordLength x ≤ m * i := by
    intro i
    induction i with
    | zero =>
      refine ⟨1, ?_, by rw [P.wordLength_one]; exact Nat.zero_le _⟩
      rw [Nat.cast_zero, min_eq_left hd0, hc0, one_smul, dist_self]
      exact hb₀0
    | succ i ih =>
      obtain ⟨x, hx, hxl⟩ := ih
      refine ⟨r (c (min ((i + 1 : ℕ) : ℝ) d)), hr _, ?_⟩
      set y := r (c (min ((i + 1 : ℕ) : ℝ) d)) with hy
      have h1 : dist o ((x⁻¹ * y) • o) ≤ 2 * b₀ + 1 := by
        rw [hdiff]
        have h2 := dist_triangle4 (x • o) (c (min (i : ℝ) d)) (c (min ((i + 1 : ℕ) : ℝ) d)) (y • o)
        have h3 := hr (c (min ((i + 1 : ℕ) : ℝ) d))
        have h4 := hstep i
        rw [dist_comm] at hx
        rw [← hy] at h3
        linarith
      have h5 := P.wordLength_mul_le x (x⁻¹ * y)
      rw [mul_inv_cancel_left] at h5
      have h6 := hmF _ h1
      rw [Nat.mul_succ]
      omega
  obtain ⟨x, hx, hxl⟩ := hchain ⌈d⌉₊
  rw [min_eq_right (Nat.le_ceil d), hcd] at hx
  have h1 : dist o ((x⁻¹ * g) • o) ≤ 2 * b₀ + 1 := by
    rw [hdiff, dist_comm]; linarith
  have h2 := P.wordLength_mul_le x (x⁻¹ * g)
  rw [mul_inv_cancel_left] at h2
  have h3 : P.wordLength g ≤ m * ⌈d⌉₊ + m := h2.trans (Nat.add_le_add hxl (hmF _ h1))
  have h4 : (P.wordLength g : ℝ) ≤ m * ⌈d⌉₊ + m := by exact_mod_cast h3
  have h5 := (Nat.ceil_lt_add_one hd0).le
  have h6 : (m : ℝ) * ⌈d⌉₊ ≤ m * (d + 1) := mul_le_mul_of_nonneg_left h5 (by linarith)
  linarith

/-- The midpoint map of a `CAT(0)` space. -/
theorem exists_midpointMap {Γ X : Type*} [Group Γ] [MetricSpace X] [MulAction Γ X] (hX : IsCAT0 X)
    (hiso : ∀ (g : Γ) (x y : X), dist (g • x) (g • y) = dist x y) :
    ∃ mid : X → X → X, IsMidpointMap mid ∧ ∀ (g : Γ) (x y : X), g • mid x y = mid (g • x) (g • y) := by
  have hex : ∀ x y : X, ∃ m : X, dist x m = dist x y / 2 ∧ dist m y = dist x y / 2 := fun x y => by
    obtain ⟨c, h0, h1, hc⟩ := hX.geodesic x y
    have hd : 0 ≤ dist x y := dist_nonneg
    have m0 : (0 : ℝ) ∈ Set.Icc 0 (dist x y) := ⟨le_rfl, hd⟩
    have m1 : dist x y ∈ Set.Icc 0 (dist x y) := ⟨hd, le_rfl⟩
    have m2 : dist x y / 2 ∈ Set.Icc 0 (dist x y) := ⟨by linarith, by linarith⟩
    refine ⟨c (dist x y / 2), ?_, ?_⟩
    · have h2 := hc _ m0 _ m2
      rw [h0] at h2
      rw [h2, zero_sub, abs_neg, abs_of_nonneg (by linarith)]
    · have h2 := hc _ m2 _ m1
      rw [h1] at h2
      rw [h2, abs_sub_comm, abs_of_nonneg (by linarith)]
      ring
  choose mid hmid using hex
  have hBT : IsMidpointMap mid := fun x y z => by
    obtain ⟨h1, h2⟩ := hmid x y
    rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | h0
    · rw [← h0, zero_div] at h1 h2
      have hx : x = mid x y := dist_eq_zero.1 h1
      have hy : mid x y = y := dist_eq_zero.1 h2
      have h3 : dist z (mid x y) = dist z x := by rw [← hx]
      have h4 : dist z y = dist z x := by rw [← hy, ← hx]
      rw [← h0, h3, h4]
      exact le_of_eq (by ring)
    · have hseg : mid x y ∈ seg x y := by
        change dist x (mid x y) + dist (mid x y) y = dist x y
        rw [h1, h2]; ring
      have h3 := hX.comparison z x y (mid x y) hseg
      rw [h1, h2] at h3
      have h4 : dist x y * dist z (mid x y) ^ 2 ≤
          dist x y * (dist z x ^ 2 / 2 + dist z y ^ 2 / 2 - dist x y ^ 2 / 4) := by
        refine h3.trans (le_of_eq ?_); ring
      exact le_of_mul_le_mul_left h4 h0
  refine ⟨mid, hBT, fun g x y => ?_⟩
  obtain ⟨h1, h2⟩ := hmid x y
  have h3 := hBT (g • x) (g • y) (g • mid x y)
  rw [hiso, hiso, hiso, dist_comm (mid x y) x, h1, h2] at h3
  have h4 : dist (g • mid x y) (mid (g • x) (g • y)) ^ 2 ≤ 0 := by linarith [h3, sq_nonneg (dist x y)]
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h4 (sq_nonneg _)))

end BaumConnesCAT0
