-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Layers
public import BaumConnesCAT0.Recursion

/-!
# Cuts and measure halving

A space belongs to `C_MH` if every finite subset can be cut into parts with at most three fifths of the points by the removal
of a set that is covered by sets of bounded diameter and multiplicity.
-/

@[expose] public section

namespace BaumConnesCAT0

universe u

/-- At every scale `R ≥ R₁` every nonempty finite set `C` has a subset `L`, covered by sets of diameter at most `κ R` of which
at most `K` meet any ball of radius `R`, and labels on `C \ L` that agree on points at distance at most `R`, such that every
label occurs at most `3/5 |C|` times. -/
def HasThinCuts (X : Type u) [PseudoMetricSpace X] (κ R₁ : ℝ) (K : ℕ) : Prop :=
  ∀ R : ℝ, R₁ ≤ R → ∀ C : Finset X, C.Nonempty → ∃ L ⊆ C,
    (∃ (J : Type u) (U : J → Set X), (∀ x ∈ L, ∃ j, x ∈ U j) ∧ (∀ j, ∀ x ∈ U j, ∀ y ∈ U j, dist x y ≤ κ * R) ∧
      ∀ (x : X) (t : Finset J), (∀ j ∈ t, ∃ y ∈ U j, dist x y ≤ R) → t.card ≤ K) ∧
    ∃ (ι : Type u) (lab : X → ι), (∀ x ∈ C, x ∉ L → ∀ y ∈ C, y ∉ L → dist x y ≤ R → lab x = lab y) ∧
      ∀ (i : ι) (A : Finset X), A ⊆ C → (∀ x ∈ A, x ∉ L ∧ lab x = i) → 5 * A.card ≤ 3 * C.card

/-- **Iterating the cut.** -/
theorem cutsmh_iterate {X : Type u} [PseudoMetricSpace X] {κ R₁ : ℝ} {K : ℕ} (h : HasThinCuts X κ R₁ K)
    {R : ℝ} (hR : R₁ ≤ R) (hR0 : 0 < R) (n : ℕ) : ∀ C : Finset X, C.card * 3 ^ n < 5 ^ n →
    ∃ (J : Type u) (V : J → Set X), (∀ x ∈ C, ∃ j, x ∈ V j) ∧ (∀ j, V j ⊆ (C : Set X)) ∧
      (∀ j, ∀ x ∈ V j, ∀ y ∈ V j, dist x y ≤ κ * R) ∧
      ∀ (p : X) (t : Finset J), (∀ j ∈ t, ∃ y ∈ V j, dist p y ≤ R / 2) → t.card ≤ K * n := by
  classical
  induction n with
  | zero =>
    intro C hC
    have hC0 : C = ∅ := by simpa using hC
    subst hC0
    exact ⟨PEmpty, fun j => j.elim, by simp, fun j => j.elim, fun j => j.elim, fun p t _ => by
      simp [Finset.eq_empty_of_isEmpty t]⟩
  | succ n ih =>
    intro C hC
    rcases C.eq_empty_or_nonempty with rfl | hne
    · exact ⟨PEmpty, fun j => j.elim, by simp, fun j => j.elim, fun j => j.elim, fun p t _ => by
        simp [Finset.eq_empty_of_isEmpty t]⟩
    obtain ⟨L, hLC, ⟨J₀, U, hcov₀, hdiam₀, hmul₀⟩, ι, lab, hlab, hcard⟩ := h R hR C hne
    have hCi : ∀ i : ι, (C.filter fun x => x ∉ L ∧ lab x = i).card * 3 ^ n < 5 ^ n := by
      intro i
      have h1 := hcard i (C.filter fun x => x ∉ L ∧ lab x = i) (Finset.filter_subset _ _)
        (fun x hx => (Finset.mem_filter.1 hx).2)
      have h2 := Nat.mul_le_mul_right (3 ^ n) h1
      rw [pow_succ, pow_succ] at hC
      have h3 : 0 < 3 ^ n := by positivity
      nlinarith
    choose J V hcov hsub hdiam hmul using fun i => ih _ (hCi i)
    refine ⟨J₀ ⊕ (Σ i, J i), Sum.elim (fun j => U j ∩ (L : Set X)) (fun s => V s.1 s.2), ?_, ?_, ?_, ?_⟩
    · intro x hx
      by_cases hxL : x ∈ L
      · obtain ⟨j, hj⟩ := hcov₀ x hxL
        exact ⟨Sum.inl j, hj, hxL⟩
      · obtain ⟨j, hj⟩ := hcov (lab x) x (Finset.mem_filter.2 ⟨hx, hxL, rfl⟩)
        exact ⟨Sum.inr ⟨lab x, j⟩, hj⟩
    · rintro (j | ⟨i, j⟩) x hx
      · exact hLC hx.2
      · exact (Finset.mem_filter.1 (hsub i j hx)).1
    · rintro (j | ⟨i, j⟩) x hx y hy
      · exact hdiam₀ j x hx.1 y hy.1
      · exact hdiam i j x hx y hy
    · intro p t ht
      have hl : t.toLeft.card ≤ K := by
        refine hmul₀ p _ fun j hj => ?_
        obtain ⟨y, hy, hd⟩ := ht _ (Finset.mem_toLeft.1 hj)
        exact ⟨y, hy.1, by linarith⟩
      have hr : t.toRight.card ≤ K * n := by
        rcases t.toRight.eq_empty_or_nonempty with h0 | ⟨⟨i₀, j₀⟩, h0⟩
        · simp [h0]
        obtain ⟨y₀, hy₀, hd₀⟩ := ht _ (Finset.mem_toRight.1 h0)
        have hy₀' := Finset.mem_filter.1 (hsub i₀ j₀ hy₀)
        have hinj : Function.Injective (Sigma.mk i₀ : J i₀ → Σ i, J i) := sigma_mk_injective
        have hsubs : t.toRight ⊆ (t.toRight.preimage (Sigma.mk i₀) hinj.injOn).image (Sigma.mk i₀) := by
          rintro ⟨i, j⟩ hij
          obtain ⟨y, hy, hd⟩ := ht _ (Finset.mem_toRight.1 hij)
          have hy' := Finset.mem_filter.1 (hsub i j hy)
          have hii : i = i₀ := by
            rw [← hy'.2.2, ← hy₀'.2.2]
            exact hlab y hy'.1 hy'.2.1 y₀ hy₀'.1 hy₀'.2.1 (by linarith [dist_triangle_left y y₀ p])
          subst hii
          exact Finset.mem_image.2 ⟨j, Finset.mem_preimage.2 hij, rfl⟩
        refine (Finset.card_le_card hsubs).trans (Finset.card_image_le.trans (hmul i₀ p _ fun j hj => ?_))
        exact ht _ (Finset.mem_toRight.1 (Finset.mem_preimage.1 hj))
      rw [← Finset.card_toLeft_add_card_toRight, Nat.mul_succ]
      omega

/-- `(5/3)^n` exceeds `exp (n/2)`, in integers. -/
theorem cutsmh_card_lt {m n : ℕ} {E : ℝ} (hm : (m : ℝ) ≤ Real.exp E) (hE : 2 * E < n) : m * 3 ^ n < 5 ^ n := by
  have h1 : Real.exp (1 / 2) ≤ 5 / 3 := by
    have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    rw [h2]
    linarith [Real.exp_one_lt_d9]
  have h3 : (m : ℝ) < (5 / 3) ^ n := calc
    (m : ℝ) ≤ Real.exp E := hm
    _ < Real.exp (n * (1 / 2)) := Real.exp_lt_exp.2 (by linarith)
    _ = Real.exp (1 / 2) ^ n := Real.exp_nat_mul _ _
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h1 n
  rw [div_pow, lt_div_iff₀ (by positivity)] at h3
  exact_mod_cast h3

/-- **Measure halving from thin cuts.** -/
theorem memMH_of_hasThinCuts {X : Type u} [MetricSpace X] {Cp : ℝ} (hCp : 0 < Cp)
    (hpack : ∀ (x : X) (r : ℝ), 0 ≤ r → ∀ F : Finset X, (∀ y ∈ F, dist x y ≤ r) →
      (∀ y ∈ F, ∀ z ∈ F, y ≠ z → 1 ≤ dist y z) → (F.card : ℝ) ≤ Real.exp (Cp * (r + 1))) {κ R₁ : ℝ} {K : ℕ}
    (h : HasThinCuts X κ R₁ K) : MemMH X := by
  classical
  intro β C₁ hβ hC₁
  have hA1 : 1 ≤ (K : ℝ) * (4 * Cp * C₁ + 2) + 1 := by
    have : 0 ≤ (K : ℝ) * (4 * Cp * C₁ + 2) := by positivity
    linarith
  obtain ⟨r₁, hr₁, hexp⟩ := LayersAux.exists_rpow_le_exp _ β hA1 (by linarith)
  obtain ⟨r₂, -, hD⟩ := exists_le_scaleD (8 + 32 * max κ 0)
  refine ⟨1, 1, max r₁ (max r₂ |R₁|), one_pos, le_rfl, hr₁.trans (le_max_left _ _),
    fun R hR Δ hΔ hΔ' Y hYne hdiam π hπ hπ1 => ?_⟩
  have hRr₁ : r₁ ≤ R := (le_max_left _ _).trans hR
  have hRr₂ : r₂ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hRR₁ : R₁ ≤ R := (le_abs_self _).trans (((le_max_right _ _).trans (le_max_right _ _)).trans hR)
  have hR16 : 16 ≤ R := hr₁.trans hRr₁
  have hR0 : 0 < R := by linarith
  have hκ : 0 ≤ max κ 0 := le_max_right _ _
  have hΔ1 : (8 + 32 * max κ 0) * R ≤ Δ := by
    rw [one_mul] at hΔ
    exact (mul_le_mul_of_nonneg_right (hD R hRr₂) hR0.le).trans hΔ
  have hκR : κ * (8 * R) ≤ max κ 0 * (8 * R) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  have hκR0 : 0 ≤ max κ 0 * R := mul_nonneg hκ hR0.le
  have hΔ0 : 0 ≤ Δ := by nlinarith
  have hRβ : 1 ≤ R ^ β := Real.one_le_rpow (by linarith) (by linarith)
  obtain ⟨p, hp⟩ := hYne
  have : Nonempty X := ⟨p⟩
  have hle : ∀ a ∈ Y, ∀ b ∈ Y, dist a b ≤ Δ := fun a ha b hb =>
    (Metric.dist_le_diam_of_mem Y.finite_toSet.isBounded ha hb).trans hdiam
  obtain ⟨N, hNY, hsep, hcovN⟩ := LayersAux.exists_separated hR0.le Y
  choose! ν hνN hνd using hcovN
  have hNcard : (N.card : ℝ) ≤ Real.exp (Cp * (Δ + 1)) :=
    hpack p Δ hΔ0 N (fun y hy => hle p hp y (hNY hy))
      (fun y hy z hz hyz => (by linarith : (1 : ℝ) ≤ R).trans (hsep y hy z hz hyz))
  set n : ℕ := ⌈4 * Cp * C₁ * R ^ β⌉₊ + 1 with hn
  have hB0 : 0 ≤ 4 * Cp * C₁ * R ^ β := by positivity
  have hn1 : 4 * Cp * C₁ * R ^ β < n := by
    rw [hn]; push_cast
    linarith [Nat.le_ceil (4 * Cp * C₁ * R ^ β)]
  have hn2 : (n : ℝ) ≤ (4 * Cp * C₁ + 2) * R ^ β := by
    rw [hn]; push_cast
    linarith [Nat.ceil_lt_add_one hB0]
  have hNn : N.card * 3 ^ n < 5 ^ n := by
    refine cutsmh_card_lt hNcard (lt_of_le_of_lt ?_ hn1)
    have h1 : 1 ≤ C₁ * R ^ β := one_le_mul_of_one_le_of_one_le hC₁ hRβ
    have h2 : Cp * (Δ + 1) ≤ Cp * (2 * (C₁ * R ^ β)) := mul_le_mul_of_nonneg_left (by linarith) hCp.le
    linarith
  have hKn : (K * n : ℝ) ≤ Real.exp (1 * R / Real.log R ^ 2) := by
    rw [one_mul]
    refine le_trans ?_ (hexp R hRr₁)
    have h1 := mul_le_mul_of_nonneg_left hn2 (Nat.cast_nonneg (α := ℝ) K)
    linarith
  obtain ⟨J, V, hcov, -, hdV, hmul⟩ := cutsmh_iterate h (R := 8 * R) (by linarith) (by linarith) n N hNn
  have : Nonempty J := ⟨(hcov _ (hνN p hp)).choose⟩
  choose! jj hjj using hcov
  set Z : J → Set X := fun j => {y | y ∈ Y ∧ ν y ∈ V j} with hZ
  have huniv : mass Y π Set.univ = 1 := by simpa [mass] using hπ1
  obtain ⟨j, -, hpos, hlight⟩ := exists_light_of_multiplicity Y π hπ hπ1.le (Y.image fun y => jj (ν y))
    Set.univ Z (fun j => near (2 * R) (Z j)) (a := 1) (K := K * n) one_pos huniv.ge
    (fun y hy _ => ⟨jj (ν y), Finset.mem_image_of_mem _ hy, hy, hjj _ (hνN y hy)⟩)
    (fun y _ t _ ht => by
      have h1 := hmul y t fun j hj => by
        obtain ⟨y', ⟨hy', hV⟩, hd⟩ := ht j hj
        exact ⟨ν y', hV, by linarith [dist_triangle y y' (ν y'), hνd y' hy']⟩
      exact_mod_cast h1)
  have hZY : Z j ⊆ (Y : Set X) := fun y hy => hy.1
  have hY'Z : ((Y.filter (· ∈ Z j) : Finset X) : Set X) = Z j := by
    ext v; simpa using fun h => hZY h
  have hsum : ∑ v ∈ Y.filter (· ∈ Z j), π v = mass Y π (Z j) := (mass_eq_filter Y π (Z j)).symm
  refine ⟨Y.filter (· ∈ Z j), Finset.filter_subset _ _, by rwa [hsum], ?_, ?_⟩
  · rw [hY'Z]
    refine Metric.diam_le_of_forall_dist_le (by linarith) ?_
    rintro a ⟨ha, haV⟩ b ⟨hb, hbV⟩
    have h1 := hdV j _ haV _ hbV
    have h2 := hνd a ha
    have h3 := hνd b hb
    have h4 := dist_triangle4_right a b (ν a) (ν b)
    have h5 := dist_triangle4 a (ν a) (ν b) b
    rw [dist_comm (ν b) b] at h5
    linarith
  · rw [hsum, hY'Z, ← near_eq_cthickening (by linarith) (Y.finite_toSet.subset hZY)]
    rw [div_one] at hlight
    refine le_trans (le_of_eq ?_) (hlight.trans (mul_le_mul_of_nonneg_right hKn hpos.le))
    rw [mass_eq_filter]

end BaumConnesCAT0
