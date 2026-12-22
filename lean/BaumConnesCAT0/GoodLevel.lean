-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Paths

/-!
# A good level

This is Lemma 3.1 of Ma, Tiwari and Yu, with explicit dependence on the radius `B` of the ball that contains the
path. By the strong convexity of the squared distance some level `j ≤ J` has short steps between the dyadic
midpoints of consecutive blocks.
-/

@[expose] public section

namespace BaumConnesCAT0

open DPath

variable {X V : Type*} [PseudoMetricSpace X] {mid : X → X → X} {pt : V → X}

/-- The sum of `F` over the paired halves of all blocks of level `l + 1`. -/
def pairSum (l : ℕ) (F : ∀ L, DPath V L → DPath V L → ℝ) : (L : ℕ) → DPath V L → ℝ
  | 0, _ => 0
  | L + 1, p => if l = L then F L p.1 p.2 else pairSum l F L p.1 + pairSum l F L p.2

/-- The distance of the dyadic midpoints of two paths. -/
def cdist (mid : X → X → X) (pt : V → X) (L : ℕ) (p q : DPath V L) : ℝ :=
  dist (center mid pt L p) (center mid pt L q)

theorem pairSum_nonneg (l : ℕ) {F : ∀ L, DPath V L → DPath V L → ℝ} (hF : ∀ L p q, 0 ≤ F L p q) (L : ℕ)
    (p : DPath V L) : 0 ≤ pairSum l F L p := by
  induction L with
  | zero => exact le_rfl
  | succ L ih =>
    rw [pairSum]; split_ifs
    · exact hF _ _ _
    · exact add_nonneg (ih _) (ih _)

theorem energy_le (hmid : IsMidpointMap mid) (o : X) {B : ℝ} (L : ℕ) (p : DPath V L)
    (hp : p.All fun v => dist o (pt v) ≤ B) :
    ∑ l ∈ Finset.range L, 2 ^ l / 2 * pairSum l (fun L p q => cdist mid pt L p q ^ 2) L p +
      2 ^ L * dist o (center mid pt L p) ^ 2 ≤ 2 ^ L * B ^ 2 := by
  induction L with
  | zero =>
    have h : dist o (pt p) ≤ B := hp
    simpa [center] using pow_le_pow_left₀ dist_nonneg h 2
  | succ L ih =>
    have h1 := ih p.1 hp.1
    have h2 := ih p.2 hp.2
    have h3 := hmid (center mid pt L p.1) (center mid pt L p.2) o
    have h4 : ∀ l ∈ Finset.range L, (2 : ℝ) ^ l / 2 * pairSum l (fun L p q => cdist mid pt L p q ^ 2) (L + 1) p =
        2 ^ l / 2 * pairSum l (fun L p q => cdist mid pt L p q ^ 2) L p.1 +
          2 ^ l / 2 * pairSum l (fun L p q => cdist mid pt L p q ^ 2) L p.2 := fun l hl => by
      rw [pairSum, ite_eq_right (Finset.mem_range.1 hl).ne]; ring
    rw [Finset.sum_range_succ, Finset.sum_congr rfl h4, Finset.sum_add_distrib, pairSum, ite_eq_left rfl]
    have h5 : (0 : ℝ) < 2 ^ L := by positivity
    have h6 := mul_le_mul_of_nonneg_left h3 h5.le
    simp only [center, cdist, pow_succ (2 : ℝ) L] at *
    linarith

theorem pairSum_sq_le (l L : ℕ) (hl : l < L) (p : DPath V L) :
    pairSum l (cdist mid pt) L p ^ 2 ≤
      2 ^ (L - 1 - l) * pairSum l (fun L p q => cdist mid pt L p q ^ 2) L p := by
  induction L with
  | zero => omega
  | succ L ih =>
    rw [pairSum, pairSum]
    rcases eq_or_ne l L with rfl | h
    · simp
    · have hlL : l < L := by omega
      rw [ite_eq_right h, ite_eq_right h]
      have h1 := ih hlL p.1
      have h2 := ih hlL p.2
      have h3 : L + 1 - 1 - l = (L - 1 - l) + 1 := by omega
      rw [h3, pow_succ (2 : ℝ)]
      nlinarith [sq_nonneg (pairSum l (cdist mid pt) L p.1 - pairSum l (cdist mid pt) L p.2)]

theorem firstQ_self {Y : Type*} (j : ℕ) (q : ∀ l, DPath V l → Y) (p : DPath V j) : firstQ j q j p = q j p := by
  cases j with
  | zero => rfl
  | succ j => rw [firstQ, ite_eq_left le_rfl]

theorem lastQ_self {Y : Type*} (j : ℕ) (q : ∀ l, DPath V l → Y) (p : DPath V j) : lastQ j q j p = q j p := by
  cases j with
  | zero => rfl
  | succ j => rw [lastQ, ite_eq_left le_rfl]

theorem chain_self {Y : Type*} (j : ℕ) (q : ∀ l, DPath V l → Y) (d : Y → Y → ℝ) (p : DPath V j) :
    chain j q d j p = 0 := by
  cases j with
  | zero => rfl
  | succ j => rw [chain, ite_eq_left le_rfl]

/-- The steps between the midpoints of the blocks are bounded by walking around the tree of midpoints. -/
theorem chain_center_le (hmid : IsMidpointMap mid) (j L : ℕ) (hjL : j ≤ L) (p : DPath V L) :
    chain j (center mid pt) dist L p + dist (center mid pt L p) (firstQ j (center mid pt) L p) +
      dist (center mid pt L p) (lastQ j (center mid pt) L p) ≤
        2 * ∑ l ∈ Finset.Ico j L, pairSum l (cdist mid pt) L p := by
  induction L with
  | zero =>
    obtain rfl : j = 0 := by omega
    simp [chain, firstQ, lastQ]
  | succ L ih =>
    rcases Nat.lt_or_ge L j with h | h
    · obtain rfl : j = L + 1 := by omega
      simp [chain_self, firstQ_self, lastQ_self]
    · have hn : ¬ L + 1 ≤ j := by omega
      have h1 := ih h p.1
      have h2 := ih h p.2
      have h4 : ∀ l ∈ Finset.Ico j L, pairSum l (cdist mid pt) (L + 1) p =
          pairSum l (cdist mid pt) L p.1 + pairSum l (cdist mid pt) L p.2 := fun l hl => by
        rw [pairSum, ite_eq_right (Finset.mem_Ico.1 hl).2.ne]
      rw [Finset.sum_Ico_succ_top h, Finset.sum_congr rfl h4, Finset.sum_add_distrib, pairSum, ite_eq_left rfl,
        chain, firstQ, lastQ, ite_eq_right hn, ite_eq_right hn, ite_eq_right hn]
      set c₁ := center mid pt L p.1 with hc₁
      set c₂ := center mid pt L p.2 with hc₂
      have hc : center mid pt (L + 1) p = mid c₁ c₂ := rfl
      have hcd : cdist mid pt L p.1 p.2 = dist c₁ c₂ := rfl
      have m1 : dist c₁ (mid c₁ c₂) ≤ dist c₁ c₂ / 2 := by
        have := hmid c₁ c₂ c₁
        rw [dist_self] at this
        refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
        nlinarith
      have m2 : dist c₂ (mid c₁ c₂) ≤ dist c₁ c₂ / 2 := by
        have := hmid c₁ c₂ c₂
        rw [dist_self, dist_comm c₂ c₁] at this
        refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
        nlinarith
      rw [hc, hcd]
      have t1 := dist_triangle (mid c₁ c₂) c₁ (firstQ j (center mid pt) L p.1)
      have t2 := dist_triangle (mid c₁ c₂) c₂ (lastQ j (center mid pt) L p.2)
      have t3 := dist_triangle4 (lastQ j (center mid pt) L p.1) c₁ c₂ (firstQ j (center mid pt) L p.2)
      rw [dist_comm (mid c₁ c₂) c₁] at t1
      rw [dist_comm (mid c₁ c₂) c₂] at t2
      rw [dist_comm (lastQ j (center mid pt) L p.1) c₁] at t3
      linarith

theorem sum_two_pow_le (n : ℕ) : ∑ j ∈ Finset.Icc 1 n, (2 : ℝ) ^ j ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    calc _ ≤ (2 : ℝ) ^ (n + 1) + 2 ^ (n + 1) := by linarith
      _ = _ := by ring

theorem sum_ratio_le (J L : ℕ) :
    ∑ l ∈ Finset.Ico 1 L, ((2 : ℝ) ^ min J l / 2 ^ l) ^ 2 ≤ (J : ℝ) + 1 := by
  have key : ∀ n : ℕ, ∑ l ∈ Finset.Ico 1 (J + 1 + n), ((2 : ℝ) ^ min J l / 2 ^ l) ^ 2 ≤ (J : ℝ) + 1 - (1 / 4) ^ n := by
    intro n
    induction n with
    | zero =>
      have h : ∀ l ∈ Finset.Ico 1 (J + 1 + 0), ((2 : ℝ) ^ min J l / 2 ^ l) ^ 2 = 1 := fun l hl => by
        have := Finset.mem_Ico.1 hl
        rw [min_eq_right (by omega), div_self (by positivity), one_pow]
      rw [Finset.sum_congr rfl h]; simp
    | succ n ih =>
      rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), min_eq_left (by omega)]
      have h : ((2 : ℝ) ^ J / 2 ^ (J + 1 + n)) ^ 2 = (1 / 4) ^ (n + 1) := by
        rw [show J + 1 + n = J + (n + 1) by ring, pow_add, div_mul_eq_div_div, div_self (by positivity), div_pow,
          one_pow, ← pow_mul, mul_comm, pow_mul, one_div, one_div, inv_pow]
        norm_num
      have h2 : (1 / 4 : ℝ) ^ n = 4 * (1 / 4) ^ (n + 1) := by rw [pow_succ]; ring
      have h3 : (0 : ℝ) < (1 / 4) ^ (n + 1) := by positivity
      rw [h]; linarith
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Ico_subset_Ico_right (by omega : L ≤ J + 1 + L)) fun _ _ _ => sq_nonneg _) ((key L).trans ?_)
  have : (0 : ℝ) < (1 / 4) ^ L := by positivity
  linarith

/-- **A good level** (Lemma 3.1 of Ma, Tiwari and Yu). For a path with `2^L` vertices in the ball of radius `B`
and for `1 ≤ J ≤ L`, some level `1 ≤ j ≤ J` has total step length at most `8 B 2^(L-j) / √J` between the dyadic
midpoints of its consecutive blocks. -/
theorem exists_good_level (hmid : IsMidpointMap mid) (o : X) {B : ℝ} (hB : 0 ≤ B) {J L : ℕ} (hJ : 1 ≤ J)
    (p : DPath V L) (hp : p.All fun v => dist o (pt v) ≤ B) :
    ∃ j, 1 ≤ j ∧ j ≤ J ∧ (j ≤ L → chain j (center mid pt) dist L p ≤ 8 * B * 2 ^ (L - j) / √J) := by
  set x : ℕ → ℝ := fun l => pairSum l (cdist mid pt) L p with hx
  have hx0 : ∀ l, 0 ≤ x l := fun l => pairSum_nonneg l (fun _ _ _ => dist_nonneg) L p
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  -- the energy bounds the weighted squares
  have henergy : ∑ l ∈ Finset.Ico 1 L, (2 ^ l * x l) ^ 2 ≤ (2 ^ L * B) ^ 2 := by
    have h1 := energy_le (pt := pt) hmid o L p hp
    have h2 : ∑ l ∈ Finset.Ico 1 L, (2 ^ l * x l) ^ 2 ≤ 2 ^ L *
        ∑ l ∈ Finset.range L, 2 ^ l / 2 * pairSum l (fun L p q => cdist mid pt L p q ^ 2) L p := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun l hl => ?_) (Finset.sum_le_sum_of_subset_of_nonneg
        (fun l hl => Finset.mem_range.2 (Finset.mem_Ico.1 hl).2) fun l _ _ => ?_)
      · have hlL := (Finset.mem_Ico.1 hl).2
        have h3 := pairSum_sq_le (mid := mid) (pt := pt) l L hlL p
        have h4 : (2 : ℝ) ^ L * (2 ^ l / 2) = (2 ^ l) ^ 2 * 2 ^ (L - 1 - l) := by
          have : L = l + (L - 1 - l) + 1 := by omega
          conv_lhs => rw [this]
          rw [pow_succ, pow_add]; ring
        rw [← mul_assoc, h4, mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      · exact mul_nonneg (by positivity)
          (mul_nonneg (by positivity) (pairSum_nonneg l (fun _ _ _ => sq_nonneg _) L p))
    have h5 : (0 : ℝ) ≤ 2 ^ L * dist o (center mid pt L p) ^ 2 := by positivity
    calc _ ≤ _ := h2
      _ ≤ 2 ^ L * (2 ^ L * B ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  -- the sum over all levels
  have hsum : ∑ j ∈ Finset.Icc 1 J, 2 ^ j * ∑ l ∈ Finset.Ico j L, x l ≤ 4 * B * 2 ^ L * √J := by
    have h1 : ∑ j ∈ Finset.Icc 1 J, 2 ^ j * ∑ l ∈ Finset.Ico j L, x l =
        ∑ l ∈ Finset.Ico 1 L, x l * ∑ j ∈ Finset.Icc 1 (min J l), (2 : ℝ) ^ j := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm' (t' := Finset.Ico 1 L) (s' := fun l => Finset.Icc 1 (min J l))]
      · exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
      · intro j l
        simp only [Finset.mem_Icc, Finset.mem_Ico, le_min_iff]; omega
    have h2 : ∑ l ∈ Finset.Ico 1 L, x l * ∑ j ∈ Finset.Icc 1 (min J l), (2 : ℝ) ^ j ≤
        ∑ l ∈ Finset.Ico 1 L, (2 * (2 ^ min J l / 2 ^ l)) * (2 ^ l * x l) := by
      refine Finset.sum_le_sum fun l _ => ?_
      calc x l * ∑ j ∈ Finset.Icc 1 (min J l), (2 : ℝ) ^ j ≤ x l * 2 ^ (min J l + 1) :=
            mul_le_mul_of_nonneg_left (sum_two_pow_le _) (hx0 l)
        _ = _ := by rw [pow_succ]; field_simp
    rw [h1]
    refine h2.trans (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    have h3 : ∑ l ∈ Finset.Ico 1 L, (2 * ((2 : ℝ) ^ min J l / 2 ^ l)) ^ 2 ≤ 4 * ((J : ℝ) + 1) := by
      simp_rw [mul_pow]
      rw [← Finset.mul_sum]
      have := sum_ratio_le J L
      norm_num; linarith
    have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    calc _ ≤ 4 * ((J : ℝ) + 1) * (2 ^ L * B) ^ 2 :=
          mul_le_mul h3 henergy (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ ≤ 16 * J * (2 ^ L * B) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = (4 * B * 2 ^ L * √J) ^ 2 := by
          have := Real.sq_sqrt hJ0.le
          rw [show (4 * B * 2 ^ L * √(J : ℝ)) ^ 2 = 16 * √(J : ℝ) ^ 2 * (2 ^ L * B) ^ 2 by ring, this]
  -- some level is at most the average
  obtain ⟨j, hj, hle⟩ : ∃ j ∈ Finset.Icc 1 J, 2 ^ j * ∑ l ∈ Finset.Ico j L, x l ≤ 4 * B * 2 ^ L / √J := by
    refine Finset.exists_le_of_sum_le ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hJ⟩⟩ (hsum.trans (le_of_eq ?_))
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
    have h1 : √(J : ℝ) ≠ 0 := (Real.sqrt_pos.2 hJ0).ne'
    field_simp
    rw [Real.sq_sqrt hJ0.le]
  rw [Finset.mem_Icc] at hj
  refine ⟨j, hj.1, hj.2, fun hjL => ?_⟩
  have h1 := chain_center_le (pt := pt) hmid j L hjL p
  have h2 : ∑ l ∈ Finset.Ico j L, x l ≤ 4 * B * 2 ^ (L - j) / √J := by
    have h3 : (2 : ℝ) ^ L = 2 ^ j * 2 ^ (L - j) := by rw [← pow_add]; congr 1; omega
    have h4 : (0 : ℝ) < 2 ^ j := by positivity
    rw [h3] at hle
    have h5 : 4 * B * (2 ^ j * 2 ^ (L - j)) / √(J : ℝ) = 2 ^ j * (4 * B * 2 ^ (L - j) / √J) := by ring
    rw [h5] at hle
    exact le_of_mul_le_mul_left hle h4
  have h3 := dist_nonneg (x := center mid pt L p) (y := firstQ j (center mid pt) L p)
  have h4 := dist_nonneg (x := center mid pt L p) (y := lastQ j (center mid pt) L p)
  calc chain j (center mid pt) dist L p ≤ 2 * (4 * B * 2 ^ (L - j) / √J) := by linarith
    _ = _ := by ring

end BaumConnesCAT0
