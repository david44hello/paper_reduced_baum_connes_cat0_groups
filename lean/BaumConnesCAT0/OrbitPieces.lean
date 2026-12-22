-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Contracting
public import BaumConnesCAT0.FiniteFamily
public import BaumConnesCAT0.Orbits
public import BaumConnesCAT0.QuasiIsometry
public import BaumConnesCAT0.TreeGraded

/-!
# Strongly contracting orbits of subgroups are undistorted
-/

@[expose] public section

namespace BaumConnesCAT0

namespace OrbitPiecesAux

variable {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X] [MulAction Γ X]

/-- Finitely many elements move `o` by at most `r`. -/
theorem finite_ball (hact : IsGeometricAction Γ X) (o : X) (r : ℝ) : {g : Γ | dist o (g • o) ≤ r}.Finite := by
  refine (hact.proper _ (isCompact_closedBall o (max r 0))).subset fun g hg => ?_
  refine ⟨g • o, ⟨o, Metric.mem_closedBall_self (le_max_right _ _), rfl⟩, ?_⟩
  rw [Metric.mem_closedBall, dist_comm]
  exact le_trans hg (le_max_left _ _)

omit [ProperSpace X] in
/-- The distance of two orbit points. -/
theorem dist_orbit (hact : IsGeometricAction Γ X) (o : X) (x y : Γ) :
    dist o ((x⁻¹ * y) • o) = dist (x • o) (y • o) := by
  rw [mul_smul, ← hact.isometric x o, smul_inv_smul]

end OrbitPiecesAux

variable {Γ X : Type*} [Group Γ] [MetricSpace X] [ProperSpace X] [MulAction Γ X]

/-- Orbits of cosets are closed. -/
theorem isClosed_orbitPiece (hact : IsGeometricAction Γ X) {k : ℕ} (H : Fin k → Subgroup Γ) (o : X) (i : Γ × Fin k) :
    IsClosed (orbitPiece H o i) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  have h1 : x ∈ closure (Metric.ball x 1 ∩ orbitPiece H o i) :=
    Metric.isOpen_ball.inter_closure ⟨Metric.mem_ball_self one_pos, hx⟩
  have hfin : (Metric.ball x 1 ∩ orbitPiece H o i).Finite := by
    refine ((OrbitPiecesAux.finite_ball hact o (dist o x + 1)).image fun g => g • o).subset ?_
    rintro y ⟨hy, h, -, rfl⟩
    refine ⟨i.1 * h, ?_, mul_smul _ _ _⟩
    change dist o ((i.1 * h) • o) ≤ dist o x + 1
    rw [mul_smul]
    have h2 := dist_triangle o x (i.1 • h • o)
    rw [Metric.mem_ball, dist_comm] at hy
    linarith
  rw [hfin.isClosed.closure_eq] at h1
  exact h1.2

/-- If the orbit `H o` is strongly contracting, then `H` is undistorted. -/
theorem orbit_undistorted (hX : IsCAT0 X) (hact : IsGeometricAction Γ X) (H : Subgroup Γ) {κ : Type*} [Finite κ]
    (Q : Group.Generators H κ) (o : X) {D₁ : ℝ} (hD₁ : 0 < D₁) (hcl : IsClosed {x : X | ∃ h ∈ H, x = h • o})
    (hcon : StronglyContracting D₁ {x : X | ∃ h ∈ H, x = h • o}) :
    ∃ L A : ℝ, 1 ≤ L ∧ 0 ≤ A ∧ ∀ h : H, (Q.wordLength h : ℝ) ≤ L * dist o ((h : Γ) • o) + A := by
  classical
  have hfin : {h : H | dist o ((h : Γ) • o) ≤ 14 * D₁ + 1}.Finite :=
    (OrbitPiecesAux.finite_ball hact o (14 * D₁ + 1)).preimage Subtype.val_injective.injOn
  set m : ℕ := 1 + hfin.toFinset.sup fun h => Q.wordLength h with hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hmF : ∀ h : H, dist o ((h : Γ) • o) ≤ 14 * D₁ + 1 → Q.wordLength h ≤ m := fun h hh => by
    have := Finset.le_sup (f := fun h => Q.wordLength h) (hfin.mem_toFinset.2 hh)
    omega
  refine ⟨m, 2 * m, hm1, by positivity, fun h => ?_⟩
  set d : ℝ := dist o ((h : Γ) • o) with hd
  have hd0 : 0 ≤ d := dist_nonneg
  obtain ⟨c, hc0, hcd, hc⟩ := hX.geodesic o ((h : Γ) • o)
  have hmem : ∀ i : ℕ, min (i : ℝ) d ∈ Set.Icc 0 d := fun i =>
    ⟨le_min (Nat.cast_nonneg _) hd0, min_le_right _ _⟩
  have hstep : ∀ i : ℕ, dist (c (min (i : ℝ) d)) (c (min ((i + 1 : ℕ) : ℝ) d)) ≤ 1 := fun i => by
    rw [hc _ (hmem i) _ (hmem (i + 1))]
    refine (abs_min_sub_min_le_max (i : ℝ) d ((i + 1 : ℕ) : ℝ) d).trans ?_
    push_cast
    simp
  have ho : o ∈ {x : X | ∃ h ∈ H, x = h • o} := ⟨1, H.one_mem, (one_smul _ _).symm⟩
  have hho : (h : Γ) • o ∈ {x : X | ∃ h ∈ H, x = h • o} := ⟨h, h.2, rfl⟩
  have hseg : ∀ i : ℕ, c (min (i : ℝ) d) ∈ seg o ((h : Γ) • o) := fun i => by
    have h1 := hc 0 ⟨le_rfl, hd0⟩ _ (hmem i)
    have h2 := hc _ (hmem i) d ⟨hd0, le_rfl⟩
    rw [hc0, zero_sub, abs_neg, abs_of_nonneg (hmem i).1] at h1
    rw [hcd, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hmem i).2)] at h2
    change dist o _ + dist _ ((h : Γ) • o) = d
    rw [h1, h2]
    ring
  have hnear : ∀ i : ℕ, ∃ y : H, dist (c (min (i : ℝ) d)) ((y : Γ) • o) ≤ 7 * D₁ := fun i => by
    obtain ⟨p, ⟨y, hy, rfl⟩, hyd⟩ := hcl.exists_infDist_eq_dist ⟨o, ho⟩ (c (min (i : ℝ) d))
    exact ⟨⟨y, hy⟩, hyd ▸ lem_3_2_2 hX hcl hD₁ hcon ho hho (hseg i)⟩
  have hchain : ∀ i : ℕ, ∀ y : H, dist (c (min (i : ℝ) d)) ((y : Γ) • o) ≤ 7 * D₁ →
      Q.wordLength y ≤ m * (i + 1) := by
    intro i
    induction i with
    | zero =>
      intro y hy
      rw [Nat.cast_zero, min_eq_left hd0, hc0] at hy
      rw [zero_add, mul_one]
      exact hmF y (by linarith)
    | succ i ih =>
      intro y hy
      obtain ⟨x, hx⟩ := hnear i
      have hxl := ih x hx
      have h1 : dist o (((x⁻¹ * y : H) : Γ) • o) ≤ 14 * D₁ + 1 := by
        rw [Subgroup.coe_mul, Subgroup.coe_inv, OrbitPiecesAux.dist_orbit hact]
        have h2 := dist_triangle4 ((x : Γ) • o) (c (min (i : ℝ) d)) (c (min ((i + 1 : ℕ) : ℝ) d)) ((y : Γ) • o)
        have h4 := hstep i
        rw [dist_comm] at hx
        linarith
      have h5 := Q.wordLength_mul_le x (x⁻¹ * y)
      rw [mul_inv_cancel_left] at h5
      have h6 := hmF _ h1
      calc Q.wordLength y ≤ m * (i + 1) + m := h5.trans (Nat.add_le_add hxl h6)
        _ = m * (i + 1 + 1) := by ring
  have hlast := hchain ⌈d⌉₊ h (by rw [min_eq_right (Nat.le_ceil d), hcd, dist_self]; positivity)
  have h1 : (Q.wordLength h : ℝ) ≤ m * (⌈d⌉₊ + 1) := by exact_mod_cast hlast
  have h2 : (⌈d⌉₊ : ℝ) + 1 ≤ d + 2 := by linarith [Nat.ceil_lt_add_one hd0]
  calc (Q.wordLength h : ℝ) ≤ m * (⌈d⌉₊ + 1) := h1
    _ ≤ m * (d + 2) := mul_le_mul_of_nonneg_left h2 (by linarith)
    _ = m * d + 2 * m := by ring

/-- If the subgroups `H j`, with word metrics, belong to `C_ODH`, and if the orbits of their cosets are strongly contracting,
then these orbits belong uniformly to `C_ODH`. -/
theorem uniformODH_orbitPiece (hX : IsCAT0 X) (hact : IsGeometricAction Γ X) {k : ℕ} (H : Fin k → Subgroup Γ)
    {κ : Fin k → Type*} [∀ j, Finite (κ j)] (Q : ∀ j, Group.Generators (H j) (κ j))
    (hQ : ∀ j, MemODH (WordSpace (Q j))) (o : X) {D₁ : ℝ} (hD₁ : 0 < D₁)
    (hcon : ∀ i, StronglyContracting D₁ (orbitPiece H o i)) : UniformODH fun i => orbitPiece H o i := by
  classical
  have hpiece : ∀ j, orbitPiece H o (1, j) = {x : X | ∃ h ∈ H j, x = h • o} := fun j => by
    ext x
    simp [orbitPiece]
  have hund : ∀ j, ∃ L A : ℝ, 1 ≤ L ∧ 0 ≤ A ∧ ∀ h : H j,
      ((Q j).wordLength h : ℝ) ≤ L * dist o ((h : Γ) • o) + A := fun j =>
    orbit_undistorted hX hact (H j) (Q j) o hD₁ (hpiece j ▸ isClosed_orbitPiece hact H o (1, j))
      (hpiece j ▸ hcon (1, j))
  choose L A hL hA hund using hund
  have hlip : ∀ j, ∃ M : ℝ, 1 ≤ M ∧ ∀ h : H j, dist o ((h : Γ) • o) ≤ M * (Q j).wordLength h := fun j =>
    OrbitsAux.exists_orbit_lipschitz (Q j) (fun h x y => hact.isometric (h : Γ) x y) o
  choose M hM1 hM using hlip
  have hterm : ∀ j, 0 ≤ L j + M j := fun j => by linarith [hL j, hM1 j]
  have hLsum : ∀ j, L j + M j ≤ ∑ j, (L j + M j) := fun j =>
    Finset.single_le_sum (f := fun j => L j + M j) (fun j _ => hterm j) (Finset.mem_univ j)
  have hAsum : ∀ j, A j ≤ ∑ j, A j := fun j =>
    Finset.single_le_sum (f := A) (fun j _ => hA j) (Finset.mem_univ j)
  have hL1 : 1 ≤ 1 + ∑ j, (L j + M j) := by
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hterm j]
  have hA0 : 0 ≤ ∑ j, A j := Finset.sum_nonneg fun j _ => hA j
  refine UniformODH.of_isQIEmbedding (uniformODH_of_finite hQ) hL1 hA0 fun i => ?_
  obtain ⟨g, j⟩ := i
  have hrep : ∀ x : orbitPiece H o (g, j), ∃ h : H j, (x : X) = g • (h : Γ) • o := fun x => by
    obtain ⟨x, h, hh, rfl⟩ := x
    exact ⟨⟨h, hh⟩, rfl⟩
  choose r hr using hrep
  refine ⟨j, fun x => WordSpace.of (Q j) (r x), hL1, hA0, fun x y => ?_⟩
  have hxy : dist x y = dist o (((r x)⁻¹ * r y : H j) • o) := by
    rw [Subtype.dist_eq, hr x, hr y, hact.isometric]
    exact (OrbitPiecesAux.dist_orbit hact o (r x : Γ) (r y : Γ)).symm
  rw [WordSpace.dist_of, hxy]
  set z : H j := (r x)⁻¹ * r y
  have h1 : dist o (z • o) ≤ M j * (Q j).wordLength z := hM j z
  have h2 : ((Q j).wordLength z : ℝ) ≤ L j * dist o (z • o) + A j := hund j z
  have hw : (0 : ℝ) ≤ (Q j).wordLength z := Nat.cast_nonneg _
  have hd : 0 ≤ dist o (z • o) := dist_nonneg
  constructor
  · have h3 : M j * ((Q j).wordLength z : ℝ) ≤ (1 + ∑ j, (L j + M j)) * (Q j).wordLength z :=
      mul_le_mul_of_nonneg_right (by linarith [hLsum j, hL j]) hw
    have h4 : (1 + ∑ j, (L j + M j))⁻¹ * dist o (z • o) ≤ (Q j).wordLength z := by
      rw [inv_mul_le_iff₀ (by linarith)]
      exact h1.trans h3
    linarith
  · have h3 : L j * dist o (z • o) ≤ (1 + ∑ j, (L j + M j)) * dist o (z • o) :=
      mul_le_mul_of_nonneg_right (by linarith [hLsum j, hM1 j]) hd
    linarith [hAsum j]

end BaumConnesCAT0
