-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.RationalAngles
public import BaumConnesCAT0.FourManifold

/-!
# An example for Theorem 5.7: the plane tiled by unit squares

All hypotheses of Theorem 5.7 on the space, the complex and the action hold together for the plane with the unit squares and
the translations by integer vectors.
-/

@[expose] public section

namespace BaumConnesCAT0

namespace SquareTilingAux

open Complex

/-- The lattice point `m + n i`. -/
def pt (p : ℤ × ℤ) : ℂ := ⟨p.1, p.2⟩

/-- The second end of an edge: the edge `(p, false)` is horizontal, and the edge `(p, true)` is vertical. -/
def ept : (ℤ × ℤ) × Bool → ℂ
  | (p, false) => ⟨p.1 + 1, p.2⟩
  | (p, true) => ⟨p.1, p.2 + 1⟩

/-- The closed unit square with lower left corner `p`. -/
def sq (p : ℤ × ℤ) : Set ℂ := Set.Icc (p.1 : ℝ) (p.1 + 1) ×ℂ Set.Icc (p.2 : ℝ) (p.2 + 1)

theorem mem_sq {p : ℤ × ℤ} {z : ℂ} : z ∈ sq p ↔ ((p.1 : ℝ) ≤ z.re ∧ z.re ≤ p.1 + 1) ∧ (p.2 : ℝ) ≤ z.im ∧ z.im ≤ p.2 + 1 :=
  Iff.rfl

theorem mem_interior_sq {p : ℤ × ℤ} {z : ℂ} :
    z ∈ interior (sq p) ↔ ((p.1 : ℝ) < z.re ∧ z.re < p.1 + 1) ∧ (p.2 : ℝ) < z.im ∧ z.im < p.2 + 1 := by
  rw [sq, interior_reProdIm, interior_Icc, interior_Icc]
  rfl

theorem mem_seg_iff {x y z : ℂ} : z ∈ seg x y ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = x + t • (y - x) := by
  change dist x z + dist z y = dist x y ↔ _
  rw [dist_add_dist_eq_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht.1, ht.2, by rw [AffineMap.lineMap_apply_module']; abel⟩
  · rintro ⟨t, h0, h1, rfl⟩
    exact ⟨t, ⟨h0, h1⟩, by rw [AffineMap.lineMap_apply_module']; abel⟩

theorem mem_edge_false {p : ℤ × ℤ} {z : ℂ} :
    z ∈ seg (pt p) (ept (p, false)) ↔ ((p.1 : ℝ) ≤ z.re ∧ z.re ≤ p.1 + 1) ∧ z.im = p.2 := by
  rw [mem_seg_iff]
  constructor
  · rintro ⟨t, h0, h1, rfl⟩
    simp [pt, ept, h0, h1]
  · rintro ⟨⟨h0, h1⟩, h2⟩
    exact ⟨z.re - p.1, by linarith, by linarith, by apply Complex.ext <;> simp [pt, ept, h2]⟩

theorem mem_edge_true {p : ℤ × ℤ} {z : ℂ} :
    z ∈ seg (pt p) (ept (p, true)) ↔ z.re = p.1 ∧ (p.2 : ℝ) ≤ z.im ∧ z.im ≤ p.2 + 1 := by
  rw [mem_seg_iff]
  constructor
  · rintro ⟨t, h0, h1, rfl⟩
    simp [pt, ept, h0, h1]
  · rintro ⟨h2, h0, h1⟩
    exact ⟨z.im - p.2, by linarith, by linarith, by apply Complex.ext <;> simp [pt, ept, h2]⟩

theorem finite_box (r : ℝ) : {p : ℤ × ℤ | (|(p.1 : ℝ)| ≤ r) ∧ |(p.2 : ℝ)| ≤ r}.Finite := by
  refine ((Set.finite_Icc (-⌊r⌋) ⌊r⌋).prod (Set.finite_Icc (-⌊r⌋) ⌊r⌋)).subset ?_
  rintro ⟨m, n⟩ ⟨h1, h2⟩
  have key : ∀ k : ℤ, |(k : ℝ)| ≤ r → k ∈ Set.Icc (-⌊r⌋) ⌊r⌋ := fun k hk => by
    have h3 : |k| ≤ ⌊r⌋ := Int.le_floor.2 (by exact_mod_cast hk)
    exact abs_le.1 h3
  exact ⟨key m h1, key n h2⟩

theorem exists_bound {K : Set ℂ} (hK : IsCompact K) : ∃ r : ℝ, ∀ z ∈ K, |z.re| ≤ r ∧ |z.im| ≤ r := by
  obtain ⟨r, hr⟩ := hK.isBounded.exists_norm_le
  exact ⟨r, fun z hz => ⟨(abs_re_le_norm z).trans (hr z hz), (abs_im_le_norm z).trans (hr z hz)⟩⟩

theorem sq_eq_convexHull (p : ℤ × ℤ) : ∃ s : Finset ℂ, sq p = convexHull ℝ (s : Set ℂ) := by
  classical
  refine ⟨{⟨p.1, p.2⟩, ⟨p.1, p.2 + 1⟩, ⟨p.1 + 1, p.2⟩, ⟨p.1 + 1, p.2 + 1⟩}, ?_⟩
  have h : ((({⟨p.1, p.2⟩, ⟨p.1, p.2 + 1⟩, ⟨p.1 + 1, p.2⟩, ⟨p.1 + 1, p.2 + 1⟩} : Finset ℂ)) : Set ℂ) =
      ({(p.1 : ℝ), (p.1 : ℝ) + 1} : Set ℝ) ×ℂ ({(p.2 : ℝ), (p.2 : ℝ) + 1} : Set ℝ) := by
    ext z
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, mem_reProdIm,
      Complex.ext_iff]
    tauto
  rw [h, convexHull_reProdIm, convexHull_pair, convexHull_pair, segment_eq_Icc (by linarith), segment_eq_Icc (by linarith)]
  rfl

/-- The four edges of a square. -/
def sqBd (p : ℤ × ℤ) : Set ((ℤ × ℤ) × Bool) :=
  {(p, false), ((p.1, p.2 + 1), false), (p, true), ((p.1 + 1, p.2), true)}

theorem mem_frontier_sq {p : ℤ × ℤ} {z : ℂ} : z ∈ frontier (sq p) ↔ z ∈ ⋃ e ∈ sqBd p, seg (pt e.1) (ept e) := by
  have hc : IsClosed (sq p) := isClosed_Icc.reProdIm isClosed_Icc
  rw [hc.frontier_eq, Set.mem_sdiff, mem_interior_sq, mem_sq]
  simp only [sqBd, Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff, exists_prop, exists_eq_or_imp, exists_eq_left,
    mem_edge_false, mem_edge_true, Int.cast_add, Int.cast_one]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
    rcases h1.eq_or_lt with h1' | h1'
    · exact Or.inr (Or.inr (Or.inl ⟨h1'.symm, h3, h4⟩))
    rcases h2.eq_or_lt with h2' | h2'
    · exact Or.inr (Or.inr (Or.inr ⟨h2', h3, h4⟩))
    rcases h3.eq_or_lt with h3' | h3'
    · exact Or.inl ⟨⟨h1, h2⟩, h3'.symm⟩
    rcases h4.eq_or_lt with h4' | h4'
    · exact Or.inr (Or.inl ⟨⟨h1, h2⟩, h4'⟩)
    exact absurd ⟨⟨h1', h2'⟩, h3', h4'⟩ h5
  · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨⟨⟨h1, h2⟩, by linarith, by linarith⟩, fun h => by linarith [h.2.1]⟩
    · exact ⟨⟨⟨h1, h2⟩, by linarith, by linarith⟩, fun h => by linarith [h.2.2]⟩
    · exact ⟨⟨⟨by linarith, by linarith⟩, h2, h3⟩, fun h => by linarith [h.1.1]⟩
    · exact ⟨⟨⟨by linarith, by linarith⟩, h2, h3⟩, fun h => by linarith [h.1.2]⟩

/-- Two integers with overlapping open and closed unit intervals are equal. -/
theorem int_eq {m k : ℤ} {t : ℝ} (h1 : (m : ℝ) < t) (h2 : t < m + 1) (h3 : (k : ℝ) ≤ t) (h4 : t ≤ k + 1) : k = m := by
  have h5 : (k : ℝ) < m + 1 := h3.trans_lt h2
  have h6 : (m : ℝ) < k + 1 := h1.trans_le h4
  have h7 : k < m + 1 := by exact_mod_cast h5
  have h8 : m < k + 1 := by exact_mod_cast h6
  omega

/-- No integer lies in an open unit interval. -/
theorem int_ne {m k : ℤ} {t : ℝ} (h1 : (m : ℝ) < t) (h2 : t < m + 1) (h3 : t = k) : False := by
  subst h3
  have h7 : k < m + 1 := by exact_mod_cast h2
  have h8 : m < k := by exact_mod_cast h1
  omega

/-- The plane tiled by unit squares. -/
def tiling : PolygonalComplex ℂ where
  vertex := Set.range pt
  Edge := (ℤ × ℤ) × Bool
  fst e := pt e.1
  snd := ept
  Cell := ℤ × ℤ
  poly := sq
  chart _ := id
  bd := sqBd
  fst_mem e := ⟨e.1, rfl⟩
  snd_mem := by
    rintro ⟨p, _ | _⟩
    · exact ⟨(p.1 + 1, p.2), by simp [pt, ept]⟩
    · exact ⟨(p.1, p.2 + 1), by simp [pt, ept]⟩
  fst_ne_snd := by
    rintro ⟨p, _ | _⟩ h
    · simpa [pt, ept] using congrArg Complex.re h
    · simpa [pt, ept] using congrArg Complex.im h
  polygon p := by
    refine ⟨sq_eq_convexHull p, ⟨p.1 + 1 / 2, p.2 + 1 / 2⟩, mem_interior_sq.2 ?_⟩
    norm_num
  isometric _ _ _ _ _ := rfl
  boundary p := by
    rw [Set.image_id]
    exact Set.ext fun z => mem_frontier_sq
  covers z := Or.inr (Or.inr ⟨(⌊z.re⌋, ⌊z.im⌋), z, mem_sq.2 ⟨⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩,
    Int.floor_le _, (Int.lt_floor_add_one _).le⟩, rfl⟩)
  open_edge := by
    rintro ⟨p, _ | _⟩ z hz h1 h2
    · obtain ⟨⟨h3, h4⟩, h5⟩ := mem_edge_false.1 hz
      have h3' : (p.1 : ℝ) < z.re := h3.lt_of_ne fun h => h1 (Complex.ext h.symm h5)
      have h4' : z.re < p.1 + 1 := h4.lt_of_ne fun h => h2 (Complex.ext h h5)
      refine ⟨?_, ?_⟩
      · rintro ⟨k, rfl⟩
        exact int_ne h3' h4' rfl
      · rintro ⟨k, _ | _⟩ hk
        · obtain ⟨⟨h6, h7⟩, h8⟩ := mem_edge_false.1 hk
          have h9 : k.1 = p.1 := int_eq h3' h4' h6 h7
          have h10 : k.2 = p.2 := by exact_mod_cast h8.symm.trans h5
          rw [Prod.ext h9 h10]
        · exact (int_ne h3' h4' (mem_edge_true.1 hk).1).elim
    · obtain ⟨h5, h3, h4⟩ := mem_edge_true.1 hz
      have h3' : (p.2 : ℝ) < z.im := h3.lt_of_ne fun h => h1 (Complex.ext h5 h.symm)
      have h4' : z.im < p.2 + 1 := h4.lt_of_ne fun h => h2 (Complex.ext h5 h)
      refine ⟨?_, ?_⟩
      · rintro ⟨k, rfl⟩
        exact int_ne h3' h4' rfl
      · rintro ⟨k, _ | _⟩ hk
        · exact (int_ne h3' h4' (mem_edge_false.1 hk).2).elim
        · obtain ⟨h8, h6, h7⟩ := mem_edge_true.1 hk
          have h9 : k.2 = p.2 := int_eq h3' h4' h6 h7
          have h10 : k.1 = p.1 := by exact_mod_cast h8.symm.trans h5
          rw [Prod.ext h10 h9]
  open_cell := by
    rintro p _ ⟨z, hz, rfl⟩
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_interior_sq.1 hz
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨k, hk⟩
      exact int_ne h1 h2 (congrArg Complex.re hk).symm
    · rintro ⟨k, _ | _⟩ hk
      · exact int_ne h3 h4 (mem_edge_false.1 hk).2
      · exact int_ne h1 h2 (mem_edge_true.1 hk).1
    · rintro k ⟨w, hw, hwz⟩
      obtain rfl : w = z := hwz
      obtain ⟨⟨h5, h6⟩, h7, h8⟩ := mem_sq.1 hw
      exact Prod.ext (int_eq h1 h2 h5 h6) (int_eq h3 h4 h7 h8)
  locally_finite K hK := by
    obtain ⟨r, hr⟩ := exists_bound hK
    have key : ∀ (k : ℤ) (t : ℝ), |t| ≤ r → (k : ℝ) ≤ t → t ≤ k + 1 → |(k : ℝ)| ≤ r + 1 := fun k t h1 h2 h3 => by
      obtain ⟨h4, h5⟩ := abs_le.1 h1
      exact abs_le.2 ⟨by linarith, by linarith⟩
    refine ⟨((finite_box (r + 1)).image pt).subset ?_, (((finite_box (r + 1)).prod (Set.finite_univ (α := Bool)))).subset ?_,
      (finite_box (r + 1)).subset ?_⟩
    · rintro _ ⟨hz, k, rfl⟩
      obtain ⟨h1, h2⟩ := hr _ hz
      exact ⟨k, ⟨key _ _ h1 le_rfl (by simp [pt]), key _ _ h2 le_rfl (by simp [pt])⟩, rfl⟩
    · rintro ⟨k, _ | _⟩ ⟨z, hz, hk⟩
      · obtain ⟨h1, h2⟩ := hr _ hz
        obtain ⟨⟨h3, h4⟩, h5⟩ := mem_edge_false.1 hk
        exact ⟨⟨key _ _ h1 h3 h4, key _ _ h2 h5.ge (by linarith)⟩, trivial⟩
      · obtain ⟨h1, h2⟩ := hr _ hz
        obtain ⟨h5, h3, h4⟩ := mem_edge_true.1 hk
        exact ⟨⟨key _ _ h1 h5.ge (by linarith), key _ _ h2 h3 h4⟩, trivial⟩
    · rintro k ⟨_, hz, z, hk, rfl⟩
      obtain ⟨h1, h2⟩ := hr _ hz
      obtain ⟨⟨h3, h4⟩, h5, h6⟩ := mem_sq.1 hk
      exact ⟨key _ _ h1 h3 h4, key _ _ h2 h5 h6⟩

/-- The translations by integer vectors. -/
@[reducible] def action : MulAction (Multiplicative (ℤ × ℤ)) ℂ where
  smul g z := z + pt g.toAdd
  one_smul z := by
    change z + pt 0 = z
    apply Complex.ext <;> simp [pt]
  mul_smul g h z := by
    change z + pt (g.toAdd + h.toAdd) = z + pt h.toAdd + pt g.toAdd
    apply Complex.ext <;> simp [pt] <;> ring

theorem isGeometricAction : @IsGeometricAction (Multiplicative (ℤ × ℤ)) ℂ _ _ action := by
  let := action
  have hs : ∀ (g : Multiplicative (ℤ × ℤ)) (z : ℂ), g • z = z + pt g.toAdd := fun _ _ => rfl
  refine ⟨⟨0⟩, fun g x y => ?_, fun K hK => ?_, sq 0, isCompact_Icc.reProdIm isCompact_Icc, fun z => ?_⟩
  · rw [hs, hs, dist_add_right]
  · obtain ⟨r, hr⟩ := exists_bound hK
    refine ((finite_box (2 * r)).image Multiplicative.ofAdd).subset ?_
    rintro g ⟨_, ⟨z, hz, rfl⟩, hz'⟩
    obtain ⟨h1, h2⟩ := hr _ hz
    obtain ⟨h3, h4⟩ := hr _ hz'
    refine ⟨g.toAdd, ?_, rfl⟩
    simp only [hs, pt, Complex.add_re, Complex.add_im, abs_le] at h1 h2 h3 h4
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · refine ⟨Multiplicative.ofAdd (⌊z.re⌋, ⌊z.im⌋), z - pt (⌊z.re⌋, ⌊z.im⌋), mem_sq.2 ?_, ?_⟩
    · have h1 := Int.floor_le z.re
      have h2 := Int.lt_floor_add_one z.re
      have h3 := Int.floor_le z.im
      have h4 := Int.lt_floor_add_one z.im
      simp only [pt, Complex.sub_re, Complex.sub_im, Prod.fst_zero, Prod.snd_zero, Int.cast_zero]
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rw [hs]
      exact (sub_add_cancel _ _).symm

theorem isCellular : @PolygonalComplex.IsCellular ℂ _ tiling (Multiplicative (ℤ × ℤ)) _ action := by
  let := action
  have hs : ∀ (g : Multiplicative (ℤ × ℤ)) (z : ℂ), g • z = z + pt g.toAdd := fun _ _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro g _ ⟨k, rfl⟩
    exact ⟨k + g.toAdd, by rw [hs]; apply Complex.ext <;> simp [pt]⟩
  · rintro g ⟨p, b⟩
    refine ⟨(p + g.toAdd, b), ?_⟩
    change (fun x : ℂ => x + pt g.toAdd) '' seg (pt p) (ept (p, b)) = seg (pt (p + g.toAdd)) (ept (p + g.toAdd, b))
    rw [Set.image_add_right]
    ext z
    rw [Set.mem_preimage]
    cases b
    · rw [mem_edge_false, mem_edge_false]
      simp only [pt, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Prod.fst_add, Prod.snd_add, Int.cast_add]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · rw [mem_edge_true, mem_edge_true]
      simp only [pt, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Prod.fst_add, Prod.snd_add, Int.cast_add]
      constructor
      · rintro ⟨h3, h1, h2⟩
        exact ⟨by linarith, by linarith, by linarith⟩
      · rintro ⟨h3, h1, h2⟩
        exact ⟨by linarith, by linarith, by linarith⟩
  · intro g (p : ℤ × ℤ)
    refine ⟨p + g.toAdd, AffineIsometryEquiv.vaddConst ℝ (pt g.toAdd), ?_, fun z _ => rfl⟩
    change (fun x : ℂ => x + pt g.toAdd) '' sq p = sq (p + g.toAdd)
    rw [Set.image_add_right]
    ext z
    rw [Set.mem_preimage, mem_sq, mem_sq]
    simp only [pt, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Prod.fst_add, Prod.snd_add, Int.cast_add]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The four directions of the edges. -/
def dirs : Set ℂ := {1, -1, I, -I}

/-- The normalized direction of a nonzero real multiple of `v`, for a unit vector `v`. -/
theorem normalize_smul {v : ℂ} (hv : ‖v‖ = 1) {t : ℝ} (ht : t ≠ 0) :
    (‖t • v‖⁻¹ : ℝ) • (t • v) = v ∨ (‖t • v‖⁻¹ : ℝ) • (t • v) = -v := by
  rw [norm_smul, hv, mul_one, Real.norm_eq_abs, smul_smul]
  rcases ht.lt_or_gt with h | h
  · right
    rw [abs_of_neg h, inv_neg, neg_mul, inv_mul_cancel₀ ht, neg_one_smul]
  · left
    rw [abs_of_pos h, inv_mul_cancel₀ ht, one_smul]

theorem edge_dir {e : (ℤ × ℤ) × Bool} {z w : ℂ} (hz : z ∈ seg (pt e.1) (ept e)) (hw : w ∈ seg (pt e.1) (ept e)) (h : z ≠ w) :
    (‖w - z‖⁻¹ : ℝ) • (w - z) ∈ dirs := by
  obtain ⟨p, _ | _⟩ := e
  · have h1 := (mem_edge_false.1 hz).2
    have h2 := (mem_edge_false.1 hw).2
    have h3 : w - z = (w.re - z.re) • (1 : ℂ) := by apply Complex.ext <;> simp [h1, h2]
    have h4 : w.re - z.re ≠ 0 := fun h0 => h (sub_eq_zero.1 (by rw [h3, h0, zero_smul])).symm
    rw [h3]
    rcases normalize_smul norm_one h4 with h5 | h5 <;> rw [h5] <;> simp [dirs]
  · have h1 := (mem_edge_true.1 hz).1
    have h2 := (mem_edge_true.1 hw).1
    have h3 : w - z = (w.im - z.im) • I := by apply Complex.ext <;> simp [h1, h2]
    have h4 : w.im - z.im ≠ 0 := fun h0 => h (sub_eq_zero.1 (by rw [h3, h0, zero_smul])).symm
    rw [h3]
    rcases normalize_smul norm_I h4 with h5 | h5 <;> rw [h5] <;> simp [dirs]

/-- A linear isometry of the plane that fixes `1` or `i` permutes the four directions. -/
theorem isometry_dirs (L : ℂ ≃ₗᵢ[ℝ] ℂ) (h : L 1 = 1 ∨ L I = I) {u : ℂ} (hu : u ∈ dirs) : L u ∈ dirs := by
  obtain ⟨a, ha⟩ := linear_isometry_complex L
  have h1 : (a : ℂ) = 1 ∨ (a : ℂ) = -1 := by
    rcases ha with rfl | rfl <;> rcases h with h | h
    · left; simpa using h
    · left; simpa using h
    · left; simpa using h
    · right
      have h2 : -((a : ℂ) * I) = I := by simpa using h
      exact mul_right_cancel₀ I_ne_zero (by rw [neg_one_mul, ← h2, neg_neg, h2])
  have hu' : u = 1 ∨ u = -1 ∨ u = I ∨ u = -I := hu
  change L u = 1 ∨ L u = -1 ∨ L u = I ∨ L u = -I
  rcases ha with rfl | rfl <;> rcases h1 with h1 | h1 <;> rcases hu' with rfl | rfl | rfl | rfl <;> simp [h1]

theorem flatDir_mem {p : tiling.Cell} {u : ℂ} (h : tiling.FlatDir p u) : u ∈ dirs := by
  induction h with
  | edge P e z w _ _ _ hne hz hw => exact edge_dir hz hw hne
  | unfold P P' e φ u hφ _ ih =>
    refine isometry_dirs _ ?_ ih
    obtain ⟨-, he, -, hfix, -⟩ := hφ
    have hsub : ∀ z ∈ seg (pt e.1) (ept e), φ z = z := fun z hz => by
      have h1 : z ∈ frontier (sq P) := mem_frontier_sq.2 (Set.mem_biUnion he hz)
      have h2 : z ∈ sq P := (isClosed_Icc.reProdIm isClosed_Icc).frontier_subset h1
      exact (hfix z h2 hz).2
    have h1 : φ (pt e.1) = pt e.1 := hsub _ (mem_seg_iff.2 ⟨0, le_rfl, zero_le_one, by simp⟩)
    have h2 : φ (ept e) = ept e := hsub _ (mem_seg_iff.2 ⟨1, zero_le_one, le_rfl, by simp⟩)
    have h3 : φ.linearIsometryEquiv (ept e - pt e.1) = ept e - pt e.1 := by
      have h4 := φ.map_vsub (ept e) (pt e.1)
      rw [h1, h2] at h4
      exact h4
    obtain ⟨p, _ | _⟩ := e
    · left
      have h5 : ept (p, false) - pt p = 1 := by apply Complex.ext <;> simp [pt, ept]
      rwa [h5] at h3
    · right
      have h5 : ept (p, true) - pt p = I := by apply Complex.ext <;> simp [pt, ept]
      rwa [h5] at h3

theorem hasFiniteHolonomy : tiling.HasFiniteHolonomy := fun _ =>
  (Set.toFinite ({1, -1, I, -I} : Set ℂ)).subset fun _ hu => flatDir_mem hu

end SquareTilingAux

/-- The plane, tiled by unit squares, with the translations by `ℤ²`, is a `CAT(0)` polygonal complex with 2-cells, a proper
cocompact cellular action and finite flat-edge holonomy. -/
theorem exists_squareTiling : ∃ (_ : MulAction (Multiplicative (ℤ × ℤ)) ℂ) (𝒞 : PolygonalComplex ℂ), IsCAT0 ℂ ∧
    IsGeometricAction (Multiplicative (ℤ × ℤ)) ℂ ∧ 𝒞.IsCellular (Multiplicative (ℤ × ℤ)) ∧ 𝒞.HasFiniteHolonomy ∧
    Infinite 𝒞.Cell := by
  refine ⟨SquareTilingAux.action, SquareTilingAux.tiling, isCAT0_inner ℂ, SquareTilingAux.isGeometricAction,
    SquareTilingAux.isCellular, SquareTilingAux.hasFiniteHolonomy, ?_⟩
  exact inferInstanceAs (Infinite (ℤ × ℤ))

end BaumConnesCAT0
