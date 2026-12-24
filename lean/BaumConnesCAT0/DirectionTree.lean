-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Comparison
public import BaumConnesCAT0.CutsMH
public import BaumConnesCAT0.Proximity

/-!
# Trees of segments with directions in a finite set, and cuts along them

`A q z` stands for "the segment from `q` to `z` starts at `q` in one of the chosen directions".
-/

@[expose] public section

open Filter Topology

namespace BaumConnesCAT0

universe u

variable {X : Type u} [MetricSpace X]

/-- The points `z` such that the segment `[v, z]` runs in chosen directions all the way. -/
def dirTree (A : X → X → Prop) (v : X) : Set X := {z | ∀ q ∈ seg v z, q ≠ z → A q z}

/-- Two segments that start at `b` in chosen directions and separate at `b` diverge linearly, with the rate `c`. -/
def Diverges (A : X → X → Prop) (c : ℝ) : Prop :=
  ∀ b z z' : X, z ≠ b → z' ≠ b → A b z → A b z' → (∀ w, w ∈ seg b z → w ∈ seg b z' → w = b) →
    c * (dist b z + dist b z') ≤ dist z z'

/-- Whether the segment `[q, z]` starts in a chosen direction depends only on its beginning. -/
def IsGerm (A : X → X → Prop) : Prop := ∀ q z z' : X, z' ∈ seg q z → z' ≠ q → (A q z ↔ A q z')

namespace DirectionTreeAux

/-- A point of a segment is determined by its distance from the beginning. -/
theorem eq_of_radius (hX : IsCAT0 X) {v z q q' : X} (hq : q ∈ seg v z) (hq' : q' ∈ seg v z)
    (h : dist v q = dist v q') : q = q' := by
  have h1 := (ProximityAux.seg_order hX hq hq' h.le).1
  exact dist_eq_zero.1 (by linarith)

/-- The last common point of the segments `[v, z]` and `[v, z']`. -/
theorem exists_last_common (hX : IsCAT0 X) (v z z' : X) : ∃ b ∈ seg v z, b ∈ seg v z' ∧
    ∀ w ∈ seg v z, w ∈ seg v z' → dist v w ≤ dist v b := by
  set S : Set ℝ := {t | ∃ w ∈ seg v z, w ∈ seg v z' ∧ dist v w = t} with hS
  have h0 : (0 : ℝ) ∈ S := ⟨v, by simp [seg], by simp [seg], dist_self v⟩
  have hle : ∀ t ∈ S, t ≤ dist v z ∧ t ≤ dist v z' := by
    rintro t ⟨w, hw, hw', rfl⟩
    have h1 : dist v w + dist w z = dist v z := hw
    have h2 : dist v w + dist w z' = dist v z' := hw'
    exact ⟨by linarith [dist_nonneg (x := w) (y := z)], by linarith [dist_nonneg (x := w) (y := z')]⟩
  have hbdd : BddAbove S := ⟨dist v z, fun t ht => (hle t ht).1⟩
  have ht0 : 0 ≤ sSup S := le_csSup hbdd h0
  obtain ⟨b, hb, hvb⟩ := ProximityAux.exists_radius hX ht0 (csSup_le ⟨0, h0⟩ fun t ht => (hle t ht).1)
  obtain ⟨b', hb', hvb'⟩ := ProximityAux.exists_radius hX ht0 (csSup_le ⟨0, h0⟩ fun t ht => (hle t ht).2)
  have hbb : b = b' := by
    refine dist_le_zero.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨t, ⟨w, hw, hw', hwt⟩, ht⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ (show sSup S - ε / 2 < sSup S by linarith)
    have hts : t ≤ sSup S := le_csSup hbdd ⟨w, hw, hw', hwt⟩
    have h1 := (ProximityAux.seg_order hX hw hb (by linarith)).1
    have h2 := (ProximityAux.seg_order hX hw' hb' (by linarith)).1
    linarith [dist_triangle_left b b' w]
  subst hbb
  exact ⟨b, hb, hb', fun w hw hw' => hvb ▸ le_csSup hbdd ⟨w, hw, hw', rfl⟩⟩

/-- Two segments of the tree that are different at the radius `ρ` have distant ends. -/
theorem separation (hX : IsCAT0 X) {A : X → X → Prop} {c : ℝ} (hc : 0 < c) (hdiv : Diverges A c) {v z z' q q' : X}
    {ρ : ℝ} (hz : z ∈ dirTree A v) (hz' : z' ∈ dirTree A v) (hq : q ∈ seg v z) (hq' : q' ∈ seg v z')
    (hvq : dist v q = ρ) (hvq' : dist v q' = ρ) (hρ : ρ < dist v z) (hρ' : ρ < dist v z') (hne : q ≠ q') :
    c * ((dist v z - ρ) + (dist v z' - ρ)) ≤ dist z z' := by
  obtain ⟨b, hb, hb', hlast⟩ := exists_last_common hX v z z'
  have hbρ : dist v b ≤ ρ := by
    by_contra hcon
    push Not at hcon
    exact hne (eq_of_radius hX (ProximityAux.seg_order hX hq hb (by linarith)).1
      (ProximityAux.seg_order hX hq' hb' (by linarith)).1 (hvq.trans hvq'.symm))
  have hbz : dist v b + dist b z = dist v z := hb
  have hbz' : dist v b + dist b z' = dist v z' := hb'
  have hzb : b ≠ z := by
    rintro rfl
    linarith
  have hzb' : b ≠ z' := by
    rintro rfl
    linarith
  have hmain := hdiv b z z' hzb.symm hzb'.symm (hz b hb hzb) (hz' b hb' hzb') fun w hw hw' => by
    have h1 : dist b w + dist w z = dist b z := hw
    have h2 : dist b w + dist w z' = dist b z' := hw'
    have h3 := dist_triangle v b w
    have h4 := dist_triangle v w z
    have h5 := dist_triangle v w z'
    have h6 := hlast w (show dist v w + dist w z = dist v z by linarith)
      (show dist v w + dist w z' = dist v z' by linarith)
    exact (dist_le_zero.1 (by linarith)).symm
  exact (mul_le_mul_of_nonneg_left (by linarith) hc.le).trans hmain

/-- The points near the ends `z` of the tree in the shell number `k` whose segments pass through `q`. -/
def piece (A : X → X → Prop) (v : X) (R s : ℝ) (k : ℕ) (q : X) : Set X :=
  {x | ∃ z ∈ dirTree A v, dist x z ≤ R ∧ k * s ≤ dist v z ∧ dist v z < (k + 1) * s ∧ q ∈ seg v z ∧
    dist v q = max ((k - 1) * s) 0}

theorem exists_piece (hX : IsCAT0 X) {A : X → X → Prop} {v x z : X} {R s : ℝ} (hs : 0 < s) (hz : z ∈ dirTree A v)
    (hxz : dist x z ≤ R) : ∃ k q, x ∈ piece A v R s k q := by
  have h1 : (⌊dist v z / s⌋₊ : ℝ) * s ≤ dist v z :=
    (le_div_iff₀ hs).1 (Nat.floor_le (div_nonneg dist_nonneg hs.le))
  have h2 : dist v z < (⌊dist v z / s⌋₊ + 1 : ℝ) * s := (div_lt_iff₀ hs).1 (Nat.lt_floor_add_one _)
  obtain ⟨q, hq, hvq⟩ := ProximityAux.exists_radius hX (p := v) (y := z)
    (le_max_right (((⌊dist v z / s⌋₊ : ℝ) - 1) * s) 0) (max_le (by linarith) dist_nonneg)
  exact ⟨_, q, z, hz, hxz, h1, h2, hq, hvq⟩

theorem piece_diam {A : X → X → Prop} {v q x y : X} {R s : ℝ} {k : ℕ} (hx : x ∈ piece A v R s k q)
    (hy : y ∈ piece A v R s k q) : dist x y ≤ 2 * R + 4 * s := by
  obtain ⟨z, -, hxz, -, hz, hq, hvq⟩ := hx
  obtain ⟨z', -, hyz, -, hz', hq', -⟩ := hy
  have h1 : dist v q + dist q z = dist v z := hq
  have h2 : dist v q + dist q z' = dist v z' := hq'
  have h3 := le_max_left (((k : ℝ) - 1) * s) 0
  linarith [dist_triangle x z y, dist_triangle z z' y, dist_triangle_left z z' q, dist_comm z' y]

/-- Two pieces near one point are in the same or in neighbouring shells. -/
theorem piece_shell {A : X → X → Prop} {v q q' x y y' : X} {R s : ℝ} {k k' : ℕ} (hs : 0 < s) (hRs : 4 * R ≤ s)
    (hy : y ∈ piece A v R s k q) (hy' : y' ∈ piece A v R s k' q') (hxy : dist x y ≤ R) (hxy' : dist x y' ≤ R) :
    k ≤ k' + 1 := by
  obtain ⟨z, -, hyz, hz, -⟩ := hy
  obtain ⟨z', -, hyz', -, hz', -⟩ := hy'
  have h1 : (k : ℝ) * s < (k' + 2) * s := by
    linarith [dist_triangle v z' z, dist_triangle_left z' z x, dist_triangle x y z, dist_triangle x y' z']
  have h2 : (k : ℝ) < k' + 2 := lt_of_mul_lt_mul_right h1 hs.le
  have h3 : k < k' + 2 := by exact_mod_cast h2
  omega

/-- Two pieces near one point in the same shell are equal. -/
theorem piece_unique (hX : IsCAT0 X) {A : X → X → Prop} {c : ℝ} (hc : 0 < c) (hdiv : Diverges A c)
    {v q q' x y y' : X} {R s : ℝ} {k : ℕ} (hs : 0 < s) (hcs : 4 * R < c * s) (hy : y ∈ piece A v R s k q)
    (hy' : y' ∈ piece A v R s k q') (hxy : dist x y ≤ R) (hxy' : dist x y' ≤ R) : q = q' := by
  obtain ⟨z, hzT, hyz, hz, -, hq, hvq⟩ := hy
  obtain ⟨z', hzT', hyz', hz', -, hq', hvq'⟩ := hy'
  by_contra hne
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 : max (((0 : ℕ) - 1 : ℝ) * s) 0 = 0 := max_eq_right (by push_cast; linarith)
    rw [h0] at hvq hvq'
    exact hne ((dist_eq_zero.1 hvq).symm.trans (dist_eq_zero.1 hvq'))
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h0 : max (((k : ℝ) - 1) * s) 0 = (k - 1) * s := max_eq_left (mul_nonneg (by linarith) hs.le)
    rw [h0] at hvq hvq'
    have hsep := separation hX hc hdiv hzT hzT' hq hq' hvq hvq' (by linarith) (by linarith) hne
    have h1 : c * (s + s) ≤ c * ((dist v z - (k - 1) * s) + (dist v z' - (k - 1) * s)) :=
      mul_le_mul_of_nonneg_left (by linarith) hc.le
    have h2 : 0 < c * s := mul_pos hc hs
    linarith [dist_triangle_left z z' x, dist_triangle x y z, dist_triangle x y' z']

end DirectionTreeAux

open DirectionTreeAux

/-- The neighbourhoods of the trees `dirTree A v` have covers of bounded diameter and multiplicity at every scale. -/
theorem exists_dirTree_cover (hX : IsCAT0 X) {A : X → X → Prop} {c : ℝ} (hc : 0 < c) (hdiv : Diverges A c)
    (hgerm : IsGerm A) : ∃ (κ : ℝ) (K : ℕ), ∀ R : ℝ, 0 < R → ∀ v : X, ∃ (J : Type u) (U : J → Set X),
      (∀ x, (∃ z ∈ dirTree A v, dist x z ≤ R) → ∃ j, x ∈ U j) ∧ (∀ j, ∀ x ∈ U j, ∀ y ∈ U j, dist x y ≤ κ * R) ∧
      ∀ (x : X) (t : Finset J), (∀ j ∈ t, ∃ y ∈ U j, dist x y ≤ R) → t.card ≤ K := by
  refine ⟨2 + 4 * (5 + 4 / c), 2, fun R hR v => ?_⟩
  set s : ℝ := (5 + 4 / c) * R with hsdef
  have hcinv : 0 < 4 / c := by positivity
  have hRs : 4 * R ≤ s := mul_le_mul_of_nonneg_right (by linarith) hR.le
  have hs : 0 < s := by linarith
  have hcs : 4 * R < c * s := by
    have h1 : c * s = 5 * (c * R) + 4 * R := by
      rw [hsdef]
      field_simp
    linarith [mul_pos hc hR]
  refine ⟨ULift.{u} ℕ × X, fun j => piece A v R s j.1.down j.2, ?_, ?_, ?_⟩
  · rintro x ⟨z, hz, hxz⟩
    obtain ⟨k, q, hkq⟩ := exists_piece hX hs hz hxz
    exact ⟨(⟨k⟩, q), hkq⟩
  · intro j x hx y hy
    calc dist x y ≤ 2 * R + 4 * s := piece_diam hx hy
      _ = _ := by rw [hsdef]; ring
  · intro x t ht
    by_contra hcard
    push Not at hcard
    obtain ⟨i, j, l, hi, hj, hl, hij, hil, hjl⟩ := Finset.two_lt_card_iff.1 hcard
    have hshell : ∀ i ∈ t, ∀ j ∈ t, i.1.down ≤ j.1.down + 1 := by
      intro i hi j hj
      obtain ⟨y, hy, hxy⟩ := ht i hi
      obtain ⟨y', hy', hxy'⟩ := ht j hj
      exact piece_shell hs hRs hy hy' hxy hxy'
    have hinj : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → i.1.down ≠ j.1.down := by
      rintro ⟨⟨k⟩, q⟩ hi ⟨⟨k'⟩, q'⟩ hj hne hk
      obtain rfl : k = k' := hk
      obtain ⟨y, hy, hxy⟩ := ht _ hi
      obtain ⟨y', hy', hxy'⟩ := ht _ hj
      obtain rfl : q = q' := piece_unique hX hc hdiv hs hcs hy hy' hxy hxy'
      exact hne rfl
    have h1 := hshell i hi j hj
    have h2 := hshell j hj i hi
    have h3 := hshell i hi l hl
    have h4 := hshell l hl i hi
    have h5 := hshell j hj l hl
    have h6 := hshell l hl j hj
    have h7 := hinj i hi j hj hij
    have h8 := hinj i hi l hl hil
    have h9 := hinj j hj l hl hjl
    omega

end BaumConnesCAT0
