-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Orbits
public import BaumConnesCAT0.WordSpace

/-!
# From the word metric of a group to the space on which it acts
-/

@[expose] public section

namespace BaumConnesCAT0

/-- If a finitely generated group with its word metric belongs to `C_ODH`, then so does every proper `CAT(0)` space on
which it acts properly and cocompactly by isometries (Milnor-Švarc and Proposition 2.4 (1)). -/
theorem memODH_of_geometricAction {Γ ι X : Type*} [Group Γ] [Finite ι] (P : Group.Generators Γ ι) [MetricSpace X]
    [ProperSpace X] [MulAction Γ X] (hX : IsCAT0 X) (hact : IsGeometricAction Γ X) (h : MemODH (WordSpace P)) :
    MemODH X := by
  obtain ⟨o⟩ := hact.nonempty
  obtain ⟨m, a, b, b₀, hm, ha, hb, hb₀, h1, h2, r, hr⟩ := exists_orbit_constants P hX hact o
  let f : X → WordSpace P := fun x => WordSpace.of P (r x)
  have hL : 1 ≤ max m a := hm.trans (le_max_left _ _)
  refine prop_2_4_1 (L := max m a) (A := 2 * a * b₀ + b + 2 * b₀) (f := f) ⟨hL, by positivity, fun x y => ?_⟩ h
  have hf : dist (f x) (f y) = P.wordLength ((r x)⁻¹ * r y) := WordSpace.dist_of P _ _
  have hD : dist o (((r x)⁻¹ * r y) • o) = dist (r x • o) (r y • o) := by
    rw [mul_smul, ← hact.isometric (r x) o, smul_inv_smul]
  have h3 := h1 ((r x)⁻¹ * r y)
  have h4 := h2 ((r x)⁻¹ * r y)
  rw [hD] at h3 h4
  have h5 := hr x
  have h6 := hr y
  have h7 := dist_triangle4 x (r x • o) (r y • o) y
  have h8 := dist_triangle4 (r x • o) x y (r y • o)
  rw [dist_comm (r y • o) y] at h7
  rw [dist_comm (r x • o) x] at h8
  rw [hf]
  set ℓ : ℝ := (P.wordLength ((r x)⁻¹ * r y) : ℝ) with hℓ
  have hℓ0 : 0 ≤ ℓ := Nat.cast_nonneg _
  have hab : 0 ≤ a * b₀ := mul_nonneg (by linarith) hb₀
  constructor
  · have h9 : dist x y ≤ max m a * (ℓ + 2 * b₀) := by
      have h10 : m * ℓ ≤ max m a * ℓ := mul_le_mul_of_nonneg_right (le_max_left _ _) hℓ0
      have h11 : 1 * (2 * b₀) ≤ max m a * (2 * b₀) := mul_le_mul_of_nonneg_right hL (by linarith)
      linarith
    have h10 : (max m a)⁻¹ * dist x y ≤ ℓ + 2 * b₀ := by rwa [inv_mul_le_iff₀ (by linarith)]
    linarith
  · have h9 : a * dist (r x • o) (r y • o) ≤ a * (dist x y + 2 * b₀) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h10 : a * dist x y ≤ max m a * dist x y := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
    linarith

end BaumConnesCAT0
