-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.MeasureHalving

/-!
# Spaces with coloured partitions belong to `C_MH`, and the real line does

`memMH_of_partition` is the counting argument in the proof of Proposition 2.4 (2). The real line is cut into
half-open intervals of length `5 R`, coloured by parity.
-/

@[expose] public section

namespace BaumConnesCAT0

/-- For all large `R` let the space be cut into pieces with `q` colours, each piece of diameter at most
`κ R`, and different pieces of one colour more than `4 R` apart. Then the space belongs to `C_MH`. -/
theorem memMH_of_partition {X : Type*} [PseudoMetricSpace X] {J : Type*} (q : ℕ) (κ R₁ : ℝ)
    (h : ∀ R, R₁ ≤ R → ∃ (col : X → Fin q) (piece : X → J),
      (∀ x y, piece x = piece y → col x = col y → dist x y ≤ κ * R) ∧
      (∀ x y, col x = col y → piece x ≠ piece y → 4 * R < dist x y)) : MemMH X := by
  classical
  intro β C₁ _ _
  obtain ⟨R₂, hR₂, hD⟩ := exists_le_scaleD (4 * |κ|)
  obtain ⟨R₃, _, hE⟩ := exists_le_exp_loss q
  refine ⟨1, 1, max R₁ (max R₂ R₃), one_pos, le_rfl,
    hR₂.trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  intro R hR Δ hΔ _ Y hYne _ π hπ0 hπ1
  have hRR₁ : R₁ ≤ R := (le_max_left _ _).trans hR
  have hRR₂ : R₂ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hRR₃ : R₃ ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hR0 : 0 ≤ R := by linarith
  obtain ⟨col, piece, hsmall, hfar⟩ := h R hRR₁
  -- the pieces in `Y`, and their `2R`-neighbourhoods
  let part : Fin q × J → Finset X := fun j => Y.filter fun x => (col x, piece x) = j
  obtain ⟨j, _, hpos, hlight⟩ := exists_light Y π hπ0 (by rw [hπ1]; exact one_pos)
    (Y.image fun x => (col x, piece x)) Finset.univ Prod.fst (fun _ _ => Finset.mem_univ _)
    (fun j => (part j : Set X))
    (fun j => near (2 * R) (part j : Set X))
    (fun a ha => ⟨(col a, piece a), Finset.mem_image_of_mem _ ha, by simp [part, ha]⟩)
    (by
      rintro ⟨c, p⟩ _ ⟨c', p'⟩ _ hne hcc
      dsimp only at hcc
      subst hcc
      rw [Set.disjoint_left]
      rintro x ⟨z, hz, hxz⟩ ⟨z', hz', hxz'⟩
      simp only [part, Finset.coe_filter, Set.mem_ofPred_eq, Prod.mk.injEq] at hz hz'
      have hpp : piece z ≠ piece z' := by
        rw [hz.2.2, hz'.2.2]; exact fun hp => hne (by rw [hp])
      have h1 := hfar z z' (hz.2.1.trans hz'.2.1.symm) hpp
      have h2 := dist_triangle_left z z' x
      linarith)
  rw [mass_coe (Finset.filter_subset _ _)] at hpos hlight
  rw [Finset.card_univ, Fintype.card_fin] at hlight
  refine ⟨part j, Finset.filter_subset _ _, hpos, ?_, ?_⟩
  · have hκ : |κ| * R ≤ Δ / 4 := by
      have h1 := mul_le_mul_of_nonneg_right (hD R hRR₂) hR0
      linarith
    refine Metric.diam_le_of_forall_dist_le ((mul_nonneg (abs_nonneg _) hR0).trans hκ) ?_
    intro x hx y hy
    simp only [part, Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
    have hxy := hx.2.trans hy.2.symm
    simp only [Prod.mk.injEq] at hxy
    exact (hsmall x y hxy.2 hxy.1).trans
      ((mul_le_mul_of_nonneg_right (le_abs_self κ) hR0).trans hκ)
  · rw [near_eq_cthickening (by linarith) (part j).finite_toSet, mass_eq_filter] at hlight
    exact hlight.trans (mul_le_mul_of_nonneg_right (hE R hRR₃) hpos.le)

/-- The real line belongs to `C_MH`. -/
theorem memMH_real : MemMH ℝ := by
  refine memMH_of_partition (J := ℤ) 2 5 1 fun R hR => ?_
  have hL : 0 < 5 * R := by linarith
  refine ⟨fun x => if Even ⌊x / (5 * R)⌋ then 0 else 1, fun x => ⌊x / (5 * R)⌋, ?_, ?_⟩
  · intro x y hxy _
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor hxy
    rw [← sub_div, abs_div, abs_of_pos hL, div_lt_one hL] at h1
    exact h1.le
  · intro x y hcol hne
    dsimp only at hcol hne
    have hx1 := Int.floor_le (x / (5 * R))
    have hx2 := Int.lt_floor_add_one (x / (5 * R))
    have hy1 := Int.floor_le (y / (5 * R))
    have hy2 := Int.lt_floor_add_one (y / (5 * R))
    generalize ⌊x / (5 * R)⌋ = m at *
    generalize ⌊y / (5 * R)⌋ = n at *
    have hpar : Even m ↔ Even n := by
      by_cases hm : Even m <;> by_cases hn : Even n <;> simp only [hm, hn, ite_true, ite_false] at hcol ⊢ <;>
        simp at hcol
    have hgap : m + 2 ≤ n ∨ n + 2 ≤ m := by
      have hev : Even (n - m) := by rw [Int.even_sub]; exact hpar.symm
      obtain ⟨k, hk⟩ := hev
      omega
    rw [Real.dist_eq]
    rw [le_div_iff₀ hL] at hx1 hy1
    rw [div_lt_iff₀ hL] at hx2 hy2
    rcases hgap with hg | hg
    · have hg' : (m : ℝ) + 2 ≤ n := by exact_mod_cast hg
      have h3 := mul_le_mul_of_nonneg_right hg' hL.le
      have : 4 * R < y - x := by nlinarith
      rw [abs_sub_comm]; exact this.trans_le (le_abs_self _)
    · have hg' : (n : ℝ) + 2 ≤ m := by exact_mod_cast hg
      have h3 := mul_le_mul_of_nonneg_right hg' hL.le
      have : 4 * R < x - y := by nlinarith
      exact this.trans_le (le_abs_self _)

end BaumConnesCAT0
