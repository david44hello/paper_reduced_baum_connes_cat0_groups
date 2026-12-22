-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Hadamard

/-!
# The factors of a cocompact Hadamard space are cocompact
-/

@[expose] public section

namespace BaumConnesCAT0

universe u

/-- A space that is isometric to a cocompact Hadamard space has finite affine rank. -/
theorem factor_affineRank (LN : CompactEmbedding.{u}) {X : Type u} [MetricSpace X] (hX : IsHadamard X)
    (hc : IsCocompactSpace X) {P : Type*} [MetricSpace P] (e : X ≃ᵢ P) : ∃ N, AffineRankLE P N := by
  obtain ⟨K, hK, hKo⟩ := hc
  have := hX.proper
  obtain ⟨N, L, f, hL, hf⟩ := LN X hX (Metric.cthickening 1 K) hK.cthickening
  refine ⟨N, ?_⟩
  intro F _ _ _ C _ hCi ⟨g, hg⟩
  obtain ⟨c, hcC⟩ := hCi
  obtain ⟨r, hr, hrC⟩ := Metric.isOpen_iff.1 isOpen_interior c hcC
  obtain ⟨φ, hφ⟩ := hKo (e.symm (g c))
  have hBC : Metric.ball c (min r 1) ⊆ C :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans (hrC.trans interior_subset)
  have hd : ∀ x ∈ C, ∀ y ∈ C, dist (φ (e.symm (g x))) (φ (e.symm (g y))) = dist x y := fun x hx y hy => by
    rw [φ.dist_eq, e.symm.dist_eq, hg x hx y hy]
  have hmem : ∀ x ∈ Metric.ball c (min r 1), φ (e.symm (g x)) ∈ Metric.cthickening 1 K := fun x hx => by
    refine Metric.mem_cthickening_of_dist_le _ _ _ _ hφ ?_
    rw [hd x (hBC hx) c (interior_subset hcC)]
    exact ((Metric.mem_ball.1 hx).trans_le (min_le_right _ _)).le
  have hanti : AntilipschitzWith (Real.toNNReal L)
      fun x : Metric.ball c (min r 1) => f (φ (e.symm (g x))) := by
    refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
    have h1 := (hf _ (hmem x x.2) _ (hmem y y.2)).1
    rw [hd x (hBC x.2) y (hBC y.2), inv_mul_le_iff₀ hL] at h1
    rw [Real.coe_toNNReal L hL.le]
    exact h1
  have h1 : dimH (Metric.ball c (min r 1)) = Module.finrank ℝ F :=
    Real.dimH_of_mem_nhds (Metric.ball_mem_nhds c (lt_min hr one_pos))
  have h2 : dimH (Set.univ : Set (Metric.ball c (min r 1))) = dimH (Metric.ball c (min r 1)) := by
    rw [← isometry_subtype_coe.dimH_image, Set.image_univ, Subtype.range_coe]
  have h3 := (hanti.le_dimH_image Set.univ).trans (dimH_mono (Set.subset_univ _))
  rw [h2, h1, Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin] at h3
  exact_mod_cast h3

/-- The coordinate in the factor `Y j` is continuous. -/
theorem factor_continuous_coord {k m : ℕ} {Y : Fin m → Type*} [∀ i, MetricSpace (Y i)] (j : Fin m) :
    Continuous fun p : WithLp 2 (EuclideanSpace ℝ (Fin k) × PiLp 2 Y) => p.snd j := by
  refine (LipschitzWith.mk_one fun p q => ?_).continuous
  exact (PiLp.dist_apply_le p.snd q.snd j).trans (WithLp.dist_snd_le p q)

/-- Let a cocompact Hadamard space be the product of `ℝ^k` and of irreducible Hadamard spaces `Y i` that are neither a line
nor a point. Then every `Y i` is cocompact under its isometry group. -/
theorem isCocompactSpace_factor (FL : ProductIsometries.{u}) (LN : CompactEmbedding.{u}) {X : Type u} [MetricSpace X]
    (hX : IsHadamard X) (hc : IsCocompactSpace X) {k m : ℕ} {Y : Fin m → Type u} [∀ i, MetricSpace (Y i)]
    (e : X ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin k) × PiLp 2 Y))
    (hY : ∀ i, IsHadamard (Y i) ∧ Nontrivial (Y i) ∧ IsIrreducible (Y i) ∧ IsEmpty (Y i ≃ᵢ ℝ)) (i : Fin m) :
    IsCocompactSpace (Y i) := by
  classical
  have hP := factor_affineRank LN hX hc e
  have hperm := FL k m Y (fun j => ⟨fun x y => by
    obtain ⟨c, h0, h1, h2⟩ := (hY j).1.cat0.geodesic x y
    exact ⟨c, h0, h1, h2⟩, (hY j).2.1, (hY j).2.2.1, (hY j).2.2.2⟩) hP
  obtain ⟨K, hK, hKo⟩ := hc
  have : ∀ j, Nonempty (Y j) := fun j => (hY j).2.1.to_nonempty
  refine ⟨⋃ j, ⋃ h : Nonempty (Y j ≃ᵢ Y i), h.some '' ((fun x => (e x).snd j) '' K), ?_, fun y => ?_⟩
  · refine isCompact_iUnion fun j => isCompact_iUnion fun h => ?_
    exact (hK.image ((factor_continuous_coord j).comp e.continuous)).image h.some.continuous
  · let p : WithLp 2 (EuclideanSpace ℝ (Fin k) × PiLp 2 Y) :=
      WithLp.toLp 2 (0, WithLp.toLp 2 (Function.update (fun j => Classical.arbitrary (Y j)) i y))
    have hp : p.snd i = y := Function.update_self i y fun j => Classical.arbitrary (Y j)
    obtain ⟨φ, hφ⟩ := hKo (e.symm p)
    obtain ⟨σ, hσ⟩ := hperm (e.symm.trans (φ.trans e))
    obtain ⟨e', he'⟩ := hσ i
    have h1 : (e (φ (e.symm p))).snd (σ i) = e' y := by
      have := he' p
      rw [hp] at this
      exact this
    have hne : Nonempty (Y (σ i) ≃ᵢ Y i) := ⟨e'.symm⟩
    refine ⟨e'.trans hne.some, ?_⟩
    exact Set.mem_iUnion.2 ⟨σ i, Set.mem_iUnion.2 ⟨hne, e' y, ⟨_, hφ, h1⟩, rfl⟩⟩

end BaumConnesCAT0
