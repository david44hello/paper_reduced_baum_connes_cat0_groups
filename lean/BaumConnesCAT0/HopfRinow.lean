-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# The theorem of Hopf and Rinow
-/

@[expose] public section

namespace BaumConnesCAT0

/-- **Hopf and Rinow.** A complete, locally compact pseudometric space in which every distance can be divided, up to
arbitrarily small errors, is proper. -/
theorem properSpace_of_length {Y : Type*} [PseudoMetricSpace Y] [CompleteSpace Y]
    (hlen : ∀ (x y : Y) (a b : ℝ), 0 ≤ a → 0 ≤ b → dist x y ≤ a + b → ∀ η : ℝ, 0 < η →
      ∃ z, dist x z ≤ a + η ∧ dist z y ≤ b + η)
    (hloc : ∀ x : Y, ∃ ε : ℝ, 0 < ε ∧ IsCompact (Metric.closedBall x ε)) : ProperSpace Y := by
  refine ⟨fun x => ?_⟩
  -- balls below a compact ball are compact
  have hdown : ∀ {r t : ℝ}, IsCompact (Metric.closedBall x r) → t ≤ r → IsCompact (Metric.closedBall x t) :=
    fun h ht => h.of_isClosed_subset Metric.isClosed_closedBall (Metric.closedBall_subset_closedBall ht)
  -- limit step
  have hlimit : ∀ r : ℝ, 0 < r → (∀ t, 0 ≤ t → t < r → IsCompact (Metric.closedBall x t)) →
      IsCompact (Metric.closedBall x r) := by
    intro r hr h
    rw [isCompact_iff_totallyBounded_isComplete]
    refine ⟨Metric.totallyBounded_iff.2 fun ε hε => ?_, Metric.isClosed_closedBall.isComplete⟩
    obtain ⟨η, hη, hηε, hηr⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ ε / 4 ∧ η ≤ r / 2 :=
      ⟨min (ε / 4) (r / 2), lt_min (by linarith) (by linarith), min_le_left _ _, min_le_right _ _⟩
    obtain ⟨F, hF, hcov⟩ := Metric.totallyBounded_iff.1
      (h (r - η / 2) (by linarith) (by linarith)).totallyBounded (ε / 2) (by linarith)
    refine ⟨F, hF, fun z hz => ?_⟩
    rw [Metric.mem_closedBall, dist_comm] at hz
    obtain ⟨z', h1, h2⟩ := hlen x z (r - η) η (by linarith) hη.le (by linarith) (η / 2) (by linarith)
    have h3 := hcov (show z' ∈ Metric.closedBall x (r - η / 2) by rw [Metric.mem_closedBall, dist_comm]; linarith)
    simp only [Set.mem_iUnion, Metric.mem_ball] at h3 ⊢
    obtain ⟨f, hf, hd⟩ := h3
    exact ⟨f, hf, by linarith [dist_triangle z z' f, dist_comm z z']⟩
  -- growth step
  have hgrow : ∀ r : ℝ, 0 ≤ r → IsCompact (Metric.closedBall x r) → ∃ δ : ℝ, 0 < δ ∧
      IsCompact (Metric.closedBall x (r + δ)) := by
    intro r hr h
    choose ε hε hεc using hloc
    obtain ⟨F, hFsub, hF⟩ := h.elim_nhds_subcover (fun z => Metric.ball z (ε z / 2))
      fun z _ => Metric.ball_mem_nhds z (by linarith [hε z])
    have hFne : F.Nonempty := by
      obtain ⟨z, hz, -⟩ := Set.mem_iUnion₂.1 (hF (Metric.mem_closedBall_self hr))
      exact ⟨z, hz⟩
    obtain ⟨z₀, -, hmin⟩ := F.exists_min_image ε hFne
    have hδ : 0 < ε z₀ / 8 := by linarith [hε z₀]
    refine ⟨ε z₀ / 8, hδ, ?_⟩
    refine (F.isCompact_biUnion fun z _ => hεc z).of_isClosed_subset Metric.isClosed_closedBall fun y hy => ?_
    rw [Metric.mem_closedBall, dist_comm] at hy
    obtain ⟨z', h1, h2⟩ : ∃ z', dist x z' ≤ r ∧ dist z' y ≤ 3 * (ε z₀ / 8) := by
      rcases le_total (ε z₀ / 8) r with hle | hle
      · obtain ⟨z', h1, h2⟩ := hlen x y (r - ε z₀ / 8) (2 * (ε z₀ / 8)) (by linarith) (by linarith) (by linarith) _ hδ
        exact ⟨z', by linarith, by linarith⟩
      · exact ⟨x, by simpa using hr, by linarith⟩
    obtain ⟨z, hz, hzz'⟩ := Set.mem_iUnion₂.1 (hF (show z' ∈ Metric.closedBall x r by
      rwa [Metric.mem_closedBall, dist_comm]))
    rw [Metric.mem_ball] at hzz'
    refine Set.mem_iUnion₂.2 ⟨z, hz, ?_⟩
    rw [Metric.mem_closedBall]
    linarith [hmin z hz, dist_triangle y z' z, dist_comm y z']
  -- the supremum of the radii of compact balls
  intro r
  by_contra hr
  set S : Set ℝ := {t | 0 ≤ t ∧ IsCompact (Metric.closedBall x t)} with hS
  have hbd : BddAbove S := ⟨r, fun t ht => le_of_lt (lt_of_not_ge fun h => hr (hdown ht.2 h))⟩
  obtain ⟨ε, hε, hεc⟩ := hloc x
  have hεS : ε ∈ S := ⟨hε.le, hεc⟩
  have hs : 0 < sSup S := hε.trans_le (le_csSup hbd hεS)
  have hc := hlimit (sSup S) hs fun t _ ht => by
    obtain ⟨t', ht', hlt⟩ := exists_lt_of_lt_csSup ⟨ε, hεS⟩ ht
    exact hdown ht'.2 hlt.le
  obtain ⟨δ, hδ, hδc⟩ := hgrow _ hs.le hc
  linarith [le_csSup hbd (show sSup S + δ ∈ S from ⟨by linarith, hδc⟩)]

end BaumConnesCAT0
