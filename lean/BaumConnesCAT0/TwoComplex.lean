-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Assembly
public import BaumConnesCAT0.Packing
public import BaumConnesCAT0.PolyDiverge
public import BaumConnesCAT0.PolyLabels

/-!
# Theorem 5.7: two-dimensional piecewise Euclidean complexes with finite flat-edge holonomy

The proof is not the one of the paper. A finite set `C` is cut at a point `v` where the sum of the distances to `C` is
minimal, along the tree of all segments from `v` that run in flat directions, or in directions at a multiple of 45 degrees to
them.
-/

@[expose] public section

namespace BaumConnesCAT0

universe u v w

/-- **Theorem 5.7, first conclusion.** A locally finite piecewise Euclidean `CAT(0)` complex of dimension two with a geometric
cellular group action and finite flat-edge holonomy belongs to `C_MH`. -/
theorem thm_5_7_mh {X : Type u} {Γ : Type v} [MetricSpace X] [ProperSpace X] [Group Γ] [MulAction Γ X] (hX : IsCAT0 X)
    (hact : IsGeometricAction Γ X) (𝒞 : PolygonalComplex X) (hcell : 𝒞.IsCellular Γ) (hfin : 𝒞.HasFiniteHolonomy) :
    MemMH X := by
  have hc : IsCocompactSpace X := by
    obtain ⟨K, hK, hcov⟩ := hact.cocompact
    refine ⟨K, hK, fun x => ?_⟩
    obtain ⟨g, k, hk, rfl⟩ := hcov x
    refine ⟨⟨MulAction.toPerm g⁻¹, Isometry.of_dist_eq fun a b => hact.isometric _ a b⟩, ?_⟩
    change g⁻¹ • g • k ∈ K
    rwa [inv_smul_smul]
  obtain ⟨Cp, hCp, hpack⟩ := exists_packing hX hc
  obtain ⟨δ, hδ, hgap⟩ := 𝒞.exists_gap hact hcell hfin
  obtain ⟨c, hc0, hdiv⟩ := 𝒞.diverges_startsChosen hX hδ hgap
  obtain ⟨κ, K, hcover⟩ := exists_dirTree_cover hX hc0 hdiv (𝒞.isGerm_startsChosen hX)
  exact memMH_of_hasThinCuts hCp hpack (hasThinCuts_of_exitLabels hX hcover (𝒞.hasExitLabels_startsChosen hX hfin))

/-- **Theorem 5.7.** The group has zero decay rate. -/
theorem thm_5_7_decay {X : Type u} {Γ : Type v} {ι : Type w} [MetricSpace X] [ProperSpace X] [Group Γ] [Finite ι]
    [MulAction Γ X] (P : Group.Generators Γ ι) (hX : IsCAT0 X) (hact : IsGeometricAction Γ X) (𝒞 : PolygonalComplex X)
    (hcell : 𝒞.IsCellular Γ) (hfin : 𝒞.HasFiniteHolonomy) (hPS : HasPolynomialPartitions X) : ZeroDecay P :=
  thm_2_5_decay P hX hact (lem_2_3 (thm_5_7_mh hX hact 𝒞 hcell hfin)) hPS

/-- **Theorem 5.7, reduced Baum-Connes conjecture.** -/
theorem thm_5_7_baumConnes {X : Type u} {Γ : Type v} {ι : Type w} [MetricSpace X] [ProperSpace X] [Group Γ] [Countable Γ]
    [Finite ι] [MulAction Γ X] (P : Group.Generators Γ ι) (hX : IsCAT0 X) (hact : IsGeometricAction Γ X)
    (𝒞 : PolygonalComplex X) (hcell : 𝒞.IsCellular Γ) (hfin : 𝒞.HasFiniteHolonomy) (hPS : HasPolynomialPartitions X)
    (hMTY : DecayCriterion.{v, v, v, u, w}) : ReducedBaumConnes Γ :=
  thm_2_5_baumConnes P hX hact (lem_2_3 (thm_5_7_mh hX hact 𝒞 hcell hfin)) hPS hMTY

end BaumConnesCAT0
