-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.BaumConnes.Definition
public import BaumConnesCAT0.BaumConnes.Hypotheses

/-!
# The algebras in the definition are not zero, and the trivial group

* `exists_projection`: for every group `Γ` with a proper length function and every `s ≥ 0` there is a
  projection `p` in the localization algebra of `P_s(Γ)` whose value at zero is a nonzero projection in the
  Roe algebra. It is the constant path at the projection onto the closed span of the vectors
  `δ_{(g z₀, 0)} ⊗ δ_0 ⊗ δ_g`, `g ∈ Γ`, where `z₀` is the vertex `1`.
* `assembly_surjective_of_subsingleton`: for the trivial group both maps in `ReducedBaumConnes` are
  surjective.
-/

@[expose] public section

open scoped NNReal ENNReal ZeroAtInfty BoundedContinuousFunction Topology
open ContinuousLinearMap (adjoint)
open Filter

namespace BaumConnesCAT0.Loc

open KTheory

noncomputable section

/-! ## Compact multiplication operators -/

section Diagonal

variable {ι Y : Type*} [MetricSpace Y] {pos : ι → Y}

/-- If only finitely many `pos i` are in any given compact set, then every `f ∈ C₀(Y)` acts on `ℓ²(ι)` by a
compact operator. -/
theorem isCompactOperator_mulOp (hpos : Tendsto pos cofinite (cocompact Y)) (f : C₀(Y, ℂ)) :
    IsCompactOperator (mulOp pos f) := by
  classical
  have hf : Tendsto (fun i => f (pos i)) cofinite (𝓝 0) := (zero_at_infty f).comp hpos
  have hcl : IsClosed {T : L2 ι →L[ℂ] L2 ι | IsCompactOperator T} := isClosed_setOfPred_isCompactOperator
  refine hcl.closure_subset (Metric.mem_closure_iff.mpr fun ε hε => ?_)
  have hfin : {i | ¬ ‖f (pos i)‖ < ε / 2}.Finite := by
    have h := (Metric.tendsto_nhds.mp hf (ε / 2) (by positivity))
    simpa only [dist_zero_right, Filter.eventually_cofinite] using h
  let F : Finset ι := hfin.toFinset
  let T : L2 ι →L[ℂ] L2 ι :=
    ∑ i ∈ F, f (pos i) • (innerSL ℂ (delta i)).smulRight (delta i : L2 ι)
  have hT : IsCompactOperator T := by
    have h : ∀ G : Finset ι, IsCompactOperator
        (∑ i ∈ G, f (pos i) • (innerSL ℂ (delta i)).smulRight (delta i : L2 ι) : L2 ι →L[ℂ] L2 ι) := by
      intro G
      induction G using Finset.induction_on with
      | empty => rw [Finset.sum_empty]; exact isCompactOperator_zero
      | insert i G hi ih =>
        rw [Finset.sum_insert hi]
        refine IsCompactOperator.add (IsCompactOperator.smul ?_ (f (pos i))) ih
        have h1 : IsCompactOperator (innerSL ℂ (delta i : L2 ι)) := by
          refine ⟨Metric.closedBall 0 1, isCompact_closedBall _ _, ?_⟩
          exact (innerSL ℂ (delta i : L2 ι)).continuous.continuousAt.preimage_mem_nhds
            (by rw [map_zero]; exact Metric.closedBall_mem_nhds _ one_pos)
        exact h1.clm_comp ((ContinuousLinearMap.id ℂ ℂ).smulRight (delta i : L2 ι))
    exact h F
  refine ⟨T, hT, ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity : 0 ≤ ε / 2) fun ξ => ?_)
    (half_lt_self hε)
  have hTi : ∀ j, T ξ j = if j ∈ F then f (pos j) * ξ j else 0 := fun j => by
    have h1 : T ξ = ∑ i ∈ F, f (pos i) • ξ i • (delta i : L2 ι) := by
      rw [sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        inner_delta]
    have h2 : T ξ j = ∑ i ∈ F, f (pos i) * (ξ i * (delta i : L2 ι) j) := by
      rw [← inner_delta j (T ξ), h1, inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_delta]; rfl
    rw [h2]
    split_ifs with hj
    · rw [Finset.sum_eq_single j, delta_self, mul_one]
      · intro i _ hij; rw [delta_ne (Ne.symm hij), mul_zero, mul_zero]
      · intro h; exact absurd hj h
    · refine Finset.sum_eq_zero fun i hi => ?_
      rw [delta_ne fun h => hj (by rw [h]; exact hi), mul_zero, mul_zero]
  refine lp.norm_le_of_forall_sum_le two_pos_toReal (by positivity) fun G => ?_
  rw [Real.mul_rpow (by positivity) (norm_nonneg _)]
  calc ∑ i ∈ G, ‖((mulOp pos f - T) ξ) i‖ ^ (2 : ℝ≥0∞).toReal
      ≤ ∑ i ∈ G, (ε / 2) ^ (2 : ℝ≥0∞).toReal * ‖ξ i‖ ^ (2 : ℝ≥0∞).toReal := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Real.mul_rpow (by positivity) (norm_nonneg _)]
        refine Real.rpow_le_rpow (norm_nonneg _) ?_ two_pos_toReal.le
        have h3 : ((mulOp pos f - T) ξ) i = f (pos i) * ξ i - T ξ i := rfl
        rw [h3, hTi]
        split_ifs with hi
        · rw [sub_self, norm_zero]; positivity
        · rw [sub_zero, norm_mul]
          have h4 : ‖f (pos i)‖ < ε / 2 := by
            by_contra h5
            exact hi (hfin.mem_toFinset.mpr h5)
          exact mul_le_mul_of_nonneg_right h4.le (norm_nonneg _)
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (lp.sum_rpow_le_norm_rpow two_pos_toReal ξ G) (by positivity)

end Diagonal

variable {Γ : Type*} [Group Γ]

/-! ## A nonzero projection for every group -/

section Projection

variable (ℓ : LengthFunction Γ) (s : ℝ≥0)

private theorem support_single_one : (Finsupp.single (1 : Γ) (1 : ℝ)).support = {1} := by
  classical
  ext b
  rw [Finsupp.mem_support_iff, Finsupp.single_apply, Finset.mem_singleton]
  by_cases h : 1 = b
  · simp [h]
  · simp [h, Ne.symm h]

/-- The vertex `1` of `P_s(Γ)`. -/
def vertex : Rips ℓ s where
  coord := Finsupp.single 1 1
  nonneg g := by
    classical
    rw [Finsupp.single_apply]; split_ifs <;> norm_num
  sum_eq_one := by
    rw [support_single_one, Finset.sum_singleton, Finsupp.single_eq_same]
  dist_le g hg h hh := by
    rw [support_single_one, Finset.mem_singleton] at hg hh
    rw [hg, hh, mul_inv_cancel, ℓ.len_one, Nat.cast_zero]
    exact s.2

theorem smul_vertex_coord (g h : Γ) (hh : (g • vertex ℓ s).coord h ≠ 0) : h = g⁻¹ := by
  rw [Rips.smul_coord] at hh
  by_contra hne
  refine hh (Finsupp.single_eq_of_ne fun h1 => hne ?_)
  exact eq_inv_of_mul_eq_one_left h1

/-- The indices `((g z₀, 0), 0, g)`. -/
def orbitIdx : Γ ↪ Idx ℓ s where
  toFun g := shift g ((⟨vertex ℓ s, fun h => by
    classical
    refine ⟨if 1 = h then 1 else 0, ?_⟩
    change (Finsupp.single 1 1 : Γ →₀ ℝ) h = _
    rw [Finsupp.single_apply]; split_ifs <;> simp⟩, 0), 0, 1)
  inj' g h hgh := by
    have h1 : g * 1 = h * 1 := congrArg (fun i => i.2.2) hgh
    simpa using h1

theorem pt_orbitIdx (g : Γ) : pt (orbitIdx ℓ s g) = g • vertex ℓ s := rfl

theorem tendsto_orbit : Tendsto (fun g : Γ => g • vertex ℓ s) cofinite (cocompact (Rips ℓ s)) := by
  rw [(hasBasis_cocompact).tendsto_right_iff]
  intro C hC
  rw [Filter.eventually_cofinite]
  obtain ⟨F, hF⟩ := Rips.exists_finset_of_isCompact hC
  refine (F.finite_toSet.preimage inv_injective.injOn).subset fun g hg => ?_
  have hg' : g • vertex ℓ s ∈ C := by
    by_contra h; exact hg h
  obtain ⟨a, ha, ha'⟩ := hF _ hg'
  change g⁻¹ ∈ (F : Set Γ)
  rwa [← smul_vertex_coord ℓ s g a ha']

/-- The projection onto the closed span of the vectors `δ_{(g z₀, 0)} ⊗ δ_0 ⊗ δ_g`. -/
def orbitProj : Op ℓ s := conj (orbitIdx ℓ s) (ContinuousLinearMap.id ℂ (L2 Γ))

theorem entry_orbitProj {i j : Idx ℓ s} (h : entry (orbitProj ℓ s) i j ≠ 0) :
    ∃ g, i = orbitIdx ℓ s g ∧ j = orbitIdx ℓ s g := by
  obtain ⟨g, g', rfl, rfl, h1⟩ := exists_of_entry_conj h
  have h2 : g = g' := by
    by_contra hne
    exact h1 (delta_ne hne)
  exact ⟨g, rfl, by rw [h2]⟩

theorem metricProp_orbitProj : metricProp pt (orbitProj ℓ s) = 0 :=
  le_antisymm (metricProp_le_iff.mpr fun i j h => by
    obtain ⟨g, rfl, rfl⟩ := entry_orbitProj ℓ s h
    rw [edist_self]) bot_le

theorem groupBound_orbitProj : GroupBound (orbitProj ℓ s) 0 := fun i j h a ha b hb => by
  obtain ⟨g, rfl, rfl⟩ := entry_orbitProj ℓ s h
  rw [smul_vertex_coord ℓ s g a (Rips.mem_support.mp ha),
    smul_vertex_coord ℓ s g b (Rips.mem_support.mp hb), mul_inv_cancel, ℓ.len_one]

theorem isInvariant_orbitProj : IsInvariant (orbitProj ℓ s) := by
  refine isInvariant_of_comm fun h => ?_
  have h1 : ∀ h : Γ, rep h ∘L pushL (orbitIdx ℓ s)
      = pushL (orbitIdx ℓ s) ∘L pushL (Equiv.mulLeft h).toEmbedding := fun h => by
    refine ext_delta fun g => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, pushL_delta, rep, pushL_delta,
      pushL_delta, pushL_delta]
    congr 1
    change shift h (shift g _) = shift (h * g) _
    simp [shift, mul_smul, mul_assoc]
  have h2 := congrArg adjoint (h1 h⁻¹)
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, adjoint_rep, inv_inv,
    adjoint_pushL_equiv] at h2
  have h3 : (Equiv.mulLeft h⁻¹ : Γ ≃ Γ).symm = Equiv.mulLeft h := by ext g; simp
  rw [h3] at h2
  have h4 : orbitProj ℓ s = pushL (orbitIdx ℓ s) ∘L adjoint (pushL (orbitIdx ℓ s)) := by
    change pushL (orbitIdx ℓ s) ∘L ContinuousLinearMap.id ℂ (L2 Γ) ∘L _ = _
    rw [ContinuousLinearMap.id_comp]
  rw [h4, ← ContinuousLinearMap.comp_assoc, h1, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.comp_assoc, h2]

theorem isLocCompact_orbitProj : IsLocCompact pt (orbitProj ℓ s) := by
  have hleft : ∀ f : C₀(Rips ℓ s, ℂ), IsCompactOperator (mulOp pt f ∘L (orbitProj ℓ s : Bd ℓ s)) := by
    intro f
    have h1 : mulOp pt f ∘L pushL (orbitIdx ℓ s)
        = pushL (orbitIdx ℓ s) ∘L mulOp (fun g : Γ => g • vertex ℓ s) f := by
      refine ext_delta fun g => ?_
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, pushL_delta, mulOp_delta,
        mulOp_delta, map_smul, pushL_delta]
      rfl
    have h2 : mulOp pt f ∘L (orbitProj ℓ s : Bd ℓ s) = pushL (orbitIdx ℓ s) ∘L
        mulOp (fun g : Γ => g • vertex ℓ s) f ∘L adjoint (pushL (orbitIdx ℓ s)) := by
      change mulOp pt f ∘L pushL (orbitIdx ℓ s) ∘L ContinuousLinearMap.id ℂ (L2 Γ) ∘L _ = _
      rw [ContinuousLinearMap.id_comp, ← ContinuousLinearMap.comp_assoc, h1]
      rfl
    rw [h2]
    exact ((isCompactOperator_mulOp (tendsto_orbit ℓ s) f).comp_clm
      (adjoint (pushL (orbitIdx ℓ s)))).clm_comp (pushL (orbitIdx ℓ s))
  have hself : adjoint (orbitProj ℓ s : Bd ℓ s) = orbitProj ℓ s := by
    change adjoint (pushL (orbitIdx ℓ s) ∘L ContinuousLinearMap.id ℂ (L2 Γ) ∘L
      adjoint (pushL (orbitIdx ℓ s))) = pushL (orbitIdx ℓ s) ∘L ContinuousLinearMap.id ℂ (L2 Γ) ∘L
      adjoint (pushL (orbitIdx ℓ s))
    rw [ContinuousLinearMap.id_comp, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  intro f
  refine ⟨hleft f, ?_⟩
  have h3 := isCompactOperator_adjoint (hleft (star f))
  have h4 : adjoint (mulOp pt (star f) ∘L (orbitProj ℓ s : Bd ℓ s)) = (orbitProj ℓ s : Bd ℓ s) ∘L mulOp pt f := by
    have h5 := ContinuousLinearMap.adjoint_comp (mulOp pt (star f)) (orbitProj ℓ s : Bd ℓ s)
    rw [adjoint_mulOp, star_star] at h5
    exact h5.trans (congrArg (fun T : Bd ℓ s => T ∘L mulOp pt f) hself)
  rw [h4] at h3
  exact h3

theorem orbitProj_mem : orbitProj ℓ s ∈ algRoe ℓ s :=
  ⟨isInvariant_orbitProj ℓ s, isLocCompact_orbitProj ℓ s,
    (groupProp_lt_top_iff (isInvariant_orbitProj ℓ s)).mpr ⟨0, groupBound_orbitProj ℓ s⟩⟩

theorem isStarProjection_orbitProj : IsStarProjection (orbitProj ℓ s) := by
  have h : IsStarProjection (1 : L2 Γ →L[ℂ] L2 Γ) := .one _
  exact ⟨by
    change conj (orbitIdx ℓ s) 1 * conj (orbitIdx ℓ s) 1 = conj (orbitIdx ℓ s) 1
    rw [← map_mul, mul_one], by
    change star (conj (orbitIdx ℓ s) 1) = conj (orbitIdx ℓ s) 1
    rw [← map_star, star_one]⟩

theorem orbitProj_ne_zero : orbitProj ℓ s ≠ 0 := by
  intro h
  have h1 : orbitProj ℓ s = pushL (orbitIdx ℓ s) ∘L adjoint (pushL (orbitIdx ℓ s)) := by
    change pushL (orbitIdx ℓ s) ∘L ContinuousLinearMap.id ℂ (L2 Γ) ∘L _ = _
    rw [ContinuousLinearMap.id_comp]
  have h2 : pushL (orbitIdx ℓ s) (adjoint (pushL (orbitIdx ℓ s)) (pushL (orbitIdx ℓ s) (delta 1))) = 0 := by
    have h3 : (pushL (orbitIdx ℓ s) ∘L adjoint (pushL (orbitIdx ℓ s)) : Bd ℓ s) = 0 := h1.symm.trans h
    exact DFunLike.congr_fun h3 _
  have h4 : adjoint (pushL (orbitIdx ℓ s)) (pushL (orbitIdx ℓ s) (delta 1)) = delta 1 :=
    DFunLike.congr_fun (adjoint_pushL_comp (orbitIdx ℓ s)) _
  rw [h4, pushL_delta] at h2
  have h5 := congrArg (fun ξ : L2 (Idx ℓ s) => ξ (orbitIdx ℓ s 1)) h2
  simp only [delta_self] at h5
  exact one_ne_zero h5

/-- The constant functions, as a homomorphism. -/
def constBCF (X : Type*) [TopologicalSpace X] (A : Type*) [NonUnitalCStarAlgebra A] :
    A →⋆ₙₐ[ℂ] (X →ᵇ A) where
  toFun := BoundedContinuousFunction.const X
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

/-- A constant path is in the localization algebra if its value has finite `Γ`-propagation and metric
propagation zero. -/
theorem const_mem_algLoc {ℓ : LengthFunction Γ} {s : ℝ≥0} {T : Roe ℓ s} (h1 : groupProp (toOp T) < ⊤)
    (h2 : metricProp pt (toOp T) = 0) : constBCF ℝ≥0 (Roe ℓ s) T ∈ algLoc ℓ s := by
  obtain ⟨R, hR⟩ := ENat.ne_top_iff_exists.mp h1.ne
  refine ⟨uniformContinuous_const, ⟨R, fun _ => hR.ge⟩, ?_⟩
  have h3 : (fun t : ℝ≥0 => metricProp pt (toOp (constBCF ℝ≥0 (Roe ℓ s) T t))) = fun _ => 0 :=
    funext fun _ => h2
  rw [h3]
  exact tendsto_const_nhds

/-- For every group with a proper length function and every `s ≥ 0`, the localization algebra of `P_s(Γ)`
contains a projection whose value at zero is a nonzero projection of the Roe algebra. -/
theorem exists_projection : ∃ p : LocRoe ℓ s, IsStarProjection p ∧
    IsStarProjection (evalZero ℓ s p) ∧ evalZero ℓ s p ≠ 0 := by
  let q : Roe ℓ s := toClos (algRoe ℓ s) (orbitProj ℓ s) (orbitProj_mem ℓ s)
  have hq : toOp q = orbitProj ℓ s := rfl
  have hq1 : q * q = q := toOp_injective (by
    rw [map_mul, hq]; exact (isStarProjection_orbitProj ℓ s).isIdempotentElem)
  have hq2 : star q = q := toOp_injective (by
    rw [map_star, hq]; exact (isStarProjection_orbitProj ℓ s).isSelfAdjoint)
  have hmem : constBCF ℝ≥0 (Roe ℓ s) q ∈ algLoc ℓ s :=
    const_mem_algLoc (orbitProj_mem ℓ s).2.2 (metricProp_orbitProj ℓ s)
  let p : LocRoe ℓ s := toClos (algLoc ℓ s) _ hmem
  have hp : toPath ℓ s p = constBCF ℝ≥0 (Roe ℓ s) q := rfl
  refine ⟨p, ⟨toPath_injective ?_, toPath_injective ?_⟩, ⟨hq1, hq2⟩, fun h => ?_⟩
  · rw [map_mul, hp, ← map_mul, hq1]
  · rw [map_star, hp, ← map_star, hq2]
  · have h1 : q = 0 := h
    have h2 := congrArg toOp h1
    rw [hq, map_zero] at h2
    exact orbitProj_ne_zero ℓ s h2

end Projection

/-! ## The trivial group: constant paths -/

section Trivial

variable [Subsingleton Γ] {ℓ : LengthFunction Γ} {s : ℝ≥0}

/-- For the trivial group the Rips complex is a point. -/
instance : Subsingleton (Rips ℓ s) := ⟨fun z w => by
  have h : ∀ x : Rips ℓ s, x.coord 1 = 1 := fun x => by
    obtain ⟨a, ha⟩ := x.support_nonempty
    have h1 : x.coord.support = {1} := by
      ext b
      rw [Subsingleton.elim b a, Subsingleton.elim (1 : Γ) a]
      simpa using Rips.mem_support.mp ha
    rw [← x.sum_eq_one, h1, Finset.sum_singleton]
  exact Rips.ext (Finsupp.ext fun g => by rw [Subsingleton.elim g 1, h, h])⟩

theorem const_mem_of_subsingleton (T : Roe ℓ s) : constBCF ℝ≥0 (Roe ℓ s) T ∈ algLoc ℓ s := by
  refine const_mem_algLoc ?_ ?_
  · refine lt_of_le_of_lt (iSup₂_le fun g _ => ?_) (ENat.natCast_lt_top 0)
    rw [Subsingleton.elim g 1, ℓ.len_one]
  · refine le_antisymm (metricProp_le_iff.mpr fun i j _ => ?_) bot_le
    rw [Subsingleton.elim (pt i) (pt j), edist_self]

/-- For the trivial group: the homomorphism from the Roe algebra to the constant paths. -/
def constLoc (ℓ : LengthFunction Γ) (s : ℝ≥0) : Roe ℓ s →⋆ₙₐ[ℂ] LocRoe ℓ s where
  toFun T := toClos (algLoc ℓ s) _ (const_mem_of_subsingleton T)
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

theorem evalZero_comp_constLoc : (evalZero ℓ s).comp (constLoc ℓ s) = NonUnitalStarAlgHom.id ℂ _ := rfl

/-- For the trivial group both maps in `ReducedBaumConnes` are surjective. -/
theorem assembly_surjective_of_subsingleton (ℓ : LengthFunction Γ) :
    Function.Surjective (assembly₀ ℓ) ∧ Function.Surjective (assembly₁ ℓ) := by
  constructor
  · intro y
    induction y using DirectLimit.induction with | _ s x
    refine ⟨⟦⟨s, K₀.map (constLoc ℓ s) x⟩⟧, ?_⟩
    have h : K₀.map (evalZero ℓ s) (K₀.map (constLoc ℓ s) x) = x := by
      rw [← K₀.map_comp, evalZero_comp_constLoc, K₀.map_id]
    exact congrArg (fun x => (⟦⟨s, x⟩⟧ : LimRoe₀ ℓ)) h
  · intro y
    induction y using DirectLimit.induction with | _ s x
    refine ⟨⟦⟨s, K₁.map (constLoc ℓ s) x⟩⟧, ?_⟩
    have h : K₁.map (evalZero ℓ s) (K₁.map (constLoc ℓ s) x) = x := by
      rw [← K₁.map_comp, evalZero_comp_constLoc, K₁.map_id]
    exact congrArg (fun x => (⟦⟨s, x⟩⟧ : LimRoe₁ ℓ)) h

end Trivial

end

end BaumConnesCAT0.Loc
