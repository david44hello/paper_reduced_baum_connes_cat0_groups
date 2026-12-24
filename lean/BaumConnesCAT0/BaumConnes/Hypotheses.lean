-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.BaumConnes.Definition

/-!
# The hypotheses of Definition B.1 hold for the choices made

Definition B.1 of Guentner, Willett and Yu asks for a locally compact metric space `Y` with a proper,
cocompact and isometric action of `Γ`, for a compact set `K` with `Γ K = Y`, and for a non-degenerate
covariant representation `H_Y` of `C₀(Y)` in which no nonzero element of `C₀(Y)` acts as a compact operator.
Here `Y = P_s(Γ)`, `K = Rips.baseSet ℓ s` and `H_Y = ℓ²(Z_s × ℕ)`. For every group `Γ` with a proper length
function, the trivial group included, and for every `s ≥ 0`:

* `P_s(Γ)` is locally compact (an instance in `Definitions.lean`),
* the action is isometric (`Rips.dist_smul`), cocompact (`Rips.isCompact_baseSet` and
  `Rips.iUnion_smul_baseSet`) and proper (`Rips.finite_smul_inter`),
* `Z_s` is dense in `P_s(Γ)` (`Rips.dense_ratPoints`),
* `C₀(P_s(Γ))` acts on `ℓ²(Z_s × ℕ)` by a *-homomorphism (`mulOp_add`, `mulOp_smul`, `mulOp_mul`,
  `adjoint_mulOp`),
* `ℓ²(Z_s × ℕ)` is non-degenerate (`exists_mulOp_delta`), covariant (`shiftY_mul` and
  `shiftY_comp_mulOp`, and for the whole Hilbert space `rep_mul` and `rep_comp_mulOp`) and no nonzero `f ∈ C₀(P_s(Γ))` acts on it as a compact operator
  (`not_isCompactOperator_mulOp`).
-/

@[expose] public section

open scoped NNReal ENNReal ZeroAtInfty Pointwise Topology
open Filter

namespace BaumConnesCAT0.Loc

variable {Γ : Type*} [Group Γ] {ℓ : LengthFunction Γ} {s : ℝ≥0}

namespace Rips

/-- A compact subset of `P_s(Γ)` is covered by finitely many open stars of vertices. -/
theorem exists_finset_of_isCompact {C : Set (Rips ℓ s)} (hC : IsCompact C) :
    ∃ F : Finset Γ, ∀ z ∈ C, ∃ a ∈ F, z.coord a ≠ 0 := by
  obtain ⟨F, hF⟩ := hC.elim_finite_subcover (fun a : Γ => {w : Rips ℓ s | w.coord a ≠ 0})
    (fun a => isOpen_ne_fun (continuous_coord a) continuous_const) fun w _ => by
      obtain ⟨a, ha⟩ := w.support_nonempty
      exact Set.mem_iUnion.mpr ⟨a, mem_support.mp ha⟩
  refine ⟨F, fun z hz => ?_⟩
  obtain ⟨a, ha, ha'⟩ := Set.mem_iUnion₂.mp (hF hz)
  exact ⟨a, ha, ha'⟩

/-- The action is proper: a compact set meets only finitely many of its translates. -/
theorem finite_smul_inter {C : Set (Rips ℓ s)} (hC : IsCompact C) :
    {g : Γ | (g • C ∩ C).Nonempty}.Finite := by
  obtain ⟨F, hF⟩ := exists_finset_of_isCompact hC
  refine ((F.finite_toSet.prod F.finite_toSet).biUnion fun p _ =>
    (finite_near ℓ s p.1).preimage (mul_right_injective p.2).injOn).subset ?_
  rintro g ⟨_, ⟨z, hz, rfl⟩, hz'⟩
  obtain ⟨a, ha, haz⟩ := hF z hz
  obtain ⟨b, hb, hbz⟩ := hF _ hz'
  refine Set.mem_iUnion₂.mpr ⟨(a, b), ⟨ha, hb⟩, ?_⟩
  have h1 : z.coord (b * g) ≠ 0 := by rwa [← smul_coord]
  exact z.dist_le (b * g) (mem_support.mpr h1) a (mem_support.mpr haz)

/-- The points with rational coordinates are dense in `P_s(Γ)`. -/
theorem dense_ratPoints : Dense (ratPoints ℓ s) := by
  classical
  intro z
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨a, ha⟩ := z.support_nonempty
  set F := z.coord.support.erase a with hF
  have hη : 0 < ε / (2 * (F.card + 1)) := by positivity
  have hq : ∀ g, ∃ q : ℚ, 0 ≤ q ∧ (g ∈ F → (q : ℝ) ≤ z.coord g ∧ z.coord g - q < ε / (2 * (F.card + 1))) ∧
      (g ∉ F → q = 0) := fun g => by
    by_cases hg : g ∈ F
    · have hpos : 0 < z.coord g := lt_of_le_of_ne (z.nonneg g)
        (Ne.symm (mem_support.mp (Finset.mem_of_mem_erase hg)))
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
        (max_lt hpos (sub_lt_self (z.coord g) hη) : max 0 (z.coord g - _) < z.coord g)
      refine ⟨q, ?_, fun _ => ⟨hq2.le, ?_⟩, fun h => absurd hg h⟩
      · exact_mod_cast ((le_max_left _ _).trans hq1.le)
      · have := (le_max_right _ _).trans_lt hq1
        linarith
    · exact ⟨0, le_rfl, fun h => absurd h hg, fun _ => rfl⟩
  choose q hq0 hq1 hq2 using hq
  have haF : a ∉ F := Finset.notMem_erase a _
  have hins : insert a F = z.coord.support := Finset.insert_erase ha
  have hsumz : z.coord a + ∑ g ∈ F, z.coord g = 1 := by
    rw [← Finset.sum_insert haF, hins]; exact z.sum_eq_one
  have hle : ∑ g ∈ F, (q g : ℝ) ≤ ∑ g ∈ F, z.coord g := Finset.sum_le_sum fun g hg => (hq1 g hg).1
  let c : Γ → ℝ := fun g => if g = a then 1 - ∑ h ∈ F, (q h : ℝ) else q g
  have hca : c a = 1 - ∑ h ∈ F, (q h : ℝ) := ite_eq_left rfl
  have hcg : ∀ g, g ≠ a → c g = q g := fun g hg => ite_eq_right hg
  have hcs : ∀ g, c g ≠ 0 → g ∈ z.coord.support := fun g hg => by
    by_cases h : g = a
    · rw [h]; exact ha
    · by_contra h'
      refine hg ?_
      rw [hcg g h, hq2 g fun h'' => h' (Finset.mem_of_mem_erase h''), Rat.cast_zero]
  let w : Rips ℓ s :=
    { coord := Finsupp.onFinset z.coord.support c hcs
      nonneg := fun g => by
        change 0 ≤ c g
        by_cases h : g = a
        · rw [h, hca]; linarith [z.nonneg a]
        · rw [hcg g h]; exact_mod_cast hq0 g
      sum_eq_one := by
        rw [Finset.sum_subset (Finsupp.support_onFinset_subset (hf := hcs))
          fun g _ hg => Finsupp.notMem_support_iff.mp hg]
        change ∑ g ∈ z.coord.support, c g = 1
        rw [← hins, Finset.sum_insert haF, hca,
          Finset.sum_congr rfl fun g hg => hcg g fun h => haF (h ▸ hg)]
        ring
      dist_le := fun g hg h hh => z.dist_le g (hcs g (Finsupp.mem_support_iff.mp hg)) h
        (hcs h (Finsupp.mem_support_iff.mp hh)) }
  refine ⟨w, fun g => ?_, ?_⟩
  · change ∃ r : ℚ, c g = r
    by_cases h : g = a
    · exact ⟨1 - ∑ h ∈ F, q h, by rw [h, hca]; push_cast; rfl⟩
    · exact ⟨q g, hcg g h⟩
  · rw [dist_eq_sum z w subset_rfl (Finsupp.support_onFinset_subset (hf := hcs))]
    change ∑ g ∈ z.coord.support, |z.coord g - c g| < ε
    rw [← hins, Finset.sum_insert haF, hca]
    have h1 : ∑ g ∈ F, |z.coord g - c g| = ∑ g ∈ F, z.coord g - ∑ g ∈ F, (q g : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun g hg => ?_
      rw [hcg g fun h => haF (h ▸ hg), abs_of_nonneg (sub_nonneg.mpr (hq1 g hg).1)]
    have h2 : ∑ g ∈ F, z.coord g - ∑ g ∈ F, (q g : ℝ) ≤ F.card * (ε / (2 * (F.card + 1))) := by
      rw [← Finset.sum_sub_distrib, ← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun g hg => (hq1 g hg).2.le
    have h3 : (F.card : ℝ) * (ε / (2 * (F.card + 1))) < ε / 2 := by
      have hc : (0 : ℝ) < F.card + 1 := by positivity
      have : (F.card : ℝ) * (ε / (2 * (F.card + 1))) = ε / 2 * (F.card / (F.card + 1)) := by field_simp
      rw [this]
      refine mul_lt_of_lt_one_right (by positivity) ?_
      rw [div_lt_one hc]; linarith
    have h4 : |z.coord a - (1 - ∑ h ∈ F, (q h : ℝ))| = ∑ g ∈ F, z.coord g - ∑ g ∈ F, (q g : ℝ) := by
      rw [show z.coord a - (1 - ∑ h ∈ F, (q h : ℝ))
        = -(∑ g ∈ F, z.coord g - ∑ g ∈ F, (q g : ℝ)) by linarith, abs_neg,
        abs_of_nonneg (sub_nonneg.mpr hle)]
    rw [h1, h4]
    linarith

end Rips

section Representation

variable {ι Y : Type*} [MetricSpace Y] (pos : ι → Y)

/-- The action of `C₀(Y)` on `ℓ²(ι)` is additive. -/
theorem mulOp_add (f f' : C₀(Y, ℂ)) : mulOp pos (f + f') = mulOp pos f + mulOp pos f' :=
  ContinuousLinearMap.ext fun ξ => lp.ext (funext fun i => add_mul (f (pos i)) (f' (pos i)) (ξ i))

/-- The action of `C₀(Y)` on `ℓ²(ι)` is linear. -/
theorem mulOp_smul (c : ℂ) (f : C₀(Y, ℂ)) : mulOp pos (c • f) = c • mulOp pos f :=
  ContinuousLinearMap.ext fun ξ => lp.ext (funext fun i => mul_assoc c (f (pos i)) (ξ i))

/-- The action of `C₀(Y)` on `ℓ²(ι)` is multiplicative. With `adjoint_mulOp` it is a representation of the
C*-algebra `C₀(Y)`. -/
theorem mulOp_mul (f f' : C₀(Y, ℂ)) : mulOp pos (f * f') = mulOp pos f ∘L mulOp pos f' :=
  ContinuousLinearMap.ext fun ξ => lp.ext (funext fun i => mul_assoc (f (pos i)) (f' (pos i)) (ξ i))

end Representation

/-- The representation of `C₀(P_s(Γ))` on `H_Y = ℓ²(Z_s × ℕ)` is non-degenerate: every basis vector is of the
form `f ξ`. -/
theorem exists_mulOp_delta (i : Rips.ratPoints ℓ s × ℕ) :
    ∃ (f : C₀(Rips ℓ s, ℂ)) (ξ : L2 (Rips.ratPoints ℓ s × ℕ)), mulOp (fun i => i.1.1) f ξ = delta i := by
  obtain ⟨f, hf, -⟩ := exists_bump isOpen_univ (Set.mem_univ i.1.1)
  exact ⟨f, (f i.1.1)⁻¹ • delta i, by rw [map_smul, mulOp_delta, smul_smul, inv_mul_cancel₀ hf, one_smul]⟩

/-- The permutation `(z, m) ↦ (g z, m)` of `Z_s × ℕ`. -/
noncomputable def shiftY (g : Γ) : Rips.ratPoints ℓ s × ℕ ≃ Rips.ratPoints ℓ s × ℕ where
  toFun i := (⟨g • i.1.1, Rips.smul_mem_ratPoints g i.1.2⟩, i.2)
  invFun i := (⟨g⁻¹ • i.1.1, Rips.smul_mem_ratPoints g⁻¹ i.1.2⟩, i.2)
  left_inv i := by simp
  right_inv i := by simp

/-- `Γ` acts on `H_Y = ℓ²(Z_s × ℕ)`: the unitaries `u_g : δ_{(z, m)} ↦ δ_{(g z, m)}` satisfy
`u_g u_h = u_{g h}`. -/
theorem shiftY_mul (g h : Γ) :
    (pushL (shiftY g).toEmbedding ∘L pushL (shiftY h).toEmbedding :
      L2 (Rips.ratPoints ℓ s × ℕ) →L[ℂ] L2 (Rips.ratPoints ℓ s × ℕ)) = pushL (shiftY (g * h)).toEmbedding := by
  refine ext_delta fun i => ?_
  rw [ContinuousLinearMap.comp_apply, pushL_delta, pushL_delta, pushL_delta]
  congr 1
  change shiftY g (shiftY h i) = shiftY (g * h) i
  simp [shiftY, mul_smul]

/-- The representation on `H_Y = ℓ²(Z_s × ℕ)` is covariant: `u_g f u_g* = f'` for `f'(z) = f(g⁻¹ z)`, where
`u_g` is the unitary `δ_{(z, m)} ↦ δ_{(g z, m)}`. -/
theorem shiftY_comp_mulOp (g : Γ) (f f' : C₀(Rips ℓ s, ℂ)) (hf : ∀ z, f' z = f (g⁻¹ • z)) :
    pushL (shiftY g).toEmbedding ∘L mulOp (fun i : Rips.ratPoints ℓ s × ℕ => i.1.1) f
        ∘L ContinuousLinearMap.adjoint (pushL (shiftY g).toEmbedding)
      = mulOp (fun i : Rips.ratPoints ℓ s × ℕ => i.1.1) f' := by
  have h : pushL (shiftY g).toEmbedding ∘L mulOp (fun i : Rips.ratPoints ℓ s × ℕ => i.1.1) f
      = mulOp (fun i : Rips.ratPoints ℓ s × ℕ => i.1.1) f' ∘L pushL (shiftY g).toEmbedding := by
    refine ext_delta fun i => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, mulOp_delta, map_smul,
      pushL_delta, mulOp_delta, hf]
    congr 2
    change i.1.1 = g⁻¹ • (g • i.1.1)
    rw [inv_smul_smul]
  have h2 : pushL (shiftY g).toEmbedding ∘L pushL (shiftY (ℓ := ℓ) (s := s) g).symm.toEmbedding
      = ContinuousLinearMap.id ℂ _ := by
    refine ext_delta fun i => ?_
    rw [ContinuousLinearMap.comp_apply, pushL_delta, pushL_delta]
    exact congrArg delta ((shiftY g).apply_symm_apply i)
  rw [← ContinuousLinearMap.comp_assoc, h, ContinuousLinearMap.comp_assoc, adjoint_pushL_equiv, h2,
    ContinuousLinearMap.comp_id]

/-- The representation is covariant: `u_g f u_g⁻¹ = f'` for `f'(z) = f(g⁻¹ z)`. This is for the whole Hilbert
space `H_Y ⊗ ℓ²(ℕ) ⊗ ℓ²(Γ)`, on which `C₀(P_s(Γ))` acts through the first factor. -/
theorem rep_comp_mulOp (g : Γ) (f f' : C₀(Rips ℓ s, ℂ)) (hf : ∀ z, f' z = f (g⁻¹ • z)) :
    (rep g ∘L mulOp pt f ∘L rep g⁻¹ : Bd ℓ s) = mulOp pt f' := by
  have h : (rep g ∘L mulOp pt f : Bd ℓ s) = mulOp pt f' ∘L rep g := by
    refine ext_delta fun i => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, mulOp_delta, map_smul, rep,
      pushL_delta, mulOp_delta, hf]
    congr 2
    change pt i = g⁻¹ • (g • pt i)
    rw [inv_smul_smul]
  rw [← ContinuousLinearMap.comp_assoc, h, ContinuousLinearMap.comp_assoc, rep_mul, mul_inv_cancel, rep_one,
    ContinuousLinearMap.comp_id]

/-- No nonzero `f ∈ C₀(P_s(Γ))` acts on `H_Y = ℓ²(Z_s × ℕ)` as a compact operator. This holds for every `s`
and every group with a proper length function. For `ℓ²(Z_s)` alone it would be false if `P_s(Γ)` is a
point. -/
theorem not_isCompactOperator_mulOp {f : C₀(Rips ℓ s, ℂ)} (hf : f ≠ 0) :
    ¬ IsCompactOperator (mulOp (fun i : Rips.ratPoints ℓ s × ℕ => i.1.1) f) := by
  intro hcomp
  obtain ⟨y, hy⟩ : ∃ y, f y ≠ 0 := by
    by_contra h
    exact hf (ZeroAtInftyContinuousMap.ext fun y => by
      by_contra h'; exact h ⟨y, h'⟩)
  obtain ⟨z, hz, hzr⟩ := Rips.dense_ratPoints.inter_open_nonempty _
    (isOpen_ne_fun f.continuous (continuous_const (y := (0 : ℂ)))) ⟨y, hy⟩
  let e : ℕ → L2 (Rips.ratPoints ℓ s × ℕ) := fun n => delta (⟨z, hzr⟩, n)
  have he : ∀ n, mulOp (fun i : Rips.ratPoints ℓ s × ℕ => i.1.1) f (e n) = f z • e n := fun n =>
    mulOp_delta f _
  have hK := hcomp.isCompact_closure_image_closedBall 1
  have hmem : ∀ n, f z • e n ∈ closure (mulOp (fun i : Rips.ratPoints ℓ s × ℕ => i.1.1) f ''
      Metric.closedBall 0 1) := fun n => by
    refine subset_closure ⟨e n, ?_, he n⟩
    rw [mem_closedBall_zero_iff]
    exact (orthonormal_delta.1 _).le
  obtain ⟨a, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  have hz' : 0 < ‖f z‖ := norm_pos_iff.mpr hz
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hlim.cauchySeq ‖f z‖ hz'
  have h1 := hN (N + 1) (Nat.le_succ N)
  have hne : φ N ≠ φ (N + 1) := (hφ (Nat.lt_succ_self N)).ne
  have h2 : ‖f z‖ ≤ dist (f z • e (φ (N + 1))) (f z • e (φ N)) := by
    rw [dist_eq_norm, ← smul_sub, norm_smul]
    refine le_mul_of_one_le_right hz'.le ?_
    have h3 := lp.norm_apply_le_norm (p := 2) (by norm_num) (e (φ (N + 1)) - e (φ N))
      (⟨z, hzr⟩, φ (N + 1))
    have h4 : (e (φ (N + 1)) - e (φ N)) (⟨z, hzr⟩, φ (N + 1)) = 1 := by
      change e (φ (N + 1)) (⟨z, hzr⟩, φ (N + 1)) - e (φ N) (⟨z, hzr⟩, φ (N + 1)) = 1
      rw [show e (φ (N + 1)) (⟨z, hzr⟩, φ (N + 1)) = 1 from delta_self _,
        show e (φ N) (⟨z, hzr⟩, φ (N + 1)) = 0 from
          delta_ne fun h => hne (congrArg Prod.snd h).symm, sub_zero]
    rw [h4, norm_one] at h3
    exact h3
  exact absurd h1 (not_lt.mpr h2)

end BaumConnesCAT0.Loc
