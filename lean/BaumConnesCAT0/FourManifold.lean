-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.HigherRank
public import BaumConnesCAT0.Comparison

/-!
# Corollary 3.7: products with manifolds of dimension at most three, and reducible four-manifolds
-/

@[expose] public section

namespace BaumConnesCAT0

universe u v w

/-! ### Products of `CAT(0)` spaces -/

/-- The comparison inequality for all points of segments follows from the inequality for one point of every ratio. -/
theorem isCAT0_of_fraction {X : Type*} [MetricSpace X]
    (hgeod : ∀ x y : X, ∃ c : ℝ → X, c 0 = x ∧ c (dist x y) = y ∧
      ∀ s ∈ Set.Icc 0 (dist x y), ∀ t ∈ Set.Icc 0 (dist x y), dist (c s) (c t) = |s - t|)
    (h : ∀ (q r : X) (l : ℝ), 0 ≤ l → l ≤ 1 → ∃ x', ∀ p, dist p x' ^ 2 ≤
      (1 - l) * dist p q ^ 2 + l * dist p r ^ 2 - l * (1 - l) * dist q r ^ 2) : IsCAT0 X := by
  refine ⟨hgeod, fun p q r x hx => ?_⟩
  have hx' : dist q x + dist x r = dist q r := hx
  rcases (dist_nonneg (x := q) (y := r)).eq_or_lt with h0 | hd
  · have h1 : dist q x = 0 := by linarith [dist_nonneg (x := q) (y := x), dist_nonneg (x := x) (y := r)]
    have h2 : dist x r = 0 := by linarith
    simp [← h0, h1, h2]
  · obtain ⟨l, hl⟩ : ∃ l, dist q x = l * dist q r := ⟨dist q x / dist q r, by field_simp⟩
    have hl2 : dist x r = (1 - l) * dist q r := by linarith
    have hl0 : 0 ≤ l := by
      by_contra hneg
      nlinarith [dist_nonneg (x := q) (y := x)]
    have hl1 : l ≤ 1 := by
      by_contra hneg
      nlinarith [dist_nonneg (x := x) (y := r)]
    obtain ⟨x', hx'⟩ := h q r l hl0 hl1
    have h1 := hx' x
    rw [dist_comm x q, hl, hl2] at h1
    have h2 : dist x x' = 0 := by
      have h3 : dist x x' ^ 2 ≤ 0 := h1.trans (le_of_eq (by ring))
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _))
    rw [dist_eq_zero.1 h2, ← dist_eq_zero.1 h2, hl, hl2]
    have h3 := hx' p
    rw [← dist_eq_zero.1 h2] at h3
    calc dist q r * dist p x ^ 2 ≤ dist q r * ((1 - l) * dist p q ^ 2 + l * dist p r ^ 2 - l * (1 - l) * dist q r ^ 2) :=
          mul_le_mul_of_nonneg_left h3 hd.le
      _ = _ := by ring

/-- The product of two `CAT(0)` spaces is a `CAT(0)` space. -/
theorem isCAT0_prod {X Y : Type*} [MetricSpace X] [MetricSpace Y] (hX : IsCAT0 X) (hY : IsCAT0 Y) :
    IsCAT0 (WithLp 2 (X × Y)) := by
  refine isCAT0_of_fraction (fun x y => ?_) fun q r l h0 h1 => ?_
  · have hsq := dist_prod_sq x y
    rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with hd | hd
    · refine ⟨fun _ => x, rfl, dist_eq_zero.1 hd.symm, fun s hs t ht => ?_⟩
      rw [← hd] at hs ht
      rw [le_antisymm hs.2 hs.1, le_antisymm ht.2 ht.1]; simp
    · obtain ⟨c, hc0, hc1, hc⟩ := hX.geodesic x.fst y.fst
      obtain ⟨c', hc0', hc1', hc'⟩ := hY.geodesic x.snd y.snd
      have hmem : ∀ (a : ℝ), 0 ≤ a → ∀ t ∈ Set.Icc 0 (dist x y), t / dist x y * a ∈ Set.Icc 0 a := fun a ha t ht =>
        ⟨mul_nonneg (div_nonneg ht.1 hd.le) ha, mul_le_of_le_one_left ha ((div_le_one hd).2 ht.2)⟩
      refine ⟨fun t => WithLp.toLp 2 (c (t / dist x y * dist x.fst y.fst), c' (t / dist x y * dist x.snd y.snd)),
        ?_, ?_, fun s hs t ht => ?_⟩
      · simp only [zero_div, zero_mul, hc0, hc0']; rfl
      · simp only [div_self hd.ne', one_mul, hc1, hc1']; rfl
      · rw [← abs_of_nonneg (dist_nonneg (x := WithLp.toLp 2 _)), ← sq_eq_sq_iff_abs_eq_abs, dist_prod_sq]
        change dist (c _) (c _) ^ 2 + dist (c' _) (c' _) ^ 2 = _
        rw [hc _ (hmem _ dist_nonneg s hs) _ (hmem _ dist_nonneg t ht),
          hc' _ (hmem _ dist_nonneg s hs) _ (hmem _ dist_nonneg t ht), sq_abs, sq_abs]
        have h2 : (s - t) ^ 2 = ((s - t) / dist x y) ^ 2 * dist x y ^ 2 := by field_simp
        rw [h2, hsq]; ring
  · obtain ⟨a, ha⟩ := exists_fraction hX q.fst r.fst h0 h1
    obtain ⟨b, hb⟩ := exists_fraction hY q.snd r.snd h0 h1
    refine ⟨WithLp.toLp 2 (a, b), fun p => ?_⟩
    rw [dist_prod_sq, dist_prod_sq, dist_prod_sq, dist_prod_sq]
    have h2 := ComparisonAux.stewart hX ha p.fst
    have h3 := ComparisonAux.stewart hY hb p.snd
    change dist p.fst a ^ 2 + dist p.snd b ^ 2 ≤ _
    linarith

/-- Euclidean spaces are `CAT(0)` spaces. -/
theorem isCAT0_inner (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : IsCAT0 E := by
  refine isCAT0_of_fraction (fun x y => ?_) fun q r l _ _ => ⟨(1 - l) • q + l • r, fun p => le_of_eq ?_⟩
  · rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with hd | hd
    · refine ⟨fun _ => x, rfl, dist_eq_zero.1 hd.symm, fun s hs t ht => ?_⟩
      rw [← hd] at hs ht
      rw [le_antisymm hs.2 hs.1, le_antisymm ht.2 ht.1]; simp
    · refine ⟨fun t => x + (t / dist x y) • (y - x), by simp, by simp [div_self hd.ne'], fun s _ t _ => ?_⟩
      rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm y x, dist_comm y x, ← sub_div, Real.norm_eq_abs,
        abs_div, abs_of_pos hd, div_mul_cancel₀ _ hd.ne']
  · rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have h1 : p - ((1 - l) • q + l • r) = (1 - l) • (p - q) + l • (p - r) := by module
    have h2 : q - r = (p - r) - (p - q) := by abel
    rw [h1, h2]
    generalize p - q = a
    generalize p - r = b
    rw [@norm_add_sq_real, @norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, mul_pow,
      mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_comm a b]
    simp only [conj_trivial]
    ring

/-! ### Manifolds of dimension at most three -/

/-- `X` is a topological manifold of dimension `n`: every point has an open neighbourhood that is homeomorphic to an open
subset of `ℝ^n`. Metric spaces are Hausdorff, and proper ones have a countable base. -/
def IsTopManifold (n : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ e.source

/-- **Papasoglu and Swenson, Theorem 4.4,** for `CAT(0)` spaces. A proper `CAT(0)` space that is a topological manifold of
dimension three has asymptotic Assouad-Nagata dimension at most three. -/
def ThreeManifoldDimension : Prop :=
  ∀ (X : Type u) [MetricSpace X] [ProperSpace X], IsCAT0 X → IsTopManifold 3 X → AsdimANLE X 3

/-- The product of a manifold with a Euclidean space is a manifold. -/
theorem IsTopManifold.prod {n : ℕ} {X : Type*} [MetricSpace X] (h : IsTopManifold n X) (k : ℕ) :
    IsTopManifold (n + k) (WithLp 2 (X × EuclideanSpace ℝ (Fin k))) := by
  intro x
  obtain ⟨e, he⟩ := h x.fst
  refine ⟨((WithLp.homeomorphProd 2 X (EuclideanSpace ℝ (Fin k))).toOpenPartialHomeomorph.trans
    (e.prod (OpenPartialHomeomorph.refl _))).trans
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := k)).symm.toHomeomorph.toOpenPartialHomeomorph, ?_⟩
  simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source, Set.univ_inter, Set.preimage_univ,
    Set.inter_univ, Set.mem_preimage, OpenPartialHomeomorph.prod_source, OpenPartialHomeomorph.refl_source]
  exact ⟨he, trivial⟩

/-- A proper `CAT(0)` manifold of dimension at most three belongs to `C_ODH`. -/
theorem memODH_of_manifold (PS : ThreeManifoldDimension.{u}) {M : Type u} [MetricSpace M] [ProperSpace M] (hM : IsCAT0 M)
    {n : ℕ} (hn : n ≤ 3) (h : IsTopManifold n M) : MemODH M := by
  obtain ⟨k, hk⟩ : ∃ k, n + k = 3 := ⟨3 - n, by omega⟩
  have hprod := h.prod k
  rw [hk] at hprod
  have hprop : ProperSpace (WithLp 2 (M × EuclideanSpace ℝ (Fin k))) :=
    (WithLp.prod_antilipschitzWith_toLp 2 M (EuclideanSpace ℝ (Fin k))).properSpace
      (WithLp.homeomorphProd 2 M (EuclideanSpace ℝ (Fin k))).symm.continuous (WithLp.toLp_surjective 2)
  have h1 := prop_2_4_2_odh ⟨3, PS _ (isCAT0_prod hM (isCAT0_inner (EuclideanSpace ℝ (Fin k)))) hprod⟩
  refine h1.of_isometry (f := fun m => WithLp.toLp 2 (m, 0)) (Isometry.of_dist_eq fun a b => ?_)
  rw [← abs_of_nonneg (dist_nonneg (x := WithLp.toLp 2 _)), ← abs_of_nonneg (dist_nonneg (x := a)), ← sq_eq_sq_iff_abs_eq_abs,
    dist_prod_sq]
  simp

/-! ### Corollary 3.7 -/

/-- The factors that Corollary 3.7 allows: a proper `CAT(0)` topological manifold of dimension at most three, a symmetric
space or a Euclidean building, or a space in `C_ODH`. -/
def ManifoldFactorCase (Y : Type u) [MetricSpace Y] : Prop :=
  (∃ n ≤ 3, ProperSpace Y ∧ IsCAT0 Y ∧ IsTopManifold n Y) ∨
    (IsHadamard Y ∧ (IsSymmetricSpace Y ∨ ∃ n, IsEuclideanBuilding n Y)) ∨ MemODH Y

/-- **Corollary 3.7, first conclusion.** A product of `ℝ^k` and of finitely many factors as in `ManifoldFactorCase` belongs
to `C_ODH`. -/
theorem cor_3_7_odh (PS : ThreeManifoldDimension.{u}) (LSb : BuildingDimension.{u}) (LSh : HomogeneousDimension.{u})
    {X : Type u} [MetricSpace X] {k m : ℕ} {Y : Fin m → Type u} [∀ i, MetricSpace (Y i)]
    (e : X ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin k) × PiLp 2 Y)) (hcase : ∀ i, ManifoldFactorCase (Y i)) : MemODH X := by
  have hfac : ∀ i, MemODH (Y i) := fun i => by
    rcases hcase i with ⟨n, hn, _, hcat, hman⟩ | ⟨hH, h⟩ | h
    · exact memODH_of_manifold PS hcat hn hman
    · exact lem_2_3 (memMH_of_model LSb LSh hH h)
    · exact h
  exact (thm_4_1 (memODH_euclideanSpace k) (thm_4_1_finite hfac)).of_isometry e.isometry

/-- **Corollary 3.7.** The group has zero decay rate. -/
theorem cor_3_7_decay (PS : ThreeManifoldDimension.{u}) (LSb : BuildingDimension.{u}) (LSh : HomogeneousDimension.{u})
    {X : Type u} {Γ : Type v} {ι : Type w} [MetricSpace X] [ProperSpace X] [Group Γ] [Finite ι] [MulAction Γ X]
    (P : Group.Generators Γ ι) (hX : IsCAT0 X) (hact : IsGeometricAction Γ X) {k m : ℕ} {Y : Fin m → Type u}
    [∀ i, MetricSpace (Y i)] (e : X ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin k) × PiLp 2 Y))
    (hcase : ∀ i, ManifoldFactorCase (Y i)) (hPS : HasPolynomialPartitions X) : ZeroDecay P :=
  thm_2_5_decay P hX hact (cor_3_7_odh PS LSb LSh e hcase) hPS

/-- **Corollary 3.7, reduced Baum-Connes conjecture.** -/
theorem cor_3_7_baumConnes (PS : ThreeManifoldDimension.{u}) (LSb : BuildingDimension.{u}) (LSh : HomogeneousDimension.{u})
    {X : Type u} {Γ : Type v} {ι : Type w} [MetricSpace X] [ProperSpace X] [Group Γ] [Countable Γ] [Finite ι]
    [MulAction Γ X] (P : Group.Generators Γ ι) (hX : IsCAT0 X) (hact : IsGeometricAction Γ X) {k m : ℕ}
    {Y : Fin m → Type u} [∀ i, MetricSpace (Y i)] (e : X ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin k) × PiLp 2 Y))
    (hcase : ∀ i, ManifoldFactorCase (Y i)) (hPS : HasPolynomialPartitions X) (hMTY : DecayCriterion.{v, v, v, u, w}) :
    ReducedBaumConnes Γ :=
  thm_2_5_baumConnes P hX hact (cor_3_7_odh PS LSb LSh e hcase) hPS hMTY

/-- **Corollary 3.7, reducible four-manifolds, in metric form.** Let `X` be the product of two proper `CAT(0)` manifolds of
positive dimensions with sum four. Then `X` belongs to `C_ODH`. The universal cover of a closed nonpositively curved
Riemannian four-manifold is of this kind if it is a nontrivial Riemannian product, by the theorem of Cartan and Hadamard. This
passage from smooth manifolds to metric spaces is not formalized. -/
theorem cor_3_7_fourManifold_odh (PS : ThreeManifoldDimension.{u}) {X Y₁ Y₂ : Type u} [MetricSpace X] [MetricSpace Y₁]
    [MetricSpace Y₂] [ProperSpace Y₁] [ProperSpace Y₂] (h₁ : IsCAT0 Y₁) (h₂ : IsCAT0 Y₂) {d₁ d₂ : ℕ} (hd₁ : 0 < d₁)
    (hd₂ : 0 < d₂) (hd : d₁ + d₂ = 4) (hY₁ : IsTopManifold d₁ Y₁) (hY₂ : IsTopManifold d₂ Y₂)
    (e : X ≃ᵢ WithLp 2 (Y₁ × Y₂)) : MemODH X :=
  (thm_4_1 (memODH_of_manifold PS h₁ (by omega) hY₁) (memODH_of_manifold PS h₂ (by omega) hY₂)).of_isometry e.isometry

/-- **Corollary 3.7, reducible four-manifolds.** A group that acts geometrically on such a product, for example the
fundamental group of the four-manifold, has zero decay rate and satisfies the reduced Baum-Connes conjecture. -/
theorem cor_3_7_fourManifold (PS : ThreeManifoldDimension.{u}) {X Y₁ Y₂ : Type u} {Γ : Type v} {ι : Type w} [MetricSpace X]
    [ProperSpace X] [MetricSpace Y₁] [MetricSpace Y₂] [ProperSpace Y₁] [ProperSpace Y₂] [Group Γ] [Countable Γ] [Finite ι]
    [MulAction Γ X] (P : Group.Generators Γ ι) (hX : IsCAT0 X) (hact : IsGeometricAction Γ X) (h₁ : IsCAT0 Y₁)
    (h₂ : IsCAT0 Y₂) {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd : d₁ + d₂ = 4) (hY₁ : IsTopManifold d₁ Y₁)
    (hY₂ : IsTopManifold d₂ Y₂) (e : X ≃ᵢ WithLp 2 (Y₁ × Y₂)) (hPS : HasPolynomialPartitions X)
    (hMTY : DecayCriterion.{v, v, v, u, w}) : ZeroDecay P ∧ ReducedBaumConnes Γ :=
  have h := cor_3_7_fourManifold_odh PS h₁ h₂ hd₁ hd₂ hd hY₁ hY₂ e
  ⟨thm_2_5_decay P hX hact h hPS, thm_2_5_baumConnes P hX hact h hPS hMTY⟩

end BaumConnesCAT0
