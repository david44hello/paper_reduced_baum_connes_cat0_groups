-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Recursion
public import BaumConnesCAT0.Partition

/-!
# Proposition 2.4: quasi-isometric embeddings, and finite asymptotic Assouad-Nagata dimension
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace BaumConnesCAT0

/-- `f` is an `(L, A)`-quasi-isometric embedding: `L ≥ 1`, `A ≥ 0`, and
`L⁻¹ d(x, y) - A ≤ d(f x, f y) ≤ L d(x, y) + A`. -/
structure IsQIEmbedding {X Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Z] (L A : ℝ) (f : X → Z) :
    Prop where
  one_le : 1 ≤ L
  nonneg : 0 ≤ A
  bounds : ∀ x y, L⁻¹ * dist x y - A ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ L * dist x y + A

/-- `f` is a quasi-isometry: a quasi-isometric embedding whose image comes within `A` of every point. -/
def IsQuasiIsometry {X Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Z] (L A : ℝ) (f : X → Z) : Prop :=
  IsQIEmbedding L A f ∧ ∀ z, ∃ x, dist (f x) z ≤ A

/-- The asymptotic Assouad-Nagata dimension of `Z` is at most `n`: for every large scale `s` the space is
covered by `n + 1` families of sets of diameter at most `κ s`, where different sets of one family are at
distance at least `s`. -/
def AsdimANLE (Z : Type*) [PseudoMetricSpace Z] (n : ℕ) : Prop :=
  ∃ κ s₀ : ℝ, ∀ s : ℝ, s₀ ≤ s → ∃ U : Fin (n + 1) → Set (Set Z),
    (∀ z, ∃ i, ∃ u ∈ U i, z ∈ u) ∧
    (∀ i, ∀ u ∈ U i, ∀ x ∈ u, ∀ y ∈ u, dist x y ≤ κ * s) ∧
    ∀ i, ∀ u ∈ U i, ∀ v ∈ U i, u ≠ v → ∀ x ∈ u, ∀ y ∈ v, s ≤ dist x y

/-- **Proposition 2.4 (1), with uniform constants.** If every `X i` has an `(L, A)`-quasi-isometric embedding,
with the same `L` and `A`, into a member of a family that belongs uniformly to `C_ODH`, then the family `X`
belongs uniformly to `C_ODH`. -/
theorem UniformODH.of_isQIEmbedding {κ ι : Type*} {P : κ → Type*} [∀ k, PseudoMetricSpace (P k)]
    {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)] (hP : UniformODH P) {L A : ℝ} (hL : 1 ≤ L) (hA : 0 ≤ A)
    (hX : ∀ i, ∃ (k : κ) (f : X i → P k), IsQIEmbedding L A f) : UniformODH X := by
  intro β C₁ Ccard hβ hC₁ hCc
  have hL0 : 0 < L := by linarith
  obtain ⟨c, d, r, hc, hd, hr, hPb⟩ := hP β (2 * L * C₁) Ccard hβ (by nlinarith) hCc
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (8 * L ^ 2) (by norm_num : (1 : ℝ) < 3)
  obtain ⟨r₁, hr₁, hD⟩ := exists_le_scaleD 12
  refine ⟨N * (c * (L + 1)) + 1, 8 * L * (L + 1) * d, max (max r r₁) (max (L + 1) (L * A)), by positivity,
    ?_, hr.trans ((le_max_left _ _).trans (le_max_left _ _)), fun i => ?_⟩
  · have h1 : 1 ≤ L * (L + 1) := by nlinarith
    have h2 : 1 ≤ L * (L + 1) * d := by nlinarith
    linarith
  obtain ⟨k, f, hf⟩ := hX i
  intro R hR Δ hΔ hΔ' W instF instD instN inst hcard ψ hψ hdiam T hT hprop
  have hRr : r ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
  have hRr₁ : r₁ ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
  have hRL : L + 1 ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hRA : L * A ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hR16 : 16 ≤ R := hr.trans hRr
  have hR0 : 0 < R := by linarith
  have hAR : A ≤ R := (le_mul_of_one_le_left hA hL).trans hRA
  have hD0 : 0 ≤ scaleD R := scaleD_nonneg hR16
  have hd0 : 0 ≤ d := zero_le_one.trans hd
  have hΔ12 : 12 * R ≤ Δ := by
    have h1 : 1 ≤ 8 * L * (L + 1) * d := by
      have h1 : 1 ≤ L * (L + 1) := by nlinarith
      have h2 : 1 ≤ L * (L + 1) * d := by nlinarith
      linarith
    have h2 : 1 * 12 ≤ 8 * L * (L + 1) * d * scaleD R := mul_le_mul h1 (hD R hRr₁) (by norm_num) (by linarith)
    exact (mul_le_mul_of_nonneg_right (by linarith) hR0.le).trans hΔ
  have hΔ0 : 0 ≤ Δ := by linarith
  -- the new radius
  set R' : ℝ := L * R + A with hR'
  have hRR' : R ≤ R' := by nlinarith
  have hR'le : R' ≤ (L + 1) * R := by linarith
  have hpowR : R ^ β ≤ R' ^ β := Real.rpow_le_rpow hR0.le hRR' (by linarith)
  have hle : ∀ a b, dist (ψ a) (ψ b) ≤ Δ := fun a b =>
    (Metric.dist_le_diam_of_mem (Set.finite_range ψ).isBounded ⟨a, rfl⟩ ⟨b, rfl⟩).trans hdiam
  have hscale : d * scaleD R' * R' ≤ Δ / (4 * L) := by
    have h1 : scaleD R' ≤ 2 * scaleD R :=
      (scaleD_mono (hR16.trans hRR') hR'le).trans (scaleD_mul_le (by linarith) hRL hR16)
    rw [le_div_iff₀ (by positivity)]
    calc d * scaleD R' * R' * (4 * L) ≤ d * (2 * scaleD R) * ((L + 1) * R) * (4 * L) := by gcongr
      _ = 8 * L * (L + 1) * d * scaleD R * R := by ring
      _ ≤ Δ := hΔ
  -- the same points with the pseudometric `L d + A`
  obtain ⟨V, _, _, g, hg, hrange⟩ := exists_chart (Set.univ : Set W)
  let instV : PseudoMetricSpace V :=
    shifted (PseudoMetricSpace.induced g inst) L A hL0.le hA
  have hdV : ∀ v v' : V, dist v v' = L * dist (g v) (g v') + if v = v' then 0 else A := fun _ _ => rfl
  have hqL : LipschitzWith 1 (fun v => f (ψ (g v))) := LipschitzWith.mk_one fun v v' => by
    rw [hdV]
    by_cases h : v = v'
    · subst h; simp
    · rw [ite_eq_right h]
      have h1 : dist (ψ (g v)) (ψ (g v')) ≤ dist (g v) (g v') := by simpa using hψ.dist_le_mul (g v) (g v')
      have h2 := (hf.bounds (ψ (g v)) (ψ (g v'))).2
      have h3 := mul_le_mul_of_nonneg_left h1 hL0.le
      linarith
  obtain ⟨w₀⟩ := instN
  obtain ⟨v₀, _⟩ : w₀ ∈ Set.range g := hrange ▸ Set.mem_univ w₀
  obtain ⟨V', _, hne, hd', hn⟩ := (hPb k).iterate (W := V) hc.le (R := R') (hRr.trans hRR') (by linarith)
    (ψ := fun v => f (ψ (g v))) (T := T.submatrix g g)
    (by
      calc (Fintype.card V : ℝ) ≤ Fintype.card W := by exact_mod_cast Fintype.card_le_of_injective g hg
        _ ≤ Real.exp (Ccard * R ^ β) := hcard
        _ ≤ _ := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hpowR (by linarith)))
    hqL (fun _ _ => hT _ _)
    (fun v v' h => by
      refine hprop _ _ ?_
      rw [hdV] at h
      have h1 : (if v = v' then 0 else A) ≤ A := by split_ifs <;> linarith
      have h2 : L * R < L * dist (g v) (g v') := by linarith
      exact lt_of_mul_lt_mul_left h2 hL0.le)
    hscale N (Δ := 2 * L * Δ)
    (by
      calc 2 * L * Δ ≤ 2 * L * (C₁ * R ^ β) := by gcongr
        _ = 2 * L * C₁ * R ^ β := by ring
        _ ≤ 2 * L * C₁ * R' ^ β := mul_le_mul_of_nonneg_left hpowR (by positivity))
    (by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hN.le hΔ0])
    (S := Set.univ) ⟨v₀, trivial⟩
    (Metric.diam_le_of_forall_dist_le (by positivity) (by
      rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩
      have h1 := (hf.bounds (ψ (g a)) (ψ (g b))).2
      have h2 := mul_le_mul_of_nonneg_left (hle (g a) (g b)) hL0.le
      have h3 : A ≤ L * Δ := by nlinarith
      linarith))
  refine ⟨g '' V', hne.image g, ?_, ?_⟩
  · refine Metric.diam_le_of_forall_dist_le (by linarith) ?_
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩ _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    have h1 : dist (f (ψ (g a))) (f (ψ (g b))) ≤ Δ / (4 * L) :=
      (Metric.dist_le_diam_of_mem (Set.toFinite _).isBounded
        (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb)).trans hd'
    have h2 := (hf.bounds (ψ (g a)) (ψ (g b))).1
    have h3 : L * (L⁻¹ * dist (ψ (g a)) (ψ (g b))) ≤ L * (Δ / (4 * L) + A) :=
      mul_le_mul_of_nonneg_left (by linarith) hL0.le
    rw [← mul_assoc, mul_inv_cancel₀ hL0.ne', one_mul] at h3
    have h4 : L * (Δ / (4 * L) + A) = Δ / 4 + L * A := by field_simp
    linarith
  · rw [compress_univ, norm_submatrix hg, hrange, compress_univ, norm_compress_submatrix hg] at hn
    refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)) hn
    have hlog : 1 ≤ Real.log R := by
      rw [Real.le_log_iff_exp_le hR0]; linarith [Real.exp_one_lt_d9]
    have hlog2 : Real.log R ^ 2 ≤ Real.log R' ^ 2 :=
      pow_le_pow_left₀ (by linarith) (Real.log_le_log hR0 hRR') 2
    have h1 : c * R' / Real.log R' ^ 2 ≤ c * ((L + 1) * R) / Real.log R ^ 2 :=
      div_le_div₀ (by positivity) (by gcongr) (by positivity) hlog2
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    have h3 : (N * (c * (L + 1)) + 1) * R / Real.log R ^ 2 =
        N * (c * ((L + 1) * R) / Real.log R ^ 2) + R / Real.log R ^ 2 := by ring
    have h4 : 0 ≤ R / Real.log R ^ 2 := by positivity
    rw [h3]; linarith

/-- **Proposition 2.4 (1).** A space with a quasi-isometric embedding into a space in `C_ODH` belongs to
`C_ODH`. -/
theorem prop_2_4_1 {X Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Z] {L A : ℝ} {f : X → Z}
    (hf : IsQIEmbedding L A f) (hZ : MemODH Z) : MemODH X :=
  (UniformODH.of_isQIEmbedding (P := fun _ : Unit => Z) (X := fun _ : Unit => X)
    (uniformODH_const_iff.2 hZ) hf.one_le hf.nonneg fun _ => ⟨(), f, hf⟩).mem ()

/-- A quasi-isometry has a quasi-inverse. -/
theorem IsQuasiIsometry.exists_inverse {X Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Z] {L A : ℝ}
    {f : X → Z} (hf : IsQuasiIsometry L A f) : ∃ g : Z → X, IsQIEmbedding L (3 * L * A) g := by
  have hL := hf.1.one_le
  have hA := hf.1.nonneg
  have hL0 : 0 < L := by linarith
  choose g hg using hf.2
  refine ⟨g, hL, by positivity, fun z z' => ?_⟩
  obtain ⟨h1, h2⟩ := hf.1.bounds (g z) (g z')
  have h3 := dist_triangle4_left z z' (f (g z)) (f (g z'))
  have h4 := dist_triangle4 (f (g z)) z z' (f (g z'))
  have h5 := hg z
  have h6 := hg z'
  have h9 := dist_triangle4 z (f (g z)) (f (g z')) z'
  rw [dist_comm z (f (g z))] at h9
  rw [dist_comm z' (f (g z'))] at h4
  constructor
  · have h7 : L⁻¹ * dist z z' ≤ L⁻¹ * (L * dist (g z) (g z') + 3 * A) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hL0.le)
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hL0.ne', one_mul] at h7
    have h8 : L⁻¹ * (3 * A) ≤ 3 * L * A := by
      have : L⁻¹ ≤ L := (inv_le_one_of_one_le₀ hL).trans hL
      nlinarith
    linarith
  · have h7 : L * (L⁻¹ * dist (g z) (g z')) ≤ L * (dist z z' + 3 * A) :=
      mul_le_mul_of_nonneg_left (by linarith) hL0.le
    rw [← mul_assoc, mul_inv_cancel₀ hL0.ne', one_mul] at h7
    linarith

/-- **Proposition 2.4 (1), last sentence.** `C_ODH` is a quasi-isometry invariant. -/
theorem prop_2_4_1_invariant {X Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Z] {L A : ℝ} {f : X → Z}
    (hf : IsQuasiIsometry L A f) : MemODH X ↔ MemODH Z := by
  obtain ⟨g, hg⟩ := hf.exists_inverse
  exact ⟨prop_2_4_1 hg, prop_2_4_1 hf.1⟩

/-- **Proposition 2.4 (2).** A space of finite asymptotic Assouad-Nagata dimension belongs to `C_MH`. -/
theorem prop_2_4_2 {Z : Type*} [PseudoMetricSpace Z] (h : ∃ n, AsdimANLE Z n) : MemMH Z := by
  obtain ⟨n, κ, s₀, h⟩ := h
  refine memMH_of_partition (J := Set Z) (n + 1) (5 * κ) (max s₀ 1) fun R hR => ?_
  have hs₀ : s₀ ≤ R := (le_max_left _ _).trans hR
  have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
  obtain ⟨U, hcov, hsmall, hfar⟩ := h (5 * R) (by linarith)
  choose col piece hpU hp using hcov
  refine ⟨col, piece, fun x y hxy _ => ?_, fun x y hc hne => ?_⟩
  · refine (hsmall (col x) (piece x) (hpU x) x (hp x) y (hxy ▸ hp y)).trans (le_of_eq (by ring))
  · have h1 := hfar (col x) (piece x) (hpU x) (piece y) (hc ▸ hpU y) hne x (hp x) y (hp y)
    linarith

/-- Finite asymptotic Assouad-Nagata dimension gives membership in `C_ODH`. -/
theorem prop_2_4_2_odh {Z : Type*} [PseudoMetricSpace Z] (h : ∃ n, AsdimANLE Z n) : MemODH Z :=
  lem_2_3 (prop_2_4_2 h)

end BaumConnesCAT0
