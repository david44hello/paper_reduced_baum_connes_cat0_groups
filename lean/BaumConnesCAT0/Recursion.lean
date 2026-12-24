-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Cuts

/-!
# From pieces near a uniform family to the whole space

If every finite configuration in `X` can be halved by removing boundedly many pieces, each of them within `4 R`
of an isometric copy of a member of a family that belongs uniformly to `C_ODH`, then `X` belongs to `C_ODH`.
This is the common end of the proofs of Theorems 4.2, 4.4 and 4.5. Points are moved to a nearest point of the
copy, and the pseudometric on `W` is enlarged by `14 R` between different points, as in the proof of
Theorem 4.2. So no convexity is needed.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Filter

namespace BaumConnesCAT0

/-! ### Radii that are large enough -/

/-- `D` is monotone from `16` on. -/
theorem scaleD_mono {R R' : ℝ} (hR : 16 ≤ R) (h : R ≤ R') : scaleD R ≤ scaleD R' := by
  have hlog : 1 < Real.log R := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith [Real.exp_one_lt_d9]
  exact Real.rpow_le_rpow (Real.log_nonneg hlog.le)
    (Real.log_le_log (by linarith) (Real.log_le_log (by linarith) h)) (by norm_num)

/-- `D(a R) ≤ 2 D(R)` for `1 ≤ a ≤ R`. -/
theorem scaleD_mul_le {a R : ℝ} (ha : 1 ≤ a) (haR : a ≤ R) (hR : 16 ≤ R) :
    scaleD (a * R) ≤ 2 * scaleD R := by
  have hR0 : 0 < R := by linarith
  have hlog : 1 < Real.log R := by
    rw [Real.lt_log_iff_exp_lt hR0]; linarith [Real.exp_one_lt_d9]
  have hlog0 : 0 < Real.log R := by linarith
  have hlog2 : 2 < Real.log R := by
    rw [Real.lt_log_iff_exp_lt hR0]
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have haR' : Real.log (a * R) ≤ 2 * Real.log R := by
    have h1 : a * R ≤ R * R := mul_le_mul_of_nonneg_right haR hR0.le
    calc Real.log (a * R) ≤ Real.log (R * R) := Real.log_le_log (by positivity) h1
      _ = 2 * Real.log R := by rw [Real.log_mul hR0.ne' hR0.ne']; ring
  have hapos : 1 < Real.log (a * R) := hlog.trans_le (Real.log_le_log hR0 (le_mul_of_one_le_left hR0.le ha))
  have hll : Real.log (Real.log (a * R)) ≤ 16 * Real.log (Real.log R) := by
    have h1 : Real.log (Real.log (a * R)) ≤ Real.log 2 + Real.log (Real.log R) := by
      rw [← Real.log_mul two_ne_zero hlog0.ne']
      exact Real.log_le_log (by linarith) haR'
    have h2 : Real.log 2 ≤ Real.log (Real.log R) := Real.log_le_log two_pos hlog2.le
    have h3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  have h0 : 0 ≤ Real.log (Real.log R) := Real.log_nonneg hlog.le
  calc scaleD (a * R) ≤ (16 * Real.log (Real.log R)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (Real.log_nonneg hapos.le) hll (by norm_num)
    _ = 2 * scaleD R := by
        rw [Real.mul_rpow (by norm_num) h0, scaleD]
        congr 1
        rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num

/-- `m (⌈log₂ n⌉ + 1)` with `n ≤ exp (C R^β)` is finally at most `exp (R / (log R)²)`. -/
theorem exists_stages_le (m : ℕ) (β Ccard : ℝ) (hβ : 0 ≤ β) (hC : 0 ≤ Ccard) :
    ∃ R₀ : ℝ, 16 ≤ R₀ ∧ ∀ R, R₀ ≤ R → ∀ n : ℕ, (n : ℝ) ≤ Real.exp (Ccard * R ^ β) →
      ((Nat.clog 2 n + 1 : ℕ) * m : ℝ) ≤ Real.exp (1 * R / Real.log R ^ 2) := by
  set A : ℝ := (2 * Ccard + 2) * m + 1 with hA
  have hA1 : 1 ≤ A := by
    have : 0 ≤ (2 * Ccard + 2) * (m : ℝ) := by positivity
    linarith
  -- `log A + β log R ≤ R / (log R)²`
  have hlim := Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero
  have hq : 0 < (Real.log A + β + 1)⁻¹ := by
    have := Real.log_nonneg hA1
    positivity
  obtain ⟨R₁, h₁⟩ := (hlim.eventually (gt_mem_nhds hq)).exists_forall_of_atTop
  refine ⟨max 16 R₁, le_max_left _ _, fun R hR n hn => ?_⟩
  have hR16 : 16 ≤ R := (le_max_left _ _).trans hR
  have hR0 : 0 < R := by linarith
  have hlog : 1 ≤ Real.log R := by
    rw [Real.le_log_iff_exp_le hR0]; linarith [Real.exp_one_lt_d9]
  have hRβ : 1 ≤ R ^ β := Real.one_le_rpow (by linarith) hβ
  have h2 : Real.log A + β * Real.log R ≤ 1 * R / Real.log R ^ 2 := by
    have h3 := h₁ R ((le_max_right _ _).trans hR)
    rw [one_mul, add_zero, div_lt_iff₀ hR0, ← div_eq_inv_mul, lt_div_iff₀ (inv_pos.1 hq)] at h3
    rw [one_mul, le_div_iff₀ (by positivity)]
    have h4 : Real.log A ≤ Real.log A * Real.log R := le_mul_of_one_le_right (Real.log_nonneg hA1) hlog
    calc (Real.log A + β * Real.log R) * Real.log R ^ 2
        ≤ (Real.log A * Real.log R + β * Real.log R) * Real.log R ^ 2 := by gcongr
      _ = Real.log R ^ 3 * (Real.log A + β) := by ring
      _ ≤ Real.log R ^ 3 * (Real.log A + β + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ R := h3.le
  have h5 : A * R ^ β ≤ Real.exp (1 * R / Real.log R ^ 2) := by
    calc A * R ^ β = Real.exp (Real.log A + β * Real.log R) := by
          rw [Real.exp_add, Real.exp_log (by linarith), Real.rpow_def_of_pos hR0, mul_comm β]
      _ ≤ _ := Real.exp_le_exp.2 h2
  have hclog : (Nat.clog 2 n : ℝ) ≤ 2 * Ccard * R ^ β + 1 := by
    rcases Nat.lt_or_ge 1 n with h1n | h1n
    · have h6 : 2 ^ (Nat.clog 2 n - 1) < n := Nat.pow_pred_clog_lt_self (by norm_num) h1n
      have h7 : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) h1n
      have h8 : (2 : ℝ) ^ (Nat.clog 2 n - 1) ≤ Real.exp (Ccard * R ^ β) := by
        refine le_trans ?_ hn
        exact_mod_cast h6.le
      have h9 := Real.log_le_log (by positivity) h8
      rw [Real.log_exp, Real.log_pow, Nat.cast_sub h7] at h9
      have h10 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h11 : (0 : ℝ) ≤ (Nat.clog 2 n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ Nat.clog 2 n := by exact_mod_cast h7
        linarith
      push_cast at h9
      nlinarith
    · have : Nat.clog 2 n = 0 := Nat.clog_of_right_le_one h1n 2
      rw [this]
      have : 0 ≤ Ccard * R ^ β := by positivity
      push_cast; linarith
  calc ((Nat.clog 2 n + 1 : ℕ) * m : ℝ) ≤ (2 * Ccard * R ^ β + 2) * m := by
        push_cast
        exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m)
    _ ≤ (2 * Ccard * R ^ β + 2 * R ^ β) * m := by gcongr; linarith
    _ = (A - 1) * R ^ β := by rw [hA]; ring
    _ ≤ A * R ^ β := by nlinarith
    _ ≤ _ := h5

/-! ### Isometric copies -/

theorem ODHBound.of_isometry {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y}
    (hf : Isometry f) {β C₁ Ccard C₂ D₀ R₀ : ℝ} (h : ODHBound Y β C₁ Ccard C₂ D₀ R₀) :
    ODHBound X β C₁ Ccard C₂ D₀ R₀ := by
  intro R hR Δ hΔ hΔ' W _ _ _ _ hcard ψ hψ hdiam T hT hprop
  obtain ⟨W', hne, hd, hn⟩ := h R hR Δ hΔ hΔ' W hcard (f ∘ ψ)
    (by simpa using hf.lipschitzWith.comp hψ) (by rwa [Set.range_comp, hf.diam_image]) T hT hprop
  exact ⟨W', hne, by rwa [Set.image_comp, hf.diam_image] at hd, hn⟩

/-- A subspace, with the restricted metric, of a space in `C_ODH` belongs to `C_ODH`. -/
theorem MemODH.of_isometry {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y}
    (hf : Isometry f) (h : MemODH Y) : MemODH X := by
  intro β C₁ Ccard hβ hC₁ hCc
  obtain ⟨C₂, D₀, R₀, h1, h2, h3, h4⟩ := h β C₁ Ccard hβ hC₁ hCc
  exact ⟨C₂, D₀, R₀, h1, h2, h3, h4.of_isometry hf⟩

/-! ### Shifting the pseudometric -/

/-- The pseudometric `L d + s` between different points, for `L, s ≥ 0`. -/
noncomputable abbrev shifted {W : Type*} [DecidableEq W] (inst : PseudoMetricSpace W) (L s : ℝ) (hL : 0 ≤ L)
    (hs : 0 ≤ s) : PseudoMetricSpace W where
  dist x y := L * inst.dist x y + if x = y then 0 else s
  dist_self x := by rw [inst.dist_self, ite_eq_left rfl, mul_zero, add_zero]
  dist_comm x y := by rw [inst.dist_comm x y]; simp only [eq_comm (a := x)]
  dist_triangle x y z := by
    have h := mul_le_mul_of_nonneg_left (inst.dist_triangle x y z) hL
    have h1 : (if x = z then 0 else s) ≤ (if x = y then 0 else s) + if y = z then 0 else s := by
      by_cases hxy : x = y
      · subst hxy; simp
      · rw [ite_eq_right hxy]
        have h2 : (if x = z then 0 else s) ≤ s := by split_ifs <;> linarith
        have h3 : 0 ≤ if y = z then 0 else s := by split_ifs <;> linarith
        linarith
    linarith

/-- The points of a finite set, as a type without a metric of its own. -/
theorem exists_chart {W : Type*} [Finite W] (S : Set W) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (g : V → W), Function.Injective g ∧ Set.range g = S := by
  classical
  let e : Shrink.{0} S ≃ S := (equivShrink.{0} S).symm
  refine ⟨Shrink.{0} S, Fintype.ofFinite _, inferInstance, fun v => (e v : W),
    Subtype.val_injective.comp e.injective, ?_⟩
  ext w; constructor
  · rintro ⟨v, rfl⟩; exact (e v).2
  · intro hw; exact ⟨e.symm ⟨w, hw⟩, by simp⟩

/-- **Moving to a nearby copy.** Let the points of `S` be within `7 R` of the image of an isometric map from a
space `P` that satisfies the bound at radius `15 R`. Then a part of `S` has image of diameter at most `Δ / 3`,
with the loss of two steps in `P`. -/
theorem ODHBound.of_near {X P : Type*} [PseudoMetricSpace X] [PseudoMetricSpace P]
    {β C₁ Ccard C₂ D₀ R₀ : ℝ} (hP : ODHBound P β (2 * C₁) Ccard C₂ D₀ R₀) (hC₂ : 0 ≤ C₂) (hβ : 0 ≤ β)
    (hC₁ : 0 ≤ C₁) (hCc : 0 ≤ Ccard) (hD₀ : 0 ≤ D₀) {f : P → X} (hf : Isometry f) {R Δ : ℝ}
    (hR₀ : R₀ ≤ R) (hR16 : 16 ≤ R) (hΔ168 : 168 * R ≤ Δ) (hΔ : 120 * D₀ * scaleD R * R ≤ Δ)
    (hΔ' : Δ ≤ C₁ * R ^ β) {W : Type*} [Fintype W] [DecidableEq W] [inst : PseudoMetricSpace W]
    (hcard : (Fintype.card W : ℝ) ≤ Real.exp (Ccard * R ^ β)) {ψ : W → X} (hψ : LipschitzWith 1 ψ)
    {T : Matrix W W ℝ} (hT : ∀ y x, 0 ≤ T y x) (hprop : ∀ y x, R < dist y x → T y x = 0)
    {S : Set W} (hS : S.Nonempty) (hdiam : ∀ a ∈ S, ∀ b ∈ S, dist (ψ a) (ψ b) ≤ Δ)
    (hnear : ∀ w ∈ S, ∃ p, dist (ψ w) (f p) ≤ 7 * R) :
    ∃ S' ⊆ S, S'.Nonempty ∧ Metric.diam (ψ '' S') ≤ Δ / 3 ∧
      Real.exp (-(30 * C₂ * R / Real.log R ^ 2)) * ‖compress S T‖ ≤ ‖compress S' T‖ := by
  classical
  have hR0 : 0 < R := by linarith
  -- work on the points of `S` with the shifted pseudometric
  obtain ⟨V, _, _, g, hg, hrange⟩ := exists_chart S
  have hgS : ∀ v, g v ∈ S := fun v => hrange ▸ Set.mem_range_self v
  choose q hq using fun v : V => hnear (g v) (hgS v)
  let instV : PseudoMetricSpace V := shifted (PseudoMetricSpace.induced g inst) 1 (14 * R) zero_le_one (by linarith)
  have hdV : ∀ v v' : V, dist v v' = dist (g v) (g v') + if v = v' then 0 else 14 * R := fun v v' => by
    rw [← one_mul (dist (g v) (g v'))]; rfl
  have hqle : ∀ v v' : V, dist (q v) (q v') ≤ dist (ψ (g v)) (ψ (g v')) + 14 * R := fun v v' => by
    rw [← hf.dist_eq]
    have h1 := hq v
    have h2 := hq v'
    linarith [dist_triangle4 (f (q v)) (ψ (g v)) (ψ (g v')) (f (q v')), dist_comm (f (q v)) (ψ (g v))]
  have hqL : LipschitzWith 1 q := LipschitzWith.mk_one fun v v' => by
    rw [hdV]
    by_cases h : v = v'
    · subst h; simp
    · rw [ite_eq_right h]
      have h1 : dist (ψ (g v)) (ψ (g v')) ≤ dist (g v) (g v') := by simpa using hψ.dist_le_mul (g v) (g v')
      linarith [hqle v v']
  have hscale : D₀ * scaleD (15 * R) * (15 * R) ≤ Δ / 4 := by
    have h1 := mul_le_mul_of_nonneg_left (scaleD_mul_le (a := 15) (by norm_num) (by linarith) hR16) (mul_nonneg hD₀ hR0.le)
    nlinarith
  have hpowR : R ^ β ≤ (15 * R) ^ β := Real.rpow_le_rpow hR0.le (by linarith) hβ
  have hΔ0 : 0 ≤ Δ := by linarith
  obtain ⟨V', _, hne, hd, hn⟩ := hP.iterate (W := V) hC₂ (R := 15 * R) (by linarith) (by linarith)
    (ψ := q) (T := T.submatrix g g)
    (by
      calc (Fintype.card V : ℝ) ≤ Fintype.card W := by exact_mod_cast Fintype.card_le_of_injective g hg
        _ ≤ Real.exp (Ccard * R ^ β) := hcard
        _ ≤ _ := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hpowR hCc))
    hqL (fun _ _ => hT _ _)
    (fun v v' h => by
      refine hprop _ _ ?_
      rw [hdV] at h
      split_ifs at h <;> linarith)
    hscale 2 (Δ := Δ + 14 * R)
    (by
      calc Δ + 14 * R ≤ 2 * Δ := by linarith
        _ ≤ 2 * C₁ * R ^ β := by linarith
        _ ≤ 2 * C₁ * (15 * R) ^ β := mul_le_mul_of_nonneg_left hpowR (by linarith))
    (by linarith) (S := Set.univ) (by
      obtain ⟨v, _⟩ : hS.some ∈ Set.range g := hrange ▸ hS.some_mem
      exact ⟨v, trivial⟩)
    (Metric.diam_le_of_forall_dist_le (by linarith) (by
      rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩
      linarith [hqle a b, hdiam _ (hgS a) _ (hgS b)]))
  refine ⟨g '' V', by rw [← hrange]; exact Set.image_subset_range _ _, hne.image g, ?_, ?_⟩
  · refine Metric.diam_le_of_forall_dist_le (by linarith) ?_
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩ _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    have h1 : dist (q a) (q b) ≤ Δ / 4 :=
      (Metric.dist_le_diam_of_mem (Set.toFinite _).isBounded
        (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb)).trans hd
    rw [← hf.dist_eq] at h1
    have h2 := hq a
    have h3 := hq b
    have h4 := dist_triangle4_right (ψ (g a)) (ψ (g b)) (f (q a)) (f (q b))
    linarith
  · rw [compress_univ, norm_submatrix hg, hrange, norm_compress_submatrix hg] at hn
    refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)) hn
    have hlog : 1 ≤ Real.log R := by
      rw [Real.le_log_iff_exp_le hR0]; linarith [Real.exp_one_lt_d9]
    have hlog2 : Real.log R ^ 2 ≤ Real.log (15 * R) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (Real.log_le_log hR0 (by linarith)) 2
    have h1 : C₂ * (15 * R) / Real.log (15 * R) ^ 2 ≤ C₂ * (15 * R) / Real.log R ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hlog2
    have h2 : 30 * C₂ * R / Real.log R ^ 2 = 2 * (C₂ * (15 * R) / Real.log R ^ 2) := by ring
    rw [h2]; push_cast; linarith

/-! ### The recursion -/

/-- For every radius `R ≥ R₁`, every finite configuration in `X` can be halved by `m` pieces, each of which is
empty or within `4 R` of an isometric copy of some `P k`. -/
def HasCuts (m : ℕ) (R₁ : ℝ) {κ : Type*} (P : κ → Type*) [∀ k, PseudoMetricSpace (P k)] (X : Type*)
    [PseudoMetricSpace X] : Prop :=
  ∀ R : ℝ, R₁ ≤ R → ∀ (W : Type) [Finite W] [PseudoMetricSpace W] (ψ : W → X), LipschitzWith 1 ψ →
    ∀ C : Set W, C.Nonempty → ∃ L : Fin m → Set W, Halves (4 * R) C L ∧
      ∀ i, (L i).Nonempty → ∃ (k : κ) (f : P k → X), Isometry f ∧ ∀ w ∈ L i, ∃ p, dist (ψ w) (f p) ≤ 4 * R

theorem HasCuts.reindex {m : ℕ} {R₁ : ℝ} {κ κ' : Type*} {P : κ' → Type*} [∀ k, PseudoMetricSpace (P k)]
    {X : Type*} [PseudoMetricSpace X] (e : κ → κ') (h : HasCuts m R₁ (fun k => P (e k)) X) :
    HasCuts m R₁ P X := by
  intro R hR W _ _ ψ hψ C hC
  obtain ⟨L, hL, hLP⟩ := h R hR W ψ hψ C hC
  refine ⟨L, hL, fun i hi => ?_⟩
  obtain ⟨k, f, hf, hfL⟩ := hLP i hi
  exact ⟨e k, f, hf, hfL⟩

/-- **The recursion.** If the family `P` belongs uniformly to `C_ODH` and every `X i` has cuts along `P`, with
the same number of pieces and the same radius, then the family `X` belongs uniformly to `C_ODH`. -/
theorem UniformODH.of_hasCuts {κ ι : Type*} {P : κ → Type*} [∀ k, PseudoMetricSpace (P k)] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] (hP : UniformODH P) {m : ℕ} {R₁ : ℝ} (hX : ∀ i, HasCuts m R₁ P (X i)) :
    UniformODH X := by
  intro β C₁ Ccard hβ hC₁ hCc
  obtain ⟨c, d, r, hc, hd, hr, hPb⟩ := hP β (2 * C₁) Ccard hβ (by linarith) hCc
  obtain ⟨r₁, hr₁, hstage⟩ := exists_stages_le m β Ccard (by linarith) (by linarith)
  obtain ⟨r₂, hr₂, hD⟩ := exists_le_scaleD 168
  refine ⟨30 * c + 1, 120 * d, max (max r r₁) (max r₂ R₁), by positivity, by linarith,
    hr.trans ((le_max_left _ _).trans (le_max_left _ _)), fun i => ?_⟩
  intro R hR Δ hΔ hΔ' W _ _ _ _ hcard ψ hψ hdiam T hT hprop
  have hRr : r ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
  have hRr₁ : r₁ ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
  have hRr₂ : r₂ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hRR₁ : R₁ ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hR16 : 16 ≤ R := hr.trans hRr
  have hR0 : 0 ≤ R := by linarith
  have hΔ168 : 168 * R ≤ Δ := by
    have h1 : 1 * 168 ≤ (120 * d) * scaleD R :=
      mul_le_mul (by linarith) (hD R hRr₂) (by norm_num) (by linarith)
    exact (mul_le_mul_of_nonneg_right (by linarith) hR0).trans hΔ
  obtain ⟨π, hπ0, hπ1, hπ⟩ := exists_perron_weight hR0 T hT hprop
  -- choose the pieces and find a light one
  have hcuts := fun C : {C : Set W // C.Nonempty} => hX i R hRR₁ W ψ hψ C.1 C.2
  choose L₀ hL₀ hL₀P using hcuts
  classical
  let L : Set W → Fin m → Set W := fun C => if h : C.Nonempty then L₀ ⟨C, h⟩ else fun _ => ∅
  have hLeq : ∀ (C : Set W) (h : C.Nonempty), L C = L₀ ⟨C, h⟩ := fun C h => by simp [L, h]
  obtain ⟨C, hCne, j, hpos, hlight⟩ := exists_light_piece (r := 2 * R) π hπ0 hπ1 L (fun C h => by
    rw [hLeq C h, ← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num]; exact hL₀ ⟨C, h⟩)
  rw [hLeq C hCne] at hpos hlight
  set Z := L₀ ⟨C, hCne⟩ j with hZdef
  have hZne : Z.Nonempty := nonempty_of_mass_pos hpos
  obtain ⟨k, f, hf, hfZ⟩ := hL₀P ⟨C, hCne⟩ j hZne
  have hnorm := hπ Z _ hpos hlight
  have hE := hstage R hRr₁ (Fintype.card W) hcard
  set M : ℝ := (Nat.clog 2 (Fintype.card W) + 1 : ℕ) * m with hM
  set E := Real.exp (1 * R / Real.log R ^ 2) with hEdef
  have hsqrt : √M ≤ E := by
    rw [Real.sqrt_le_left (Real.exp_pos _).le]
    have h1 : 1 ≤ E := Real.one_le_exp (lossExp_nonneg zero_le_one hR0)
    nlinarith
  -- the neighbourhood of the light piece is close to one copy
  have hle : ∀ a b, dist (ψ a) (ψ b) ≤ Δ := fun a b =>
    (Metric.dist_le_diam_of_mem (Set.finite_range ψ).isBounded ⟨a, rfl⟩ ⟨b, rfl⟩).trans hdiam
  obtain ⟨S', _, hne, hd', hn⟩ := (hPb k).of_near hc.le (by linarith) (by linarith) (by linarith)
    (by linarith) hf hRr hR16 hΔ168 hΔ hΔ' hcard hψ hT hprop
    (S := near (3 * R) Z) (hZne.mono (subset_near (by linarith) Z)) (fun a _ b _ => hle a b)
    (by
      rintro w ⟨z, hz, hwz⟩
      obtain ⟨p, hp⟩ := hfZ z hz
      refine ⟨p, ?_⟩
      have h1 : dist (ψ w) (ψ z) ≤ dist w z := by simpa using hψ.dist_le_mul w z
      linarith [dist_triangle (ψ w) (ψ z) (f p)])
  refine ⟨S', hne, hd', le_trans ?_ hn⟩
  have h1 : Real.exp (-((30 * c + 1) * R / Real.log R ^ 2)) =
      Real.exp (-(30 * c * R / Real.log R ^ 2)) * E⁻¹ := by
    rw [hEdef, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  rw [h1, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [inv_mul_le_iff₀ (Real.exp_pos _)]
  exact hnorm.trans (mul_le_mul_of_nonneg_right hsqrt (norm_nonneg _))

/-- The recursion for one space. -/
theorem MemODH.of_hasCuts {κ : Type*} {P : κ → Type*} [∀ k, PseudoMetricSpace (P k)] {X : Type*}
    [PseudoMetricSpace X] (hP : UniformODH P) {m : ℕ} {R₁ : ℝ} (hX : HasCuts m R₁ P X) : MemODH X :=
  (UniformODH.of_hasCuts (X := fun _ : Unit => X) hP fun _ => hX).mem ()

end BaumConnesCAT0
