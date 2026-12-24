-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.CoxeterColour
public import BaumConnesCAT0.Median
public import BaumConnesCAT0.Products
public import BaumConnesCAT0.QuasiIsometry

/-!
# The word metric of a Coxeter group belongs to `C_ODH`

A root `γ` is positive or negative at every `x ∈ W`, and `ℓ(x⁻¹ y)` is the number of roots that are positive at `x` and
negative at `y`. The reflections get finitely many colours such that the product of two different reflections of one
colour has infinite order. Two walls of one colour never cross: otherwise each of the infinitely many roots of the
dihedral group of the two reflections would separate one of two fixed pairs of elements. So for each colour the number of
separating walls of this colour is a pseudometric like that of a tree, and it has cuts along single points. The word
metric is the sum of these finitely many pseudometrics, and Theorem 4.1 on products finishes the proof.
-/

@[expose] public section

namespace BaumConnesCAT0.Cox

variable {B : Type*} [Fintype B] [DecidableEq B] {W : Type*} [Group W] {M : CoxeterMatrix B}

/-! ### The invariant form -/

/-- The symmetric form `∑ u_i k_ij v_j`. It is `-2` times the usual one. -/
noncomputable def bil (M : CoxeterMatrix B) (u v : B → ℝ) : ℝ := ∑ i, u i * form M i v

omit [DecidableEq B] in
theorem bil_add_left (u u' v : B → ℝ) : bil M (u + u') v = bil M u v + bil M u' v := by
  simp [bil, add_mul, Finset.sum_add_distrib]

omit [DecidableEq B] in
theorem bil_smul_left (a : ℝ) (u v : B → ℝ) : bil M (a • u) v = a * bil M u v := by
  simp [bil, Finset.mul_sum, mul_assoc]

omit [DecidableEq B] in
theorem bil_symm (u v : B → ℝ) : bil M u v = bil M v u := by
  simp only [bil, form_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [coef_symm M j i]; ring

omit [DecidableEq B] in
theorem bil_add_right (u v v' : B → ℝ) : bil M u (v + v') = bil M u v + bil M u v' := by
  rw [bil_symm, bil_add_left, bil_symm v, bil_symm v']

omit [DecidableEq B] in
theorem bil_smul_right (a : ℝ) (u v : B → ℝ) : bil M u (a • v) = a * bil M u v := by
  rw [bil_symm, bil_smul_left, bil_symm v]

theorem bil_single (i : B) (v : B → ℝ) : bil M (Pi.single i 1) v = form M i v := by
  rw [bil, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem bil_refl (i : B) (u v : B → ℝ) : bil M (refl M i u) (refl M i v) = bil M u v := by
  rw [refl_apply, refl_apply, bil_add_left, bil_add_right, bil_add_right, bil_smul_left, bil_smul_left, bil_smul_right,
    bil_smul_right, bil_single, bil_single, form_single, coef_self, bil_symm u (Pi.single i 1), bil_single]
  ring

theorem bil_rep (cs : CoxeterSystem M W) (w : W) (u v : B → ℝ) : bil M (rep cs w u) (rep cs w v) = bil M u v := by
  induction w using cs.simple_induction_left generalizing u v with
  | one => simp
  | mul_simple_left w i ih => rw [map_mul, Module.End.mul_apply, Module.End.mul_apply, rep_simple, bil_refl, ih]

/-! ### Roots -/

/-- The roots `w e_i`. -/
def IsRoot (cs : CoxeterSystem M W) (γ : B → ℝ) : Prop := ∃ w i, γ = rep cs w (Pi.single i 1)

/-- `γ` is positive at `x`. -/
def PosAt (cs : CoxeterSystem M W) (x : W) (γ : B → ℝ) : Prop := ∀ j, 0 ≤ rep cs x⁻¹ γ j

theorem rep_mul_apply (cs : CoxeterSystem M W) (x y : W) (v : B → ℝ) : rep cs (x * y) v = rep cs x (rep cs y v) := by
  rw [map_mul, Module.End.mul_apply]

theorem rep_inv_apply (cs : CoxeterSystem M W) (x : W) (v : B → ℝ) : rep cs x⁻¹ (rep cs x v) = v := by
  rw [← rep_mul_apply, inv_mul_cancel, map_one, Module.End.one_apply]

theorem refl_single (i : B) : refl M i (Pi.single i 1) = -Pi.single i 1 := by
  rw [refl_apply, form_single, coef_self]; module

theorem rep_nonpos (cs : CoxeterSystem M W) (w : W) (i : B) (h : cs.length (w * cs.simple i) < cs.length w) (j : B) :
    rep cs w (Pi.single i 1) j ≤ 0 := by
  have h1 := rep_nonneg cs (w * cs.simple i) i (by rwa [cs.simple_mul_simple_cancel_right]) j
  rw [rep_mul_apply, rep_simple, refl_single, map_neg, Pi.neg_apply] at h1
  linarith

theorem IsRoot.bil {cs : CoxeterSystem M W} {γ : B → ℝ} (h : IsRoot cs γ) : bil M γ γ = -2 := by
  obtain ⟨w, i, rfl⟩ := h
  rw [bil_rep, bil_single, form_single, coef_self]

theorem IsRoot.ne_zero {cs : CoxeterSystem M W} {γ : B → ℝ} (h : IsRoot cs γ) : γ ≠ 0 := by
  rintro rfl
  have h1 := h.bil
  rw [← zero_smul ℝ (0 : B → ℝ), bil_smul_left] at h1
  norm_num at h1

theorem IsRoot.rep {cs : CoxeterSystem M W} {γ : B → ℝ} (h : IsRoot cs γ) (x : W) : IsRoot cs (rep cs x γ) := by
  obtain ⟨w, i, rfl⟩ := h
  exact ⟨x * w, i, (rep_mul_apply cs x w _).symm⟩

theorem IsRoot.neg {cs : CoxeterSystem M W} {γ : B → ℝ} (h : IsRoot cs γ) : IsRoot cs (-γ) := by
  obtain ⟨w, i, rfl⟩ := h
  exact ⟨w * cs.simple i, i, by rw [rep_mul_apply, rep_simple, refl_single, map_neg]⟩

theorem posAt_or (cs : CoxeterSystem M W) {γ : B → ℝ} (h : IsRoot cs γ) (x : W) : PosAt cs x γ ∨ PosAt cs x (-γ) := by
  obtain ⟨w, i, hw⟩ := h.rep x⁻¹
  unfold PosAt
  rw [map_neg, hw]
  rcases cs.length_mul_simple w i with h1 | h1
  · exact Or.inl fun j => rep_nonneg cs w i (by omega) j
  · exact Or.inr fun j => by rw [Pi.neg_apply]; linarith [rep_nonpos cs w i (by omega) j]

theorem not_posAt_neg {cs : CoxeterSystem M W} {γ : B → ℝ} (h : IsRoot cs γ) {x : W} (hx : PosAt cs x γ) :
    ¬ PosAt cs x (-γ) := by
  intro hx'
  refine (h.rep x⁻¹).ne_zero (funext fun j => le_antisymm ?_ (hx j))
  have h1 := hx' j
  rw [map_neg, Pi.neg_apply] at h1
  rw [Pi.zero_apply]; linarith

theorem posAt_neg_iff {cs : CoxeterSystem M W} {γ : B → ℝ} (h : IsRoot cs γ) (x : W) :
    PosAt cs x (-γ) ↔ ¬ PosAt cs x γ :=
  ⟨fun h1 h2 => not_posAt_neg h h2 h1, fun h1 => (posAt_or cs h x).resolve_left h1⟩

theorem PosAt.comb {cs : CoxeterSystem M W} {x : W} {γ γ' : B → ℝ} (h : PosAt cs x γ) (h' : PosAt cs x γ') {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : PosAt cs x (a • γ + b • γ') := fun j => by
  rw [map_add, map_smul, map_smul]
  exact add_nonneg (mul_nonneg ha (h j)) (mul_nonneg hb (h' j))

/-- The representation is faithful. -/
theorem rep_injective (cs : CoxeterSystem M W) {w : W} (h : rep cs w = 1) : w = 1 := by
  by_contra hw
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hw
  have h1 := rep_nonpos cs w i hi i
  rw [h, Module.End.one_apply, Pi.single_eq_same] at h1
  linarith

/-- The reflection in a root. -/
theorem exists_reflection (cs : CoxeterSystem M W) {γ : B → ℝ} (h : IsRoot cs γ) :
    ∃ t : W, ∀ v, rep cs t v = v + bil M γ v • γ := by
  obtain ⟨w, i, rfl⟩ := h
  refine ⟨w * cs.simple i * w⁻¹, fun v => ?_⟩
  have h1 : bil M (rep cs w (Pi.single i 1)) v = form M i (rep cs w⁻¹ v) := by
    rw [← bil_single, ← bil_rep cs w (Pi.single i 1), ← rep_mul_apply, mul_inv_cancel, map_one, Module.End.one_apply]
  rw [rep_mul_apply, rep_mul_apply, rep_simple, refl_apply, map_add, map_smul, h1, ← rep_mul_apply, mul_inv_cancel,
    map_one, Module.End.one_apply]

theorem rep_ext (cs : CoxeterSystem M W) {x y : W} (h : ∀ v, rep cs x v = rep cs y v) : x = y := by
  refine mul_inv_eq_one.1 (rep_injective cs (LinearMap.ext fun v => ?_))
  rw [rep_mul_apply, h, ← rep_mul_apply, mul_inv_cancel, map_one]

/-! ### Separating roots -/

/-- The roots that are positive at `x` and not at `y`. -/
def sep (cs : CoxeterSystem M W) (x y : W) : Set (B → ℝ) := {γ | IsRoot cs γ ∧ PosAt cs x γ ∧ ¬ PosAt cs y γ}

theorem sep_simple (cs : CoxeterSystem M W) (x : W) (i : B) :
    sep cs x (x * cs.simple i) = {rep cs x (Pi.single i 1)} := by
  ext γ
  constructor
  · rintro ⟨hγ, h1, h2⟩
    have h3 := (posAt_neg_iff hγ _).2 h2
    set u := rep cs x⁻¹ γ with hu
    have hγu : γ = rep cs x u := by
      rw [hu, ← rep_mul_apply, mul_inv_cancel, map_one, Module.End.one_apply]
    have h4 : ∀ j, j ≠ i → u j = 0 := fun j hj => by
      have h5 := h3 j
      rw [_root_.mul_inv_rev, cs.inv_simple, rep_mul_apply, map_neg, map_neg, ← hu, rep_simple, refl_apply, Pi.neg_apply,
        Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero, add_zero] at h5
      linarith [h1 j]
    have h5 : u = u i • Pi.single i 1 := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · rw [h4 j hj, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero]
    have h6 : bil M u u = -2 := (hγ.rep x⁻¹).bil
    rw [h5, bil_smul_left, bil_smul_right, bil_single, form_single, coef_self] at h6
    have h7 : 0 ≤ u i := h1 i
    have h8 : u i = 1 := by nlinarith
    rw [Set.mem_singleton_iff, hγu, h5, h8, one_smul]
  · rintro rfl
    refine ⟨⟨x, i, rfl⟩, fun j => ?_, fun h => ?_⟩
    · rw [rep_inv_apply]
      by_cases hj : j = i
      · subst hj; simp
      · rw [Pi.single_eq_of_ne hj]
    · have h1 := h i
      rw [_root_.mul_inv_rev, cs.inv_simple, rep_mul_apply, rep_inv_apply, rep_simple, refl_single, Pi.neg_apply,
        Pi.single_eq_same] at h1
      linarith

theorem sep_subset (cs : CoxeterSystem M W) (x y z : W) : sep cs x z ⊆ sep cs x y ∪ sep cs y z := by
  rintro γ ⟨h, h1, h2⟩
  by_cases h3 : PosAt cs y γ
  · exact Or.inr ⟨h, h3, h2⟩
  · exact Or.inl ⟨h, h1, h3⟩

theorem sep_self (cs : CoxeterSystem M W) (x : W) : sep cs x x = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ h => h.2.2 h.2.1

theorem neg_mem_sep {cs : CoxeterSystem M W} {x y : W} {γ : B → ℝ} (h : γ ∈ sep cs x y) : -γ ∈ sep cs y x :=
  ⟨h.1.neg, (posAt_neg_iff h.1 y).2 h.2.2, not_posAt_neg h.1 h.2.1⟩

/-- The number of separating roots is the word distance. -/
theorem sep_finite_ncard (cs : CoxeterSystem M W) (x y : W) :
    (sep cs x y).Finite ∧ (sep cs x y).ncard = cs.length (x⁻¹ * y) := by
  induction hn : cs.length (x⁻¹ * y) generalizing y with
  | zero =>
    rw [cs.length_eq_zero_iff, inv_mul_eq_one] at hn
    subst hn
    rw [sep_self]; exact ⟨Set.finite_empty, Set.ncard_empty _⟩
  | succ n ih =>
    have hne : x⁻¹ * y ≠ 1 := fun h => by rw [h, cs.length_one] at hn; omega
    obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hne
    set y' := y * cs.simple i with hy'
    have hyy : y' * cs.simple i = y := by rw [hy', cs.simple_mul_simple_cancel_right]
    have h1 : cs.length (x⁻¹ * y') = n := by
      have h2 := cs.length_mul_simple (x⁻¹ * y) i
      change cs.length (x⁻¹ * y * cs.simple i) < cs.length (x⁻¹ * y) at hi
      rw [hy', ← mul_assoc]; omega
    obtain ⟨hfin, hcard⟩ := ih y' h1
    set γ₀ := rep cs y' (Pi.single i 1) with hγ₀
    have hs : sep cs y' y = {γ₀} := by rw [← hyy, sep_simple]
    have hγs : γ₀ ∈ sep cs y' y := by rw [hs]; rfl
    have hxγ : PosAt cs x γ₀ := fun j => by
      rw [hγ₀, ← rep_mul_apply]
      refine rep_nonneg cs _ i ?_ j
      rw [mul_assoc, hyy, h1, hn]; omega
    have hEq : sep cs x y = insert γ₀ (sep cs x y') := by
      refine Set.Subset.antisymm (fun γ hγ => ?_) (Set.insert_subset ⟨hγs.1, hxγ, hγs.2.2⟩ fun γ hγ => ?_)
      · rcases sep_subset cs x y' y hγ with h | h
        · exact Or.inr h
        · rw [hs] at h; exact Or.inl h
      · refine ⟨hγ.1, hγ.2.1, fun h => ?_⟩
        have h3 : -γ ∈ sep cs y' y := neg_mem_sep ⟨hγ.1, h, hγ.2.2⟩
        rw [hs] at h3
        have h4 : -γ = γ₀ := h3
        exact not_posAt_neg hγ.1 hγ.2.1 (h4 ▸ hxγ)
    have hnot : γ₀ ∉ sep cs x y' := fun h => h.2.2 hγs.2.1
    rw [hEq, Set.ncard_insert_of_notMem hnot hfin, hcard]
    exact ⟨hfin.insert _, rfl⟩

/-! ### Walls of one colour do not cross -/

/-- If all four combinations of signs of `γ` and `γ'` occur, then the product of the two reflections has finite order. -/
theorem isOfFinOrder_of_cross (cs : CoxeterSystem M W) {γ γ' : B → ℝ} (hγ : IsRoot cs γ) (hγ' : IsRoot cs γ') {t t' : W}
    (ht : ∀ v, rep cs t v = v + bil M γ v • γ) (ht' : ∀ v, rep cs t' v = v + bil M γ' v • γ') {x y z v : W}
    (hx : PosAt cs x γ ∧ PosAt cs x γ') (hy : ¬ PosAt cs y γ ∧ ¬ PosAt cs y γ')
    (hz : PosAt cs z γ ∧ ¬ PosAt cs z γ') (hv : ¬ PosAt cs v γ ∧ PosAt cs v γ') : IsOfFinOrder (t * t') := by
  have htt : t * t = 1 := rep_injective cs (LinearMap.ext fun u => by
    rw [rep_mul_apply, ht, ht, bil_add_right, bil_smul_right, hγ.bil, Module.End.one_apply]; module)
  have htt' : t' * t' = 1 := rep_injective cs (LinearMap.ext fun u => by
    rw [rep_mul_apply, ht', ht', bil_add_right, bil_smul_right, hγ'.bil, Module.End.one_apply]; module)
  set g := t * t' with hg
  -- the orbit of `γ` stays in the plane of the two roots
  have hspan : ∀ n : ℕ, ∃ a b : ℝ, rep cs (g ^ n) γ = a • γ + b • γ' := by
    intro n
    induction n with
    | zero => exact ⟨1, 0, by simp⟩
    | succ n ih =>
      obtain ⟨a, b, hab⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      rotate_left 2
      · rw [pow_succ', rep_mul_apply, hab, hg, rep_mul_apply, ht', ht]
        rw [show a • γ + b • γ' + bil M γ' (a • γ + b • γ') • γ' + bil M γ (a • γ + b • γ' + bil M γ' (a • γ + b • γ') • γ') • γ
          = (a + bil M γ (a • γ + b • γ' + bil M γ' (a • γ + b • γ') • γ')) • γ +
            (b + bil M γ' (a • γ + b • γ')) • γ' by module]
  -- so it is finite, because each of its roots separates one of two pairs
  have hfin : (sep cs x y ∪ sep cs y x ∪ (sep cs z v ∪ sep cs v z)).Finite :=
    ((sep_finite_ncard cs x y).1.union (sep_finite_ncard cs y x).1).union
      ((sep_finite_ncard cs z v).1.union (sep_finite_ncard cs v z).1)
  have hneg : ∀ (w : W) (δ : B → ℝ), IsRoot cs δ → PosAt cs w (-δ) → ¬ PosAt cs w δ := fun w δ hδ h =>
    (posAt_neg_iff hδ w).1 h
  have hmem : ∀ n : ℕ, rep cs (g ^ n) γ ∈ sep cs x y ∪ sep cs y x ∪ (sep cs z v ∪ sep cs v z) := by
    intro n
    have hδ := hγ.rep (g ^ n)
    obtain ⟨a, b, hab⟩ := hspan n
    have hnγ : ∀ w, ¬ PosAt cs w γ → PosAt cs w (-γ) := fun w => (posAt_neg_iff hγ w).2
    have hnγ' : ∀ w, ¬ PosAt cs w γ' → PosAt cs w (-γ') := fun w => (posAt_neg_iff hγ' w).2
    rw [hab] at hδ ⊢
    have e1 : -(a • γ + b • γ') = a • (-γ) + b • (-γ') := by module
    have e2 : a • γ + b • γ' = (-a) • (-γ) + (-b) • (-γ') := by module
    have e3 : -(a • γ + b • γ') = (-a) • γ + (-b) • γ' := by module
    have e4 : a • γ + b • γ' = a • γ + (-b) • (-γ') := by module
    have e5 : -(a • γ + b • γ') = a • (-γ) + (-b) • γ' := by module
    have e6 : a • γ + b • γ' = (-a) • (-γ) + b • γ' := by module
    have e7 : -(a • γ + b • γ') = (-a) • γ + b • (-γ') := by module
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · refine Or.inl (Or.inl ⟨hδ, hx.1.comb hx.2 ha hb, hneg _ _ hδ ?_⟩)
      rw [e1]; exact (hnγ _ hy.1).comb (hnγ' _ hy.2) ha hb
    · refine Or.inr (Or.inl ⟨hδ, ?_, hneg _ _ hδ ?_⟩)
      · rw [e4]; exact hz.1.comb (hnγ' _ hz.2) ha (by linarith)
      · rw [e5]; exact (hnγ _ hv.1).comb hv.2 ha (by linarith)
    · refine Or.inr (Or.inr ⟨hδ, ?_, hneg _ _ hδ ?_⟩)
      · rw [e6]; exact (hnγ _ hv.1).comb hv.2 (by linarith) hb
      · rw [e7]; exact hz.1.comb (hnγ' _ hz.2) (by linarith) hb
    · refine Or.inl (Or.inr ⟨hδ, ?_, hneg _ _ hδ ?_⟩)
      · rw [e2]; exact (hnγ _ hy.1).comb (hnγ' _ hy.2) (by linarith) (by linarith)
      · rw [e3]; exact hx.1.comb hx.2 (by linarith) (by linarith)
  obtain ⟨k, l, hkl, hEq⟩ : ∃ k l : ℕ, k < l ∧ rep cs (g ^ k) γ = rep cs (g ^ l) γ := by
    by_contra hno
    push Not at hno
    have hinj : Function.Injective fun n : ℕ => rep cs (g ^ n) γ := fun k l h => by
      rcases lt_trichotomy k l with h1 | h1 | h1
      · exact absurd h (hno k l h1)
      · exact h1
      · exact absurd h.symm (hno l k h1)
    exact (Set.infinite_range_of_injective hinj) (hfin.subset (Set.range_subset_iff.2 hmem))
  -- a power of `g` fixes `γ`, so it commutes with `t`
  set h := g ^ (l - k) with hh
  have hfix : rep cs h γ = γ := by
    have h1 : g ^ l = g ^ k * h := by rw [hh, ← pow_add]; congr 1; omega
    rw [h1, rep_mul_apply] at hEq
    have h2 := congrArg (rep cs (g ^ k)⁻¹) hEq
    rw [rep_inv_apply, rep_inv_apply] at h2
    exact h2.symm
  have hcomm : h * t = t * h := rep_ext cs fun u => by
    rw [rep_mul_apply, rep_mul_apply, ht, ht, map_add, map_smul, hfix, ← bil_rep cs h γ u, hfix]
  have hinvt : t⁻¹ = t := inv_eq_of_mul_eq_one_left htt
  have hinvt' : t'⁻¹ = t' := inv_eq_of_mul_eq_one_left htt'
  have hconj : t * g * t⁻¹ = g⁻¹ := by
    rw [hg, _root_.mul_inv_rev, hinvt, hinvt', ← mul_assoc, htt, one_mul]
  have hconj' : t * h * t⁻¹ = h⁻¹ := by rw [hh, ← conj_pow, hconj, inv_pow]
  have h1 : h * h = 1 := by
    rw [← hcomm, mul_inv_cancel_right] at hconj'
    exact mul_eq_one_iff_eq_inv.2 hconj'
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨(l - k) * 2, by omega, ?_⟩
  rw [pow_mul, ← hh, pow_two, h1]

/-! ### One colour -/

/-- A colour for every root: opposite roots have the same colour, and walls of one colour do not cross. -/
def IsWallColouring (cs : CoxeterSystem M W) {n : ℕ} (κ : (B → ℝ) → Fin n) : Prop :=
  (∀ γ, IsRoot cs γ → κ (-γ) = κ γ) ∧
  ∀ γ γ', IsRoot cs γ → IsRoot cs γ' → κ γ = κ γ' → ∀ x y z v : W, PosAt cs x γ ∧ PosAt cs x γ' →
    ¬ PosAt cs y γ ∧ ¬ PosAt cs y γ' → PosAt cs z γ ∧ ¬ PosAt cs z γ' → ¬ PosAt cs v γ ∧ PosAt cs v γ' → False

theorem exists_wallColouring (cs : CoxeterSystem M W) : ∃ (n : ℕ) (κ : (B → ℝ) → Fin n), IsWallColouring cs κ := by
  classical
  obtain ⟨n, c, hc⟩ := exists_colouring cs
  choose t ht using fun γ : {γ // IsRoot cs γ} => exists_reflection cs γ.2
  refine ⟨n, fun γ => if h : IsRoot cs γ then c (t ⟨γ, h⟩) else c 1, fun γ hγ => ?_, ?_⟩
  · dsimp only
    rw [dite_eq_left hγ, dite_eq_left hγ.neg]
    congr 1
    refine rep_ext cs fun v => ?_
    rw [ht, ht]
    change v + bil M (-γ) v • (-γ) = v + bil M γ v • γ
    rw [← neg_one_smul ℝ γ, bil_smul_left]
    module
  · intro γ γ' hγ hγ' hEq x y z v hx hy hz hv
    dsimp only at hEq
    rw [dite_eq_left hγ, dite_eq_left hγ'] at hEq
    have h1 := isOfFinOrder_of_cross cs hγ hγ' (ht ⟨γ, hγ⟩) (ht ⟨γ', hγ'⟩) hx hy hz hv
    have h2 : (t ⟨γ', hγ'⟩)⁻¹ = t ⟨γ', hγ'⟩ := inv_eq_of_mul_eq_one_left (rep_injective cs (LinearMap.ext fun u => by
      rw [rep_mul_apply, ht, ht, bil_add_right, bil_smul_right, hγ'.bil, Module.End.one_apply]; module))
    have h3 := hc _ _ hEq (by rwa [h2])
    -- equal reflections have proportional roots
    have h4 : γ + (-2 : ℝ) • γ = γ + bil M γ' γ • γ' := by
      rw [← ht ⟨γ', hγ'⟩ γ, ← h3, ht, hγ.bil]
    set a := bil M γ' γ with ha
    have h5 : γ = (-a / 2) • γ' + (0 : ℝ) • γ' := by
      have h6 : (-2 : ℝ) • γ = a • γ' := add_left_cancel h4
      have h7 : γ = (-1 / 2 : ℝ) • ((-2 : ℝ) • γ) := by module
      rw [h7, h6]; module
    rcases le_total 0 (-a / 2) with h6 | h6
    · exact hv.1 (by rw [h5]; exact hv.2.comb hv.2 h6 le_rfl)
    · refine not_posAt_neg hγ hx.1 ?_
      have h7 : -γ = (a / 2) • γ' + (0 : ℝ) • γ' := by
        conv_lhs => rw [h5]
        module
      rw [h7]; exact hx.2.comb hx.2 (by linarith) le_rfl

/-- The separating roots of colour `c`. -/
def sepC (cs : CoxeterSystem M W) {n : ℕ} (κ : (B → ℝ) → Fin n) (c : Fin n) (x y : W) : Set (B → ℝ) :=
  {γ | γ ∈ sep cs x y ∧ κ γ = c}

section colour
variable {cs : CoxeterSystem M W} {n : ℕ} {κ : (B → ℝ) → Fin n}

theorem sepC_finite (c : Fin n) (x y : W) : (sepC cs κ c x y).Finite :=
  (sep_finite_ncard cs x y).1.subset fun _ h => h.1

theorem sepC_subset (c : Fin n) (x y z : W) : sepC cs κ c x z ⊆ sepC cs κ c x y ∪ sepC cs κ c y z := fun γ h => by
  rcases sep_subset cs x y z h.1 with h1 | h1
  · exact Or.inl ⟨h1, h.2⟩
  · exact Or.inr ⟨h1, h.2⟩

theorem sepC_triangle (c : Fin n) (x y z : W) :
    (sepC cs κ c x z).ncard ≤ (sepC cs κ c x y).ncard + (sepC cs κ c y z).ncard :=
  (Set.ncard_le_ncard (sepC_subset c x y z) ((sepC_finite c x y).union (sepC_finite c y z))).trans
    (Set.ncard_union_le _ _)

theorem sepC_symm (hκ : IsWallColouring cs κ) (c : Fin n) (x y : W) :
    (sepC cs κ c x y).ncard = (sepC cs κ c y x).ncard := by
  have h1 : ∀ x y, (sepC cs κ c x y).ncard ≤ (sepC cs κ c y x).ncard := fun x y =>
    Set.ncard_le_ncard_of_injOn (fun γ => -γ) (fun γ h => ⟨neg_mem_sep h.1, by rw [hκ.1 γ h.1.1, h.2]⟩)
      (fun _ _ _ _ h => neg_injective h) (sepC_finite c y x)
  exact le_antisymm (h1 x y) (h1 y x)

/-- `W` with the number of separating walls of colour `c` as distance. -/
def ColourSpace (_ : IsWallColouring cs κ) (_ : Fin n) : Type _ := W

/-- A point as an element of `W`. -/
def ColourSpace.val {hκ : IsWallColouring cs κ} {c : Fin n} (x : ColourSpace hκ c) : W := x

noncomputable instance (hκ : IsWallColouring cs κ) (c : Fin n) : PseudoMetricSpace (ColourSpace hκ c) where
  dist x y := (sepC cs κ c x.val y.val).ncard
  dist_self x := by
    have h : sepC cs κ c x.val x.val = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun γ h => by have h1 := h.1; rw [sep_self] at h1; exact h1
    rw [h, Set.ncard_empty, Nat.cast_zero]
  dist_comm x y := by rw [sepC_symm hκ]
  dist_triangle x y z := by exact_mod_cast sepC_triangle c x.val y.val z.val

theorem ColourSpace.dist_eq {hκ : IsWallColouring cs κ} {c : Fin n} (x y : ColourSpace hκ c) :
    dist x y = (sepC cs κ c x.val y.val).ncard := rfl

/-- If a wall of colour `c` separates `v` from `y`, then the first such wall on a shortest path is a wall of some
`u` that no wall of colour `c` separates from `v`. -/
theorem exists_first_wall (c : Fin n) {v y : W} (h : (sepC cs κ c v y).Nonempty) :
    ∃ u i, sepC cs κ c v u = ∅ ∧ κ (rep cs u (Pi.single i 1)) = c ∧ ¬ PosAt cs y (rep cs u (Pi.single i 1)) := by
  obtain ⟨u, hu, hmin⟩ := WellFounded.has_min (measure fun u => cs.length (y⁻¹ * u)).wf
    {u | sepC cs κ c v u = ∅} ⟨v, Set.eq_empty_iff_forall_notMem.2 fun γ h => by
      have h1 := h.1; rw [sep_self] at h1; exact h1⟩
  have hu' : sepC cs κ c v u = ∅ := hu
  have hne : y⁻¹ * u ≠ 1 := fun h1 => by
    rw [inv_mul_eq_one] at h1
    rw [h1, hu'] at h
    exact Set.not_nonempty_empty h
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hne
  have hi' : cs.length (y⁻¹ * u * cs.simple i) < cs.length (y⁻¹ * u) := hi
  have h1 : (sepC cs κ c v (u * cs.simple i)).Nonempty := by
    by_contra h2
    refine hmin (u * cs.simple i) (Set.not_nonempty_iff_eq_empty.1 h2) ?_
    change cs.length (y⁻¹ * (u * cs.simple i)) < cs.length (y⁻¹ * u)
    rwa [← mul_assoc]
  obtain ⟨γ, hγ⟩ := h1
  rcases sepC_subset c v u _ hγ with h2 | h2
  · rw [hu'] at h2; exact absurd h2 (Set.notMem_empty _)
  · have h3 := h2.1
    rw [sep_simple] at h3
    have h4 : γ = rep cs u (Pi.single i 1) := h3
    refine ⟨u, i, hu', h4 ▸ h2.2, ?_⟩
    have hroot : IsRoot cs (rep cs u (Pi.single i 1)) := ⟨u, i, rfl⟩
    refine (posAt_neg_iff hroot y).1 fun j => ?_
    rw [map_neg, Pi.neg_apply, ← rep_mul_apply]
    linarith [rep_nonpos cs (y⁻¹ * u) i hi' j]

theorem hasCuts_colour (hκ : IsWallColouring cs κ) (c : Fin n) :
    HasCuts 1 0 (fun _ : Unit => PUnit.{1}) (ColourSpace hκ c) := by
  classical
  intro R hR X _ _ ψ hψ C _
  have hR0 : (0 : ℝ) ≤ 4 * R := by linarith
  let τ : X → W := fun x => (ψ x).val
  have hτd : ∀ x y, ((sepC cs κ c (τ x) (τ y)).ncard : ℝ) ≤ dist x y := fun x y => by
    have h1 := hψ.dist_le_mul x y
    rw [NNReal.coe_one, one_mul] at h1
    exact h1
  have hnW : Nonempty W := ⟨1⟩
  obtain ⟨v, hv⟩ := exists_min_center (U := W) (fun v x => (sepC cs κ c v (τ x)).ncard) C
  refine ⟨fun _ => {x | x ∈ C ∧ ((sepC cs κ c v (τ x)).ncard : ℝ) ≤ 4 * R}, ⟨fun i x hx => hx.1, fun x hx hxL => ?_⟩,
    fun i _ => ⟨(), fun _ => (show ColourSpace hκ c from v), Isometry.of_dist_eq fun p p' => ?_, fun x hx =>
      ⟨PUnit.unit, ?_⟩⟩⟩
  · -- the first wall of colour `c` between `v` and `x`
    have hsep : (sepC cs κ c v (τ x)).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      exact hxL 0 ⟨hx, by rw [h, Set.ncard_empty]; simpa using hR0⟩
    obtain ⟨u, i, hvu, hcol, hxγ⟩ := exists_first_wall c hsep
    set γ₀ := rep cs u (Pi.single i 1) with hγ₀
    set w := u * cs.simple i with hw
    have hγr : IsRoot cs γ₀ := ⟨u, i, rfl⟩
    have huw : sep cs u w = {γ₀} := sep_simple cs u i
    have hγuw : γ₀ ∈ sep cs u w := by rw [huw]; rfl
    have huv : sepC cs κ c u v = ∅ := by
      rw [← Set.ncard_eq_zero (sepC_finite c u v), sepC_symm hκ, hvu, Set.ncard_empty]
    have hvγ : PosAt cs v γ₀ := by
      by_contra h
      have : γ₀ ∈ sepC cs κ c u v := ⟨⟨hγr, hγuw.2.1, h⟩, hcol⟩
      rw [huv] at this; exact this
    -- a root that is positive at `w` and not at `u` is `-γ₀`
    have hwu : ∀ γ, IsRoot cs γ → PosAt cs w γ → ¬ PosAt cs u γ → γ = -γ₀ := fun γ hγ h1 h2 => by
      have h3 : -γ ∈ sep cs u w := neg_mem_sep ⟨hγ, h1, h2⟩
      rw [huw] at h3
      have h4 : -γ = γ₀ := h3
      rw [← h4, neg_neg]
    have hD : ∀ y, (sepC cs κ c u y).ncard ≤ (sepC cs κ c v y).ncard := fun y => by
      have h1 := sepC_triangle (cs := cs) (κ := κ) c u v y
      rwa [huv, Set.ncard_empty, zero_add] at h1
    refine ⟨{y | y ∈ C ∧ ¬ PosAt cs (τ y) γ₀}, fun y hy => hy.1, ⟨hx, hxγ⟩,
      hv w _ (fun y hy => hy.1) (fun y hy => ?_) (fun y _ => ?_), ?_⟩
    · refine le_trans ?_ (hD (τ y))
      have h1 : γ₀ ∉ sepC cs κ c w (τ y) := fun h => hγuw.2.2 h.1.2.1
      have h2 : insert γ₀ (sepC cs κ c w (τ y)) ⊆ sepC cs κ c u (τ y) := by
        refine Set.insert_subset ⟨⟨hγr, hγuw.2.1, hy.2⟩, hcol⟩ fun γ hγ => ⟨⟨hγ.1.1, ?_, hγ.1.2.2⟩, hγ.2⟩
        by_contra h3
        have h4 := hwu γ hγ.1.1 hγ.1.2.1 h3
        exact hγ.1.2.2 (h4 ▸ (posAt_neg_iff hγr _).2 hy.2)
      have h3 := Set.ncard_le_ncard h2 (sepC_finite c u (τ y))
      rwa [Set.ncard_insert_of_notMem h1 (sepC_finite c w (τ y))] at h3
    · have h1 := sepC_triangle (cs := cs) (κ := κ) c w u (τ y)
      have h2 : (sepC cs κ c w u).ncard ≤ 1 := by
        rw [sepC_symm hκ]
        refine (Set.ncard_le_ncard (fun γ h => h.1) (sep_finite_ncard cs u w).1).trans ?_
        rw [huw, Set.ncard_singleton]
      have h3 := hD (τ y)
      omega
    intro a ha haL y hy _ hay
    refine ⟨hy, fun hyγ => haL 0 ⟨ha.1, ?_⟩⟩
    -- every wall of colour `c` between `v` and `a` also separates `y` from `a`
    have hsub : sepC cs κ c v (τ a) ⊆ sepC cs κ c (τ y) (τ a) := by
      intro γ hγ
      refine ⟨⟨hγ.1.1, ?_, hγ.1.2.2⟩, hγ.2⟩
      by_contra hyn
      have hu1 : PosAt cs u γ := by
        by_contra h1
        have : γ ∈ sepC cs κ c v u := ⟨⟨hγ.1.1, hγ.1.2.1, h1⟩, hγ.2⟩
        rw [hvu] at this; exact this
      have hw1 : PosAt cs w γ := by
        by_contra h1
        have h2 : γ ∈ sep cs u w := ⟨hγ.1.1, hu1, h1⟩
        rw [huw] at h2
        have h3 : γ = γ₀ := h2
        exact hyn (h3 ▸ hyγ)
      exact hκ.2 γ₀ γ hγr hγ.1.1 (hcol.trans hγ.2.symm) v (τ a) (τ y) w ⟨hvγ, hγ.1.2.1⟩ ⟨ha.2, hγ.1.2.2⟩ ⟨hyγ, hyn⟩
        ⟨hγuw.2.2, hw1⟩
    have h1 : ((sepC cs κ c v (τ a)).ncard : ℝ) ≤ (sepC cs κ c (τ y) (τ a)).ncard := by
      exact_mod_cast Set.ncard_le_ncard hsub (sepC_finite c _ _)
    have h2 := hτd a y
    rw [sepC_symm hκ] at h2
    exact h1.trans (h2.trans hay)
  · rw [dist_self, dist_self]
  · rw [dist_comm]; exact hx.2

theorem memODH_colour (hκ : IsWallColouring cs κ) (c : Fin n) : MemODH (ColourSpace hκ c) :=
  MemODH.of_hasCuts (uniformODH_of_dist_le 0 fun _ x y => by rw [Subsingleton.elim x y, dist_self]) (hasCuts_colour hκ c)

end colour

/-! ### The word metric -/

/-- The Coxeter group `W` with the metric `d(x, y) = ℓ(x⁻¹ y)`. -/
def LengthSpace (_ : CoxeterSystem M W) : Type _ := W

noncomputable instance (cs : CoxeterSystem M W) : PseudoMetricSpace (LengthSpace cs) where
  dist x y := cs.length ((show W from x)⁻¹ * (show W from y))
  dist_self x := by rw [inv_mul_cancel, cs.length_one, Nat.cast_zero]
  dist_comm x y := by rw [← cs.length_inv, _root_.mul_inv_rev, inv_inv]
  dist_triangle x y z := by
    have h := cs.length_mul_le ((show W from x)⁻¹ * (show W from y)) ((show W from y)⁻¹ * (show W from z))
    rw [mul_assoc, mul_inv_cancel_left] at h
    exact_mod_cast h

theorem memODH_length (cs : CoxeterSystem M W) : MemODH (LengthSpace cs) := by
  classical
  obtain ⟨n, κ, hκ⟩ := exists_wallColouring cs
  have hprod : MemODH (PiLp 2 fun c : Fin n => ColourSpace hκ c) := thm_4_1_finite fun c => memODH_colour hκ c
  let f : LengthSpace cs → PiLp 2 fun c : Fin n => ColourSpace hκ c := fun x => WithLp.toLp 2 fun _ => x
  have hsum : ∀ x y : LengthSpace cs, dist x y = ∑ c, dist (f x c) (f y c) := fun x y => by
    have h1 : cs.length ((show W from x)⁻¹ * (show W from y)) = ∑ c, (sepC cs κ c x y).ncard := by
      have hfin := (sep_finite_ncard cs x y).1
      rw [← (sep_finite_ncard cs x y).2, Set.ncard_eq_toFinset_card _ hfin,
        Finset.card_eq_sum_card_fiberwise (f := κ) (t := Finset.univ) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Set.ncard_coe_finset]
      congr 1; ext γ
      simp only [Finset.coe_filter, Set.Finite.mem_toFinset]
      rfl
    change ((cs.length _ : ℕ) : ℝ) = ∑ c, ((sepC cs κ c x y).ncard : ℝ)
    rw [h1, Nat.cast_sum]
  have hdist : ∀ x y : LengthSpace cs, dist (f x) (f y) = √(∑ c, dist (f x c) (f y c) ^ 2) := fun x y => by
    rw [PiLp.dist_eq_sum (by norm_num), Real.sqrt_eq_rpow]
    norm_num
  refine prop_2_4_1 (L := n + 1) (A := 0) (f := f) ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], le_rfl, fun x y => ?_⟩ hprod
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h0 : ∀ c, 0 ≤ dist (f x c) (f y c) := fun c => dist_nonneg
  have hle : ∀ c, dist (f x c) (f y c) ≤ dist (f x) (f y) := fun c => by
    rw [hdist]
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun c => dist (f x c) (f y c) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
  constructor
  · rw [sub_zero, inv_mul_le_iff₀ (by linarith), hsum]
    calc ∑ c, dist (f x c) (f y c) ≤ ∑ _c : Fin n, dist (f x) (f y) := Finset.sum_le_sum fun c _ => hle c
      _ = n * dist (f x) (f y) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
  · have h1 : dist (f x) (f y) ≤ dist x y := by
      rw [hdist, hsum, Real.sqrt_le_left (Finset.sum_nonneg fun c _ => h0 c)]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun c _ => h0 c
    have h2 : 0 ≤ n * dist x y := mul_nonneg hn dist_nonneg
    linarith

end BaumConnesCAT0.Cox
