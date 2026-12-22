-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# The geometric representation of a Coxeter group

`W` acts on `ℝ^B` by `s_i v = v + (∑_j k_ij v_j) e_i` with `k_ij = 2 cos(π / m_ij)`. In Mathlib `M i j = 0` stands for
`m_ij = ∞`, and then `π / 0 = 0` gives `k_ij = 2`. For `i = j` it gives `k_ii = 2 cos π = -2`.
-/

@[expose] public section

namespace BaumConnesCAT0.Cox

variable {B : Type*} [Fintype B] [DecidableEq B] {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- The coefficients `k_ij = 2 cos(π / m_ij)`. -/
noncomputable def coef (M : CoxeterMatrix B) (i j : B) : ℝ := 2 * Real.cos (Real.pi / M i j)

/-- The linear form `v ↦ ∑_j k_ij v_j`. -/
noncomputable def form (M : CoxeterMatrix B) (i : B) : (B → ℝ) →ₗ[ℝ] ℝ := ∑ j, coef M i j • LinearMap.proj j

/-- The action of the generator `s_i`. -/
noncomputable def refl (M : CoxeterMatrix B) (i : B) : Module.End ℝ (B → ℝ) :=
  LinearMap.id + (form M i).smulRight (Pi.single i 1)

omit [Fintype B] [DecidableEq B] in
theorem coef_self (M : CoxeterMatrix B) (i : B) : coef M i i = -2 := by simp [coef]

omit [Fintype B] [DecidableEq B] in
theorem coef_symm (M : CoxeterMatrix B) (i j : B) : coef M i j = coef M j i := by
  rw [coef, coef, M.symmetric]

omit [DecidableEq B] in
theorem form_apply (M : CoxeterMatrix B) (i : B) (v : B → ℝ) : form M i v = ∑ j, coef M i j * v j := by
  simp [form]

theorem form_single (M : CoxeterMatrix B) (i j : B) : form M i (Pi.single j 1) = coef M i j := by
  rw [form_apply, Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem refl_apply (M : CoxeterMatrix B) (i : B) (v : B → ℝ) :
    refl M i v = v + form M i v • Pi.single i 1 := by simp [refl]

/-- The braid relations. On the plane of `e_i, e_j` the product `s_i s_j` turns the vectors
`sin(x + θ) e_i + sin(x) e_j` by the angle `2 θ`, with `θ = π / m_ij`. -/
theorem refl_liftable (M : CoxeterMatrix B) : M.IsLiftable (refl M) := by
  intro i j
  by_cases hij : i = j
  · subst hij
    rw [M.diagonal, pow_one]
    refine LinearMap.ext fun v => ?_
    rw [Module.End.mul_apply, refl_apply M i v, refl_apply, map_add, map_smul, form_single, coef_self,
      Module.End.one_apply, smul_eq_mul]
    module
  rcases eq_or_ne (M i j) 0 with h0 | h0
  · rw [h0, pow_zero]
  have hm2 : 2 ≤ M i j := by have := M.off_diagonal i j hij; omega
  set m := M i j with hm
  set θ : ℝ := Real.pi / m with hθ
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hθ0 : 0 < θ := div_pos Real.pi_pos (by linarith)
  have hθπ : θ < Real.pi := div_lt_self Real.pi_pos (by linarith)
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hk : coef M i j = 2 * Real.cos θ := rfl
  have hk' : coef M j i = 2 * Real.cos θ := by rw [coef_symm, hk]
  set e₁ : B → ℝ := Pi.single i 1 with he₁
  set e₂ : B → ℝ := Pi.single j 1 with he₂
  set g := refl M i * refl M j with hg
  have hplane : ∀ a b : ℝ, g (a • e₁ + b • e₂) =
      (2 * Real.cos θ * (2 * Real.cos θ * a - b) - a) • e₁ + (2 * Real.cos θ * a - b) • e₂ := fun a b => by
    have h1 : refl M j (a • e₁ + b • e₂) = a • e₁ + (2 * Real.cos θ * a - b) • e₂ := by
      rw [refl_apply, map_add, map_smul, map_smul, form_single, form_single, coef_self, hk', smul_eq_mul, smul_eq_mul]
      module
    rw [hg, Module.End.mul_apply, h1, refl_apply, map_add, map_smul, map_smul, form_single, form_single, coef_self, hk,
      smul_eq_mul, smul_eq_mul]
    module
  have hsin : ∀ y : ℝ, Real.sin (y + 2 * θ) = 2 * Real.cos θ * Real.sin (y + θ) - Real.sin y := fun y => by
    have h1 := Real.sin_add (y + θ) θ
    have h2 := Real.sin_sub (y + θ) θ
    rw [add_sub_cancel_right] at h2
    rw [show y + 2 * θ = y + θ + θ by ring]
    linarith
  have hturn : ∀ x : ℝ, g (Real.sin (x + θ) • e₁ + Real.sin x • e₂) =
      Real.sin (x + 2 * θ + θ) • e₁ + Real.sin (x + 2 * θ) • e₂ := fun x => by
    rw [hplane, ← hsin x]
    have h1 := hsin (x + θ)
    rw [show x + θ + 2 * θ = x + 2 * θ + θ by ring, show x + θ + θ = x + 2 * θ by ring] at h1
    rw [h1]
  have hpow : ∀ (n : ℕ) (x : ℝ), (g ^ n) (Real.sin (x + θ) • e₁ + Real.sin x • e₂) =
      Real.sin (x + n * (2 * θ) + θ) • e₁ + Real.sin (x + n * (2 * θ)) • e₂ := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ, Module.End.mul_apply, hturn, ih]
      push_cast
      rw [show x + 2 * θ + n * (2 * θ) = x + (n + 1) * (2 * θ) by ring]
  have hfull : (m : ℝ) * (2 * θ) = 2 * Real.pi := by rw [hθ]; field_simp
  have hfix : ∀ x : ℝ, (g ^ m) (Real.sin (x + θ) • e₁ + Real.sin x • e₂) = Real.sin (x + θ) • e₁ + Real.sin x • e₂ :=
    fun x => by
      rw [hpow, hfull, show x + 2 * Real.pi + θ = x + θ + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_add_two_pi]
  have hf₁ : (g ^ m) e₁ = e₁ := by
    have h1 := hfix 0
    rw [zero_add, Real.sin_zero, zero_smul, add_zero, map_smul] at h1
    exact smul_right_injective _ hs.ne' h1
  have hf₂ : (g ^ m) e₂ = e₂ := by
    have h1 := hfix (Real.pi - θ)
    rw [sub_add_cancel, Real.sin_pi, zero_smul, zero_add, Real.sin_pi_sub, map_smul] at h1
    exact smul_right_injective _ hs.ne' h1
  refine LinearMap.ext fun v => ?_
  -- split off a vector that both forms send to zero
  have hdet : 4 - (2 * Real.cos θ) ^ 2 ≠ 0 := by
    have h1 := Real.sin_sq_add_cos_sq θ
    have h2 : 4 - (2 * Real.cos θ) ^ 2 = 4 * Real.sin θ ^ 2 := by linarith
    rw [h2]; positivity
  set x : ℝ := (-2 * form M i v - 2 * Real.cos θ * form M j v) / (4 - (2 * Real.cos θ) ^ 2)
  set y : ℝ := (-(2 * Real.cos θ) * form M i v - 2 * form M j v) / (4 - (2 * Real.cos θ) ^ 2)
  have hxD : x * (4 - (2 * Real.cos θ) ^ 2) = -2 * form M i v - 2 * Real.cos θ * form M j v := div_mul_cancel₀ _ hdet
  have hyD : y * (4 - (2 * Real.cos θ) ^ 2) = -(2 * Real.cos θ) * form M i v - 2 * form M j v :=
    div_mul_cancel₀ _ hdet
  clear_value x y
  set v₀ : B → ℝ := v - x • e₁ - y • e₂ with hv₀
  have h1 : form M i v₀ = 0 := by
    rw [hv₀, map_sub, map_sub, map_smul, map_smul, form_single, form_single, coef_self, hk, smul_eq_mul, smul_eq_mul]
    refine (mul_eq_zero.1 (?_ : _ * (4 - (2 * Real.cos θ) ^ 2) = 0)).resolve_right hdet
    linear_combination 2 * hxD - 2 * Real.cos θ * hyD
  have h2 : form M j v₀ = 0 := by
    rw [hv₀, map_sub, map_sub, map_smul, map_smul, form_single, form_single, coef_self, hk', smul_eq_mul, smul_eq_mul]
    refine (mul_eq_zero.1 (?_ : _ * (4 - (2 * Real.cos θ) ^ 2) = 0)).resolve_right hdet
    linear_combination 2 * hyD - 2 * Real.cos θ * hxD
  have h3 : g v₀ = v₀ := by
    rw [hg, Module.End.mul_apply, refl_apply M j, h2, zero_smul, add_zero, refl_apply, h1, zero_smul, add_zero]
  have h4 : ∀ n : ℕ, (g ^ n) v₀ = v₀ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Module.End.mul_apply, h3, ih]
  have h5 : v = v₀ + x • e₁ + y • e₂ := by rw [hv₀]; abel
  rw [Module.End.one_apply]
  conv_lhs => rw [h5]
  rw [map_add, map_add, map_smul, map_smul, h4, hf₁, hf₂, ← h5]

/-- The geometric representation. -/
noncomputable def rep (cs : CoxeterSystem M W) : W →* Module.End ℝ (B → ℝ) :=
  cs.lift ⟨refl M, refl_liftable M⟩

theorem rep_simple (cs : CoxeterSystem M W) (i : B) : rep cs (cs.simple i) = refl M i :=
  cs.lift_apply_simple (refl_liftable M) i

end BaumConnesCAT0.Cox
