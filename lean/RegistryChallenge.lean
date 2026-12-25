-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Reduced Baum-Connes conjecture for new families of `CAT(0)` groups: the compared statements

The theorems stand at the end, in the order of the paper: Theorem 2.5, Corollary 2.6, Theorem 3.3, Theorem 4.1 (two factors), Theorem 4.2 (membership),
Theorem 4.5 (membership) and Theorem 5.7 (15 compared statements). Before them stand all definitions that they need:
first the reduced Baum-Connes conjecture (`ReducedBaumConnes`), then the classes `C_MH` and `C_ODH` and the notions of the single theorems. Lemmas that begin
with "Used in the definition of" are needed only to state a definition. All proofs are left open here. They are in the library `BaumConnesCAT0`.
-/

@[expose] public section

section
open Matrix
namespace BaumConnesCAT0.KTheory
section Limit
variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] {G H : ι → Type*}
variable [∀ i, Group (G i)] [∀ i, Group (H i)]

omit [Nonempty ι] in
/-- Used in the definition of `limMap`: the map of the direct limits given by commuting homomorphisms respects products. -/
@[to_additive addLimMap_add /-- Used in the definition of `addLimMap`: the map of the direct limits given by commuting homomorphisms respects sums. -/]
theorem limMap_mul (f : ∀ i j, i ≤ j → G i →* G j) (g : ∀ i j, i ≤ j → H i →* H j)
    [DirectedSystem G (f · · ·)] [DirectedSystem H (g · · ·)] (φ : ∀ i, G i →* H i)
    (hφ : ∀ i j h x, g i j h (φ i x) = φ j (f i j h x)) (x y : DirectLimit G f) :
    DirectLimit.map f g (fun i => φ i) hφ (x * y)
      = DirectLimit.map f g (fun i => φ i) hφ x * DirectLimit.map f g (fun i => φ i) hφ y := by sorry
/-- Homomorphisms `φ i : G i → H i` that commute with the maps of two directed systems of groups give a homomorphism of the direct limits. -/
@[to_additive addLimMap /-- Homomorphisms `φ i : G i → H i` that commute with the maps of two directed systems of
additive groups give a homomorphism of the direct limits. -/]
noncomputable def limMap (f : ∀ i j, i ≤ j → G i →* G j) (g : ∀ i j, i ≤ j → H i →* H j)
    [DirectedSystem G (f · · ·)] [DirectedSystem H (g · · ·)] (φ : ∀ i, G i →* H i)
    (hφ : ∀ i j h x, g i j h (φ i x) = φ j (f i j h x)) : DirectLimit G f →* DirectLimit H g :=
  MonoidHom.mk' (DirectLimit.map f g (fun i => φ i) hφ) (limMap_mul f g φ hφ)
end Limit

section Equivalence
variable {R : Type*} [CStarAlgebra R]
variable {ι κ μ ν : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

/-- Murray-von Neumann equivalence of projections in matrices of possibly different sizes: `p = v* v` and `q = v v*` for a rectangular matrix `v`. -/
def MvN (p : Matrix ι ι R) (q : Matrix κ κ R) : Prop :=
  ∃ v : Matrix κ ι R, vᴴ * v = p ∧ v * vᴴ = q
end Equivalence

/-- A projection in `Mₙ(R)`, for some `n`. -/
structure Proj (R : Type*) [CStarAlgebra R] where
  /-- the size `n` -/
  size : ℕ
  /-- the matrix -/
  mat : Matrix (Fin size) (Fin size) R
  isProj : IsStarProjection mat

variable {R S T : Type*} [CStarAlgebra R] [CStarAlgebra S] [CStarAlgebra T]

/-- Used in the definition of `V`: Murray-von Neumann equivalence is an equivalence relation on projections. -/
theorem Proj.equivalence (R : Type*) [CStarAlgebra R] : Equivalence fun p q : Proj R => MvN p.mat q.mat := by sorry
/-- Murray-von Neumann equivalence is an equivalence relation on projections. -/
instance Proj.setoid (R : Type*) [CStarAlgebra R] : Setoid (Proj R) where
  r p q := MvN p.mat q.mat
  iseqv := Proj.equivalence R

/-- Used in the definition of `Proj.add`: `diag(p, q)` with renumbered indices is a projection. -/
theorem Proj.isStarProjection_add (p q : Proj R) : IsStarProjection
    ((fromBlocks p.mat 0 0 q.mat).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) := by sorry
/-- The block sum `diag(p, q)`. -/
def Proj.add (p q : Proj R) : Proj R :=
  ⟨p.size + q.size, (fromBlocks p.mat 0 0 q.mat).submatrix finSumFinEquiv.symm finSumFinEquiv.symm, p.isStarProjection_add q⟩

/-- The projection in `M₀(R)`. -/
def Proj.zero (R : Type*) [CStarAlgebra R] : Proj R := ⟨0, 0, .zero _⟩

/-- Used in the definitions of `Proj.map` and `V.mapFun`: a homomorphism maps projections to projections and equivalent ones to equivalent ones. -/
theorem Proj.map_rules (f : R →⋆ₐ[ℂ] S) : (∀ p : Proj R, IsStarProjection (p.mat.map f)) ∧
    ∀ p q : Proj R, MvN p.mat q.mat → MvN (p.mat.map f) (q.mat.map f) := by sorry
/-- The image of a projection under a homomorphism. -/
def Proj.map (f : R →⋆ₐ[ℂ] S) (p : Proj R) : Proj S := ⟨p.size, p.mat.map f, (Proj.map_rules f).1 p⟩

/-- The Murray-von Neumann classes of projections in matrices over `R`. -/
def V (R : Type*) [CStarAlgebra R] : Type _ := Quotient (Proj.setoid R)

/-- Used in the definition of the addition on `V`: the class of `diag(p, q)` depends on the classes only. -/
theorem Proj.add_congr {p p' q q' : Proj R} (h : p ≈ p') (h' : q ≈ q') : p.add q ≈ p'.add q' := by sorry
instance : Add (V R) := ⟨Quotient.map₂ Proj.add fun _ _ h _ _ h' => Proj.add_congr h h'⟩
instance : Zero (V R) := ⟨Quotient.mk _ (Proj.zero R)⟩

/-- Used in the definition of the monoid `V`: the addition is associative and commutative, with neutral element `0`. -/
theorem V.add_rules : (∀ x y z : V R, x + y + z = x + (y + z)) ∧ (∀ x y : V R, x + y = y + x) ∧
    (∀ x : V R, 0 + x = x) ∧ ∀ x : V R, x + 0 = x := by sorry
/-- Block sums make the classes of projections a commutative monoid. -/
instance : AddCommMonoid (V R) :=
  { add_assoc := V.add_rules.1, add_comm := V.add_rules.2.1, zero_add := V.add_rules.2.2.1, add_zero := V.add_rules.2.2.2, nsmul := nsmulRec }

/-- The map on classes of projections induced by a homomorphism, `[p] ↦ [f(p)]`. -/
def V.mapFun (f : R →⋆ₐ[ℂ] S) : V R → V S := Quotient.map (Proj.map f) (Proj.map_rules f).2

/-- Used in the definition of `V.map`: the map respects zero and sums. -/
theorem V.mapFun_rules (f : R →⋆ₐ[ℂ] S) : V.mapFun f 0 = 0 ∧ ∀ x y : V R, V.mapFun f (x + y) = V.mapFun f x + V.mapFun f y := by sorry
/-- The map on classes of projections induced by a homomorphism, as a homomorphism of monoids. -/
def V.map (f : R →⋆ₐ[ℂ] S) : V R →+ V S := { toFun := V.mapFun f, map_zero' := (V.mapFun_rules f).1, map_add' := (V.mapFun_rules f).2 }

/-- The Grothendieck group of the monoid of classes of projections. For a C*-algebra with unit this is `K₀`. -/
abbrev K00 (R : Type*) [CStarAlgebra R] : Type _ := Algebra.GrothendieckAddGroup (V R)

/-- The map on `K00` induced by a homomorphism with `f 1 = 1`. -/
noncomputable def K00.map (f : R →⋆ₐ[ℂ] S) : K00 R →+ K00 S := Algebra.GrothendieckAddGroup.lift (Algebra.GrothendieckAddGroup.of.comp (V.map f))

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]

/-- The homomorphism `A⁺ → ℂ` with kernel `A`. -/
def scalarPart (A : Type*) [NonUnitalCStarAlgebra A] : Unitization ℂ A →⋆ₐ[ℂ] ℂ := { Unitization.fstHom ℂ A with map_star' := fun _ => rfl }

/-- `K₀` of a C*-algebra `A`, with or without unit: the kernel of `K00 A⁺ → K00 ℂ`. -/
noncomputable def K₀ (A : Type*) [NonUnitalCStarAlgebra A] : AddSubgroup (K00 (Unitization ℂ A)) := (K00.map (scalarPart A)).ker

/-- Used in the definition of `K₀.map`: the map `K00 A⁺ → K00 B⁺` sends `K₀ A` into `K₀ B`. -/
theorem K₀.map_mem (φ : A →⋆ₙₐ[ℂ] B) (x : K₀ A) : ((K00.map (Unitization.starMap φ)).comp (K₀ A).subtype) x ∈ K₀ B := by sorry
/-- The map on `K₀` induced by a homomorphism. -/
noncomputable def K₀.map (φ : A →⋆ₙₐ[ℂ] B) : K₀ A →+ K₀ B := ((K00.map (Unitization.starMap φ)).comp (K₀ A).subtype).codRestrict (K₀ B) (K₀.map_mem φ)

/-- Applying a homomorphism to every entry of a square matrix. -/
def matrixMap (f : R →⋆ₐ[ℂ] S) (n : ℕ) :
    Matrix (Fin n) (Fin n) R →⋆* Matrix (Fin n) (Fin n) S where
  toFun M := M.map f
  map_one' := Matrix.map_one f (map_zero f) (map_one f)
  map_mul' _ _ := Matrix.map_mul
  map_star' _ := conjTranspose_map (f := f) fun x => map_star f x

/-- For `n ≤ m`, the splitting of `m` indices into the first `n` and the other `m - n`. -/
def splitIndex {n m : ℕ} (h : n ≤ m) : Fin m ≃ Fin n ⊕ Fin (m - n) := (finCongr (Nat.add_sub_cancel' h).symm).trans finSumFinEquiv.symm

/-- The matrix `diag(M, 1)` in `Mₘ(R)` for `M` in `Mₙ(R)`, `n ≤ m`. -/
def stabFun {n m : ℕ} (h : n ≤ m) (M : Matrix (Fin n) (Fin n) R) : Matrix (Fin m) (Fin m) R :=
  (fromBlocks M 0 0 1).submatrix (splitIndex h) (splitIndex h)

/-- Used in the definition of `stab`: `M ↦ diag(M, 1)` respects `1`, products and the star. -/
theorem stabFun_rules {n m : ℕ} (h : n ≤ m) : stabFun h (1 : Matrix (Fin n) (Fin n) R) = 1 ∧
    (∀ M N : Matrix (Fin n) (Fin n) R, stabFun h (M * N) = stabFun h M * stabFun h N) ∧
    ∀ M : Matrix (Fin n) (Fin n) R, stabFun h (star M) = star (stabFun h M) := by sorry
/-- The map `M ↦ diag(M, 1)` from `Mₙ(R)` to `Mₘ(R)`, `n ≤ m`. -/
def stab (R : Type*) [CStarAlgebra R] {n m : ℕ} (h : n ≤ m) : Matrix (Fin n) (Fin n) R →⋆* Matrix (Fin m) (Fin m) R :=
  { toFun := stabFun h, map_one' := (stabFun_rules h).1, map_mul' := (stabFun_rules h).2.1, map_star' := (stabFun_rules h).2.2 }

/-- Used in the definition of `stabComp`: `M ↦ diag(M, 1)` is continuous. -/
theorem continuous_stab {n m : ℕ} (h : n ≤ m) : Continuous (stab R h) := by sorry
/-- The unitary group `Uₙ(R)` of `Mₙ(R)`. -/
abbrev U (R : Type*) [CStarAlgebra R] (n : ℕ) : Type _ := unitary (Matrix (Fin n) (Fin n) R)

/-- The group `Uₙ(R) / Uₙ(R)₀` of path components of `Uₙ(R)`. -/
abbrev UComp (R : Type*) [CStarAlgebra R] (n : ℕ) : Type _ := U R n ⧸ Subgroup.pathComponentOne (U R n)

/-- Used in the definition of `compMap`: a path of unitaries that starts at `1` is mapped to such a path. -/
theorem pathComponentOne_le_comap {n m : ℕ} (F : Matrix (Fin n) (Fin n) R →⋆* Matrix (Fin m) (Fin m) S)
    (hF : Continuous F) : Subgroup.pathComponentOne (U R n) ≤ (Subgroup.pathComponentOne (U S m)).comap (Unitary.map F : U R n →* U S m) := by sorry
/-- A continuous multiplicative *-map between matrix algebras acts on path components of unitaries. -/
def compMap {n m : ℕ} (F : Matrix (Fin n) (Fin n) R →⋆* Matrix (Fin m) (Fin m) S) (hF : Continuous F) : UComp R n →* UComp S m :=
  QuotientGroup.map _ _ (Unitary.map F : U R n →* U S m) (pathComponentOne_le_comap F hF)

/-- Used in the definition of `KU.map`: applying a homomorphism to every entry is continuous. -/
theorem continuous_matrixMap (f : R →⋆ₐ[ℂ] S) (n : ℕ) : Continuous (matrixMap f n) := by sorry
/-- The stabilization `[u] ↦ [diag(u, 1)]`. -/
def stabComp (R : Type*) [CStarAlgebra R] (n m : ℕ) (h : n ≤ m) : UComp R n →* UComp R m := compMap (stab R h) (continuous_stab h)

/-- Used in the definition of `KU`: the stabilization maps form a directed system. -/
instance directedSystem_UComp : DirectedSystem (UComp R) fun n m h => stabComp R n m h := by sorry
/-- The direct limit over `n` of the groups of path components of the unitary groups `Uₙ(R)`. For a C*-algebra with unit this is `K₁`. -/
abbrev KU (R : Type*) [CStarAlgebra R] : Type _ := DirectLimit (UComp R) (stabComp R)

/-- Used in the definition of `KU.map`: the induced maps commute with stabilization. -/
theorem stabComp_compMap (f : R →⋆ₐ[ℂ] S) (n m : ℕ) (h : n ≤ m) (x : UComp R n) :
    stabComp S n m h (compMap (matrixMap f n) (continuous_matrixMap f n) x)
      = compMap (matrixMap f m) (continuous_matrixMap f m) (stabComp R n m h x) := by sorry
/-- The map on `KU` induced by a homomorphism with `f 1 = 1`. -/
noncomputable def KU.map (f : R →⋆ₐ[ℂ] S) : KU R →* KU S :=
  limMap (stabComp R) (stabComp S) (fun n => compMap (matrixMap f n) (continuous_matrixMap f n)) (stabComp_compMap f)

/-- `K₁` of a C*-algebra `A`, with or without unit: the direct limit of the groups of path components of the unitary groups of `Mₙ(A⁺)`. -/
abbrev K₁ (A : Type*) [NonUnitalCStarAlgebra A] : Type _ := KU (Unitization ℂ A)

/-- The map on `K₁` induced by a homomorphism. -/
noncomputable def K₁.map (φ : A →⋆ₙₐ[ℂ] B) : K₁ A →* K₁ B := KU.map (Unitization.starMap φ)
end BaumConnesCAT0.KTheory
end

section
open scoped NNReal Pointwise
namespace BaumConnesCAT0.Loc

/-- A proper length function on a group. The metric that belongs to it is `d(g, h) = |g h⁻¹|`. -/
structure LengthFunction (Γ : Type*) [Group Γ] where
  /-- the length `|g|` -/
  len : Γ → ℕ
  len_eq_zero : ∀ g, len g = 0 ↔ g = 1
  len_mul_le : ∀ g h, len (g * h) ≤ len g + len h
  len_inv : ∀ g, len g⁻¹ = len g
  finite_ball : ∀ r : ℕ, {g | len g ≤ r}.Finite

variable {Γ : Type*} [Group Γ]

/-- The Rips complex `P_s(Γ)`: the points are the formal sums `∑ t_g g` with finitely many nonzero coefficients `t_g ≥ 0`, with `∑ t_g = 1`, whose
support `{g | t_g ≠ 0}` has mutual distances `d(g, h) = |g h⁻¹| ≤ s`. -/
@[ext] structure Rips (ℓ : LengthFunction Γ) (s : ℝ≥0) where
  /-- the barycentric coordinates `t_g` -/
  coord : Γ →₀ ℝ
  nonneg : ∀ g, 0 ≤ coord g
  sum_eq_one : ∑ g ∈ coord.support, coord g = 1
  dist_le : ∀ g ∈ coord.support, ∀ h ∈ coord.support, (ℓ.len (g * h⁻¹) : ℝ) ≤ s

variable {ℓ : LengthFunction Γ} {s t : ℝ≥0}
namespace Rips

/-- The `ℓ¹`-metric `d(∑ t_g g, ∑ s_g g) = ∑ |t_g - s_g|`. -/
noncomputable instance : Dist (Rips ℓ s) where
  dist z w := (z.coord - w.coord).sum fun _ x => |x|

/-- Used in the definition of the metric on `P_s(Γ)`: the four rules of a metric. -/
theorem dist_rules : (∀ z : Rips ℓ s, dist z z = 0) ∧ (∀ z w : Rips ℓ s, dist z w = dist w z) ∧
    (∀ x y z : Rips ℓ s, dist x z ≤ dist x y + dist y z) ∧ ∀ z w : Rips ℓ s, dist z w = 0 → z = w := by sorry
noncomputable instance : MetricSpace (Rips ℓ s) :=
  { dist_self := dist_rules.1, dist_comm := dist_rules.2.1, dist_triangle := dist_rules.2.2.1, eq_of_dist_eq_zero := dist_rules.2.2.2 _ _ }

/-- Used in the definition of the action on `P_s(Γ)`: the coordinates of `z g⁻¹` have sum `1`. -/
theorem sum_translate (g : Γ) (z : Rips ℓ s) : ∑ h ∈ (Finsupp.equivMapDomain (Equiv.mulRight g⁻¹) z.coord).support,
      Finsupp.equivMapDomain (Equiv.mulRight g⁻¹) z.coord h = 1 := by sorry
/-- Used in the definition of the action on `P_s(Γ)`: the support of `z g⁻¹` spans a simplex. -/
theorem dist_le_translate (g : Γ) (z : Rips ℓ s) : ∀ a ∈ (Finsupp.equivMapDomain (Equiv.mulRight g⁻¹) z.coord).support,
    ∀ b ∈ (Finsupp.equivMapDomain (Equiv.mulRight g⁻¹) z.coord).support, (ℓ.len (a * b⁻¹) : ℝ) ≤ s := by sorry
/-- The translation action: `g • z = z g⁻¹`, so the coordinate of `g • z` at `h` is that of `z` at `h g`. -/
noncomputable instance : SMul Γ (Rips ℓ s) where
  smul g z := ⟨Finsupp.equivMapDomain (Equiv.mulRight g⁻¹) z.coord, fun _ => z.nonneg _, sum_translate g z, dist_le_translate g z⟩

/-- Used in the definition of the action on `P_s(Γ)`: the two rules of an action. -/
theorem smul_rules : (∀ z : Rips ℓ s, (1 : Γ) • z = z) ∧ ∀ (a b : Γ) (z : Rips ℓ s), (a * b) • z = a • b • z := by sorry
noncomputable instance : MulAction Γ (Rips ℓ s) := { one_smul := smul_rules.1, mul_smul := smul_rules.2 }

/-- The inclusion `P_s(Γ) → P_t(Γ)` for `s ≤ t`. -/
def incl (h : s ≤ t) (z : Rips ℓ s) : Rips ℓ t :=
  ⟨z.coord, z.nonneg, z.sum_eq_one, fun a ha b hb => (z.dist_le a ha b hb).trans (NNReal.coe_le_coe.mpr h)⟩

/-- The compact set `K` of the points with support in the ball of radius `s` around `1`. -/
def baseSet (ℓ : LengthFunction Γ) (s : ℝ≥0) : Set (Rips ℓ s) := {z | ∀ g ∈ z.coord.support, (ℓ.len g : ℝ) ≤ s}

/-- The set `Z_s` of the points of `P_s(Γ)` with rational barycentric coordinates. -/
def ratPoints (ℓ : LengthFunction Γ) (s : ℝ≥0) : Set (Rips ℓ s) := {z | ∀ g, ∃ q : ℚ, z.coord g = q}

/-- Used in the definition of `shift`: `Γ` maps points with rational coordinates to such points. -/
theorem smul_mem_ratPoints (g : Γ) {z : Rips ℓ s} (hz : z ∈ ratPoints ℓ s) : g • z ∈ ratPoints ℓ s := by sorry
/-- Used in the definition of `inclFun`: the inclusion `P_s(Γ) → P_t(Γ)` respects rational coordinates. -/
theorem incl_mem_ratPoints (h : s ≤ t) {z : Rips ℓ s} (hz : z ∈ ratPoints ℓ s) :
    incl h z ∈ ratPoints ℓ t := by sorry
end Rips
end BaumConnesCAT0.Loc
end

section
open scoped ENNReal ZeroAtInfty InnerProductSpace
open ContinuousLinearMap (adjoint)
namespace BaumConnesCAT0.Loc

/-- The Hilbert space `ℓ²(ι)` of square summable complex functions on `ι`. -/
abbrev L2 (ι : Type*) : Type _ := lp (fun _ : ι => ℂ) 2

noncomputable section
section Basis
variable {ι κ μ : Type*}
open Classical in
/-- The basis vector `δ_i` of `ℓ²(ι)`. -/
def delta (i : ι) : L2 ι := lp.single 2 i 1

/-- Used in the definition of `push`: the vectors `δ_i` are orthonormal. -/
theorem orthonormal_delta : Orthonormal ℂ (delta : ι → L2 ι) := by sorry
end Basis

section Push
variable {ι κ μ : Type*}

/-- The isometry `ℓ²(ι) → ℓ²(κ)`, `δ_i ↦ δ_{e i}`, of an injective map `e : ι → κ`. -/
def push (e : ι ↪ κ) : L2 ι →ₗᵢ[ℂ] L2 κ := (orthonormal_delta.comp e e.injective).orthogonalFamily.linearIsometry

/-- The operator of the isometry `push e`. -/
def pushL (e : ι ↪ κ) : L2 ι →L[ℂ] L2 κ := (push e).toContinuousLinearMap

/-- The operator `V T V*` for the isometry `V = push e`. -/
def conjFun (e : ι ↪ κ) (T : L2 ι →L[ℂ] L2 ι) : L2 κ →L[ℂ] L2 κ := pushL e ∘L T ∘L adjoint (pushL e)

/-- Used in the definition of `conj`: `T ↦ V T V*` respects multiples, zero, sums, products and adjoints. -/
theorem conjFun_rules (e : ι ↪ κ) : (∀ (c : ℂ) (T : L2 ι →L[ℂ] L2 ι), conjFun e (c • T) = c • conjFun e T) ∧ conjFun e 0 = 0 ∧
    (∀ S T : L2 ι →L[ℂ] L2 ι, conjFun e (S + T) = conjFun e S + conjFun e T) ∧
    (∀ S T : L2 ι →L[ℂ] L2 ι, conjFun e (S * T) = conjFun e S * conjFun e T) ∧
    ∀ T : L2 ι →L[ℂ] L2 ι, conjFun e (star T) = star (conjFun e T) := by sorry
/-- The homomorphism `T ↦ V T V*` for the isometry `V = push e`. -/
def conj (e : ι ↪ κ) : (L2 ι →L[ℂ] L2 ι) →⋆ₙₐ[ℂ] (L2 κ →L[ℂ] L2 κ) :=
  { toFun := conjFun e, map_smul' := (conjFun_rules e).1, map_zero' := (conjFun_rules e).2.1, map_add' := (conjFun_rules e).2.2.1,
    map_mul' := (conjFun_rules e).2.2.2.1, map_star' := (conjFun_rules e).2.2.2.2 }
end Push

section Space
variable {ι Y : Type*} [MetricSpace Y]

/-- Used in the definition of `mulLin`: the function `i ↦ f(pos i) ξ(i)` is square summable. -/
theorem memℓp_C0_mul (pos : ι → Y) (f : C₀(Y, ℂ)) (ξ : L2 ι) : Memℓp (fun i => f (pos i) * ξ i) 2 := by sorry
/-- Multiplication by `f ∈ C₀(Y)` on `ℓ²(ι)` as a linear map: `(f ξ)(i) = f(pos i) ξ(i)`. -/
def mulLin (pos : ι → Y) (f : C₀(Y, ℂ)) : L2 ι →ₗ[ℂ] L2 ι where
  toFun ξ := ⟨fun i => f (pos i) * ξ i, memℓp_C0_mul pos f ξ⟩
  map_add' _ _ := lp.ext (funext fun _ => mul_add _ _ _)
  map_smul' _ _ := lp.ext (funext fun _ => mul_left_comm _ _ _)

/-- Used in the definition of `mulOp`: multiplication by `f` is bounded by the norm of `f`. -/
theorem norm_mulLin_le (pos : ι → Y) (f : C₀(Y, ℂ)) (ξ : L2 ι) : ‖mulLin pos f ξ‖ ≤ ‖f‖ * ‖ξ‖ := by sorry
/-- The action of `f ∈ C₀(Y)` on `ℓ²(ι)`: `(f ξ)(i) = f(pos i) ξ(i)`, as a bounded operator. -/
def mulOp (pos : ι → Y) (f : C₀(Y, ℂ)) : L2 ι →L[ℂ] L2 ι := (mulLin pos f).mkContinuous ‖f‖ (norm_mulLin_le pos f)

variable {pos : ι → Y}

/-- The support of an operator `T`: the complement of the set of the pairs `(y, z)` for which there are `f₁, f₂ ∈ C₀(Y)` with `f₁(y) ≠ 0`, `f₂(z) ≠ 0`
and `f₁ T f₂ = 0`. -/
def supp (pos : ι → Y) (T : L2 ι →L[ℂ] L2 ι) : Set (Y × Y) :=
  {p | ∃ f₁ f₂ : C₀(Y, ℂ), f₁ p.1 ≠ 0 ∧ f₂ p.2 ≠ 0 ∧ mulOp pos f₁ ∘L T ∘L mulOp pos f₂ = 0}ᶜ

/-- The metric propagation of `T`: the supremum of `d(y, z)` over the support, in `[0, ∞]`. -/
def metricProp (pos : ι → Y) (T : L2 ι →L[ℂ] L2 ι) : ℝ≥0∞ := ⨆ p ∈ supp pos T, edist p.1 p.2

/-- `T` is locally compact: `f T` and `T f` are compact operators for every `f ∈ C₀(Y)`. -/
def IsLocCompact (pos : ι → Y) (T : L2 ι →L[ℂ] L2 ι) : Prop :=
  ∀ f : C₀(Y, ℂ), IsCompactOperator (mulOp pos f ∘L T) ∧ IsCompactOperator (T ∘L mulOp pos f)

variable {S T : L2 ι →L[ℂ] L2 ι}
end Space
end
end BaumConnesCAT0.Loc
end

section
open scoped BoundedContinuousFunction
namespace BaumConnesCAT0.Loc
noncomputable section
variable {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]

/-- Used in the definition of `closMap` and `mapBCF`: homomorphisms of C*-algebras are continuous. -/
theorem continuous_starHom (φ : A →⋆ₙₐ[ℂ] B) : Continuous φ := by sorry
/-- The norm closure of a *-subalgebra of a C*-algebra. -/
def Clos (S : NonUnitalStarSubalgebra ℂ A) : Type _ := S.topologicalClosure

instance (S : NonUnitalStarSubalgebra ℂ A) : NonUnitalCStarAlgebra (Clos S) := NonUnitalStarSubalgebra.nonUnitalCStarAlgebra S.topologicalClosure
    (h_closed := S.isClosed_topologicalClosure)

/-- The inclusion of the closure into the C*-algebra. -/
def closIncl (S : NonUnitalStarSubalgebra ℂ A) : Clos S →⋆ₙₐ[ℂ] A :=
  { toFun x := x.1, map_smul' _ _ := rfl, map_zero' := rfl, map_add' _ _ := rfl, map_mul' _ _ := rfl, map_star' _ := rfl }

/-- The homomorphism of closures induced by a homomorphism that maps `S` into `T`. -/
def closMap (φ : A →⋆ₙₐ[ℂ] B) (S : NonUnitalStarSubalgebra ℂ A) (T : NonUnitalStarSubalgebra ℂ B)
    (h : ∀ x ∈ S, φ x ∈ T) : Clos S →⋆ₙₐ[ℂ] Clos T where
  toFun x := ⟨φ (closIncl S x), map_mem_closure (continuous_starHom φ) x.2 h⟩
  map_smul' c x := Subtype.ext (map_smul φ c (closIncl S x))
  map_zero' := Subtype.ext (map_zero φ)
  map_add' x y := Subtype.ext (map_add φ (closIncl S x) (closIncl S y))
  map_mul' x y := Subtype.ext (map_mul φ (closIncl S x) (closIncl S y))
  map_star' x := Subtype.ext (map_star φ (closIncl S x))

variable {X : Type*} [TopologicalSpace X]

/-- Composition of bounded continuous functions with a homomorphism of C*-algebras. -/
def mapBCF (X : Type*) [TopologicalSpace X] (φ : A →⋆ₙₐ[ℂ] B) : (X →ᵇ A) →⋆ₙₐ[ℂ] (X →ᵇ B) where
  toFun a := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => φ (a x))
    ((continuous_starHom φ).comp a.continuous) ‖a‖
    fun x => (NonUnitalStarAlgHom.norm_apply_le φ _).trans (a.norm_coe_le_norm x)
  map_smul' c a := by ext x; exact map_smul φ c (a x)
  map_zero' := by ext x; exact map_zero φ
  map_add' a b := by ext x; exact map_add φ (a x) (b x)
  map_mul' a b := by ext x; exact map_mul φ (a x) (b x)
  map_star' a := by ext x; exact map_star φ (a x)

/-- Evaluation of bounded continuous functions at a point. -/
def evalBCF (A : Type*) [NonUnitalCStarAlgebra A] (x : X) : (X →ᵇ A) →⋆ₙₐ[ℂ] A :=
  { toFun a := a x, map_smul' _ _ := rfl, map_zero' := rfl, map_add' _ _ := rfl, map_mul' _ _ := rfl, map_star' _ := rfl }
end
end BaumConnesCAT0.Loc
end

section
open scoped NNReal ENNReal ZeroAtInfty Pointwise BoundedContinuousFunction Topology
open ContinuousLinearMap (adjoint)
open Filter
namespace BaumConnesCAT0.Loc
noncomputable section
variable {Γ : Type*} [Group Γ] (ℓ : LengthFunction Γ) (s : ℝ≥0)

/-- The index set `(Z_s × ℕ) × ℕ × Γ`, so that `ℓ²(Idx ℓ s) = H_Y ⊗ ℓ²(ℕ) ⊗ ℓ²(Γ)` with `H_Y = ℓ²(Z_s × ℕ)`. -/
abbrev Idx : Type _ := (Rips.ratPoints ℓ s × ℕ) × ℕ × Γ

/-- The bounded operators on `ℓ²((Z_s × ℕ) × ℕ × Γ)`. -/
abbrev Bd : Type _ := L2 (Idx ℓ s) →L[ℂ] L2 (Idx ℓ s)

/-- The bounded operators on `ℓ²((Z_s × ℕ) × ℕ × Γ)` as a C*-algebra, with the operator norm. -/
def Op : Type _ := Bd ℓ s

instance : CStarAlgebra (Op ℓ s) := inferInstanceAs (CStarAlgebra (L2 (Idx ℓ s) →L[ℂ] L2 (Idx ℓ s)))

variable {ℓ s}

/-- The point of the Rips complex that belongs to an index. `C₀(P_s(Γ))` acts through it, so it acts on the factor `H_Y = ℓ²(Z_s × ℕ)` only. -/
def pt (i : Idx ℓ s) : Rips ℓ s := i.1.1.1

/-- The permutation `((z, m), n, h) ↦ ((g z, m), n, g h)` of the index set. -/
def shift (g : Γ) : Idx ℓ s ≃ Idx ℓ s where
  toFun i := ((⟨g • i.1.1.1, Rips.smul_mem_ratPoints g i.1.1.2⟩, i.1.2), i.2.1, g * i.2.2)
  invFun i := ((⟨g⁻¹ • i.1.1.1, Rips.smul_mem_ratPoints g⁻¹ i.1.1.2⟩, i.1.2), i.2.1, g⁻¹ * i.2.2)
  left_inv i := by simp
  right_inv i := by simp

/-- The unitary by which `g` acts: `δ_{(z, m)} ⊗ δ_n ⊗ δ_h ↦ δ_{(g z, m)} ⊗ δ_n ⊗ δ_{g h}`. -/
def rep (g : Γ) : Bd ℓ s := pushL (shift g).toEmbedding

/-- `T` is `Γ`-invariant: `u_g T u_g⁻¹ = T` for all `g`. -/
def IsInvariant (T : Bd ℓ s) : Prop := ∀ g : Γ, rep g ∘L T ∘L rep g⁻¹ = T

/-- The `Γ`-propagation of `T`: the supremum of `|g|` over all `g` with `supp T ∩ (K × g K) ≠ ∅`, where `K` is the compact set `Rips.baseSet ℓ s`,
with `Γ K = P_s(Γ)`. -/
def groupProp (T : Bd ℓ s) : ℕ∞ := ⨆ g ∈ {g : Γ | (supp pt T ∩ Rips.baseSet ℓ s ×ˢ (g • Rips.baseSet ℓ s)).Nonempty}, (ℓ.len g : ℕ∞)

variable (ℓ s)

/-- The set of all `Γ`-invariant, locally compact operators of finite `Γ`-propagation. -/
def roeSet : Set (Op ℓ s) := {T | IsInvariant T ∧ IsLocCompact pt T ∧ groupProp T < ⊤}

variable {ℓ s}

/-- Used in the definition of `algRoe`: the set contains `0` and is closed under sums, products, multiples and adjoints. -/
theorem roeSet_rules : (0 : Op ℓ s) ∈ roeSet ℓ s ∧ (∀ S ∈ roeSet ℓ s, ∀ T ∈ roeSet ℓ s, S + T ∈ roeSet ℓ s ∧ S * T ∈ roeSet ℓ s) ∧
    ∀ T ∈ roeSet ℓ s, (∀ c : ℂ, c • T ∈ roeSet ℓ s) ∧ star T ∈ roeSet ℓ s := by sorry

variable (ℓ s)

/-- The *-algebra of all `Γ`-invariant, locally compact operators of finite `Γ`-propagation. -/
def algRoe : NonUnitalStarSubalgebra ℂ (Op ℓ s) :=
  { carrier := roeSet ℓ s, zero_mem' := roeSet_rules.1, add_mem' hS hT := (roeSet_rules.2.1 _ hS _ hT).1,
    mul_mem' hS hT := (roeSet_rules.2.1 _ hS _ hT).2, smul_mem' c _ hT := (roeSet_rules.2.2 _ hT).1 c, star_mem' hT := (roeSet_rules.2.2 _ hT).2 }

/-- The Roe algebra `C*(P_s(Γ))`: the closure of `algRoe ℓ s` in the operator norm. -/
def Roe : Type _ := Clos (algRoe ℓ s)

instance : NonUnitalCStarAlgebra (Roe ℓ s) := inferInstanceAs (NonUnitalCStarAlgebra (Clos (algRoe ℓ s)))

variable {ℓ s}

/-- An element of the Roe algebra as an operator on `ℓ²((Z_s × ℕ) × ℕ × Γ)`. -/
def toOp : Roe ℓ s →⋆ₙₐ[ℂ] Op ℓ s := closIncl (algRoe ℓ s)

variable (ℓ s)

/-- The set of all bounded, uniformly continuous functions `a : [0, ∞) → C*(P_s(Γ))` such that the `Γ`-propagation of `a(t)` is bounded independently
of `t` and the metric propagation of `a(t)` tends to `0` as `t → ∞`. -/
def locSet : Set (ℝ≥0 →ᵇ Roe ℓ s) := {a | UniformContinuous a ∧ (∃ R : ℕ, ∀ t, groupProp (toOp (a t)) ≤ R) ∧
    Tendsto (fun t => metricProp pt (toOp (a t))) atTop (𝓝 0)}

variable {ℓ s}

/-- Used in the definition of `algLoc`: the set contains `0` and is closed under sums, products, multiples and adjoints. -/
theorem locSet_rules : (0 : ℝ≥0 →ᵇ Roe ℓ s) ∈ locSet ℓ s ∧ (∀ a ∈ locSet ℓ s, ∀ b ∈ locSet ℓ s, a + b ∈ locSet ℓ s ∧ a * b ∈ locSet ℓ s) ∧
    ∀ a ∈ locSet ℓ s, (∀ c : ℂ, c • a ∈ locSet ℓ s) ∧ star a ∈ locSet ℓ s := by sorry

variable (ℓ s)

/-- The *-algebra of all bounded, uniformly continuous functions `a : [0, ∞) → C*(P_s(Γ))` such that the `Γ`-propagation of `a(t)` is bounded
independently of `t` and the metric propagation of `a(t)` tends to `0` as `t → ∞`. -/
def algLoc : NonUnitalStarSubalgebra ℂ (ℝ≥0 →ᵇ Roe ℓ s) :=
  { carrier := locSet ℓ s, zero_mem' := locSet_rules.1, add_mem' ha hb := (locSet_rules.2.1 _ ha _ hb).1,
    mul_mem' ha hb := (locSet_rules.2.1 _ ha _ hb).2, smul_mem' c _ ha := (locSet_rules.2.2 _ ha).1 c, star_mem' ha := (locSet_rules.2.2 _ ha).2 }

/-- The localization algebra `C*_L(P_s(Γ))`: the completion of `algLoc ℓ s` in the norm `sup_t ‖a(t)‖`, that is, its closure in the bounded continuous
functions `[0, ∞) → C*(P_s(Γ))`. -/
def LocRoe : Type _ := Clos (algLoc ℓ s)

instance : NonUnitalCStarAlgebra (LocRoe ℓ s) := inferInstanceAs (NonUnitalCStarAlgebra (Clos (algLoc ℓ s)))

/-- An element of the localization algebra as a function `[0, ∞) → C*(P_s(Γ))`. -/
def toPath : LocRoe ℓ s →⋆ₙₐ[ℂ] (ℝ≥0 →ᵇ Roe ℓ s) := closIncl (algLoc ℓ s)

/-- Evaluation at zero, `C*_L(P_s(Γ)) → C*(P_s(Γ))`, `a ↦ a(0)`. -/
def evalZero : LocRoe ℓ s →⋆ₙₐ[ℂ] Roe ℓ s := (evalBCF (Roe ℓ s) (0 : ℝ≥0)).comp (toPath ℓ s)

variable {ℓ s}
variable {t u : ℝ≥0}

/-- The map `((z, m), n, g) ↦ ((z, m), n, g)` from `(Z_s × ℕ) × ℕ × Γ` to `(Z_t × ℕ) × ℕ × Γ`. -/
def inclFun (h : s ≤ t) (i : Idx ℓ s) : Idx ℓ t := ((⟨Rips.incl h i.1.1.1, Rips.incl_mem_ratPoints h i.1.1.2⟩, i.1.2), i.2)

/-- Used in the definition of `inclIdx`: the inclusion of the index sets is injective. -/
theorem inclFun_injective (h : s ≤ t) : Function.Injective (inclFun (ℓ := ℓ) h) := by sorry
/-- The inclusion `(Z_s × ℕ) × ℕ × Γ → (Z_t × ℕ) × ℕ × Γ`. -/
def inclIdx (h : s ≤ t) : Idx ℓ s ↪ Idx ℓ t := ⟨inclFun h, inclFun_injective h⟩

/-- The homomorphism `T ↦ V T V*` on bounded operators, where `V` is the inclusion of the Hilbert space for `s` into that for `t`. -/
def conjOp (ℓ : LengthFunction Γ) (h : s ≤ t) : Op ℓ s →⋆ₙₐ[ℂ] Op ℓ t := Loc.conj (inclIdx h)

/-- Used in the definition of `roeMap`: `T ↦ V T V*` maps the *-algebra for `s` into the one for `t`. -/
theorem conjOp_mem_algRoe (h : s ≤ t) (T : Op ℓ s) (hT : T ∈ algRoe ℓ s) : conjOp ℓ h T ∈ algRoe ℓ t := by sorry
/-- The inclusion `C*(P_s(Γ)) → C*(P_t(Γ))`, `T ↦ V T V*`. -/
def roeMap (ℓ : LengthFunction Γ) (h : s ≤ t) : Roe ℓ s →⋆ₙₐ[ℂ] Roe ℓ t := closMap (conjOp ℓ h) (algRoe ℓ s) (algRoe ℓ t) (conjOp_mem_algRoe h)

/-- Used in the definition of `locMap`: applying `roeMap` to every `a(t)` maps the *-algebra for `s` into the one for `t`. -/
theorem mapBCF_mem_algLoc (h : s ≤ t) (a : ℝ≥0 →ᵇ Roe ℓ s) (ha : a ∈ algLoc ℓ s) : mapBCF ℝ≥0 (roeMap ℓ h) a ∈ algLoc ℓ t := by sorry
/-- The inclusion `C*_L(P_s(Γ)) → C*_L(P_t(Γ))`: apply `roeMap` to every `a(t)`. -/
def locMap (ℓ : LengthFunction Γ) (h : s ≤ t) : LocRoe ℓ s →⋆ₙₐ[ℂ] LocRoe ℓ t :=
  closMap (mapBCF ℝ≥0 (roeMap ℓ h)) (algLoc ℓ s) (algLoc ℓ t) (mapBCF_mem_algLoc h)
end
end BaumConnesCAT0.Loc
end

namespace BaumConnesCAT0
section
open scoped NNReal

open Loc KTheory
namespace Loc
noncomputable section
variable {Γ : Type*} [Group Γ] (ℓ : LengthFunction Γ)

/-- Used in the definition of `LimLoc₀`: the inclusions give a directed system. -/
instance directedSystem_locRoe₀ : DirectedSystem (fun s : ℝ≥0 => K₀ (LocRoe ℓ s)) fun _ _ h => K₀.map (locMap ℓ h) := by sorry
/-- Used in the definition of `LimRoe₀`: the inclusions give a directed system. -/
instance directedSystem_roe₀ : DirectedSystem (fun s : ℝ≥0 => K₀ (Roe ℓ s)) fun _ _ h => K₀.map (roeMap ℓ h) := by sorry
/-- Used in the definition of `LimLoc₁`: the inclusions give a directed system. -/
instance directedSystem_locRoe₁ : DirectedSystem (fun s : ℝ≥0 => K₁ (LocRoe ℓ s)) fun _ _ h => K₁.map (locMap ℓ h) := by sorry
/-- Used in the definition of `LimRoe₁`: the inclusions give a directed system. -/
instance directedSystem_roe₁ : DirectedSystem (fun s : ℝ≥0 => K₁ (Roe ℓ s)) fun _ _ h => K₁.map (roeMap ℓ h) := by sorry
/-- Used in the definitions of `assembly₀` and `assembly₁`: evaluation at zero commutes with the inclusions. -/
theorem evalZero_comm (s t : ℝ≥0) (h : s ≤ t) : (∀ x : K₀ (LocRoe ℓ s),
      K₀.map (roeMap ℓ h) (K₀.map (evalZero ℓ s) x) = K₀.map (evalZero ℓ t) (K₀.map (locMap ℓ h) x)) ∧ ∀ x : K₁ (LocRoe ℓ s),
      K₁.map (roeMap ℓ h) (K₁.map (evalZero ℓ s) x) = K₁.map (evalZero ℓ t) (K₁.map (locMap ℓ h) x) := by sorry
/-- `lim_{s → ∞} K₀(C*_L(P_s(Γ)))`. -/
abbrev LimLoc₀ : Type _ := DirectLimit (fun s : ℝ≥0 => K₀ (LocRoe ℓ s)) fun _ _ h => K₀.map (locMap ℓ h)

/-- `lim_{s → ∞} K₀(C*(P_s(Γ)))`. -/
abbrev LimRoe₀ : Type _ := DirectLimit (fun s : ℝ≥0 => K₀ (Roe ℓ s)) fun _ _ h => K₀.map (roeMap ℓ h)

/-- `lim_{s → ∞} K₁(C*_L(P_s(Γ)))`. -/
abbrev LimLoc₁ : Type _ := DirectLimit (fun s : ℝ≥0 => K₁ (LocRoe ℓ s)) fun _ _ h => K₁.map (locMap ℓ h)

/-- `lim_{s → ∞} K₁(C*(P_s(Γ)))`. -/
abbrev LimRoe₁ : Type _ := DirectLimit (fun s : ℝ≥0 => K₁ (Roe ℓ s)) fun _ _ h => K₁.map (roeMap ℓ h)

/-- Evaluation at zero in `K₀`, in the limit over the Rips complexes: `ε₀ : lim K₀(C*_L(P_s(Γ))) → lim K₀(C*(P_s(Γ)))`. -/
def assembly₀ : LimLoc₀ ℓ →+ LimRoe₀ ℓ := addLimMap (fun _ _ h => K₀.map (locMap ℓ h)) (fun _ _ h => K₀.map (roeMap ℓ h))
    (fun s => K₀.map (evalZero ℓ s)) fun s t h => (evalZero_comm ℓ s t h).1

/-- Evaluation at zero in `K₁`, in the limit over the Rips complexes: `ε₀ : lim K₁(C*_L(P_s(Γ))) → lim K₁(C*(P_s(Γ)))`. The groups are written
multiplicatively. -/
def assembly₁ : LimLoc₁ ℓ →* LimRoe₁ ℓ :=
  limMap (fun _ _ h => K₁.map (locMap ℓ h)) (fun _ _ h => K₁.map (roeMap ℓ h))
    (fun s => K₁.map (evalZero ℓ s)) fun s t h => (evalZero_comm ℓ s t h).2
end
end Loc

/-- The reduced Baum-Connes conjecture with trivial coefficients for the countable discrete group `Γ`: for every proper length function on `Γ`,
evaluation at zero is an isomorphism from `lim_{s → ∞} K_*(C*_L(P_s(Γ)))` to `lim_{s → ∞} K_*(C*(P_s(Γ)))`, for `* = 0` and `* = 1`.

A countable group has a proper length function (`Loc.nonempty_lengthFunction` in the library), and by Theorem B.3 of Guentner, Willett and Yu the
statement for one of them is the usual conjecture. So it does not depend on the length function. -/
def ReducedBaumConnes (Γ : Type*) [Group Γ] [Countable Γ] : Prop :=
  ∀ ℓ : LengthFunction Γ, Function.Bijective (assembly₀ ℓ) ∧ Function.Bijective (assembly₁ ℓ)
end

/-- The segment `[x, y]`: the points on which the triangle inequality is an equality. In a `CAT(0)` space this is the geodesic segment. -/
def seg {X : Type*} [PseudoMetricSpace X] (x y : X) : Set X := {p | dist x p + dist p y = dist x y}

/-- `CAT(0)` spaces: any two points are joined by a geodesic, and for every point `x` on a geodesic side `[q, r]` of a triangle `p, q, r` the distance
from `p` to `x` is at most the distance in the Euclidean comparison triangle, which Stewart's formula gives. -/
structure IsCAT0 (X : Type*) [MetricSpace X] : Prop where
  geodesic : ∀ x y : X, ∃ c : ℝ → X, c 0 = x ∧ c (dist x y) = y ∧
    ∀ s ∈ Set.Icc 0 (dist x y), ∀ t ∈ Set.Icc 0 (dist x y), dist (c s) (c t) = |s - t|
  comparison : ∀ p q r x : X, x ∈ seg q r →
    dist q r * dist p x ^ 2 ≤
      dist x r * dist p q ^ 2 + dist q x * dist p r ^ 2 - dist q x * dist x r * dist q r

section
open scoped Matrix.Norms.L2Operator

/-- The scale factor `D(R) = (log log R)^{1/4}`. -/
noncomputable def scaleD (R : ℝ) : ℝ := Real.log (Real.log R) ^ (1 / 4 : ℝ)

/-- The operator `P_S T P_S`, where `P_S` is the projection of `ℓ²(W)` onto the coordinates in `S`. -/
noncomputable def compress {W : Type*} [Fintype W] [DecidableEq W] (S : Set W) (T : Matrix W W ℝ) : Matrix W W ℝ :=
  Matrix.diagonal (S.indicator 1) * T * Matrix.diagonal (S.indicator 1)

/-- Definition 2.2 (1) for given constants: every probability measure `π` on a finite set `Y` of diameter at most `Δ` has a part `Y'` of positive
measure and diameter at most `Δ / 4` whose closed `2R`-neighbourhood in `Y` has measure at most `exp (C₂ R / (log R)²) π(Y')`. -/
def MHBound (X : Type*) [PseudoMetricSpace X] (β C₁ C₂ D₀ R₀ : ℝ) : Prop := ∀ R : ℝ, R₀ ≤ R → ∀ Δ : ℝ, D₀ * scaleD R * R ≤ Δ → Δ ≤ C₁ * R ^ β →
  ∀ Y : Finset X, Y.Nonempty → Metric.diam (Y : Set X) ≤ Δ → ∀ π : X → ℝ, (∀ x ∈ Y, 0 ≤ π x) → ∑ x ∈ Y, π x = 1 →
  ∃ Y' ⊆ Y, 0 < ∑ x ∈ Y', π x ∧ Metric.diam (Y' : Set X) ≤ Δ / 4 ∧ open Classical in
    ∑ x ∈ Y with x ∈ Metric.cthickening (2 * R) (Y' : Set X), π x ≤ Real.exp (C₂ * R / Real.log R ^ 2) * ∑ x ∈ Y', π x

/-- Definition 2.2 (2) for given constants: for all `R ≥ R₀`, `D₀ D(R) R ≤ Δ ≤ C₁ R^β`, every finite nonempty pseudometric space `W` with at most
`exp (Ccard R^β)` points, every 1-Lipschitz map `ψ : W → X` whose image has diameter at most `Δ`, and every entrywise nonnegative operator `T` of
propagation at most `R`, there is a nonempty part `W'` whose image has diameter at most `Δ / 3` and keeps `‖T‖` up to `exp (- C₂ R / (log R)²)`. -/
def ODHBound (X : Type*) [PseudoMetricSpace X] (β C₁ Ccard C₂ D₀ R₀ : ℝ) : Prop := ∀ R : ℝ, R₀ ≤ R → ∀ Δ : ℝ, D₀ * scaleD R * R ≤ Δ → Δ ≤ C₁ * R ^ β →
  ∀ (W : Type) [Fintype W] [DecidableEq W] [Nonempty W] [PseudoMetricSpace W], (Fintype.card W : ℝ) ≤ Real.exp (Ccard * R ^ β) →
  ∀ ψ : W → X, LipschitzWith 1 ψ → Metric.diam (Set.range ψ) ≤ Δ → ∀ T : Matrix W W ℝ, (∀ y x, 0 ≤ T y x) → (∀ y x, R < dist y x → T y x = 0) →
  ∃ W' : Set W, W'.Nonempty ∧ Metric.diam (ψ '' W') ≤ Δ / 3 ∧ Real.exp (-(C₂ * R / Real.log R ^ 2)) * ‖T‖ ≤ ‖compress W' T‖

/-- A family of spaces that belongs uniformly to `C_ODH` (Definition 2.2 (3)). -/
def UniformODH {ι : Type*} (P : ι → Type*) [∀ i, PseudoMetricSpace (P i)] : Prop := ∀ β C₁ Ccard : ℝ, 1 ≤ β → 1 ≤ C₁ → 1 ≤ Ccard →
    ∃ C₂ D₀ R₀ : ℝ, 0 < C₂ ∧ 1 ≤ D₀ ∧ 16 ≤ R₀ ∧ ∀ i, ODHBound (P i) β C₁ Ccard C₂ D₀ R₀

/-- The measure-halving class `C_MH` (Definition 2.2 (1)). -/
def MemMH (X : Type*) [PseudoMetricSpace X] : Prop := ∀ β C₁ : ℝ, 1 ≤ β → 1 ≤ C₁ → ∃ C₂ D₀ R₀ : ℝ, 0 < C₂ ∧ 1 ≤ D₀ ∧ 16 ≤ R₀ ∧ MHBound X β C₁ C₂ D₀ R₀

/-- The operator diameter-halving class `C_ODH` (Definition 2.2 (2)). -/
def MemODH (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ β C₁ Ccard : ℝ, 1 ≤ β → 1 ≤ C₁ → 1 ≤ Ccard →
    ∃ C₂ D₀ R₀ : ℝ, 0 < C₂ ∧ 1 ≤ D₀ ∧ 16 ≤ R₀ ∧ ODHBound X β C₁ Ccard C₂ D₀ R₀
end

section
variable {Γ ι : Type*} [Group Γ]

/-- The group `Γ` with the word metric of the generating family `P`. -/
def WordSpace (_ : Group.Generators Γ ι) : Type _ := Γ

noncomputable instance (P : Group.Generators Γ ι) : MetricSpace (WordSpace P) := P.normedGroup.toMetricSpace

/-- A point of the metric space as an element of `Γ`. -/
def WordSpace.val {P : Group.Generators Γ ι} (g : WordSpace P) : Γ := g

/-- The subgroup `H` with the restriction of the word metric of `Γ`. -/
def SubgroupSpace (P : Group.Generators Γ ι) (H : Subgroup Γ) : Type _ := {g : WordSpace P // g.val ∈ H}

noncomputable instance (P : Group.Generators Γ ι) (H : Subgroup Γ) : MetricSpace (SubgroupSpace P H) :=
  inferInstanceAs (MetricSpace {g : WordSpace P // g.val ∈ H})
end

section
open Filter Topology
open scoped ENNReal

/-- The Hilbert space `ℓ²(Γ)`. -/
abbrev EllTwo (Γ : Type*) : Type _ := lp (fun _ : Γ => ℂ) 2

section regular
variable {Γ : Type*} [Group Γ]

/-- Used in the definition of `translate`: a translate of `ξ ∈ ℓ²(Γ)` belongs to `ℓ²(Γ)` and has the same norm. -/
theorem translate_rules (g : Γ) (ξ : EllTwo Γ) : ∃ h : Memℓp (fun x => ξ (g⁻¹ * x)) 2, ‖(⟨fun x => ξ (g⁻¹ * x), h⟩ : EllTwo Γ)‖ = ‖ξ‖ := by sorry
/-- Left translation `(λ(g) ξ)(x) = ξ(g⁻¹ x)` on `ℓ²(Γ)`. -/
noncomputable def translate (g : Γ) : EllTwo Γ →ₗᵢ[ℂ] EllTwo Γ where
  toFun ξ := ⟨fun x => ξ (g⁻¹ * x), (translate_rules g ξ).fst⟩
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl
  norm_map' ξ := (translate_rules g ξ).snd

/-- The convolution operator `λ(f) = ∑ f(g) λ(g)` of a finitely supported function `f`, an element of the group algebra `ℂ[Γ]`. -/
noncomputable def leftReg (f : Γ →₀ ℂ) : EllTwo Γ →L[ℂ] EllTwo Γ :=
  f.sum fun g c => c • (translate g).toContinuousLinearMap
end regular

section growth
variable {Γ ι : Type*} [Group Γ]

/-- The values `‖λ(f)‖` for `f` supported in the ball of radius `R` for the word length `w` of `P`, with `‖f‖₂ = 1`. -/
def growthSet (P : Group.Generators Γ ι) (R : ℝ) : Set ℝ :=
  {t | ∃ f : Γ →₀ ℂ, (∀ g ∈ f.support, (P.wordLength g : ℝ) ≤ R) ∧ ∑ g ∈ f.support, ‖f g‖ ^ 2 = 1 ∧ t = ‖leftReg f‖}

/-- The convolution norm growth function `C_w(R)`. For a finite generating family and `R ≥ 0` the supremum is taken over a nonempty bounded set. For
an infinite family it can be a supremum of an unbounded set, which Lean sets to `0`, so every theorem below assumes that the family is finite. -/
noncomputable def convGrowth (P : Group.Generators Γ ι) (R : ℝ) : ℝ := sSup (growthSet P R)

/-- Zero convolution decay rate: `log C_w(R) / R → 0` as `R → ∞`. It is meant for finite generating families. -/
def ZeroDecay (P : Group.Generators Γ ι) : Prop :=
  Tendsto (fun R : ℝ => Real.log (convGrowth P R) / R) atTop (𝓝 0)
end growth

/-- The discrete group `Γ` acts properly and cocompactly by isometries on the nonempty space `X`. -/
structure IsGeometricAction (Γ X : Type*) [Group Γ] [MetricSpace X] [MulAction Γ X] : Prop where
  nonempty : Nonempty X
  isometric : ∀ (g : Γ) (x y : X), dist (g • x) (g • y) = dist x y
  proper : ∀ K : Set X, IsCompact K → {g : Γ | ((fun x => g • x) '' K ∩ K).Nonempty}.Finite
  cocompact : ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : Γ, ∃ k ∈ K, x = g • k

/-- The conclusion of Peteranderl and Stadler, Proposition 5.7, at level `j = 0`, for the space `X`: there are `K > 0`, `s₀ ≥ 1` and `α ∈ (0, 1]` such
that every nonempty finite `F ⊆ X` has for every `s ≥ s₀` a partition `v : F → ℝ^I` with `v i ≥ 0`, `∑ v i² = 1`, mesh at most `s`, and squared
Lipschitz constant at most `K s^{-α}`. The source proves this for spaces of finite asymptotic rank, and every proper cocompact `CAT(0)` space has
finite asymptotic rank (first paragraph of the proof of Corollary 2 there, with B. Kleiner, The local structure of length spaces with curvature
bounded above, Theorem C). -/
def HasPolynomialPartitions (X : Type*) [MetricSpace X] : Prop :=
  ∃ K s₀ α : ℝ, 0 < K ∧ 1 ≤ s₀ ∧ 0 < α ∧ α ≤ 1 ∧ ∀ F : Finset X, F.Nonempty → ∀ s : ℝ, s₀ ≤ s →
    ∃ (n : ℕ) (v : Fin n → X → ℝ), (∀ i, ∀ x ∈ F, 0 ≤ v i x) ∧ (∀ x ∈ F, ∑ i, v i x ^ 2 = 1) ∧
      (∀ i, ∀ x ∈ F, ∀ y ∈ F, 0 < v i x → 0 < v i y → dist x y ≤ s) ∧
      ∀ x ∈ F, ∀ y ∈ F, ∑ i, (v i x - v i y) ^ 2 ≤ K * s ^ (-α) * dist x y ^ 2
end

section
open Filter Topology

/-- A discrete group is amenable if it has almost invariant finite sets (Følner's condition). -/
def IsAmenableGroup (N : Type*) [Group N] : Prop := ∀ (S : Finset N) (ε : ℝ), 0 < ε → ∃ F : Finset N, F.Nonempty ∧
    ∀ s ∈ S, (({x | x ∈ F ∧ s * x ∉ F} : Set N).ncard : ℝ) ≤ ε * F.card

/-- **Ma, Tiwari and Yu, Lemma 6.4.** Let `π : E → Q` be a surjective homomorphism of finitely generated groups with amenable kernel `N`. Give `E` the
word length of a finite generating family and `Q` the word length of its image. Suppose that `log C_Q(R) = o(R)` and `log |N ∩ B_E(R)| = o(R)`,
and that `Q` embeds in a discrete group `W` that acts properly and cocompactly by isometries on a proper `CAT(0)` space. Then the reduced assembly
map of `E` is an isomorphism. -/
def DecayCriterion.{u, v, w, x, y} : Prop :=
  ∀ (E : Type u) (Q : Type v) (W : Type w) (X : Type x) (ι : Type y) [Group E] [Countable E] [Group Q] [Group W]
    [MetricSpace X] [ProperSpace X] [MulAction W X] [Finite ι] (P : Group.Generators E ι) (π : E →* Q)
    (hπ : Function.Surjective π) (j : Q →* W), Function.Injective j → IsAmenableGroup π.ker → ZeroDecay (P.map π hπ) →
    Tendsto (fun R : ℝ => Real.log (Nat.card {n : E // n ∈ π.ker ∧ (P.wordLength n : ℝ) ≤ R}) / R) atTop (𝓝 0) →
    IsCAT0 X → IsGeometricAction W X → ReducedBaumConnes E

universe uΓ uX uι uE uκ
variable {Γ : Type uΓ} {ι : Type uι} {X : Type uX} [Group Γ] [Countable Γ] [Finite ι] [MetricSpace X] [ProperSpace X] [MulAction Γ X]
end

section
open Filter Topology Bundle
open scoped Manifold ContDiff Bundle

/-- Some compact set meets every orbit of the isometry group. -/
def IsCocompactSpace (X : Type*) [MetricSpace X] : Prop :=
  ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : X ≃ᵢ X, g x ∈ K
end

section
open Filter Topology

/-- The data of an asymptotic cone of `X`: a non-principal ultrafilter on `ℕ`, base points, and scales that tend to infinity. -/
structure ConeData (X : Type*) where
  ω : Ultrafilter ℕ
  nonprincipal : (ω : Filter ℕ) ≤ atTop
  base : ℕ → X
  scale : ℕ → ℝ
  pos : ∀ n, 0 < scale n
  tendsto : Tendsto scale atTop atTop

section cone
variable {X : Type*} [MetricSpace X]

/-- The asymptotic cone: sequences in `X` at bounded rescaled distance from the base points. Its metric is the limit of the rescaled distances along
the ultrafilter. Sequences at distance zero are not identified. -/
def Cone (D : ConeData X) : Type _ := {y : ℕ → X // ∃ C : ℝ, ∀ n, dist (D.base n) (y n) ≤ C * D.scale n}

/-- The rescaled distance along the sequences. -/
noncomputable def Cone.gap {D : ConeData X} (y z : Cone D) (n : ℕ) : ℝ := dist (y.1 n) (z.1 n) / D.scale n

/-- Used in the definition of `Cone.d`: the rescaled distances converge along the ultrafilter. -/
theorem Cone.exists_tendsto {D : ConeData X} (y z : Cone D) : ∃ a : ℝ, Tendsto (y.gap z) D.ω (𝓝 a) := by sorry
/-- The distance in the cone. -/
noncomputable def Cone.d {D : ConeData X} (y z : Cone D) : ℝ := (y.exists_tendsto z).choose

/-- Used in the definition of the metric of the cone: the three rules of a pseudometric. -/
theorem Cone.d_rules (D : ConeData X) : (∀ y : Cone D, y.d y = 0) ∧ (∀ y z : Cone D, y.d z = z.d y) ∧
    ∀ x y z : Cone D, x.d z ≤ x.d y + y.d z := by sorry
noncomputable instance (D : ConeData X) : PseudoMetricSpace (Cone D) :=
  { dist := Cone.d, dist_self := (Cone.d_rules D).1, dist_comm := (Cone.d_rules D).2.1, dist_triangle := (Cone.d_rules D).2.2 }
end cone

section cross
variable {Z : Type*} [PseudoMetricSpace Z]

/-- `c` is a line parallel to the line `γ`, with the same direction. -/
def IsParallelLine (γ c : ℝ → Z) : Prop := Isometry c ∧ ∃ C : ℝ, ∀ t, dist (c t) (γ t) ≤ C

/-- The distance of two parallel lines, as sets. The parallel set of a line `γ` in a `CAT(0)` space is the product of `ℝ` with the cross-section `Y`,
the points of `Y` are the lines parallel to `γ` up to translation, and this is the metric of `Y`. -/
noncomputable def lineDist (c c' : ℝ → Z) : ℝ := ⨅ s : ℝ, dist (c 0) (c' s)

/-- The cross-section of the parallel set of `γ` is locally compact: every line `c` parallel to `γ` has a closed ball around it in which every
sequence has a convergent subsequence. -/
def HasLocallyCompactCrossSection (γ : ℝ → Z) : Prop :=
  ∀ c, IsParallelLine γ c → ∃ ε : ℝ, 0 < ε ∧ ∀ u : ℕ → ℝ → Z, (∀ k, IsParallelLine γ (u k) ∧ lineDist c (u k) ≤ ε) →
    ∃ c', IsParallelLine γ c' ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => lineDist (u (φ k)) c') atTop (𝓝 0)
end cross

section pieces
variable {X : Type*} [MetricSpace X]

/-- `q` is a nearest point of `P` to `x`. -/
def IsNearest (P : Set X) (x q : X) : Prop := q ∈ P ∧ ∀ p ∈ P, dist x q ≤ dist x p

/-- **(P2)** `P` is `D₁`-strongly contracting: the nearest points of a closed ball that is disjoint from `P` form a set of diameter at most `D₁`. -/
def StronglyContracting (D₁ : ℝ) (P : Set X) : Prop :=
  ∀ (z : X) (r : ℝ), Disjoint (Metric.closedBall z r) P → ∀ x ∈ Metric.closedBall z r, ∀ y ∈ Metric.closedBall z r,
    ∀ q q', IsNearest P x q → IsNearest P y q' → dist q q' ≤ D₁

/-- **(P1*)** For `dist x y = 0.04 Δ` at admissible scales, only finitely many indices `i` have `P i` within `6 R + 9 D₁` of both endpoints `x` and `y`,
and their count is at most `exp (C₃ R / (log R)²)`. -/
def FellowTravelBound {I : Type*} (D₁ : ℝ) (P : I → Set X) : Prop :=
  ∀ β C₁ : ℝ, 1 ≤ β → 1 ≤ C₁ → ∃ C₃ R₀ : ℝ, 0 < C₃ ∧ ∀ R, R₀ ≤ R → ∀ Δ : ℝ, scaleD R * R ≤ Δ → Δ ≤ C₁ * R ^ β → ∀ x y : X, dist x y = 0.04 * Δ →
      {i | Metric.infDist x (P i) ≤ 6 * R + 9 * D₁ ∧ Metric.infDist y (P i) ≤ 6 * R + 9 * D₁}.Finite ∧
      ({i | Metric.infDist x (P i) ≤ 6 * R + 9 * D₁ ∧ Metric.infDist y (P i) ≤ 6 * R + 9 * D₁}.ncard : ℝ) ≤ Real.exp (C₃ * R / Real.log R ^ 2)

/-- **(P3)** In every asymptotic cone every line whose parallel set has a cross-section that is not locally compact lies in the ultralimit of a
sequence of pieces: the points of the line are limits of points that lie in the pieces for almost all `n`. -/
def ConeLocalization {I : Type*} (P : I → Set X) : Prop := ∀ (D : ConeData X) (γ : ℝ → Cone D), Isometry γ → ¬ HasLocallyCompactCrossSection γ →
    ∃ i : ℕ → I, ∀ t, ∃ y : Cone D, (∀ᶠ n in (D.ω : Filter ℕ), y.1 n ∈ P (i n)) ∧ dist (γ t) y = 0

/-- The bad set `B_m(Y; p)` of Proposition 3.1, with `L = m R`: points `x ∈ Y` with `L ≤ d(p, x) < L + R` for which points at distance `L - 0.08 Δ`
from `p` on segments `[p, y]` (`y ∈ Y`, `d(x, y) ≤ 4 R`) are not covered by `exp (R / (log R)²)` balls of radius `R / (log R)²`. In a `CAT(0)` space,
when `0 ≤ L - 0.08 Δ` and `4 R ≤ 0.08 Δ` (e.g. `Δ / 10 ≤ m R` and large admissible `R`), each segment has a unique such point, the radial projection. -/
def badSet (R Δ : ℝ) (Y : Set X) (p : X) (m : ℕ) : Set X :=
  {x | x ∈ Y ∧ m * R ≤ dist p x ∧ dist p x < (m + 1) * R ∧
    ¬ ∃ F : Finset X, (F.card : ℝ) ≤ Real.exp (R / Real.log R ^ 2) ∧ ∀ y ∈ Y, dist x y ≤ 4 * R →
      ∀ q ∈ seg p y, dist p q = m * R - 0.08 * Δ → ∃ z ∈ F, dist q z ≤ R / Real.log R ^ 2}
end pieces
end

section
universe u v

/-- A locally finite piecewise Euclidean polygonal complex of dimension at most two on the metric space `X`. The cells are closed, `edge e` is a
segment between two vertices, and `poly P` is a convex polygon in the plane with interior points, which the chart of the cell `P` maps
isometrically into `X`. Edges need not lie in a 2-cell. -/
structure PolygonalComplex (X : Type u) [MetricSpace X] where
  /-- the vertices -/
  vertex : Set X
  /-- the 1-cells -/
  Edge : Type u
  /-- the two ends of a 1-cell -/
  fst : Edge → X
  snd : Edge → X
  /-- the 2-cells -/
  Cell : Type u
  poly : Cell → Set ℂ
  chart : Cell → ℂ → X
  /-- the 1-cells in the boundary of a 2-cell -/
  bd : Cell → Set Edge
  fst_mem : ∀ e, fst e ∈ vertex
  snd_mem : ∀ e, snd e ∈ vertex
  fst_ne_snd : ∀ e, fst e ≠ snd e
  polygon : ∀ P, (∃ s : Finset ℂ, poly P = convexHull ℝ (s : Set ℂ)) ∧ (interior (poly P)).Nonempty
  isometric : ∀ P, ∀ z ∈ poly P, ∀ w ∈ poly P, dist (chart P z) (chart P w) = dist z w
  boundary : ∀ P, chart P '' frontier (poly P) = ⋃ e ∈ bd P, seg (fst e) (snd e)
  covers : ∀ x : X, x ∈ vertex ∨ (∃ e, x ∈ seg (fst e) (snd e)) ∨ ∃ P, x ∈ chart P '' poly P
  /-- open cells are disjoint -/
  open_edge : ∀ e x, x ∈ seg (fst e) (snd e) → x ≠ fst e → x ≠ snd e →
    x ∉ vertex ∧ ∀ e', x ∈ seg (fst e') (snd e') → e' = e
  open_cell : ∀ P, ∀ x ∈ chart P '' interior (poly P),
    x ∉ vertex ∧ (∀ e, x ∉ seg (fst e) (snd e)) ∧ ∀ P', x ∈ chart P' '' poly P' → P' = P
  /-- a compact set meets only finitely many cells -/
  locally_finite : ∀ K : Set X, IsCompact K → (K ∩ vertex).Finite ∧ {e | (K ∩ seg (fst e) (snd e)).Nonempty}.Finite ∧
    {P | (K ∩ chart P '' poly P).Nonempty}.Finite

namespace PolygonalComplex
variable {X : Type u} [MetricSpace X] (𝒞 : PolygonalComplex X)

/-- The closed 1-cell. -/
def edgeSet (e : 𝒞.Edge) : Set X := seg (𝒞.fst e) (𝒞.snd e)

/-- `φ` is the unfolding of the 2-cell `P` across its boundary 1-cell `e` into the plane of the 2-cell `P'`: it agrees with the gluing on `e`, and it
maps `P` and `P'` to different sides of `e`. -/
def IsUnfolding (P P' : 𝒞.Cell) (e : 𝒞.Edge) (φ : ℂ ≃ᵃⁱ[ℝ] ℂ) : Prop := P ≠ P' ∧ e ∈ 𝒞.bd P ∧ e ∈ 𝒞.bd P' ∧
    (∀ z ∈ 𝒞.poly P, 𝒞.chart P z ∈ 𝒞.edgeSet e → φ z ∈ 𝒞.poly P' ∧ 𝒞.chart P' (φ z) = 𝒞.chart P z) ∧
    Disjoint (φ '' interior (𝒞.poly P)) (interior (𝒞.poly P'))

/-- The flat directions `𝒜_flat(P)` of Definition 5.1: the smallest family of sets of unit vectors in the planes of the 2-cells that contains both
directions of every boundary 1-cell and is invariant under all unfoldings. -/
inductive FlatDir : 𝒞.Cell → ℂ → Prop
  | edge (P : 𝒞.Cell) (e : 𝒞.Edge) (z w : ℂ) : e ∈ 𝒞.bd P → z ∈ 𝒞.poly P → w ∈ 𝒞.poly P → z ≠ w → 𝒞.chart P z ∈ 𝒞.edgeSet e →
      𝒞.chart P w ∈ 𝒞.edgeSet e → FlatDir P ((‖w - z‖⁻¹ : ℝ) • (w - z))
  | unfold (P P' : 𝒞.Cell) (e : 𝒞.Edge) (φ : ℂ ≃ᵃⁱ[ℝ] ℂ) (u : ℂ) : 𝒞.IsUnfolding P P' e φ → FlatDir P u →
      FlatDir P' (φ.linearIsometryEquiv u)

/-- **Finite flat-edge holonomy** (Definition 5.1): every 2-cell has only finitely many flat directions. -/
def HasFiniteHolonomy : Prop := ∀ P, {u | 𝒞.FlatDir P u}.Finite

/-- The group preserves vertices, closed 1-cells and closed 2-cells, and acts by affine isometries of the plane on 2-cell charts; global isometry
of the action on `X` is supplied separately by `IsGeometricAction`. -/
structure IsCellular (Γ : Type v) [Group Γ] [MulAction Γ X] : Prop where
  vertex : ∀ (g : Γ), ∀ x ∈ 𝒞.vertex, g • x ∈ 𝒞.vertex
  edge : ∀ (g : Γ) (e : 𝒞.Edge), ∃ e', (fun x => g • x) '' 𝒞.edgeSet e = 𝒞.edgeSet e'
  cell : ∀ (g : Γ) (P : 𝒞.Cell), ∃ (P' : 𝒞.Cell) (ψ : ℂ ≃ᵃⁱ[ℝ] ℂ), ψ '' 𝒞.poly P = 𝒞.poly P' ∧
    ∀ z ∈ 𝒞.poly P, g • 𝒞.chart P z = 𝒞.chart P' (ψ z)
end PolygonalComplex
end

/-! ## The theorems of the paper -/

section
open Filter Topology

variable {Γ ι X : Type*} [Group Γ] [Finite ι] [MetricSpace X] [ProperSpace X] [MulAction Γ X]

/-- **Theorem 2.5, first conclusion.** For a proper cocompact isometric action of `Γ` on a nonempty proper `CAT(0)` space `X` in `C_ODH` and the word
length of any finite generating family, `log C_w(R) / R → 0`, given `HasPolynomialPartitions X` (Peteranderl–Stadler, Prop. 5.7). -/
theorem thm_2_5_decay (P : Group.Generators Γ ι) (hX : IsCAT0 X) (hact : IsGeometricAction Γ X)
    (hODH : MemODH X) (hPS : HasPolynomialPartitions X) : ZeroDecay P := by sorry
/-- **Corollary 2.6, zero decay for subgroups.** Every finitely generated subgroup `H` of `Γ` has zero decay rate. -/
theorem cor_2_6_subgroup_decay (P : Group.Generators Γ ι) (hX : IsCAT0 X) (hact : IsGeometricAction Γ X)
    (hODH : MemODH X) (hPS : HasPolynomialPartitions X) (H : Subgroup Γ) {κ : Type*} [Finite κ]
    (Q : Group.Generators H κ) : ZeroDecay Q := by sorry
/-- **Corollary 2.6, zero decay for extensions.** A finitely generated group `E` surjecting onto `H ≤ Γ` with `log |ker π ∩ B_E(R)| = o(R)` has zero decay. -/
theorem cor_2_6_extension_decay (P : Group.Generators Γ ι) (hX : IsCAT0 X) (hact : IsGeometricAction Γ X)
    (hODH : MemODH X) (hPS : HasPolynomialPartitions X) (H : Subgroup Γ) {E κ : Type*} [Group E] [Finite κ]
    (PE : Group.Generators E κ) (π : E →* H) (_hπ : Function.Surjective π)
    (hN : Tendsto (fun R : ℝ => Real.log (Nat.card {n : E // n ∈ π.ker ∧ (PE.wordLength n : ℝ) ≤ R}) / R) atTop (𝓝 0)) : ZeroDecay PE := by sorry
end

section
open Filter Topology
universe uΓ uX uι uE uκ
variable {Γ : Type uΓ} {ι : Type uι} {X : Type uX} [Group Γ] [Countable Γ] [Finite ι] [MetricSpace X] [ProperSpace X] [MulAction Γ X]

/-- **Theorem 2.5, second conclusion.** Under the same hypotheses, `Γ` satisfies the reduced Baum-Connes conjecture with trivial complex coefficients,
given `HasPolynomialPartitions X` and `DecayCriterion` (Ma–Tiwari–Yu, Lemma 6.4; Theorems 1.6 and 5.1 cover this trivial-kernel case). -/
theorem thm_2_5_baumConnes (P : Group.Generators Γ ι) (hX : IsCAT0 X) (hact : IsGeometricAction Γ X) (hODH : MemODH X)
    (hPS : HasPolynomialPartitions X) (hMTY : DecayCriterion.{uΓ, uΓ, uΓ, uX, uι}) : ReducedBaumConnes Γ := by sorry
omit [Countable Γ] in
/-- **Corollary 2.6, Baum-Connes for extensions.** If `ker π` is also amenable, `E` satisfies the reduced Baum-Connes conjecture. -/
theorem cor_2_6_extension_baumConnes (P : Group.Generators Γ ι) (hX : IsCAT0 X) (hact : IsGeometricAction Γ X)
    (hODH : MemODH X) (hPS : HasPolynomialPartitions X) (hMTY : DecayCriterion.{uE, uΓ, uΓ, uX, uκ}) (H : Subgroup Γ) {E : Type uE} {κ : Type uκ} [Group E]
    [Countable E] [Finite κ] (PE : Group.Generators E κ) (π : E →* H) (hπ : Function.Surjective π) (hamen : IsAmenableGroup π.ker)
    (hN : Tendsto (fun R : ℝ => Real.log (Nat.card {n : E // n ∈ π.ker ∧ (PE.wordLength n : ℝ) ≤ R}) / R) atTop (𝓝 0)) : ReducedBaumConnes E := by sorry
/-- **Corollary 2.6, Baum-Connes for subgroups.** Every finitely generated subgroup of `Γ` satisfies the reduced Baum-Connes conjecture. -/
theorem cor_2_6_subgroup_baumConnes (P : Group.Generators Γ ι) (hX : IsCAT0 X) (hact : IsGeometricAction Γ X)
    (hODH : MemODH X) (hPS : HasPolynomialPartitions X) (hMTY : DecayCriterion.{uΓ, uΓ, uΓ, uX, uκ}) (H : Subgroup Γ) {κ : Type uκ} [Finite κ]
    (Q : Group.Generators H κ) : ReducedBaumConnes H := by sorry
end

section
open Filter Topology
open scoped Matrix.Norms.L2Operator
variable {X : Type*} [MetricSpace X] [ProperSpace X]

/-- **Theorem 3.3 (1), bad sets.** On a proper cocompact `CAT(0)` space whose cone parallel sets have locally compact cross-sections, for every
`β, C₁ ≥ 1` and all sufficiently large `R`, `badSet R Δ Y p m = ∅` whenever `scaleD R * R ≤ Δ ≤ C₁ * R ^ β`, `Y` is finite and `Δ / 10 ≤ m * R`. -/
theorem thm_3_3_1_badSet (hX : IsCAT0 X) (hc : IsCocompactSpace X)
    (hcone : ∀ (D : ConeData X) (γ : ℝ → Cone D), Isometry γ → HasLocallyCompactCrossSection γ) (β C₁ : ℝ) (hβ : 1 ≤ β)
    (hC₁ : 1 ≤ C₁) : ∃ R₀ : ℝ, ∀ R, R₀ ≤ R → ∀ Δ : ℝ, scaleD R * R ≤ Δ → Δ ≤ C₁ * R ^ β →
      ∀ Y : Set X, Y.Finite → ∀ (p : X) (m : ℕ), Δ / 10 ≤ m * R → badSet R Δ Y p m = ∅ := by sorry

/-- **Theorem 3.3 (1).** Under the same hypotheses `X` belongs to `C_MH`. -/
theorem thm_3_3_1_mh (hX : IsCAT0 X) (hc : IsCocompactSpace X)
    (hcone : ∀ (D : ConeData X) (γ : ℝ → Cone D), Isometry γ → HasLocallyCompactCrossSection γ) : MemMH X := by sorry

/-- **Theorem 3.3 (2).** Let `X` be a proper cocompact `CAT(0)` space with a family of nonempty closed subsets `P i` that satisfies (P1*), (P2) and
(P3). If the `P i`, with the restricted metric, belong uniformly to `C_ODH`, then `X` belongs to `C_ODH`. -/
theorem thm_3_3_2 (hX : IsCAT0 X) (hc : IsCocompactSpace X) {I : Type*} (P : I → Set X) (hne : ∀ i, (P i).Nonempty)
    (hclosed : ∀ i, IsClosed (P i)) {D₁ : ℝ} (hD₁ : 0 < D₁) (h1 : FellowTravelBound D₁ P)
    (h2 : ∀ i, StronglyContracting D₁ (P i)) (h3 : ConeLocalization P) (hP : UniformODH fun i => P i) : MemODH X := by sorry
end

/-- **Theorem 4.1, two factors.** If `X₁` and `X₂` belong to `C_ODH`, so does their product with the `ℓ²` product metric. -/
theorem thm_4_1 {X₁ X₂ : Type*} [PseudoMetricSpace X₁] [PseudoMetricSpace X₂]
    (h₁ : MemODH X₁) (h₂ : MemODH X₂) : MemODH (WithLp 2 (X₁ × X₂)) := by sorry

section
variable {Γ ι V : Type*} [Group Γ]

/-- **Theorem 4.2, first conclusion.** Let the finitely generated group `Γ`, with the word metric of a finite generating family `P`, act on a tree `T`
by automorphisms. Suppose that every orbit of vertices contains a vertex whose stabilizer, with the restricted word metric of `Γ`, belongs to
`C_ODH`. Then `Γ` belongs to `C_ODH`. For the Bass-Serre tree of a finite graph of groups this is the printed statement. -/
theorem thm_4_2_odh [Finite ι] (P : Group.Generators Γ ι) {T : SimpleGraph V} (hT : T.IsTree)
    [MulAction Γ V] (hadj : ∀ (g : Γ) (u v : V), T.Adj u v → T.Adj (g • u) (g • v))
    (hstab : ∀ v : V, ∃ g : Γ, MemODH (SubgroupSpace P (MulAction.stabilizer Γ (g • v)))) :
    MemODH (WordSpace P) := by sorry
end

/-- **Theorem 4.5, first conclusion.** Let `W` be a Coxeter group with finitely many generators that acts properly and cocompactly by isometries on a
proper `CAT(0)` space `X`. Then `X` belongs to `C_ODH`. The Davis complex of `W` is such a space: it is proper with a proper cocompact action by
isometries (Davis), and it is `CAT(0)` (Moussong). It is not defined in this project. -/
theorem thm_4_5_odh {B W X : Type*} [Finite B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    [MetricSpace X] [ProperSpace X] [MulAction W X] (hX : IsCAT0 X) (hact : IsGeometricAction W X) : MemODH X := by sorry

section
universe u v w

/-- **Theorem 5.7, first conclusion.** A proper, locally finite piecewise Euclidean `CAT(0)` complex of dimension at most two with a geometric cellular
group action and finite flat-edge holonomy belongs to `C_MH`. -/
theorem thm_5_7_mh {X : Type u} {Γ : Type v} [MetricSpace X] [ProperSpace X] [Group Γ] [MulAction Γ X] (hX : IsCAT0 X)
    (hact : IsGeometricAction Γ X) (𝒞 : PolygonalComplex X) (hcell : 𝒞.IsCellular Γ) (hfin : 𝒞.HasFiniteHolonomy) : MemMH X := by sorry

/-- **Theorem 5.7.** The group has zero decay rate. -/
theorem thm_5_7_decay {X : Type u} {Γ : Type v} {ι : Type w} [MetricSpace X] [ProperSpace X] [Group Γ] [Finite ι]
    [MulAction Γ X] (P : Group.Generators Γ ι) (hX : IsCAT0 X) (hact : IsGeometricAction Γ X) (𝒞 : PolygonalComplex X)
    (hcell : 𝒞.IsCellular Γ) (hfin : 𝒞.HasFiniteHolonomy) (hPS : HasPolynomialPartitions X) : ZeroDecay P := by sorry

/-- **Theorem 5.7, reduced Baum-Connes conjecture.** -/
theorem thm_5_7_baumConnes {X : Type u} {Γ : Type v} {ι : Type w} [MetricSpace X] [ProperSpace X] [Group Γ] [Countable Γ]
    [Finite ι] [MulAction Γ X] (P : Group.Generators Γ ι) (hX : IsCAT0 X) (hact : IsGeometricAction Γ X)
    (𝒞 : PolygonalComplex X) (hcell : 𝒞.IsCellular Γ) (hfin : 𝒞.HasFiniteHolonomy) (hPS : HasPolynomialPartitions X)
    (hMTY : DecayCriterion.{v, v, v, u, w}) : ReducedBaumConnes Γ := by sorry
end
end BaumConnesCAT0
