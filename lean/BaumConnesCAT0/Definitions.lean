-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# All definitions behind the theorems of `RegistryChallenge.lean`

First the reduced Baum-Connes conjecture, then the notions of the paper. Everything stands in one file, in the same order as in
`RegistryChallenge.lean`. The other files of the library import it.
-/

@[expose] public section

section

/-!
# The groups `K₀` and `K₁` of a C*-algebra, with or without unit

The definitions are the usual ones by projections and unitaries in matrices, see for example M. Rørdam,
F. Larsen and N. Laustsen, *An introduction to K-theory for C*-algebras*, Chapters 2 to 4 and 8.

* For a C*-algebra `R` with unit, `V R` is the monoid of Murray-von Neumann classes of projections in
  `Mₙ(R)`, `n = 0, 1, 2, ...`, with the block sum as addition, and `K00 R` is its Grothendieck group.
* For any C*-algebra `A`, with unitization `A⁺ = Unitization ℂ A`, the group `K₀ A` is the kernel of
  `K00 A⁺ → K00 ℂ`.
* For a C*-algebra `R` with unit, `KU R` is the direct limit over `n` of the groups of path components
  `Uₙ(R) / Uₙ(R)₀` of the unitary groups, along `u ↦ diag(u, 1)`.
* For any C*-algebra `A`, `K₁ A = KU A⁺`.

Matrices carry the product topology. For matrices over a C*-algebra this is the norm topology.
-/

open Matrix

namespace BaumConnesCAT0.KTheory

/-! ## Maps of direct limits -/

section Limit

variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] {G H : ι → Type*}
variable [∀ i, Group (G i)] [∀ i, Group (H i)]

omit [Nonempty ι] in
/-- The map of the direct limits given by commuting homomorphisms respects products. -/
@[to_additive addLimMap_add /-- The map of the direct limits given by commuting homomorphisms respects
sums. -/]
theorem limMap_mul (f : ∀ i j, i ≤ j → G i →* G j) (g : ∀ i j, i ≤ j → H i →* H j)
    [DirectedSystem G (f · · ·)] [DirectedSystem H (g · · ·)] (φ : ∀ i, G i →* H i)
    (hφ : ∀ i j h x, g i j h (φ i x) = φ j (f i j h x)) (x y : DirectLimit G f) :
    DirectLimit.map f g (fun i => φ i) hφ (x * y)
      = DirectLimit.map f g (fun i => φ i) hφ x * DirectLimit.map f g (fun i => φ i) hφ y := by
  induction x, y using DirectLimit.induction₂ with | _ i x y
  rw [DirectLimit.mul_def, DirectLimit.map_def, DirectLimit.map_def, DirectLimit.map_def,
    DirectLimit.mul_def, map_mul]

/-- Homomorphisms `φ i : G i → H i` that commute with the maps of two directed systems of groups give a
homomorphism of the direct limits. -/
@[to_additive addLimMap /-- Homomorphisms `φ i : G i → H i` that commute with the maps of two directed systems of
additive groups give a homomorphism of the direct limits. -/]
noncomputable def limMap (f : ∀ i j, i ≤ j → G i →* G j) (g : ∀ i j, i ≤ j → H i →* H j)
    [DirectedSystem G (f · · ·)] [DirectedSystem H (g · · ·)] (φ : ∀ i, G i →* H i)
    (hφ : ∀ i j h x, g i j h (φ i x) = φ j (f i j h x)) : DirectLimit G f →* DirectLimit H g :=
  MonoidHom.mk' (DirectLimit.map f g (fun i => φ i) hφ) (limMap_mul f g φ hφ)

end Limit

/-! ## Murray-von Neumann equivalence -/

section Equivalence

variable {R : Type*} [CStarAlgebra R]
variable {ι κ μ ν : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

/-- Murray-von Neumann equivalence of projections in matrices of possibly different sizes:
`p = v* v` and `q = v v*` for a rectangular matrix `v`. -/
def MvN (p : Matrix ι ι R) (q : Matrix κ κ R) : Prop :=
  ∃ v : Matrix κ ι R, vᴴ * v = p ∧ v * vᴴ = q

/-- Used in the definition of `V`: a projection is Murray-von Neumann equivalent to itself. -/
theorem MvN.refl {p : Matrix ι ι R} (hp : IsStarProjection p) : MvN p p := by
  have h1 : pᴴ = p := hp.isSelfAdjoint
  have h2 : p * p = p := hp.isIdempotentElem
  exact ⟨p, by rw [h1, h2], by rw [h1, h2]⟩

/-- Used in the definition of `V`: Murray-von Neumann equivalence is symmetric. -/
theorem MvN.symm {p : Matrix ι ι R} {q : Matrix κ κ R} (h : MvN p q) : MvN q p := by
  obtain ⟨v, h1, h2⟩ := h
  exact ⟨vᴴ, by rw [conjTranspose_conjTranspose, h2], by rw [conjTranspose_conjTranspose, h1]⟩

/-- Used in the definition of `V`: Murray-von Neumann equivalence of projections is transitive. -/
theorem MvN.trans {p : Matrix ι ι R} {q : Matrix κ κ R} {r : Matrix μ μ R}
    (hp : IsStarProjection p) (hr : IsStarProjection r) (h : MvN p q) (h' : MvN q r) : MvN p r := by
  obtain ⟨v, h1, h2⟩ := h
  obtain ⟨w, h3, h4⟩ := h'
  have hp2 : p * p = p := hp.isIdempotentElem
  have hr2 : r * r = r := hr.isIdempotentElem
  refine ⟨w * v, ?_, ?_⟩
  · calc (w * v)ᴴ * (w * v) = vᴴ * (wᴴ * w) * v := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = (vᴴ * v) * (vᴴ * v) := by rw [h3, ← h2]; simp only [Matrix.mul_assoc]
      _ = p := by rw [h1, hp2]
  · calc (w * v) * (w * v)ᴴ = w * (v * vᴴ) * wᴴ := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = (w * wᴴ) * (w * wᴴ) := by rw [h2, ← h3]; simp only [Matrix.mul_assoc]
      _ = r := by rw [h4, hr2]

/-- Used in the definition of `Proj.add`: `diag(p, q)` is a projection. -/
theorem isStarProjection_blocks {p : Matrix ι ι R} {q : Matrix κ κ R} (hp : IsStarProjection p)
    (hq : IsStarProjection q) : IsStarProjection (fromBlocks p 0 0 q) := by
  have h1 : pᴴ = p := hp.isSelfAdjoint
  have h2 : p * p = p := hp.isIdempotentElem
  have h3 : qᴴ = q := hq.isSelfAdjoint
  have h4 : q * q = q := hq.isIdempotentElem
  constructor
  · change fromBlocks p 0 0 q * fromBlocks p 0 0 q = _
    rw [fromBlocks_multiply]; simp [h2, h4]
  · change (fromBlocks p 0 0 q)ᴴ = _
    rw [fromBlocks_conjTranspose]; simp [h1, h3]

/-- Used in the definition of `Proj.add`: renumbering the indices of a projection gives a projection. -/
theorem isStarProjection_submatrix {p : Matrix ι ι R} (hp : IsStarProjection p) (e : κ ≃ ι) :
    IsStarProjection (p.submatrix e e) := by
  have h1 : pᴴ = p := hp.isSelfAdjoint
  have h2 : p * p = p := hp.isIdempotentElem
  constructor
  · change p.submatrix e e * p.submatrix e e = _
    rw [submatrix_mul_equiv, h2]
  · change (p.submatrix e e)ᴴ = _
    rw [conjTranspose_submatrix, h1]

theorem MvN.submatrix {p : Matrix ι ι R} (hp : IsStarProjection p) (e : κ ≃ ι) :
    MvN p (p.submatrix e e) := by
  have h1 : pᴴ = p := hp.isSelfAdjoint
  have h2 : p * p = p := hp.isIdempotentElem
  refine ⟨p.submatrix e id, ?_, ?_⟩
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, h1, h2, submatrix_id_id]
  · rw [conjTranspose_submatrix, h1]
    have := submatrix_mul_equiv p p e (Equiv.refl ι) e
    rw [h2] at this
    exact this

theorem MvN.blocks {p : Matrix ι ι R} {q : Matrix κ κ R} {p' : Matrix μ μ R} {q' : Matrix ν ν R}
    (h : MvN p p') (h' : MvN q q') : MvN (fromBlocks p 0 0 q) (fromBlocks p' 0 0 q') := by
  obtain ⟨v, h1, h2⟩ := h
  obtain ⟨w, h3, h4⟩ := h'
  refine ⟨fromBlocks v 0 0 w, ?_, ?_⟩
  · rw [fromBlocks_conjTranspose, fromBlocks_multiply]; simp [h1, h3]
  · rw [fromBlocks_conjTranspose, fromBlocks_multiply]; simp [h2, h4]

/-- Used in the definition of `Proj.map`: a homomorphism maps projections to projections. -/
theorem isStarProjection_map {S : Type*} [CStarAlgebra S] (f : R →⋆ₐ[ℂ] S) {p : Matrix ι ι R}
    (hp : IsStarProjection p) : IsStarProjection (p.map f) := by
  have h1 : pᴴ = p := hp.isSelfAdjoint
  have h2 : p * p = p := hp.isIdempotentElem
  constructor
  · change p.map f * p.map f = _
    rw [← Matrix.map_mul, h2]
  · change (p.map f)ᴴ = _
    rw [← conjTranspose_map (f := f) (fun x => map_star f x), h1]

/-- Used in the definition of `V.mapFun`: a homomorphism respects Murray-von Neumann equivalence. -/
theorem MvN.map {S : Type*} [CStarAlgebra S] (f : R →⋆ₐ[ℂ] S) {p : Matrix ι ι R} {q : Matrix κ κ R}
    (h : MvN p q) : MvN (p.map f) (q.map f) := by
  obtain ⟨v, h1, h2⟩ := h
  refine ⟨v.map f, ?_, ?_⟩
  · rw [← conjTranspose_map (f := f) (fun x => map_star f x), ← Matrix.map_mul, h1]
  · rw [← conjTranspose_map (f := f) (fun x => map_star f x), ← Matrix.map_mul, h2]

omit [Fintype ι] [Fintype κ] [Fintype μ] in
theorem map_blocks_submatrix {S : Type*} [CStarAlgebra S] (f : R →⋆ₐ[ℂ] S) (p : Matrix ι ι R)
    (q : Matrix κ κ R) (e : μ → ι ⊕ κ) :
    ((fromBlocks p 0 0 q).submatrix e e).map f = (fromBlocks (p.map f) 0 0 (q.map f)).submatrix e e := by
  ext i j
  simp only [map_apply, submatrix_apply]
  rcases e i with a | a <;> rcases e j with b | b <;> simp

end Equivalence

/-! ## The monoid of classes of projections -/

/-- A projection in `Mₙ(R)`, for some `n`. -/
structure Proj (R : Type*) [CStarAlgebra R] where
  /-- the size `n` -/
  size : ℕ
  /-- the matrix -/
  mat : Matrix (Fin size) (Fin size) R
  isProj : IsStarProjection mat

variable {R S T : Type*} [CStarAlgebra R] [CStarAlgebra S] [CStarAlgebra T]

/-- Used in the definition of `V`: Murray-von Neumann equivalence is an equivalence relation on projections. -/
theorem Proj.equivalence (R : Type*) [CStarAlgebra R] : Equivalence fun p q : Proj R => MvN p.mat q.mat :=
  ⟨fun p => .refl p.isProj, .symm, fun {p _ r} => .trans p.isProj r.isProj⟩

/-- Murray-von Neumann equivalence is an equivalence relation on projections. -/
instance Proj.setoid (R : Type*) [CStarAlgebra R] : Setoid (Proj R) where
  r p q := MvN p.mat q.mat
  iseqv := Proj.equivalence R

/-- Used in the definition of `Proj.add`: `diag(p, q)` with renumbered indices is a projection. -/
theorem Proj.isStarProjection_add (p q : Proj R) : IsStarProjection
    ((fromBlocks p.mat 0 0 q.mat).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) :=
  isStarProjection_submatrix (isStarProjection_blocks p.isProj q.isProj) _

/-- The block sum `diag(p, q)`. -/
def Proj.add (p q : Proj R) : Proj R :=
  ⟨p.size + q.size, (fromBlocks p.mat 0 0 q.mat).submatrix finSumFinEquiv.symm finSumFinEquiv.symm, p.isStarProjection_add q⟩

/-- The projection in `M₀(R)`. -/
def Proj.zero (R : Type*) [CStarAlgebra R] : Proj R := ⟨0, 0, .zero _⟩

/-- Used in the definitions of `Proj.map` and `V.mapFun`: a homomorphism maps projections to projections and
equivalent ones to equivalent ones. -/
theorem Proj.map_rules (f : R →⋆ₐ[ℂ] S) : (∀ p : Proj R, IsStarProjection (p.mat.map f)) ∧
    ∀ p q : Proj R, MvN p.mat q.mat → MvN (p.mat.map f) (q.mat.map f) :=
  ⟨fun p => isStarProjection_map f p.isProj, fun _ _ h => MvN.map f h⟩

/-- The image of a projection under a homomorphism. -/
def Proj.map (f : R →⋆ₐ[ℂ] S) (p : Proj R) : Proj S := ⟨p.size, p.mat.map f, (Proj.map_rules f).1 p⟩

/-- The Murray-von Neumann classes of projections in matrices over `R`. -/
def V (R : Type*) [CStarAlgebra R] : Type _ := Quotient (Proj.setoid R)

theorem Proj.add_equiv (p q : Proj R) : MvN (fromBlocks p.mat 0 0 q.mat) (p.add q).mat :=
  .submatrix (isStarProjection_blocks p.isProj q.isProj) _

/-- Used in the definition of the addition on `V`: the class of `diag(p, q)` depends on the classes only. -/
theorem Proj.add_congr {p p' q q' : Proj R} (h : p ≈ p') (h' : q ≈ q') : p.add q ≈ p'.add q' := by
  have hb := isStarProjection_blocks p.isProj q.isProj
  have h1 : MvN (fromBlocks p.mat 0 0 q.mat) (p'.add q').mat :=
    .trans hb (p'.add q').isProj (.blocks h h') (p'.add_equiv q')
  exact .trans (p.add q).isProj (p'.add q').isProj (p.add_equiv q).symm h1

instance : Add (V R) := ⟨Quotient.map₂ Proj.add fun _ _ h _ _ h' => Proj.add_congr h h'⟩
instance : Zero (V R) := ⟨Quotient.mk _ (Proj.zero R)⟩

/-- To compare a block sum with another projection it is enough to do so before reindexing. -/
theorem Proj.add_equiv_of {p q r : Proj R} (h : MvN (fromBlocks p.mat 0 0 q.mat) r.mat) :
    p.add q ≈ r :=
  .trans (p.add q).isProj r.isProj (p.add_equiv q).symm h

theorem Proj.add_comm_equiv (p q : Proj R) : p.add q ≈ q.add p := by
  refine Proj.add_equiv_of ?_
  have hb := isStarProjection_blocks p.isProj q.isProj
  have h : fromBlocks q.mat 0 0 p.mat
      = (fromBlocks p.mat 0 0 q.mat).submatrix (Equiv.sumComm _ _) (Equiv.sumComm _ _) := by
    ext (i | i) (j | j) <;> rfl
  refine .trans hb (q.add p).isProj ?_ (q.add_equiv p)
  rw [h]
  exact .submatrix hb _

theorem Proj.zero_add_equiv (p : Proj R) : (Proj.zero R).add p ≈ p := by
  refine Proj.add_equiv_of ?_
  have hb := isStarProjection_blocks (Proj.zero R).isProj p.isProj
  have h : p.mat = (fromBlocks (Proj.zero R).mat 0 0 p.mat).submatrix
      (Equiv.emptySum (Fin 0) (Fin p.size)).symm (Equiv.emptySum (Fin 0) (Fin p.size)).symm := by
    ext i j; rfl
  have h2 := MvN.submatrix hb (Equiv.emptySum (Fin 0) (Fin p.size)).symm
  exact h ▸ h2

theorem Proj.add_assoc_equiv (p q r : Proj R) : (p.add q).add r ≈ p.add (q.add r) := by
  refine Proj.add_equiv_of ?_
  have hpq := isStarProjection_blocks p.isProj q.isProj
  have hqr := isStarProjection_blocks q.isProj r.isProj
  have h1 := isStarProjection_blocks (p.add q).isProj r.isProj
  have h2 := isStarProjection_blocks hpq r.isProj
  have h3 := isStarProjection_blocks p.isProj hqr
  have h4 := isStarProjection_blocks p.isProj (q.add r).isProj
  have h5 := (p.add (q.add r)).isProj
  have a1 : MvN (fromBlocks (p.add q).mat 0 0 r.mat)
      (fromBlocks (fromBlocks p.mat 0 0 q.mat) 0 0 r.mat) :=
    .blocks (p.add_equiv q).symm (.refl r.isProj)
  have a2 : MvN (fromBlocks p.mat 0 0 (fromBlocks q.mat 0 0 r.mat))
      (fromBlocks (fromBlocks p.mat 0 0 q.mat) 0 0 r.mat) := by
    have h : fromBlocks (fromBlocks p.mat 0 0 q.mat) 0 0 r.mat
        = (fromBlocks p.mat 0 0 (fromBlocks q.mat 0 0 r.mat)).submatrix
          (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _) := by
      ext ((i | i) | i) ((j | j) | j) <;> rfl
    rw [h]
    exact .submatrix h3 _
  have a3 : MvN (fromBlocks p.mat 0 0 (fromBlocks q.mat 0 0 r.mat)) (p.add (q.add r)).mat :=
    .trans h3 h5 (.blocks (.refl p.isProj) (q.add_equiv r)) (p.add_equiv (q.add r))
  exact .trans h1 h5 (.trans h1 h3 a1 a2.symm) a3

/-- Used in the definition of the monoid `V`: the addition is associative. -/
protected theorem V.add_assoc (x y z : V R) : x + y + z = x + (y + z) := by
  induction x using Quotient.ind
  induction y using Quotient.ind
  induction z using Quotient.ind
  exact Quotient.sound (Proj.add_assoc_equiv _ _ _)

/-- Used in the definition of the monoid `V`: the addition is commutative. -/
protected theorem V.add_comm (x y : V R) : x + y = y + x := by
  induction x using Quotient.ind
  induction y using Quotient.ind
  exact Quotient.sound (Proj.add_comm_equiv _ _)

/-- Used in the definition of the monoid `V`: the class of the empty matrix is zero. -/
protected theorem V.zero_add (x : V R) : 0 + x = x := by
  induction x using Quotient.ind
  exact Quotient.sound (Proj.zero_add_equiv _)

/-- Used in the definition of the monoid `V`: the class of the empty matrix is zero. -/
protected theorem V.add_zero (x : V R) : x + 0 = x := (V.add_comm x 0).trans (V.zero_add x)

/-- Used in the definition of the monoid `V`: the addition is associative and commutative, with neutral element `0`. -/
theorem V.add_rules : (∀ x y z : V R, x + y + z = x + (y + z)) ∧ (∀ x y : V R, x + y = y + x) ∧
    (∀ x : V R, 0 + x = x) ∧ ∀ x : V R, x + 0 = x := ⟨V.add_assoc, V.add_comm, V.zero_add, V.add_zero⟩

/-- Block sums make the classes of projections a commutative monoid. -/
instance : AddCommMonoid (V R) :=
  { add_assoc := V.add_rules.1, add_comm := V.add_rules.2.1, zero_add := V.add_rules.2.2.1, add_zero := V.add_rules.2.2.2, nsmul := nsmulRec }

/-- The map on classes of projections induced by a homomorphism, `[p] ↦ [f(p)]`. -/
def V.mapFun (f : R →⋆ₐ[ℂ] S) : V R → V S := Quotient.map (Proj.map f) (Proj.map_rules f).2

/-- Used in the definition of `V.map`: the map respects zero. -/
theorem V.mapFun_zero (f : R →⋆ₐ[ℂ] S) : V.mapFun f 0 = 0 := by
  refine Quotient.sound ?_
  have h : ((Proj.zero R).map f).mat = (Proj.zero S).mat := by ext i; exact i.elim0
  change MvN ((Proj.zero R).map f).mat (Proj.zero S).mat
  rw [h]
  exact .refl (Proj.zero S).isProj

/-- Used in the definition of `V.map`: the map respects sums. -/
theorem V.mapFun_add (f : R →⋆ₐ[ℂ] S) (x y : V R) : V.mapFun f (x + y) = V.mapFun f x + V.mapFun f y := by
  induction x using Quotient.ind with | _ p
  induction y using Quotient.ind with | _ q
  refine Quotient.sound ?_
  have h : ((p.add q).map f).mat = ((p.map f).add (q.map f)).mat :=
    map_blocks_submatrix f p.mat q.mat finSumFinEquiv.symm
  change MvN ((p.add q).map f).mat ((p.map f).add (q.map f)).mat
  rw [h]
  exact .refl ((p.map f).add (q.map f)).isProj

/-- Used in the definition of `V.map`: the map respects zero and sums. -/
theorem V.mapFun_rules (f : R →⋆ₐ[ℂ] S) : V.mapFun f 0 = 0 ∧
    ∀ x y : V R, V.mapFun f (x + y) = V.mapFun f x + V.mapFun f y := ⟨V.mapFun_zero f, V.mapFun_add f⟩

/-- The map on classes of projections induced by a homomorphism, as a homomorphism of monoids. -/
def V.map (f : R →⋆ₐ[ℂ] S) : V R →+ V S :=
  { toFun := V.mapFun f, map_zero' := (V.mapFun_rules f).1, map_add' := (V.mapFun_rules f).2 }

theorem V.map_id : V.map (StarAlgHom.id ℂ R) = AddMonoidHom.id (V R) := by
  ext x
  induction x using Quotient.ind
  rfl

theorem V.map_comp (g : S →⋆ₐ[ℂ] T) (f : R →⋆ₐ[ℂ] S) :
    V.map (g.comp f) = (V.map g).comp (V.map f) := by
  ext x
  induction x using Quotient.ind
  rfl

/-! ## `K₀` -/

/-- The Grothendieck group of the monoid of classes of projections. For a C*-algebra with unit this is
`K₀`. -/
abbrev K00 (R : Type*) [CStarAlgebra R] : Type _ := Algebra.GrothendieckAddGroup (V R)

/-- The map on `K00` induced by a homomorphism with `f 1 = 1`. -/
noncomputable def K00.map (f : R →⋆ₐ[ℂ] S) : K00 R →+ K00 S :=
  Algebra.GrothendieckAddGroup.lift (Algebra.GrothendieckAddGroup.of.comp (V.map f))

theorem K00.map_comp_of (f : R →⋆ₐ[ℂ] S) :
    (K00.map f).comp Algebra.GrothendieckAddGroup.of
      = Algebra.GrothendieckAddGroup.of.comp (V.map f) :=
  Algebra.GrothendieckAddGroup.lift.symm_apply_apply _

theorem K00.hom_ext {G : Type*} [AddCommGroup G] {f g : K00 R →+ G}
    (h : f.comp Algebra.GrothendieckAddGroup.of = g.comp Algebra.GrothendieckAddGroup.of) : f = g :=
  Algebra.GrothendieckAddGroup.lift.symm.injective h

theorem K00.map_id : K00.map (StarAlgHom.id ℂ R) = AddMonoidHom.id (K00 R) := by
  refine K00.hom_ext ?_
  rw [K00.map_comp_of, V.map_id]
  rfl

theorem K00.map_comp (g : S →⋆ₐ[ℂ] T) (f : R →⋆ₐ[ℂ] S) :
    K00.map (g.comp f) = (K00.map g).comp (K00.map f) := by
  refine K00.hom_ext ?_
  rw [K00.map_comp_of, V.map_comp, AddMonoidHom.comp_assoc, K00.map_comp_of f,
    ← AddMonoidHom.comp_assoc (V.map f) _ (K00.map g), K00.map_comp_of g, AddMonoidHom.comp_assoc]

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]

/-- The homomorphism `A⁺ → ℂ` with kernel `A`. -/
def scalarPart (A : Type*) [NonUnitalCStarAlgebra A] : Unitization ℂ A →⋆ₐ[ℂ] ℂ :=
  { Unitization.fstHom ℂ A with map_star' := fun _ => rfl }

/-- `K₀` of a C*-algebra `A`, with or without unit: the kernel of `K00 A⁺ → K00 ℂ`. -/
noncomputable def K₀ (A : Type*) [NonUnitalCStarAlgebra A] : AddSubgroup (K00 (Unitization ℂ A)) :=
  (K00.map (scalarPart A)).ker

theorem scalarPart_comp (φ : A →⋆ₙₐ[ℂ] B) :
    (scalarPart B).comp (Unitization.starMap φ) = scalarPart A := by
  ext x
  change (Unitization.starMap φ (x : Unitization ℂ A)).fst = (x : Unitization ℂ A).fst
  rw [Unitization.starMap_inr]
  rfl

/-- Used in the definition of `K₀.map`: the map `K00 A⁺ → K00 B⁺` sends `K₀ A` into `K₀ B`. -/
theorem K₀.map_mem (φ : A →⋆ₙₐ[ℂ] B) (x : K₀ A) :
    ((K00.map (Unitization.starMap φ)).comp (K₀ A).subtype) x ∈ K₀ B := by
  have hx : K00.map (scalarPart A) x = 0 := x.2
  change K00.map (scalarPart B) (K00.map (Unitization.starMap φ) x) = 0
  rw [← AddMonoidHom.comp_apply, ← K00.map_comp, scalarPart_comp, hx]

/-- The map on `K₀` induced by a homomorphism. -/
noncomputable def K₀.map (φ : A →⋆ₙₐ[ℂ] B) : K₀ A →+ K₀ B :=
  ((K00.map (Unitization.starMap φ)).comp (K₀ A).subtype).codRestrict (K₀ B) (K₀.map_mem φ)

theorem K₀.map_id (x : K₀ A) : K₀.map (NonUnitalStarAlgHom.id ℂ A) x = x := by
  refine Subtype.ext ?_
  change K00.map (Unitization.starMap (NonUnitalStarAlgHom.id ℂ A)) x = x
  rw [Unitization.starMap_id, K00.map_id]
  rfl

theorem K₀.map_comp (ψ : B →⋆ₙₐ[ℂ] C) (φ : A →⋆ₙₐ[ℂ] B) (x : K₀ A) :
    K₀.map (ψ.comp φ) x = K₀.map ψ (K₀.map φ x) := by
  refine Subtype.ext ?_
  change K00.map (Unitization.starMap (ψ.comp φ)) x
    = K00.map (Unitization.starMap ψ) (K00.map (Unitization.starMap φ) x)
  rw [Unitization.starMap_comp, K00.map_comp]
  rfl

/-! ## `K₁` -/

/-- Applying a homomorphism to every entry of a square matrix. -/
def matrixMap (f : R →⋆ₐ[ℂ] S) (n : ℕ) :
    Matrix (Fin n) (Fin n) R →⋆* Matrix (Fin n) (Fin n) S where
  toFun M := M.map f
  map_one' := Matrix.map_one f (map_zero f) (map_one f)
  map_mul' _ _ := Matrix.map_mul
  map_star' _ := conjTranspose_map (f := f) fun x => map_star f x

/-- For `n ≤ m`, the splitting of `m` indices into the first `n` and the other `m - n`. -/
def splitIndex {n m : ℕ} (h : n ≤ m) : Fin m ≃ Fin n ⊕ Fin (m - n) :=
  (finCongr (Nat.add_sub_cancel' h).symm).trans finSumFinEquiv.symm

/-- The matrix `diag(M, 1)` in `Mₘ(R)` for `M` in `Mₙ(R)`, `n ≤ m`. -/
def stabFun {n m : ℕ} (h : n ≤ m) (M : Matrix (Fin n) (Fin n) R) : Matrix (Fin m) (Fin m) R :=
  (fromBlocks M 0 0 1).submatrix (splitIndex h) (splitIndex h)

/-- Used in the definition of `stab`: `diag(1, 1) = 1`. -/
theorem stabFun_one {n m : ℕ} (h : n ≤ m) : stabFun h (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [stabFun, fromBlocks_one, submatrix_one_equiv]

/-- Used in the definition of `stab`: `M ↦ diag(M, 1)` respects products. -/
theorem stabFun_mul {n m : ℕ} (h : n ≤ m) (M N : Matrix (Fin n) (Fin n) R) :
    stabFun h (M * N) = stabFun h M * stabFun h N := by
  rw [stabFun, stabFun, stabFun, submatrix_mul_equiv, fromBlocks_multiply]; simp

/-- Used in the definition of `stab`: `M ↦ diag(M, 1)` respects the star. -/
theorem stabFun_star {n m : ℕ} (h : n ≤ m) (M : Matrix (Fin n) (Fin n) R) :
    stabFun h (star M) = star (stabFun h M) := by
  rw [stabFun, stabFun, star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_submatrix,
    fromBlocks_conjTranspose]
  simp

/-- Used in the definition of `stab`: `M ↦ diag(M, 1)` respects `1`, products and the star. -/
theorem stabFun_rules {n m : ℕ} (h : n ≤ m) : stabFun h (1 : Matrix (Fin n) (Fin n) R) = 1 ∧
    (∀ M N : Matrix (Fin n) (Fin n) R, stabFun h (M * N) = stabFun h M * stabFun h N) ∧
    ∀ M : Matrix (Fin n) (Fin n) R, stabFun h (star M) = star (stabFun h M) :=
  ⟨stabFun_one h, stabFun_mul h, stabFun_star h⟩

/-- The map `M ↦ diag(M, 1)` from `Mₙ(R)` to `Mₘ(R)`, `n ≤ m`. -/
def stab (R : Type*) [CStarAlgebra R] {n m : ℕ} (h : n ≤ m) :
    Matrix (Fin n) (Fin n) R →⋆* Matrix (Fin m) (Fin m) R :=
  { toFun := stabFun h, map_one' := (stabFun_rules h).1, map_mul' := (stabFun_rules h).2.1, map_star' := (stabFun_rules h).2.2 }

/-- The entries of `diag(M, 1)`. -/
theorem stab_apply {n m : ℕ} (h : n ≤ m) (M : Matrix (Fin n) (Fin n) R) (i j : Fin m) :
    stab R h M i j = if hi : (i : ℕ) < n then if hj : (j : ℕ) < n then M ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else if i = j then 1 else 0 := by
  obtain ⟨i, rfl⟩ := (splitIndex h).symm.surjective i
  obtain ⟨j, rfl⟩ := (splitIndex h).symm.surjective j
  change fromBlocks M 0 0 1 (splitIndex h ((splitIndex h).symm i))
    (splitIndex h ((splitIndex h).symm j)) = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rcases i with i | i <;> rcases j with j | j <;>
    simp [splitIndex, Matrix.one_apply, Fin.ext_iff]
  intro h
  exact absurd h (by omega)

theorem stab_refl {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : stab R le_rfl M = M := by
  ext i j
  simp [stab_apply]

theorem stab_stab {n m k : ℕ} (h : n ≤ m) (h' : m ≤ k) (M : Matrix (Fin n) (Fin n) R) :
    stab R h' (stab R h M) = stab R (h.trans h') M := by
  ext i j
  simp only [stab_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

/-- Used in the definition of `stabComp`: `M ↦ diag(M, 1)` is continuous. -/
theorem continuous_stab {n m : ℕ} (h : n ≤ m) : Continuous (stab R h) := by
  refine continuous_matrix fun i j => ?_
  simp only [stab_apply]
  split_ifs
  · exact continuous_id.matrix_elem _ _
  all_goals exact continuous_const

theorem matrixMap_stab (f : R →⋆ₐ[ℂ] S) {n m : ℕ} (h : n ≤ m) (M : Matrix (Fin n) (Fin n) R) :
    matrixMap f m (stab R h M) = stab S h (matrixMap f n M) := by
  ext i j
  change f (stab R h M i j) = _
  simp only [stab_apply]
  split_ifs <;> simp [matrixMap]

/-- The unitary group `Uₙ(R)` of `Mₙ(R)`. -/
abbrev U (R : Type*) [CStarAlgebra R] (n : ℕ) : Type _ := unitary (Matrix (Fin n) (Fin n) R)

/-- The group `Uₙ(R) / Uₙ(R)₀` of path components of `Uₙ(R)`. -/
abbrev UComp (R : Type*) [CStarAlgebra R] (n : ℕ) : Type _ := U R n ⧸ Subgroup.pathComponentOne (U R n)

/-- Used in the definition of `compMap`: a path of unitaries that starts at `1` is mapped to such a path. -/
theorem pathComponentOne_le_comap {n m : ℕ} (F : Matrix (Fin n) (Fin n) R →⋆* Matrix (Fin m) (Fin m) S)
    (hF : Continuous F) : Subgroup.pathComponentOne (U R n)
      ≤ (Subgroup.pathComponentOne (U S m)).comap (Unitary.map F : U R n →* U S m) := fun u hu => by
  have hc : Continuous (Unitary.map F : U R n → U S m) :=
    (hF.comp continuous_subtype_val).subtype_mk _
  have hu' : Joined (1 : U R n) u := hu
  have h2 := hu'.map hc
  rw [map_one] at h2
  exact h2

/-- A continuous multiplicative *-map between matrix algebras acts on path components of unitaries. -/
def compMap {n m : ℕ} (F : Matrix (Fin n) (Fin n) R →⋆* Matrix (Fin m) (Fin m) S) (hF : Continuous F) :
    UComp R n →* UComp S m :=
  QuotientGroup.map _ _ (Unitary.map F : U R n →* U S m) (pathComponentOne_le_comap F hF)

/-- Used in the definition of `KU.map`: applying a homomorphism to every entry is continuous. -/
theorem continuous_matrixMap (f : R →⋆ₐ[ℂ] S) (n : ℕ) : Continuous (matrixMap f n) := by
  have hf : Continuous f := AddMonoidHomClass.continuous_of_bound f 1 fun x => by
    rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le f x
  exact continuous_id.matrix_map hf

/-- The stabilization `[u] ↦ [diag(u, 1)]`. -/
def stabComp (R : Type*) [CStarAlgebra R] (n m : ℕ) (h : n ≤ m) : UComp R n →* UComp R m :=
  compMap (stab R h) (continuous_stab h)

/-- Used in the definition of `KU`: the stabilization maps form a directed system. -/
instance directedSystem_UComp : DirectedSystem (UComp R) fun n m h => stabComp R n m h where
  map_self n x := by
    induction x using QuotientGroup.induction_on with | _ u
    exact congrArg _ (Subtype.ext (stab_refl u.1))
  map_map k j i hij hjk x := by
    induction x using QuotientGroup.induction_on with | _ u
    exact congrArg _ (Subtype.ext (stab_stab hij hjk u.1))

/-- The direct limit over `n` of the groups of path components of the unitary groups `Uₙ(R)`. For a
C*-algebra with unit this is `K₁`. -/
abbrev KU (R : Type*) [CStarAlgebra R] : Type _ := DirectLimit (UComp R) (stabComp R)

/-- Used in the definition of `KU.map`: the induced maps commute with stabilization. -/
theorem stabComp_compMap (f : R →⋆ₐ[ℂ] S) (n m : ℕ) (h : n ≤ m) (x : UComp R n) :
    stabComp S n m h (compMap (matrixMap f n) (continuous_matrixMap f n) x)
      = compMap (matrixMap f m) (continuous_matrixMap f m) (stabComp R n m h x) := by
  induction x using QuotientGroup.induction_on with | _ u
  exact congrArg _ (Subtype.ext (matrixMap_stab f h u.1).symm)

/-- The map on `KU` induced by a homomorphism with `f 1 = 1`. -/
noncomputable def KU.map (f : R →⋆ₐ[ℂ] S) : KU R →* KU S :=
  limMap (stabComp R) (stabComp S) (fun n => compMap (matrixMap f n) (continuous_matrixMap f n))
    (stabComp_compMap f)

theorem KU.map_id (x : KU R) : KU.map (StarAlgHom.id ℂ R) x = x := by
  induction x using DirectLimit.induction with | _ n x
  induction x using QuotientGroup.induction_on with | _ u
  rfl

theorem KU.map_comp (g : S →⋆ₐ[ℂ] T) (f : R →⋆ₐ[ℂ] S) (x : KU R) :
    KU.map (g.comp f) x = KU.map g (KU.map f x) := by
  induction x using DirectLimit.induction with | _ n x
  induction x using QuotientGroup.induction_on with | _ u
  rfl

/-- `K₁` of a C*-algebra `A`, with or without unit: the direct limit of the groups of path components of
the unitary groups of `Mₙ(A⁺)`. -/
abbrev K₁ (A : Type*) [NonUnitalCStarAlgebra A] : Type _ := KU (Unitization ℂ A)

/-- The map on `K₁` induced by a homomorphism. -/
noncomputable def K₁.map (φ : A →⋆ₙₐ[ℂ] B) : K₁ A →* K₁ B := KU.map (Unitization.starMap φ)

theorem K₁.map_id (x : K₁ A) : K₁.map (NonUnitalStarAlgHom.id ℂ A) x = x := by
  rw [K₁.map, Unitization.starMap_id, KU.map_id]

theorem K₁.map_comp (ψ : B →⋆ₙₐ[ℂ] C) (φ : A →⋆ₙₐ[ℂ] B) (x : K₁ A) :
    K₁.map (ψ.comp φ) x = K₁.map ψ (K₁.map φ x) := by
  rw [K₁.map, Unitization.starMap_comp, KU.map_comp]
  rfl

end BaumConnesCAT0.KTheory

end

section

/-!
# Length functions and Rips complexes

The definitions follow E. Guentner, R. Willett and G. Yu, *Dynamical complexity and controlled operator
K-theory*, Astérisque 451 (2024), Definitions 2.1, 2.2 and 2.3.

* `LengthFunction Γ`: a proper length function on a group, with values in `ℕ`. Every countable group has one
  (`nonempty_lengthFunction`).
* `Rips ℓ s`: the Rips complex `P_s(Γ)`, a point being a finite convex combination `∑ t_g g` of group
  elements at mutual distance `d(g, h) = |g h⁻¹| ≤ s`. It carries the `ℓ¹`-metric.
* `Γ` acts on the right by translation. As usual this is written as a left action, `g • z = z g⁻¹`.
* `ratPoints ℓ s`: the set `Z_s` of the points with rational coordinates.
* `baseSet ℓ s`: a compact set `K` with `Γ K = P_s(Γ)`.
-/

open scoped NNReal Pointwise

namespace BaumConnesCAT0.Loc

/-! ## Length functions -/

/-- A proper length function on a group. The metric that belongs to it is `d(g, h) = |g h⁻¹|`. -/
structure LengthFunction (Γ : Type*) [Group Γ] where
  /-- the length `|g|` -/
  len : Γ → ℕ
  len_eq_zero : ∀ g, len g = 0 ↔ g = 1
  len_mul_le : ∀ g h, len (g * h) ≤ len g + len h
  len_inv : ∀ g, len g⁻¹ = len g
  finite_ball : ∀ r : ℕ, {g | len g ≤ r}.Finite

section Existence

variable {Γ : Type*} [Group Γ]

/-- The products of elements of `B 1, B 2, ...` that can have total weight at most `r`. -/
private def wordBall (B : ℕ → Set Γ) : ℕ → Set Γ
  | 0 => {1}
  | r + 1 => wordBall B r ∪ B (r + 1) * wordBall B r

private theorem wordBall_finite {B : ℕ → Set Γ} (hB : ∀ r, (B r).Finite) (r : ℕ) :
    (wordBall B r).Finite := by
  induction r with
  | zero => exact Set.finite_singleton 1
  | succ r ih => exact ih.union ((hB _).mul ih)

private theorem one_mem_wordBall (B : ℕ → Set Γ) (r : ℕ) : (1 : Γ) ∈ wordBall B r := by
  induction r with
  | zero => rfl
  | succ r ih => exact Or.inl ih

private theorem prod_mem_wordBall {w : Γ → ℕ} (hw : ∀ g, w g = 0 → g = 1) (l : List Γ) :
    ∀ r, (l.map w).sum ≤ r → l.prod ∈ wordBall (fun r => {g | w g ≤ r}) r := by
  induction l with
  | nil => intro r _; exact one_mem_wordBall _ r
  | cons a l ih =>
    intro r hr
    rw [List.map_cons, List.sum_cons] at hr
    rw [List.prod_cons]
    by_cases ha : w a = 0
    · rw [hw a ha, one_mul]
      exact ih r (by omega)
    · obtain ⟨r, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      exact Or.inr (Set.mul_mem_mul (by change w a ≤ r + 1; omega) (ih r (by omega)))

/-- Every countable group has a proper length function. -/
theorem nonempty_lengthFunction (Γ : Type*) [Group Γ] [Countable Γ] : Nonempty (LengthFunction Γ) := by
  classical
  obtain ⟨e, he⟩ := exists_injective_nat Γ
  let w : Γ → ℕ := fun g => if g = 1 then 0 else e g + e g⁻¹ + 1
  have w_one : w 1 = 0 := ite_eq_left rfl
  have w_zero : ∀ g, w g = 0 → g = 1 := fun g hg => by
    by_contra h
    simp only [w, ite_eq_right h] at hg
    omega
  have w_inv : ∀ g, w g⁻¹ = w g := fun g => by
    by_cases h : g = 1
    · rw [h, inv_one]
    · simp only [w, inv_eq_one, ite_eq_right h, inv_inv]; omega
  have w_fin : ∀ r, {g | w g ≤ r}.Finite := fun r => by
    refine ((Set.finite_singleton (1 : Γ)).union
      ((Set.finite_Iic r).preimage he.injOn)).subset fun g hg => ?_
    by_cases h : g = 1
    · exact Or.inl h
    · refine Or.inr ?_
      change w g ≤ r at hg
      simp only [w, ite_eq_right h] at hg
      change e g ≤ r
      omega
  let P : Γ → ℕ → Prop := fun g n => ∃ l : List Γ, l.prod = g ∧ (l.map w).sum = n
  have hP : ∀ g, ∃ n, P g n := fun g => ⟨_, [g], List.prod_singleton, rfl⟩
  have hle : ∀ (l : List Γ), Nat.find (hP l.prod) ≤ (l.map w).sum := fun l => Nat.find_min' _ ⟨l, rfl, rfl⟩
  have hinv : ∀ g, Nat.find (hP g⁻¹) ≤ Nat.find (hP g) := fun g => by
    obtain ⟨l, h1, h2⟩ := Nat.find_spec (hP g)
    have h3 := hle (l.map (·⁻¹)).reverse
    have h4 : (l.map (·⁻¹)).reverse.prod = g⁻¹ := by rw [← List.prod_inv_reverse, h1]
    have h5 : ((l.map (·⁻¹)).reverse.map w).sum = (l.map w).sum := by
      rw [List.map_reverse, List.sum_reverse, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun a _ => w_inv a)
    rw [h5, h2] at h3
    simp only [h4] at h3
    exact h3
  refine ⟨⟨fun g => Nat.find (hP g), fun g => ⟨fun h => ?_, fun h => ?_⟩, fun g h => ?_, fun g => ?_,
    fun r => ?_⟩⟩
  · obtain ⟨l, h1, h2⟩ := Nat.find_spec (hP g)
    rw [h] at h2
    rw [← h1]
    refine List.prod_eq_one fun a ha => w_zero a ?_
    have := List.sum_eq_zero_iff.mp h2 (w a) (List.mem_map_of_mem ha)
    exact this
  · have := hle []
    simp only [List.prod_nil, List.map_nil, List.sum_nil, nonpos_iff_eq_zero] at this
    simp only [h, this]
  · obtain ⟨l, h1, h2⟩ := Nat.find_spec (hP g)
    obtain ⟨l', h3, h4⟩ := Nat.find_spec (hP h)
    have h5 := hle (l ++ l')
    rw [List.map_append, List.sum_append, h2, h4] at h5
    simp only [List.prod_append, h1, h3] at h5
    exact h5
  · refine le_antisymm (hinv g) ?_
    have := hinv g⁻¹
    simp only [inv_inv] at this
    exact this
  · refine (wordBall_finite w_fin r).subset fun g hg => ?_
    obtain ⟨l, h1, h2⟩ := Nat.find_spec (hP g)
    rw [← h1]
    exact prod_mem_wordBall w_zero l r (h2.trans_le hg)

end Existence

variable {Γ : Type*} [Group Γ]

theorem LengthFunction.len_one (ℓ : LengthFunction Γ) : ℓ.len 1 = 0 := (ℓ.len_eq_zero 1).2 rfl

/-! ## The Rips complex -/

/-- The Rips complex `P_s(Γ)`: the points are the formal sums `∑ t_g g` with finitely many nonzero
coefficients `t_g ≥ 0`, with `∑ t_g = 1`, whose support `{g | t_g ≠ 0}` has mutual distances
`d(g, h) = |g h⁻¹| ≤ s`. -/
@[ext] structure Rips (ℓ : LengthFunction Γ) (s : ℝ≥0) where
  /-- the barycentric coordinates `t_g` -/
  coord : Γ →₀ ℝ
  nonneg : ∀ g, 0 ≤ coord g
  sum_eq_one : ∑ g ∈ coord.support, coord g = 1
  dist_le : ∀ g ∈ coord.support, ∀ h ∈ coord.support, (ℓ.len (g * h⁻¹) : ℝ) ≤ s

variable {ℓ : LengthFunction Γ} {s t : ℝ≥0}

namespace Rips

theorem mem_support {z : Rips ℓ s} {g : Γ} : g ∈ z.coord.support ↔ z.coord g ≠ 0 :=
  Finsupp.mem_support_iff

theorem support_nonempty (z : Rips ℓ s) : z.coord.support.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have := z.sum_eq_one
  rw [h, Finset.sum_empty] at this
  exact zero_ne_one this

/-- The `ℓ¹`-metric `d(∑ t_g g, ∑ s_g g) = ∑ |t_g - s_g|`. -/
noncomputable instance : Dist (Rips ℓ s) where
  dist z w := (z.coord - w.coord).sum fun _ x => |x|

theorem dist_eq_sum (z w : Rips ℓ s) {F : Finset Γ} (hz : z.coord.support ⊆ F)
    (hw : w.coord.support ⊆ F) : dist z w = ∑ g ∈ F, |z.coord g - w.coord g| := by
  classical
  change (z.coord - w.coord).sum (fun _ x => |x|) = _
  rw [Finsupp.sum_of_support_subset _ (Finsupp.support_sub.trans (Finset.union_subset hz hw)) _
    fun _ _ => abs_zero]
  rfl

/-- Used in the definition of the metric on `P_s(Γ)`: the distance of a point to itself is zero. -/
protected theorem dist_self (z : Rips ℓ s) : dist z z = 0 := by
  rw [dist_eq_sum z z subset_rfl subset_rfl]; simp

/-- Used in the definition of the metric on `P_s(Γ)`: the distance is symmetric. -/
protected theorem dist_comm (z w : Rips ℓ s) : dist z w = dist w z := by
  classical
  rw [dist_eq_sum z w Finset.subset_union_left Finset.subset_union_right,
    dist_eq_sum w z Finset.subset_union_right Finset.subset_union_left]
  exact Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _

/-- Used in the definition of the metric on `P_s(Γ)`: the triangle inequality. -/
protected theorem dist_triangle (x y z : Rips ℓ s) : dist x z ≤ dist x y + dist y z := by
  classical
  let F := x.coord.support ∪ y.coord.support ∪ z.coord.support
  have hx : x.coord.support ⊆ F := Finset.subset_union_left.trans Finset.subset_union_left
  have hy : y.coord.support ⊆ F := Finset.subset_union_right.trans Finset.subset_union_left
  have hz : z.coord.support ⊆ F := Finset.subset_union_right
  rw [dist_eq_sum x z hx hz, dist_eq_sum x y hx hy, dist_eq_sum y z hy hz, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => abs_sub_le _ _ _

/-- Used in the definition of the metric on `P_s(Γ)`: points at distance zero are equal. -/
protected theorem eq_of_dist_eq_zero {z w : Rips ℓ s} (h : dist z w = 0) : z = w := by
  classical
  rw [dist_eq_sum z w Finset.subset_union_left Finset.subset_union_right,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _] at h
  refine Rips.ext (Finsupp.ext fun g => ?_)
  by_cases hg : g ∈ z.coord.support ∪ w.coord.support
  · exact sub_eq_zero.mp (abs_eq_zero.mp (h g hg))
  · rw [Finset.mem_union, not_or, mem_support, mem_support, not_not, not_not] at hg
    rw [hg.1, hg.2]

/-- Used in the definition of the metric on `P_s(Γ)`: the four rules of a metric. -/
theorem dist_rules : (∀ z : Rips ℓ s, dist z z = 0) ∧ (∀ z w : Rips ℓ s, dist z w = dist w z) ∧
    (∀ x y z : Rips ℓ s, dist x z ≤ dist x y + dist y z) ∧ ∀ z w : Rips ℓ s, dist z w = 0 → z = w :=
  ⟨Rips.dist_self, Rips.dist_comm, Rips.dist_triangle, fun _ _ => Rips.eq_of_dist_eq_zero⟩

noncomputable instance : MetricSpace (Rips ℓ s) :=
  { dist_self := dist_rules.1, dist_comm := dist_rules.2.1, dist_triangle := dist_rules.2.2.1, eq_of_dist_eq_zero := dist_rules.2.2.2 _ _ }

/-- A barycentric coordinate changes by at most the distance. -/
theorem abs_coord_sub_le (z w : Rips ℓ s) (g : Γ) : |z.coord g - w.coord g| ≤ dist z w := by
  classical
  rw [dist_eq_sum z w (F := insert g (z.coord.support ∪ w.coord.support))
    (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    (Finset.subset_union_right.trans (Finset.subset_insert _ _))]
  exact Finset.single_le_sum (f := fun g => |z.coord g - w.coord g|) (fun _ _ => abs_nonneg _)
    (Finset.mem_insert_self _ _)

theorem continuous_coord (g : Γ) : Continuous fun z : Rips ℓ s => z.coord g :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun z w => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq]; exact abs_coord_sub_le z w g).continuous

/-! ### Compactness -/

/-- The points of `P_s(Γ)` with support in a finite set form a compact set. -/
theorem isCompact_support_subset (F : Finset Γ) :
    IsCompact {z : Rips ℓ s | z.coord.support ⊆ F} := by
  classical
  let C : Set (F → ℝ) := (Set.Icc 0 1 ∩ {v | ∑ a, v a = 1}) ∩
    ⋂ (a : F) (b : F) (_ : (s : ℝ) < ℓ.len (a.1 * b.1⁻¹)), {v | v a * v b = 0}
  have hC : IsCompact C := by
    refine (isCompact_Icc.inter_right (isClosed_eq
      (continuous_finsetSum _ fun a _ => continuous_apply a) continuous_const)).inter_right ?_
    refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => ?_
    exact isClosed_eq ((continuous_apply a).mul (continuous_apply b)) continuous_const
  let ext : (F → ℝ) → Γ → ℝ := fun v g => if h : g ∈ F then v ⟨g, h⟩ else 0
  have ext_mem : ∀ v (a : F), ext v a.1 = v a := fun v a => dite_eq_left a.2
  have ext_not : ∀ v g, ext v g ≠ 0 → g ∈ F := fun v g h => by
    by_contra h'; exact h (dite_eq_right h')
  have sum_ext : ∀ v, ∑ g ∈ F, ext v g = ∑ a : F, v a := fun v => by
    rw [← Finset.sum_coe_sort F]
    exact Finset.sum_congr rfl fun a _ => ext_mem v a
  let Φ : C → Rips ℓ s := fun v =>
    { coord := Finsupp.onFinset F (ext v.1) (ext_not v.1)
      nonneg := fun g => by
        change 0 ≤ ext v.1 g
        by_cases h : g ∈ F
        · rw [show ext v.1 g = v.1 ⟨g, h⟩ from dite_eq_left h]; exact v.2.1.1.1 _
        · rw [show ext v.1 g = 0 from dite_eq_right h]
      sum_eq_one := by
        rw [Finset.sum_subset (Finsupp.support_onFinset_subset (hf := ext_not v.1))
          fun g _ hg => Finsupp.notMem_support_iff.mp hg]
        exact (sum_ext v.1).trans v.2.1.2
      dist_le := fun g hg h hh => by
        have hg' : ext v.1 g ≠ 0 := Finsupp.mem_support_iff.mp hg
        have hh' : ext v.1 h ≠ 0 := Finsupp.mem_support_iff.mp hh
        by_contra hlt
        have h1 := v.2.2
        simp only [Set.mem_iInter] at h1
        have h2 : v.1 ⟨g, ext_not _ _ hg'⟩ * v.1 ⟨h, ext_not _ _ hh'⟩ = 0 :=
          h1 ⟨g, ext_not _ _ hg'⟩ ⟨h, ext_not _ _ hh'⟩ (not_le.mp hlt)
        rw [← ext_mem v.1 ⟨g, ext_not _ _ hg'⟩, ← ext_mem v.1 ⟨h, ext_not _ _ hh'⟩] at h2
        exact (mul_ne_zero hg' hh') h2 }
  have hsupp : ∀ v, (Φ v).coord.support ⊆ F := fun v =>
    Finsupp.support_onFinset_subset (hf := ext_not v.1)
  have hΦ : Continuous Φ := by
    rw [continuous_iff_continuousAt]
    intro v
    refine tendsto_iff_dist_tendsto_zero.mpr ?_
    have h1 : ∀ w, dist (Φ w) (Φ v) = ∑ g ∈ F, |ext w.1 g - ext v.1 g| := fun w =>
      dist_eq_sum _ _ (hsupp w) (hsupp v)
    simp only [h1]
    have h2 : Continuous fun w : C => ∑ g ∈ F, |ext w.1 g - ext v.1 g| := by
      refine continuous_finsetSum _ fun g hg => ?_
      have h3 : ∀ w : C, ext w.1 g = w.1 ⟨g, hg⟩ := fun w => dite_eq_left hg
      simp only [h3]
      exact (((continuous_apply _).comp continuous_subtype_val).sub continuous_const).abs
    have h4 := h2.tendsto v
    simpa using h4
  have himg : Φ '' Set.univ = {z : Rips ℓ s | z.coord.support ⊆ F} := by
    ext z
    constructor
    · rintro ⟨v, -, rfl⟩; exact hsupp v
    · intro hz
      have hz' : z.coord.support ⊆ F := hz
      have hsum : ∑ a : F, z.coord a = 1 := by
        rw [Finset.sum_coe_sort F fun g => z.coord g, ← z.sum_eq_one]
        exact (Finset.sum_subset hz' fun g _ hg => Finsupp.notMem_support_iff.mp hg).symm
      refine ⟨⟨fun a => z.coord a, ⟨⟨fun a => z.nonneg a, fun a => ?_⟩, hsum⟩, ?_⟩, trivial, ?_⟩
      · change z.coord a ≤ 1
        rw [← hsum]
        exact Finset.single_le_sum (f := fun a : F => z.coord a) (fun a _ => z.nonneg a)
          (Finset.mem_univ a)
      · simp only [Set.mem_iInter]
        intro a b hab
        change z.coord a * z.coord b = 0
        by_contra h
        exact absurd (z.dist_le a (mem_support.mpr (left_ne_zero_of_mul h)) b
          (mem_support.mpr (right_ne_zero_of_mul h))) (not_le.mpr hab)
      · refine Rips.ext (Finsupp.ext fun g => ?_)
        change ext _ g = z.coord g
        by_cases hg : g ∈ F
        · exact dite_eq_left hg
        · rw [show ext _ g = 0 from dite_eq_right hg]
          exact (Finsupp.notMem_support_iff.mp fun h => hg (hz' h)).symm
  rw [← himg]
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  exact isCompact_univ.image hΦ

/-- The group elements at distance at most `s` from `a`. -/
theorem finite_near (ℓ : LengthFunction Γ) (s : ℝ≥0) (a : Γ) :
    {b : Γ | (ℓ.len (b * a⁻¹) : ℝ) ≤ s}.Finite := by
  refine ((ℓ.finite_ball ⌊(s : ℝ)⌋₊).preimage (mul_left_injective a⁻¹).injOn).subset fun b hb => ?_
  exact Nat.le_floor hb

/-- The Rips complex is locally compact. -/
instance : LocallyCompactSpace (Rips ℓ s) := by
  have : WeaklyLocallyCompactSpace (Rips ℓ s) := ⟨fun z => by
    obtain ⟨a, ha⟩ := z.support_nonempty
    refine ⟨_, isCompact_support_subset (finite_near ℓ s a).toFinset, ?_⟩
    have hopen : IsOpen {w : Rips ℓ s | w.coord a ≠ 0} :=
      isOpen_ne_fun (continuous_coord a) continuous_const
    refine Filter.mem_of_superset (hopen.mem_nhds (mem_support.mp ha)) fun w hw b hb => ?_
    rw [Set.Finite.mem_toFinset]
    exact w.dist_le b hb a (mem_support.mpr hw)⟩
  infer_instance

/-! ### The action -/

/-- Used in the definition of the action on `P_s(Γ)`: the coordinates of `z g⁻¹` have sum `1`. -/
theorem sum_translate (g : Γ) (z : Rips ℓ s) :
    ∑ h ∈ (Finsupp.equivMapDomain (Equiv.mulRight g⁻¹) z.coord).support,
      Finsupp.equivMapDomain (Equiv.mulRight g⁻¹) z.coord h = 1 := by
  rw [← z.sum_eq_one]
  exact Finsupp.sum_equivMapDomain (Equiv.mulRight g⁻¹) z.coord fun _ x => x

/-- Used in the definition of the action on `P_s(Γ)`: the support of `z g⁻¹` spans a simplex. -/
theorem dist_le_translate (g : Γ) (z : Rips ℓ s) :
    ∀ a ∈ (Finsupp.equivMapDomain (Equiv.mulRight g⁻¹) z.coord).support,
    ∀ b ∈ (Finsupp.equivMapDomain (Equiv.mulRight g⁻¹) z.coord).support,
      (ℓ.len (a * b⁻¹) : ℝ) ≤ s := fun a ha b hb => by
  rw [Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply] at ha hb
  have h := z.dist_le _ (mem_support.mpr ha) _ (mem_support.mpr hb)
  simpa using h

/-- The translation action: `g • z = z g⁻¹`, so the coordinate of `g • z` at `h` is that of `z` at `h g`. -/
noncomputable instance : SMul Γ (Rips ℓ s) where
  smul g z := ⟨Finsupp.equivMapDomain (Equiv.mulRight g⁻¹) z.coord, fun _ => z.nonneg _, sum_translate g z, dist_le_translate g z⟩

/-- Used in the definition of the action on `P_s(Γ)`: the coordinate of `g • z` at `h` is that of `z` at `h g`. -/
theorem smul_coord (g : Γ) (z : Rips ℓ s) (h : Γ) : (g • z).coord h = z.coord (h * g) := by
  change Finsupp.equivMapDomain (Equiv.mulRight g⁻¹) z.coord h = _
  rw [Finsupp.equivMapDomain_apply]
  simp

/-- Used in the definition of the action on `P_s(Γ)`: the two rules of an action. -/
theorem smul_rules : (∀ z : Rips ℓ s, (1 : Γ) • z = z) ∧ ∀ (a b : Γ) (z : Rips ℓ s), (a * b) • z = a • b • z :=
  ⟨fun z => Rips.ext (Finsupp.ext fun h => by rw [smul_coord, mul_one]), fun a b z => Rips.ext
    (Finsupp.ext fun h => by rw [smul_coord, smul_coord, smul_coord, mul_assoc])⟩

noncomputable instance : MulAction Γ (Rips ℓ s) := { one_smul := smul_rules.1, mul_smul := smul_rules.2 }

/-- The action is isometric. -/
theorem dist_smul (g : Γ) (z w : Rips ℓ s) : dist (g • z) (g • w) = dist z w := by
  classical
  let F := z.coord.support ∪ w.coord.support
  have key : ∀ x : Rips ℓ s, x.coord.support ⊆ F →
      (g • x).coord.support ⊆ F.map (Equiv.mulRight g⁻¹).toEmbedding := fun x hx h hh => by
    rw [mem_support, smul_coord] at hh
    refine Finset.mem_map.mpr ⟨h * g, hx (mem_support.mpr hh), ?_⟩
    simp
  rw [dist_eq_sum z w (F := F) Finset.subset_union_left Finset.subset_union_right,
    dist_eq_sum (g • z) (g • w) (key z Finset.subset_union_left) (key w Finset.subset_union_right),
    Finset.sum_map]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [smul_coord, smul_coord]
  simp

/-! ### The inclusions `P_s(Γ) ⊆ P_t(Γ)` -/

/-- The inclusion `P_s(Γ) → P_t(Γ)` for `s ≤ t`. -/
def incl (h : s ≤ t) (z : Rips ℓ s) : Rips ℓ t :=
  ⟨z.coord, z.nonneg, z.sum_eq_one, fun a ha b hb => (z.dist_le a ha b hb).trans (NNReal.coe_le_coe.mpr h)⟩

theorem isometry_incl (h : s ≤ t) : Isometry (incl h : Rips ℓ s → Rips ℓ t) :=
  Isometry.of_dist_eq fun _ _ => rfl

theorem incl_smul (h : s ≤ t) (g : Γ) (z : Rips ℓ s) : incl h (g • z) = g • incl h z := rfl

theorem isClosedEmbedding_incl (h : s ≤ t) :
    Topology.IsClosedEmbedding (incl h : Rips ℓ s → Rips ℓ t) := by
  refine ⟨(isometry_incl h).isEmbedding, ?_⟩
  have hr : Set.range (incl h : Rips ℓ s → Rips ℓ t)
      = ⋂ (a : Γ) (b : Γ) (_ : (s : ℝ) < ℓ.len (a * b⁻¹)), {w | w.coord a * w.coord b = 0} := by
    ext w
    simp only [Set.mem_iInter]
    constructor
    · rintro ⟨z, rfl⟩ a b hab
      change z.coord a * z.coord b = 0
      by_contra hne
      exact absurd (z.dist_le a (mem_support.mpr (left_ne_zero_of_mul hne)) b
        (mem_support.mpr (right_ne_zero_of_mul hne))) (not_le.mpr hab)
    · intro hw
      refine ⟨⟨w.coord, w.nonneg, w.sum_eq_one, fun a ha b hb => ?_⟩, rfl⟩
      by_contra hlt
      exact mul_ne_zero (mem_support.mp ha) (mem_support.mp hb) (hw a b (not_le.mp hlt))
  rw [hr]
  refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => ?_
  exact isClosed_eq ((continuous_coord a).mul (continuous_coord b)) continuous_const

/-! ### The compact set `K` -/

/-- The compact set `K` of the points with support in the ball of radius `s` around `1`. -/
def baseSet (ℓ : LengthFunction Γ) (s : ℝ≥0) : Set (Rips ℓ s) :=
  {z | ∀ g ∈ z.coord.support, (ℓ.len g : ℝ) ≤ s}

theorem isCompact_baseSet : IsCompact (baseSet ℓ s) := by
  have h := isCompact_support_subset (ℓ := ℓ) (s := s) (finite_near ℓ s 1).toFinset
  have h2 : baseSet ℓ s = {z : Rips ℓ s | z.coord.support ⊆ (finite_near ℓ s 1).toFinset} := by
    ext z
    refine forall₂_congr fun g _ => ?_
    simp
  rw [h2]; exact h

/-- If `g` is in the support of `z`, then `g • z` is in `K`. -/
theorem smul_mem_baseSet {z : Rips ℓ s} {g : Γ} (hg : g ∈ z.coord.support) : g • z ∈ baseSet ℓ s := by
  intro a ha
  rw [mem_support, smul_coord] at ha
  have := z.dist_le _ (mem_support.mpr ha) g hg
  simpa using this

/-- The translates of `K` cover `P_s(Γ)`: the action is cocompact. -/
theorem iUnion_smul_baseSet : ⋃ g : Γ, g • baseSet ℓ s = Set.univ := by
  refine Set.eq_univ_of_forall fun z => ?_
  obtain ⟨g, hg⟩ := z.support_nonempty
  exact Set.mem_iUnion.mpr ⟨g⁻¹, g • z, smul_mem_baseSet hg, inv_smul_smul g z⟩

/-! ### Rational points -/

/-- The set `Z_s` of the points of `P_s(Γ)` with rational barycentric coordinates. -/
def ratPoints (ℓ : LengthFunction Γ) (s : ℝ≥0) : Set (Rips ℓ s) :=
  {z | ∀ g, ∃ q : ℚ, z.coord g = q}

/-- Used in the definition of `shift`: `Γ` maps points with rational coordinates to such points. -/
theorem smul_mem_ratPoints (g : Γ) {z : Rips ℓ s} (hz : z ∈ ratPoints ℓ s) : g • z ∈ ratPoints ℓ s :=
  fun h => by rw [smul_coord]; exact hz _

/-- Used in the definition of `inclFun`: the inclusion `P_s(Γ) → P_t(Γ)` respects rational coordinates. -/
theorem incl_mem_ratPoints (h : s ≤ t) {z : Rips ℓ s} (hz : z ∈ ratPoints ℓ s) :
    incl h z ∈ ratPoints ℓ t := hz

end Rips

end BaumConnesCAT0.Loc

end

section

/-!
# Operators on `ℓ²` spaces over a metric space

Let `ι` be a set with a map `pos : ι → Y` to a metric space `Y`. Then `C₀(Y)` acts on `ℓ²(ι)` by
`(f ξ)(i) = f(pos i) ξ(i)`. For a bounded operator `T` on `ℓ²(ι)` this file has the definitions of
E. Guentner, R. Willett and G. Yu, *Dynamical complexity and controlled operator K-theory*, Astérisque 451
(2024), Definition B.1 (i) and (ii), for trivial coefficients:

* `supp pos T`: the support of `T`, a subset of `Y × Y`,
* `metricProp pos T`: the metric propagation, `sup {d(y, z) | (y, z) ∈ supp T}`,
* `IsLocCompact pos T`: `T` is locally compact.

`supp_eq_closure` says that the support is the closure of the set of the places where `T` has a nonzero
matrix coefficient.
-/

open scoped ENNReal ZeroAtInfty InnerProductSpace
open ContinuousLinearMap (adjoint)

namespace BaumConnesCAT0.Loc

/-- The Hilbert space `ℓ²(ι)` of square summable complex functions on `ι`. -/
abbrev L2 (ι : Type*) : Type _ := lp (fun _ : ι => ℂ) 2

noncomputable section

/-! ## Basis vectors -/

section Basis

variable {ι κ μ : Type*}

open Classical in
/-- The basis vector `δ_i` of `ℓ²(ι)`. -/
def delta (i : ι) : L2 ι := lp.single 2 i 1

theorem delta_self (i : ι) : delta i i = 1 := by
  classical
  exact lp.single_apply_self (E := fun _ : ι => ℂ) 2 i 1

theorem delta_ne {i j : ι} (h : j ≠ i) : delta i j = 0 := by
  classical
  exact lp.single_apply_ne (E := fun _ : ι => ℂ) 2 i 1 h

theorem inner_delta (i : ι) (ξ : L2 ι) : ⟪delta i, ξ⟫_ℂ = ξ i := by
  classical
  have h := lp.inner_single_left (𝕜 := ℂ) (G := fun _ : ι => ℂ) i 1 ξ
  rw [delta]
  convert h using 1
  simp

theorem hasSum_delta (ξ : L2 ι) : HasSum (fun i => ξ i • delta i) ξ := by
  classical
  have h := lp.hasSum_single (E := fun _ : ι => ℂ) (p := 2) (by norm_num) ξ
  convert h using 2 with i
  rw [delta, ← lp.single_smul, smul_eq_mul, mul_one]

/-- Used in the definition of `push`: the vectors `δ_i` are orthonormal. -/
theorem orthonormal_delta : Orthonormal ℂ (delta : ι → L2 ι) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_delta]
  split_ifs with h
  · rw [h, delta_self]
  · exact delta_ne h

theorem ext_delta {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S T : L2 κ →L[ℂ] E}
    (h : ∀ j, S (delta j) = T (delta j)) : S = T := by
  refine ContinuousLinearMap.ext fun ξ => ?_
  have h1 := S.hasSum (hasSum_delta ξ)
  have h2 := T.hasSum (hasSum_delta ξ)
  simp only [map_smul, h] at h1 h2
  exact h1.unique h2

end Basis

/-! ## Isometries from injective maps -/

section Push

variable {ι κ μ : Type*}

/-- The isometry `ℓ²(ι) → ℓ²(κ)`, `δ_i ↦ δ_{e i}`, of an injective map `e : ι → κ`. -/
def push (e : ι ↪ κ) : L2 ι →ₗᵢ[ℂ] L2 κ :=
  (orthonormal_delta.comp e e.injective).orthogonalFamily.linearIsometry

theorem push_delta (e : ι ↪ κ) (i : ι) : push e (delta i) = delta (e i) := by
  classical
  have h := (orthonormal_delta.comp e e.injective).orthogonalFamily.linearIsometry_apply_single
    (i := i) (1 : ℂ)
  rw [push, delta]
  convert h using 1
  simp

theorem push_apply (e : ι ↪ κ) (ξ : L2 ι) (i : ι) : push e ξ (e i) = ξ i := by
  rw [← inner_delta (e i), ← push_delta, LinearIsometry.inner_map_map, inner_delta]

/-- The operator of the isometry `push e`. -/
def pushL (e : ι ↪ κ) : L2 ι →L[ℂ] L2 κ := (push e).toContinuousLinearMap

theorem pushL_delta (e : ι ↪ κ) (i : ι) : pushL e (delta i) = delta (e i) := push_delta e i

theorem pushL_comp (f : κ ↪ μ) (e : ι ↪ κ) : pushL f ∘L pushL e = pushL (e.trans f) := by
  refine ext_delta fun i => ?_
  rw [ContinuousLinearMap.comp_apply, pushL_delta, pushL_delta, pushL_delta]
  rfl

theorem pushL_refl : pushL (Function.Embedding.refl ι) = ContinuousLinearMap.id ℂ (L2 ι) :=
  ext_delta fun i => pushL_delta _ i

theorem adjoint_pushL_comp (e : ι ↪ κ) : adjoint (pushL e) ∘L pushL e = ContinuousLinearMap.id ℂ (L2 ι) :=
  (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (pushL e)).mp (push e).norm_map

theorem adjoint_pushL_equiv (e : ι ≃ κ) :
    adjoint (pushL e.toEmbedding) = pushL e.symm.toEmbedding := by
  have h : pushL e.toEmbedding ∘L pushL e.symm.toEmbedding = ContinuousLinearMap.id ℂ (L2 κ) := by
    rw [pushL_comp, ← pushL_refl]
    congr 1
    ext i
    exact e.apply_symm_apply i
  calc adjoint (pushL e.toEmbedding)
      = adjoint (pushL e.toEmbedding) ∘L (pushL e.toEmbedding ∘L pushL e.symm.toEmbedding) := by
        rw [h, ContinuousLinearMap.comp_id]
    _ = pushL e.symm.toEmbedding := by
        rw [← ContinuousLinearMap.comp_assoc, adjoint_pushL_comp, ContinuousLinearMap.id_comp]

/-- The operator `V T V*` for the isometry `V = push e`. -/
def conjFun (e : ι ↪ κ) (T : L2 ι →L[ℂ] L2 ι) : L2 κ →L[ℂ] L2 κ := pushL e ∘L T ∘L adjoint (pushL e)

/-- Used in the definition of `conj`: `T ↦ V T V*` respects scalar multiples. -/
theorem conjFun_smul (e : ι ↪ κ) (c : ℂ) (T : L2 ι →L[ℂ] L2 ι) : conjFun e (c • T) = c • conjFun e T := by
  ext ξ : 1
  simp [conjFun]

/-- Used in the definition of `conj`: `T ↦ V T V*` respects zero. -/
theorem conjFun_zero (e : ι ↪ κ) : conjFun e 0 = 0 := by
  ext ξ : 1
  simp [conjFun]

/-- Used in the definition of `conj`: `T ↦ V T V*` respects sums. -/
theorem conjFun_add (e : ι ↪ κ) (S T : L2 ι →L[ℂ] L2 ι) :
    conjFun e (S + T) = conjFun e S + conjFun e T := by
  ext ξ : 1
  simp [conjFun]

/-- Used in the definition of `conj`: `T ↦ V T V*` respects products, because `V* V = 1`. -/
theorem conjFun_mul (e : ι ↪ κ) (S T : L2 ι →L[ℂ] L2 ι) :
    conjFun e (S * T) = conjFun e S * conjFun e T := by
  have h : ∀ ξ, adjoint (pushL e) (pushL e ξ) = ξ := fun ξ =>
    DFunLike.congr_fun (adjoint_pushL_comp e) ξ
  ext ξ : 1
  simp [conjFun, h]

/-- Used in the definition of `conj`: `T ↦ V T V*` respects adjoints. -/
theorem conjFun_star (e : ι ↪ κ) (T : L2 ι →L[ℂ] L2 ι) : conjFun e (star T) = star (conjFun e T) := by
  simp only [conjFun, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]

/-- Used in the definition of `conj`: `T ↦ V T V*` respects multiples, zero, sums, products and adjoints. -/
theorem conjFun_rules (e : ι ↪ κ) :
    (∀ (c : ℂ) (T : L2 ι →L[ℂ] L2 ι), conjFun e (c • T) = c • conjFun e T) ∧ conjFun e 0 = 0 ∧
    (∀ S T : L2 ι →L[ℂ] L2 ι, conjFun e (S + T) = conjFun e S + conjFun e T) ∧
    (∀ S T : L2 ι →L[ℂ] L2 ι, conjFun e (S * T) = conjFun e S * conjFun e T) ∧
    ∀ T : L2 ι →L[ℂ] L2 ι, conjFun e (star T) = star (conjFun e T) :=
  ⟨conjFun_smul e, conjFun_zero e, conjFun_add e, conjFun_mul e, conjFun_star e⟩

/-- The homomorphism `T ↦ V T V*` for the isometry `V = push e`. -/
def conj (e : ι ↪ κ) : (L2 ι →L[ℂ] L2 ι) →⋆ₙₐ[ℂ] (L2 κ →L[ℂ] L2 κ) :=
  { toFun := conjFun e, map_smul' := (conjFun_rules e).1, map_zero' := (conjFun_rules e).2.1, map_add' := (conjFun_rules e).2.2.1,
    map_mul' := (conjFun_rules e).2.2.2.1, map_star' := (conjFun_rules e).2.2.2.2 }

theorem conj_apply (e : ι ↪ κ) (T : L2 ι →L[ℂ] L2 ι) :
    conj e T = pushL e ∘L T ∘L adjoint (pushL e) := rfl

theorem norm_conj_le (e : ι ↪ κ) (T : L2 ι →L[ℂ] L2 ι) : ‖conj e T‖ ≤ ‖T‖ :=
  NonUnitalStarAlgHom.norm_apply_le (conj e) T

theorem conj_refl (T : L2 ι →L[ℂ] L2 ι) : conj (Function.Embedding.refl ι) T = T := by
  rw [conj_apply, pushL_refl]
  ext ξ : 1
  simp [← ContinuousLinearMap.one_def, ← ContinuousLinearMap.star_eq_adjoint]

theorem conj_conj (f : κ ↪ μ) (e : ι ↪ κ) (T : L2 ι →L[ℂ] L2 ι) :
    conj f (conj e T) = conj (e.trans f) T := by
  rw [conj_apply, conj_apply, conj_apply, ← pushL_comp, ContinuousLinearMap.adjoint_comp]
  rfl

end Push

/-! ## Matrix coefficients -/

section Entries

variable {ι κ μ : Type*}

/-- The matrix coefficient `⟨δ_i, T δ_j⟩`. -/
def entry (T : L2 κ →L[ℂ] L2 ι) (i : ι) (j : κ) : ℂ := T (delta j) i

theorem hasSum_entry (T : L2 κ →L[ℂ] L2 ι) (ξ : L2 κ) (i : ι) :
    HasSum (fun j => ξ j * entry T i j) (T ξ i) := by
  have h := ((innerSL ℂ (delta i)).comp T).hasSum (hasSum_delta ξ)
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_smul, inner_delta,
    smul_eq_mul] at h
  exact h

theorem ext_entry {S T : L2 κ →L[ℂ] L2 ι} (h : ∀ i j, entry S i j = entry T i j) : S = T := by
  refine ContinuousLinearMap.ext fun ξ => lp.ext (funext fun i => ?_)
  have h1 := hasSum_entry S ξ i
  simp only [h] at h1
  exact h1.unique (hasSum_entry T ξ i)

theorem entry_zero (i : ι) (j : κ) : entry (0 : L2 κ →L[ℂ] L2 ι) i j = 0 := rfl

theorem entry_add (S T : L2 κ →L[ℂ] L2 ι) (i : ι) (j : κ) :
    entry (S + T) i j = entry S i j + entry T i j := rfl

theorem entry_smul (c : ℂ) (T : L2 κ →L[ℂ] L2 ι) (i : ι) (j : κ) :
    entry (c • T) i j = c * entry T i j := rfl

theorem entry_adjoint (T : L2 κ →L[ℂ] L2 ι) (i : ι) (j : κ) :
    entry (adjoint T) j i = starRingEnd ℂ (entry T i j) := by
  rw [entry, entry, ← inner_delta, ContinuousLinearMap.adjoint_inner_right, ← inner_delta i,
    inner_conj_symm]

/-- If a product `S T` has a nonzero coefficient at `(i, j)`, then for some `k` so have `S` at `(i, k)`
and `T` at `(k, j)`. -/
theorem exists_of_entry_comp {S : L2 κ →L[ℂ] L2 ι} {T : L2 μ →L[ℂ] L2 κ} {i : ι} {j : μ}
    (h : entry (S ∘L T) i j ≠ 0) : ∃ k, entry S i k ≠ 0 ∧ entry T k j ≠ 0 := by
  by_contra hne
  refine h ?_
  have h1 := hasSum_entry S (T (delta j)) i
  have h2 : (fun k => T (delta j) k * entry S i k) = fun _ => 0 := by
    funext k
    by_contra h3
    exact hne ⟨k, right_ne_zero_of_mul h3, left_ne_zero_of_mul h3⟩
  rw [h2] at h1
  exact h1.unique hasSum_zero

theorem eq_of_entry_pushL {e : ι ↪ κ} {k : κ} {i : ι} (h : entry (pushL e) k i ≠ 0) : k = e i := by
  by_contra hne
  refine h ?_
  rw [entry, pushL_delta]
  exact delta_ne hne

/-- The nonzero coefficients of `V T V*` are at the images of those of `T`. -/
theorem exists_of_entry_conj {e : ι ↪ κ} {T : L2 ι →L[ℂ] L2 ι} {k l : κ}
    (h : entry (conj e T) k l ≠ 0) : ∃ i j, k = e i ∧ l = e j ∧ entry T i j ≠ 0 := by
  obtain ⟨i, h1, h2⟩ := exists_of_entry_comp h
  obtain ⟨j, h3, h4⟩ := exists_of_entry_comp h2
  rw [entry_adjoint] at h4
  exact ⟨i, j, eq_of_entry_pushL h1, eq_of_entry_pushL fun h5 => h4 (by rw [h5, map_zero]), h3⟩

end Entries

/-! ## The adjoint of a compact operator -/

/-- Schauder's theorem for Hilbert spaces: the adjoint of a compact operator is compact. -/
theorem isCompactOperator_adjoint {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {T : E →L[ℂ] F}
    (hT : IsCompactOperator T) : IsCompactOperator (adjoint T) := by
  have h1 : IsCompactOperator (T ∘L adjoint T) := hT.comp_clm (adjoint T)
  have h2 : TotallyBounded ((T ∘L adjoint T) '' Metric.closedBall 0 1) :=
    (h1.isCompact_closure_image_closedBall 1).totallyBounded.subset subset_closure
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall (adjoint T).toLinearMap
    one_pos).mpr ?_
  refine TotallyBounded.isCompact_of_isClosed (TotallyBounded.closure ?_) isClosed_closure
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨c, hc, hcf, hcover⟩ := Metric.finite_approx_of_totallyBounded h2 (ε ^ 2 / 2) (by positivity)
  choose! x hx hxc using fun y (hy : y ∈ c) => hc hy
  refine ⟨(fun y => adjoint T (x y)) '' c, hcf.image _, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨y, hy, hvy⟩ := Set.mem_iUnion₂.mp (hcover ⟨v, hv, rfl⟩)
  refine Set.mem_iUnion₂.mpr ⟨_, ⟨y, hy, rfl⟩, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hvy ⊢
  change ‖adjoint T v - adjoint T (x y)‖ < ε
  rw [← map_sub]
  have h3 : ‖T (adjoint T (v - x y))‖ < ε ^ 2 / 2 := by
    rw [map_sub, map_sub]
    have := hxc y hy
    rw [← this] at hvy
    exact hvy
  have h4 : ‖v - x y‖ ≤ 2 := by
    have h5 := mem_closedBall_zero_iff.mp hv
    have h6 := mem_closedBall_zero_iff.mp (hx y hy)
    exact (norm_sub_le _ _).trans (by linarith)
  have h5 : ‖adjoint T (v - x y)‖ ^ 2 < ε ^ 2 := by
    have h6 : ‖adjoint T (v - x y)‖ ^ 2 = RCLike.re ⟪v - x y, T (adjoint T (v - x y))⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq]
    rw [h6]
    calc RCLike.re ⟪v - x y, T (adjoint T (v - x y))⟫_ℂ
        ≤ ‖v - x y‖ * ‖T (adjoint T (v - x y))‖ := re_inner_le_norm _ _
      _ ≤ 2 * ‖T (adjoint T (v - x y))‖ := by gcongr
      _ < ε ^ 2 := by linarith
  exact lt_of_pow_lt_pow_left₀ 2 hε.le h5

/-! ## The action of `C₀(Y)`, support, propagation -/

section Space

variable {ι Y : Type*} [MetricSpace Y]

theorem two_pos_toReal : 0 < (2 : ℝ≥0∞).toReal := by norm_num

theorem memℓp_mul {η : ι → ℂ} {C : ℝ} {ξ : L2 ι} (h : ∀ i, ‖η i‖ ≤ C * ‖ξ i‖) :
    Memℓp η 2 := by
  refine memℓp_gen (((lp.memℓp ξ).summable two_pos_toReal).mul_left (C ^ (2 : ℝ≥0∞).toReal)
    |>.of_nonneg_of_le (fun i => by positivity) fun i => ?_)
  by_cases hC : 0 ≤ C
  · rw [← Real.mul_rpow hC (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (h i) two_pos_toReal.le
  · have h0 : ‖η i‖ = 0 := le_antisymm
      ((h i).trans (mul_nonpos_of_nonpos_of_nonneg (not_le.mp hC).le (norm_nonneg _))) (norm_nonneg _)
    rw [h0, Real.zero_rpow two_pos_toReal.ne']
    have h2 : C ^ (2 : ℝ≥0∞).toReal = C ^ 2 := by norm_num
    rw [h2]
    positivity

theorem norm_C0_apply_le (f : C₀(Y, ℂ)) (y : Y) : ‖f y‖ ≤ ‖f‖ :=
  f.toBCF.norm_coe_le_norm y

theorem norm_C0_mul_le (pos : ι → Y) (f : C₀(Y, ℂ)) (ξ : L2 ι) (i : ι) :
    ‖f (pos i) * ξ i‖ ≤ ‖f‖ * ‖ξ i‖ := by
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right (norm_C0_apply_le f _) (norm_nonneg _)

/-- The function `i ↦ f(pos i) ξ(i)` is square summable. -/
theorem memℓp_C0_mul (pos : ι → Y) (f : C₀(Y, ℂ)) (ξ : L2 ι) : Memℓp (fun i => f (pos i) * ξ i) 2 :=
  memℓp_mul (norm_C0_mul_le pos f ξ)

/-- Multiplication by `f ∈ C₀(Y)` on `ℓ²(ι)` as a linear map: `(f ξ)(i) = f(pos i) ξ(i)`. -/
def mulLin (pos : ι → Y) (f : C₀(Y, ℂ)) : L2 ι →ₗ[ℂ] L2 ι where
  toFun ξ := ⟨fun i => f (pos i) * ξ i, memℓp_C0_mul pos f ξ⟩
  map_add' _ _ := lp.ext (funext fun _ => mul_add _ _ _)
  map_smul' _ _ := lp.ext (funext fun _ => mul_left_comm _ _ _)

/-- Used in the definition of `mulOp`: multiplication by `f` is bounded by the norm of `f`. -/
theorem norm_mulLin_le (pos : ι → Y) (f : C₀(Y, ℂ)) (ξ : L2 ι) : ‖mulLin pos f ξ‖ ≤ ‖f‖ * ‖ξ‖ := by
  refine lp.norm_le_of_forall_sum_le two_pos_toReal (by positivity) fun F => ?_
  rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  calc ∑ i ∈ F, ‖f (pos i) * ξ i‖ ^ (2 : ℝ≥0∞).toReal
      ≤ ∑ i ∈ F, ‖f‖ ^ (2 : ℝ≥0∞).toReal * ‖ξ i‖ ^ (2 : ℝ≥0∞).toReal := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
        exact Real.rpow_le_rpow (norm_nonneg _) (norm_C0_mul_le pos f ξ i) two_pos_toReal.le
    _ ≤ ‖f‖ ^ (2 : ℝ≥0∞).toReal * ‖ξ‖ ^ (2 : ℝ≥0∞).toReal := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (lp.sum_rpow_le_norm_rpow two_pos_toReal ξ F) (by positivity)

/-- The action of `f ∈ C₀(Y)` on `ℓ²(ι)`: `(f ξ)(i) = f(pos i) ξ(i)`, as a bounded operator. -/
def mulOp (pos : ι → Y) (f : C₀(Y, ℂ)) : L2 ι →L[ℂ] L2 ι :=
  (mulLin pos f).mkContinuous ‖f‖ (norm_mulLin_le pos f)

variable {pos : ι → Y}

theorem mulOp_apply (f : C₀(Y, ℂ)) (ξ : L2 ι) (i : ι) : mulOp pos f ξ i = f (pos i) * ξ i := rfl

theorem mulOp_delta (f : C₀(Y, ℂ)) (j : ι) : mulOp pos f (delta j) = f (pos j) • delta j := by
  refine lp.ext (funext fun i => ?_)
  change f (pos i) * delta j i = f (pos j) * delta j i
  by_cases h : i = j
  · rw [h]
  · rw [delta_ne h, mul_zero, mul_zero]

theorem entry_mulOp_comp (f₁ f₂ : C₀(Y, ℂ)) (T : L2 ι →L[ℂ] L2 ι) (i j : ι) :
    entry (mulOp pos f₁ ∘L T ∘L mulOp pos f₂) i j = f₁ (pos i) * (f₂ (pos j) * entry T i j) := by
  rw [entry, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, mulOp_delta, map_smul]
  rfl

theorem adjoint_mulOp (f : C₀(Y, ℂ)) : adjoint (mulOp pos f) = mulOp pos (star f) := by
  refine ext_entry fun i j => ?_
  rw [entry_adjoint, entry, entry, mulOp_apply, mulOp_apply]
  change starRingEnd ℂ (f (pos j) * delta i j) = starRingEnd ℂ (f (pos i)) * delta j i
  by_cases h : i = j
  · rw [h, delta_self, mul_one, mul_one]
  · rw [delta_ne h, delta_ne (Ne.symm h), mul_zero, mul_zero, map_zero]

/-- The support of an operator `T`: the complement of the set of the pairs `(y, z)` for which there are
`f₁, f₂ ∈ C₀(Y)` with `f₁(y) ≠ 0`, `f₂(z) ≠ 0` and `f₁ T f₂ = 0`. -/
def supp (pos : ι → Y) (T : L2 ι →L[ℂ] L2 ι) : Set (Y × Y) :=
  {p | ∃ f₁ f₂ : C₀(Y, ℂ), f₁ p.1 ≠ 0 ∧ f₂ p.2 ≠ 0 ∧ mulOp pos f₁ ∘L T ∘L mulOp pos f₂ = 0}ᶜ

/-- The metric propagation of `T`: the supremum of `d(y, z)` over the support, in `[0, ∞]`. -/
def metricProp (pos : ι → Y) (T : L2 ι →L[ℂ] L2 ι) : ℝ≥0∞ := ⨆ p ∈ supp pos T, edist p.1 p.2

/-- `T` is locally compact: `f T` and `T f` are compact operators for every `f ∈ C₀(Y)`. -/
def IsLocCompact (pos : ι → Y) (T : L2 ι →L[ℂ] L2 ι) : Prop :=
  ∀ f : C₀(Y, ℂ), IsCompactOperator (mulOp pos f ∘L T) ∧ IsCompactOperator (T ∘L mulOp pos f)

theorem exists_bump [LocallyCompactSpace Y] {y : Y} {W : Set Y} (hW : IsOpen W) (hy : y ∈ W) :
    ∃ f : C₀(Y, ℂ), f y ≠ 0 ∧ ∀ x ∉ W, f x = 0 := by
  obtain ⟨f, h1, h2, h3, -⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := y))
    hW.isClosed_compl (Set.disjoint_singleton_left.mpr fun h => h hy)
  have hc : HasCompactSupport fun x => (f x : ℂ) := h3.comp_left (g := fun r : ℝ => (r : ℂ)) rfl
  refine ⟨⟨⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩,
    hc.is_zero_at_infty⟩, ?_, fun x hx => ?_⟩
  · change (f y : ℂ) ≠ 0
    rw [h1 rfl]; simp
  · change (f x : ℂ) = 0
    rw [h2 hx]; simp

/-- The support is the closure of the set of the places of the nonzero matrix coefficients. -/
theorem supp_eq_closure [LocallyCompactSpace Y] (T : L2 ι →L[ℂ] L2 ι) :
    supp pos T = closure {p | ∃ i j, (pos i, pos j) = p ∧ entry T i j ≠ 0} := by
  ext ⟨y, z⟩
  constructor
  · intro hp
    by_contra hcl
    refine hp ?_
    obtain ⟨W₁, W₂, hW₁, hW₂, hy, hz, hW⟩ := isOpen_prod_iff.mp isClosed_closure.isOpen_compl y z hcl
    obtain ⟨f₁, h1, h1'⟩ := exists_bump hW₁ hy
    obtain ⟨f₂, h2, h2'⟩ := exists_bump hW₂ hz
    refine ⟨f₁, f₂, h1, h2, ext_entry fun i j => ?_⟩
    rw [entry_mulOp_comp, entry_zero]
    by_cases hi : pos i ∈ W₁
    · by_cases hj : pos j ∈ W₂
      · have h3 : entry T i j = 0 := by
          by_contra h4
          exact hW (Set.mk_mem_prod hi hj) (subset_closure ⟨i, j, rfl, h4⟩)
        rw [h3, mul_zero, mul_zero]
      · rw [h2' _ hj, zero_mul, mul_zero]
    · rw [h1' _ hi, zero_mul]
  · rintro hcl ⟨f₁, f₂, h1, h2, h3⟩
    have ho : IsOpen {p : Y × Y | f₁ p.1 ≠ 0 ∧ f₂ p.2 ≠ 0} :=
      (isOpen_ne_fun (f₁.continuous.comp continuous_fst) continuous_const).inter
        (isOpen_ne_fun (f₂.continuous.comp continuous_snd) continuous_const)
    obtain ⟨-, ⟨h4, h5⟩, i, j, rfl, h6⟩ := mem_closure_iff.mp hcl _ ho ⟨h1, h2⟩
    have h7 := entry_mulOp_comp (pos := pos) f₁ f₂ T i j
    rw [h3, entry_zero] at h7
    exact mul_ne_zero h4 (mul_ne_zero h5 h6) h7.symm

theorem mem_supp_of_entry [LocallyCompactSpace Y] {T : L2 ι →L[ℂ] L2 ι} {i j : ι}
    (h : entry T i j ≠ 0) : (pos i, pos j) ∈ supp pos T := by
  rw [supp_eq_closure]
  exact subset_closure ⟨i, j, rfl, h⟩

/-- The metric propagation is at most `r` iff all nonzero coefficients are at distance at most `r`. -/
theorem metricProp_le_iff [LocallyCompactSpace Y] {T : L2 ι →L[ℂ] L2 ι} {r : ℝ≥0∞} :
    metricProp pos T ≤ r ↔ ∀ i j, entry T i j ≠ 0 → edist (pos i) (pos j) ≤ r := by
  rw [metricProp, iSup₂_le_iff]
  constructor
  · intro h i j hij
    exact h _ (mem_supp_of_entry hij)
  · intro h
    have hc : IsClosed {p : Y × Y | edist p.1 p.2 ≤ r} :=
      isClosed_le (continuous_fst.edist continuous_snd) continuous_const
    rw [supp_eq_closure]
    refine closure_minimal ?_ hc
    rintro _ ⟨i, j, rfl, hij⟩
    exact h i j hij

theorem edist_le_metricProp [LocallyCompactSpace Y] {T : L2 ι →L[ℂ] L2 ι} {i j : ι}
    (h : entry T i j ≠ 0) : edist (pos i) (pos j) ≤ metricProp pos T :=
  metricProp_le_iff.mp le_rfl i j h

section Algebra

variable [LocallyCompactSpace Y] {S T : L2 ι →L[ℂ] L2 ι}

theorem metricProp_zero : metricProp pos (0 : L2 ι →L[ℂ] L2 ι) = 0 :=
  le_antisymm (metricProp_le_iff.mpr fun _ _ h => absurd rfl h) bot_le

theorem metricProp_add_le : metricProp pos (S + T) ≤ metricProp pos S + metricProp pos T := by
  refine metricProp_le_iff.mpr fun i j h => ?_
  by_cases hS : entry S i j = 0
  · have hT : entry T i j ≠ 0 := fun hT => h (by rw [entry_add, hS, hT, add_zero])
    exact (edist_le_metricProp hT).trans le_add_self
  · exact (edist_le_metricProp hS).trans le_self_add

theorem metricProp_smul_le (c : ℂ) : metricProp pos (c • T) ≤ metricProp pos T :=
  metricProp_le_iff.mpr fun i j h =>
    edist_le_metricProp (right_ne_zero_of_mul (by rwa [entry_smul] at h))

theorem metricProp_comp_le : metricProp pos (S ∘L T) ≤ metricProp pos S + metricProp pos T := by
  refine metricProp_le_iff.mpr fun i j h => ?_
  obtain ⟨k, h1, h2⟩ := exists_of_entry_comp h
  exact (edist_triangle _ (pos k) _).trans
    (add_le_add (edist_le_metricProp h1) (edist_le_metricProp h2))

theorem entry_ne_of_adjoint {i j : ι} (h : entry (adjoint T) i j ≠ 0) : entry T j i ≠ 0 := by
  rw [entry_adjoint] at h
  exact fun h' => h (by rw [h', map_zero])

theorem metricProp_adjoint_le : metricProp pos (adjoint T) ≤ metricProp pos T :=
  metricProp_le_iff.mpr fun i j h => by
    rw [edist_comm]; exact edist_le_metricProp (entry_ne_of_adjoint h)

end Algebra

theorem IsLocCompact.zero : IsLocCompact pos (0 : L2 ι →L[ℂ] L2 ι) := fun f => by
  rw [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp]
  exact ⟨isCompactOperator_zero, isCompactOperator_zero⟩

variable {S T : L2 ι →L[ℂ] L2 ι}

theorem IsLocCompact.add (hS : IsLocCompact pos S) (hT : IsLocCompact pos T) :
    IsLocCompact pos (S + T) := fun f => by
  rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]
  exact ⟨(hS f).1.add (hT f).1, (hS f).2.add (hT f).2⟩

theorem IsLocCompact.smul (c : ℂ) (hT : IsLocCompact pos T) : IsLocCompact pos (c • T) := fun f => by
  rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]
  exact ⟨(hT f).1.smul c, (hT f).2.smul c⟩

theorem IsLocCompact.comp (hS : IsLocCompact pos S) (hT : IsLocCompact pos T) :
    IsLocCompact pos (S ∘L T) := fun f =>
  ⟨(hS f).1.comp_clm T, (hT f).2.clm_comp S⟩

theorem IsLocCompact.adjoint (hT : IsLocCompact pos T) :
    IsLocCompact pos (ContinuousLinearMap.adjoint T) := fun f => by
  have h1 := isCompactOperator_adjoint (hT (star f)).2
  have h2 := isCompactOperator_adjoint (hT (star f)).1
  rw [ContinuousLinearMap.adjoint_comp, adjoint_mulOp, star_star] at h1 h2
  exact ⟨h1, h2⟩

end Space

end

end BaumConnesCAT0.Loc

end

section

/-!
# Closures of *-subalgebras, and algebras of bounded functions

General facts on C*-algebras `A`, `B` that are used for the Roe algebra and for the localization algebra:

* `Clos S`: the norm closure of a *-subalgebra `S` of `A`. It is a C*-algebra.
* `closMap`: a homomorphism `A → B` that maps `S` into `T` gives a homomorphism `Clos S → Clos T`.
* `mapBCF`: a homomorphism `A → B` gives one from the bounded continuous functions with values in `A` to
  those with values in `B`.
* `uniformContinuous_mul`: a product of bounded, uniformly continuous functions is uniformly continuous.
-/

open scoped BoundedContinuousFunction

namespace BaumConnesCAT0.Loc

noncomputable section

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]

/-- Used in the definition of `closMap` and `mapBCF`: homomorphisms of C*-algebras are continuous. -/
theorem continuous_starHom (φ : A →⋆ₙₐ[ℂ] B) : Continuous φ :=
  AddMonoidHomClass.continuous_of_bound φ 1 fun x => by
    rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le φ x

/-- The norm closure of a *-subalgebra of a C*-algebra. -/
def Clos (S : NonUnitalStarSubalgebra ℂ A) : Type _ := S.topologicalClosure

instance (S : NonUnitalStarSubalgebra ℂ A) : NonUnitalCStarAlgebra (Clos S) :=
  NonUnitalStarSubalgebra.nonUnitalCStarAlgebra S.topologicalClosure
    (h_closed := S.isClosed_topologicalClosure)

/-- The inclusion of the closure into the C*-algebra. -/
def closIncl (S : NonUnitalStarSubalgebra ℂ A) : Clos S →⋆ₙₐ[ℂ] A :=
  { toFun x := x.1, map_smul' _ _ := rfl, map_zero' := rfl, map_add' _ _ := rfl, map_mul' _ _ := rfl, map_star' _ := rfl }

theorem closIncl_injective (S : NonUnitalStarSubalgebra ℂ A) : Function.Injective (closIncl S) :=
  Subtype.val_injective

theorem closIncl_mem (S : NonUnitalStarSubalgebra ℂ A) (x : Clos S) :
    closIncl S x ∈ closure (S : Set A) := x.2

/-- An element of the *-subalgebra as an element of its closure. -/
def toClos (S : NonUnitalStarSubalgebra ℂ A) (x : A) (hx : x ∈ S) : Clos S := ⟨x, subset_closure hx⟩

/-- The homomorphism of closures induced by a homomorphism that maps `S` into `T`. -/
def closMap (φ : A →⋆ₙₐ[ℂ] B) (S : NonUnitalStarSubalgebra ℂ A) (T : NonUnitalStarSubalgebra ℂ B)
    (h : ∀ x ∈ S, φ x ∈ T) : Clos S →⋆ₙₐ[ℂ] Clos T where
  toFun x := ⟨φ (closIncl S x), map_mem_closure (continuous_starHom φ) x.2 h⟩
  map_smul' c x := Subtype.ext (map_smul φ c (closIncl S x))
  map_zero' := Subtype.ext (map_zero φ)
  map_add' x y := Subtype.ext (map_add φ (closIncl S x) (closIncl S y))
  map_mul' x y := Subtype.ext (map_mul φ (closIncl S x) (closIncl S y))
  map_star' x := Subtype.ext (map_star φ (closIncl S x))

theorem closIncl_closMap (φ : A →⋆ₙₐ[ℂ] B) (S : NonUnitalStarSubalgebra ℂ A)
    (T : NonUnitalStarSubalgebra ℂ B) (h : ∀ x ∈ S, φ x ∈ T) (x : Clos S) :
    closIncl T (closMap φ S T h x) = φ (closIncl S x) := rfl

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

theorem mapBCF_apply (φ : A →⋆ₙₐ[ℂ] B) (a : X →ᵇ A) (x : X) : mapBCF X φ a x = φ (a x) := rfl

/-- Evaluation of bounded continuous functions at a point. -/
def evalBCF (A : Type*) [NonUnitalCStarAlgebra A] (x : X) : (X →ᵇ A) →⋆ₙₐ[ℂ] A :=
  { toFun a := a x, map_smul' _ _ := rfl, map_zero' := rfl, map_add' _ _ := rfl, map_mul' _ _ := rfl, map_star' _ := rfl }

theorem uniformContinuous_starHom (φ : A →⋆ₙₐ[ℂ] B) : UniformContinuous φ :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact NonUnitalStarAlgHom.norm_apply_le φ _).uniformContinuous

/-- The product of two bounded, uniformly continuous functions is uniformly continuous. -/
theorem uniformContinuous_mul {X : Type*} [PseudoMetricSpace X] {a b : X →ᵇ A}
    (ha : UniformContinuous a) (hb : UniformContinuous b) : UniformContinuous (a * b) := by
  rw [Metric.uniformContinuous_iff] at ha hb ⊢
  intro ε hε
  have hC : 0 < ‖a‖ + ‖b‖ + 1 := by positivity
  have hη : 0 < ε / (2 * (‖a‖ + ‖b‖ + 1)) := by positivity
  obtain ⟨δ, hδ, h7⟩ := ha _ hη
  obtain ⟨δ', hδ', h8⟩ := hb _ hη
  refine ⟨min δ δ', lt_min hδ hδ', fun {x y} hxy => ?_⟩
  have h9 := h7 (hxy.trans_le (min_le_left _ _))
  have h10 := h8 (hxy.trans_le (min_le_right _ _))
  rw [dist_eq_norm] at h9 h10 ⊢
  have h11 : (a * b) x - (a * b) y = a x * (b x - b y) + (a x - a y) * b y := by
    rw [BoundedContinuousFunction.mul_apply, BoundedContinuousFunction.mul_apply, mul_sub, sub_mul]
    abel
  have h12 : ‖a x * (b x - b y)‖ ≤ ‖a‖ * (ε / (2 * (‖a‖ + ‖b‖ + 1))) :=
    (norm_mul_le _ _).trans (mul_le_mul (a.norm_coe_le_norm x) h10.le (norm_nonneg _) (norm_nonneg _))
  have h13 : ‖(a x - a y) * b y‖ ≤ ε / (2 * (‖a‖ + ‖b‖ + 1)) * ‖b‖ :=
    (norm_mul_le _ _).trans (mul_le_mul h9.le (b.norm_coe_le_norm y) (norm_nonneg _) hη.le)
  have h14 : ‖a‖ * (ε / (2 * (‖a‖ + ‖b‖ + 1))) + ε / (2 * (‖a‖ + ‖b‖ + 1)) * ‖b‖
      = (‖a‖ + ‖b‖) / (‖a‖ + ‖b‖ + 1) * (ε / 2) := by field_simp
  have h15 : (‖a‖ + ‖b‖) / (‖a‖ + ‖b‖ + 1) * (ε / 2) ≤ 1 * (ε / 2) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_one hC]; linarith
  rw [h11]
  linarith [norm_add_le (a x * (b x - b y)) ((a x - a y) * b y)]

end

end BaumConnesCAT0.Loc

end

section

/-!
# The Roe algebra and the localization algebra of a Rips complex

This file has Definition B.1 of E. Guentner, R. Willett and G. Yu, *Dynamical complexity and controlled
operator K-theory*, Astérisque 451 (2024), pp. 67-68, for trivial coefficients `A = ℂ` and for the Rips
complexes `Y = P_s(Γ)`.

* The Hilbert space is `H_Y ⊗ H ⊗ ℓ²(Γ)` with `H_Y = ℓ²(Z_s × ℕ)` and `H = ℓ²(ℕ)`, written as
  `ℓ²((Z_s × ℕ) × ℕ × Γ)`. `C₀(P_s(Γ))` acts on `H_Y` by `(f ξ)(z, m) = f(z) ξ(z, m)`.
* `g ∈ Γ` acts by the unitary `δ_{(z, m)} ⊗ δ_n ⊗ δ_h ↦ δ_{(g z, m)} ⊗ δ_n ⊗ δ_{g h}`.
* `groupProp`: the `Γ`-propagation `sup {|g| : supp T ∩ (K × g K) ≠ ∅}`.
* `algRoe`: the *-algebra of the `Γ`-invariant, locally compact operators of finite `Γ`-propagation.
  `Roe`, the Roe algebra `C*(P_s(Γ))`, is its closure in the operator norm.
* `algLoc`: the *-algebra of the bounded, uniformly continuous functions `a : [0, ∞) → C*(P_s(Γ))` for which
  the `Γ`-propagation of `a(t)` is bounded independently of `t` and the metric propagation of `a(t)` tends to
  `0`. `LocRoe`, the localization algebra `C*_L(P_s(Γ))`, is its closure in the supremum norm.
* `evalZero`: evaluation at zero, `C*_L(P_s(Γ)) → C*(P_s(Γ))`.
* `roeMap`, `locMap`: the inclusions for `s ≤ t`.

*The choice of `H_Y`.* Definition B.1 allows every non-degenerate covariant representation `H_Y` of `C₀(Y)`
in which no nonzero function acts as a compact operator. Remark B.2 (iii) takes `ℓ²(Z_s)`, for `s` so large
that `P_s(Γ)` is not zero-dimensional. The factor `ℕ` in `Z_s × ℕ` makes the condition true for all `s ≥ 0`
and for the trivial group as well, see `Hypotheses.lean`. It changes nothing else: a bijection
`ℕ × ℕ → ℕ` turns `ℓ²(Z_s × ℕ) ⊗ ℓ²(ℕ)` into `ℓ²(Z_s) ⊗ ℓ²(ℕ)` and respects the two actions and the
inclusions for `s ≤ t`.
-/

open scoped NNReal ENNReal ZeroAtInfty Pointwise BoundedContinuousFunction Topology
open ContinuousLinearMap (adjoint)
open Filter

namespace BaumConnesCAT0.Loc

noncomputable section

variable {Γ : Type*} [Group Γ] (ℓ : LengthFunction Γ) (s : ℝ≥0)

/-! ## The Hilbert space and the action of `Γ` -/

/-- The index set `(Z_s × ℕ) × ℕ × Γ`, so that `ℓ²(Idx ℓ s) = H_Y ⊗ ℓ²(ℕ) ⊗ ℓ²(Γ)` with
`H_Y = ℓ²(Z_s × ℕ)`. -/
abbrev Idx : Type _ := (Rips.ratPoints ℓ s × ℕ) × ℕ × Γ

/-- The bounded operators on `ℓ²((Z_s × ℕ) × ℕ × Γ)`. -/
abbrev Bd : Type _ := L2 (Idx ℓ s) →L[ℂ] L2 (Idx ℓ s)

/-- The bounded operators on `ℓ²((Z_s × ℕ) × ℕ × Γ)` as a C*-algebra, with the operator norm. -/
def Op : Type _ := Bd ℓ s

instance : CStarAlgebra (Op ℓ s) := inferInstanceAs (CStarAlgebra (L2 (Idx ℓ s) →L[ℂ] L2 (Idx ℓ s)))

variable {ℓ s}

/-- The point of the Rips complex that belongs to an index. `C₀(P_s(Γ))` acts through it, so it acts on
the factor `H_Y = ℓ²(Z_s × ℕ)` only. -/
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

/-- The `Γ`-propagation of `T`: the supremum of `|g|` over all `g` with `supp T ∩ (K × g K) ≠ ∅`, where `K`
is the compact set `Rips.baseSet ℓ s`, with `Γ K = P_s(Γ)`. -/
def groupProp (T : Bd ℓ s) : ℕ∞ :=
  ⨆ g ∈ {g : Γ | (supp pt T ∩ Rips.baseSet ℓ s ×ˢ (g • Rips.baseSet ℓ s)).Nonempty}, (ℓ.len g : ℕ∞)

theorem rep_mul (g h : Γ) : (rep g ∘L rep h : Bd ℓ s) = rep (g * h) := by
  have h1 : (shift h).toEmbedding.trans (shift g).toEmbedding
      = (shift (g * h) : Idx ℓ s ≃ Idx ℓ s).toEmbedding := by
    refine Function.Embedding.ext fun i => ?_
    change shift g (shift h i) = shift (g * h) i
    simp [shift, mul_smul, mul_assoc]
  rw [rep, rep, rep, pushL_comp, h1]

theorem rep_one : (rep 1 : Bd ℓ s) = ContinuousLinearMap.id ℂ _ := by
  have h1 : (shift 1 : Idx ℓ s ≃ Idx ℓ s).toEmbedding = Function.Embedding.refl _ := by
    refine Function.Embedding.ext fun i => ?_
    change shift 1 i = i
    simp [shift]
  rw [rep, h1, pushL_refl]

theorem adjoint_rep (g : Γ) : adjoint (rep g : Bd ℓ s) = rep g⁻¹ := by
  have h1 : (shift g : Idx ℓ s ≃ Idx ℓ s).symm = shift g⁻¹ := Equiv.ext fun _ => rfl
  rw [rep, adjoint_pushL_equiv, h1, rep]

theorem rep_inv_comp (g : Γ) : (rep g⁻¹ ∘L rep g : Bd ℓ s) = ContinuousLinearMap.id ℂ _ := by
  rw [rep_mul, inv_mul_cancel, rep_one]

/-! ## Invariance -/

theorem IsInvariant.comm {T : Bd ℓ s} (hT : IsInvariant T) (g : Γ) : rep g ∘L T = T ∘L rep g := by
  have h : (rep g ∘L T ∘L rep g⁻¹) ∘L rep g = T ∘L rep g := by rw [hT g]
  rwa [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, rep_inv_comp,
    ContinuousLinearMap.comp_id] at h

theorem isInvariant_of_comm {T : Bd ℓ s} (hT : ∀ g : Γ, rep g ∘L T = T ∘L rep g) : IsInvariant T :=
  fun g => by
    rw [← ContinuousLinearMap.comp_assoc, hT g, ContinuousLinearMap.comp_assoc, rep_mul, mul_inv_cancel,
      rep_one, ContinuousLinearMap.comp_id]

theorem IsInvariant.entry_shift {T : Bd ℓ s} (hT : IsInvariant T) (g : Γ) (i j : Idx ℓ s) :
    entry T (shift g i) (shift g j) = entry T i j := by
  have h1 : T (delta (shift g j)) = rep g (T (delta j)) := by
    have h2 := DFunLike.congr_fun (hT.comm g) (delta j)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, rep, pushL_delta] at h2
    exact h2.symm
  rw [entry, h1]
  exact push_apply (shift g).toEmbedding _ i

theorem IsInvariant.zero : IsInvariant (0 : Bd ℓ s) :=
  isInvariant_of_comm fun g => by rw [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp]

theorem IsInvariant.add {S T : Bd ℓ s} (hS : IsInvariant S) (hT : IsInvariant T) :
    IsInvariant (S + T) := isInvariant_of_comm fun g => by
  rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, hS.comm, hT.comm]

theorem IsInvariant.smul (c : ℂ) {T : Bd ℓ s} (hT : IsInvariant T) : IsInvariant (c • T) :=
  isInvariant_of_comm fun g => by
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, hT.comm]

theorem IsInvariant.comp {S T : Bd ℓ s} (hS : IsInvariant S) (hT : IsInvariant T) :
    IsInvariant (S ∘L T) := isInvariant_of_comm fun g => by
  rw [← ContinuousLinearMap.comp_assoc, hS.comm, ContinuousLinearMap.comp_assoc, hT.comm,
    ContinuousLinearMap.comp_assoc]

theorem IsInvariant.adjoint {T : Bd ℓ s} (hT : IsInvariant T) :
    IsInvariant (ContinuousLinearMap.adjoint T) := isInvariant_of_comm fun g => by
  have h := congrArg ContinuousLinearMap.adjoint (hT.comm g⁻¹)
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, adjoint_rep, inv_inv] at h
  exact h.symm

theorem isClosed_isInvariant : IsClosed {T : Bd ℓ s | IsInvariant T} := by
  have h : {T : Bd ℓ s | IsInvariant T} = ⋂ g : Γ, {T | rep g ∘L T ∘L rep g⁻¹ = T} := by
    ext T; simp [IsInvariant]
  rw [h]
  refine isClosed_iInter fun g => isClosed_eq ?_ continuous_id
  exact continuous_const.clm_comp (continuous_id.clm_comp continuous_const)

/-! ## The `Γ`-propagation in terms of matrix coefficients

For an invariant operator the `Γ`-propagation is finite iff `d(a, b)` is bounded over all `a`, `b` in the
supports of points `y`, `z` with `T_{y,z} ≠ 0`. -/

/-- All `a`, `b` in the supports of points `y`, `z` with `T_{y,z} ≠ 0` satisfy `d(a, b) ≤ R`. -/
def GroupBound (T : Bd ℓ s) (R : ℕ) : Prop :=
  ∀ i j, entry T i j ≠ 0 → ∀ a ∈ (pt i).coord.support, ∀ b ∈ (pt j).coord.support,
    ℓ.len (a * b⁻¹) ≤ R

theorem groupBound_of_groupProp_le {T : Bd ℓ s} (hT : IsInvariant T) {R : ℕ}
    (h : groupProp T ≤ R) : GroupBound T R := by
  intro i j hij a ha b hb
  have h1 : entry T (shift a i) (shift a j) ≠ 0 := by rwa [hT.entry_shift]
  have h2 : (a • pt i, a • pt j) ∈ supp pt T := mem_supp_of_entry h1
  have h3 : a • pt j ∈ (a * b⁻¹) • Rips.baseSet ℓ s :=
    ⟨b • pt j, Rips.smul_mem_baseSet hb, by
      change (a * b⁻¹) • b • pt j = a • pt j
      rw [smul_smul, inv_mul_cancel_right]⟩
  have h4 : (ℓ.len (a * b⁻¹) : ℕ∞) ≤ groupProp T :=
    le_iSup₂ (f := fun (g : Γ) (_ : g ∈ {g : Γ | (supp pt T ∩ Rips.baseSet ℓ s ×ˢ
      (g • Rips.baseSet ℓ s)).Nonempty}) => (ℓ.len g : ℕ∞)) (a * b⁻¹)
      ⟨_, h2, Rips.smul_mem_baseSet ha, h3⟩
  exact_mod_cast h4.trans h

theorem GroupBound.groupProp_le {T : Bd ℓ s} {R : ℕ} (h : GroupBound T R) :
    groupProp T ≤ ((R + 2 * ⌊(s : ℝ)⌋₊ : ℕ) : ℕ∞) := by
  refine iSup₂_le fun g hg => ?_
  obtain ⟨⟨x, z⟩, hxz, hx, w, hw, hwz⟩ := hg
  obtain ⟨a, ha⟩ := x.support_nonempty
  obtain ⟨b, hb⟩ := z.support_nonempty
  have ho : IsOpen {p : Rips ℓ s × Rips ℓ s | p.1.coord a ≠ 0 ∧ p.2.coord b ≠ 0} :=
    (isOpen_ne_fun ((Rips.continuous_coord a).comp continuous_fst) continuous_const).inter
      (isOpen_ne_fun ((Rips.continuous_coord b).comp continuous_snd) continuous_const)
  rw [supp_eq_closure] at hxz
  obtain ⟨-, ⟨h1, h2⟩, i, j, rfl, h3⟩ :=
    mem_closure_iff.mp hxz _ ho ⟨Rips.mem_support.mp ha, Rips.mem_support.mp hb⟩
  have h4 := h i j h3 a (Rips.mem_support.mpr h1) b (Rips.mem_support.mpr h2)
  have h5 : ℓ.len a ≤ ⌊(s : ℝ)⌋₊ := Nat.le_floor (hx a ha)
  have h6 : ℓ.len (b * g) ≤ ⌊(s : ℝ)⌋₊ := by
    refine Nat.le_floor (hw (b * g) ?_)
    have hwz' : g • w = z := hwz
    rw [Rips.mem_support, ← Rips.smul_coord, hwz']
    exact Rips.mem_support.mp hb
  have h7 : ℓ.len b ≤ R + ⌊(s : ℝ)⌋₊ := by
    have h8 := ℓ.len_mul_le (a * b⁻¹)⁻¹ a
    rw [ℓ.len_inv, mul_inv_rev, inv_inv, inv_mul_cancel_right] at h8
    omega
  have h9 : ℓ.len g ≤ R + 2 * ⌊(s : ℝ)⌋₊ := by
    have h10 := ℓ.len_mul_le b⁻¹ (b * g)
    rw [ℓ.len_inv, inv_mul_cancel_left] at h10
    omega
  exact_mod_cast h9

theorem GroupBound.mono {T : Bd ℓ s} {R R' : ℕ} (h : GroupBound T R) (hR : R ≤ R') : GroupBound T R' :=
  fun i j hij a ha b hb => (h i j hij a ha b hb).trans hR

theorem GroupBound.zero (R : ℕ) : GroupBound (0 : Bd ℓ s) R := fun _ _ h => absurd rfl h

theorem GroupBound.add {S T : Bd ℓ s} {R R' : ℕ} (hS : GroupBound S R) (hT : GroupBound T R') :
    GroupBound (S + T) (R + R') := fun i j h a ha b hb => by
  by_cases h1 : entry S i j = 0
  · have h2 : entry T i j ≠ 0 := fun h2 => h (by rw [entry_add, h1, h2, add_zero])
    exact (hT i j h2 a ha b hb).trans (Nat.le_add_left _ _)
  · exact (hS i j h1 a ha b hb).trans (Nat.le_add_right _ _)

theorem GroupBound.smul (c : ℂ) {T : Bd ℓ s} {R : ℕ} (hT : GroupBound T R) : GroupBound (c • T) R :=
  fun i j h => hT i j (right_ne_zero_of_mul (by rwa [entry_smul] at h))

theorem GroupBound.comp {S T : Bd ℓ s} {R R' : ℕ} (hS : GroupBound S R) (hT : GroupBound T R') :
    GroupBound (S ∘L T) (R + R') := fun i j h a ha b hb => by
  obtain ⟨k, h1, h2⟩ := exists_of_entry_comp h
  obtain ⟨c, hc⟩ := (pt k).support_nonempty
  have h3 := ℓ.len_mul_le (a * c⁻¹) (c * b⁻¹)
  rw [mul_assoc, inv_mul_cancel_left] at h3
  exact h3.trans (add_le_add (hS i k h1 a ha c hc) (hT k j h2 c hc b hb))

theorem GroupBound.adjoint {T : Bd ℓ s} {R : ℕ} (hT : GroupBound T R) :
    GroupBound (ContinuousLinearMap.adjoint T) R := fun i j h a ha b hb => by
  have h1 := hT j i (entry_ne_of_adjoint h) b hb a ha
  rwa [← ℓ.len_inv, mul_inv_rev, inv_inv] at h1

theorem groupProp_lt_top_iff {T : Bd ℓ s} (hT : IsInvariant T) :
    groupProp T < ⊤ ↔ ∃ R, GroupBound T R := by
  constructor
  · intro h
    obtain ⟨R, hR⟩ := ENat.ne_top_iff_exists.mp h.ne
    exact ⟨R, groupBound_of_groupProp_le hT hR.ge⟩
  · rintro ⟨R, hR⟩
    exact hR.groupProp_le.trans_lt (ENat.natCast_lt_top _)

/-! ## The Roe algebra -/

variable (ℓ s)

/-- The set of all `Γ`-invariant, locally compact operators of finite `Γ`-propagation. -/
def roeSet : Set (Op ℓ s) := {T | IsInvariant T ∧ IsLocCompact pt T ∧ groupProp T < ⊤}

variable {ℓ s}

/-- Used in the definition of `algRoe`: the set contains zero. -/
theorem zero_mem_roeSet : (0 : Op ℓ s) ∈ roeSet ℓ s :=
  ⟨.zero, .zero, (groupProp_lt_top_iff .zero).mpr ⟨0, .zero 0⟩⟩

/-- Used in the definition of `algRoe`: the set is closed under sums. -/
theorem add_mem_roeSet {S T : Op ℓ s} (hS : S ∈ roeSet ℓ s) (hT : T ∈ roeSet ℓ s) :
    S + T ∈ roeSet ℓ s := by
  obtain ⟨h1, h2, h3⟩ := hS
  obtain ⟨h4, h5, h6⟩ := hT
  obtain ⟨R, hR⟩ := (groupProp_lt_top_iff h1).mp h3
  obtain ⟨R', hR'⟩ := (groupProp_lt_top_iff h4).mp h6
  exact ⟨h1.add h4, h2.add h5, (groupProp_lt_top_iff (h1.add h4)).mpr ⟨_, hR.add hR'⟩⟩

/-- Used in the definition of `algRoe`: the set is closed under products. -/
theorem mul_mem_roeSet {S T : Op ℓ s} (hS : S ∈ roeSet ℓ s) (hT : T ∈ roeSet ℓ s) :
    S * T ∈ roeSet ℓ s := by
  obtain ⟨h1, h2, h3⟩ := hS
  obtain ⟨h4, h5, h6⟩ := hT
  obtain ⟨R, hR⟩ := (groupProp_lt_top_iff h1).mp h3
  obtain ⟨R', hR'⟩ := (groupProp_lt_top_iff h4).mp h6
  exact ⟨h1.comp h4, h2.comp h5, (groupProp_lt_top_iff (h1.comp h4)).mpr ⟨_, hR.comp hR'⟩⟩

/-- Used in the definition of `algRoe`: the set is closed under scalar multiples. -/
theorem smul_mem_roeSet (c : ℂ) {T : Op ℓ s} (hT : T ∈ roeSet ℓ s) : c • T ∈ roeSet ℓ s := by
  obtain ⟨h1, h2, h3⟩ := hT
  obtain ⟨R, hR⟩ := (groupProp_lt_top_iff h1).mp h3
  exact ⟨h1.smul c, h2.smul c, (groupProp_lt_top_iff (h1.smul c)).mpr ⟨_, hR.smul c⟩⟩

/-- Used in the definition of `algRoe`: the set is closed under adjoints. -/
theorem star_mem_roeSet {T : Op ℓ s} (hT : T ∈ roeSet ℓ s) : star T ∈ roeSet ℓ s := by
  obtain ⟨h1, h2, h3⟩ := hT
  obtain ⟨R, hR⟩ := (groupProp_lt_top_iff h1).mp h3
  exact ⟨h1.adjoint, h2.adjoint, (groupProp_lt_top_iff h1.adjoint).mpr ⟨_, hR.adjoint⟩⟩

/-- Used in the definition of `algRoe`: the set contains `0` and is closed under sums, products, multiples and
adjoints. -/
theorem roeSet_rules : (0 : Op ℓ s) ∈ roeSet ℓ s ∧
    (∀ S ∈ roeSet ℓ s, ∀ T ∈ roeSet ℓ s, S + T ∈ roeSet ℓ s ∧ S * T ∈ roeSet ℓ s) ∧
    ∀ T ∈ roeSet ℓ s, (∀ c : ℂ, c • T ∈ roeSet ℓ s) ∧ star T ∈ roeSet ℓ s :=
  ⟨zero_mem_roeSet, fun _ hS _ hT => ⟨add_mem_roeSet hS hT, mul_mem_roeSet hS hT⟩,
    fun _ hT => ⟨fun c => smul_mem_roeSet c hT, star_mem_roeSet hT⟩⟩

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

theorem isInvariant_toOp (T : Roe ℓ s) : IsInvariant (toOp T) :=
  closure_minimal (s := (algRoe ℓ s : Set (Op ℓ s))) (fun _ h => h.1) isClosed_isInvariant
    (closIncl_mem (algRoe ℓ s) T)

theorem groupBound_toOp {T : Roe ℓ s} {R : ℕ} (h : groupProp (toOp T) ≤ R) : GroupBound (toOp T) R :=
  groupBound_of_groupProp_le (isInvariant_toOp T) h

/-! ## The localization algebra -/

variable (ℓ s)

/-- The set of all bounded, uniformly continuous functions `a : [0, ∞) → C*(P_s(Γ))` such that the
`Γ`-propagation of `a(t)` is bounded independently of `t` and the metric propagation of `a(t)` tends to `0`
as `t → ∞`. -/
def locSet : Set (ℝ≥0 →ᵇ Roe ℓ s) :=
  {a | UniformContinuous a ∧ (∃ R : ℕ, ∀ t, groupProp (toOp (a t)) ≤ R) ∧
    Tendsto (fun t => metricProp pt (toOp (a t))) atTop (𝓝 0)}

variable {ℓ s}

/-- Used in the definition of `algLoc`: the set contains zero. -/
theorem zero_mem_locSet : (0 : ℝ≥0 →ᵇ Roe ℓ s) ∈ locSet ℓ s := by
  refine ⟨uniformContinuous_const, ⟨_, fun t => (GroupBound.zero 0).groupProp_le⟩, ?_⟩
  have h : (fun t => metricProp pt (toOp ((0 : ℝ≥0 →ᵇ Roe ℓ s) t))) = fun _ => 0 :=
    funext fun t => metricProp_zero
  rw [h]
  exact tendsto_const_nhds

/-- Used in the definition of `algLoc`: the set is closed under sums. -/
theorem add_mem_locSet {a b : ℝ≥0 →ᵇ Roe ℓ s} (ha : a ∈ locSet ℓ s) (hb : b ∈ locSet ℓ s) :
    a + b ∈ locSet ℓ s := by
  obtain ⟨h1, ⟨R, h2⟩, h3⟩ := ha
  obtain ⟨h4, ⟨R', h5⟩, h6⟩ := hb
  refine ⟨h1.add h4,
    ⟨_, fun t => ((groupBound_toOp (h2 t)).add (groupBound_toOp (h5 t))).groupProp_le⟩, ?_⟩
  have h7 := h3.add h6
  rw [add_zero] at h7
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h7 (fun _ => bot_le)
    fun t => metricProp_add_le (S := toOp (a t)) (T := toOp (b t))

/-- Used in the definition of `algLoc`: the set is closed under products. -/
theorem mul_mem_locSet {a b : ℝ≥0 →ᵇ Roe ℓ s} (ha : a ∈ locSet ℓ s) (hb : b ∈ locSet ℓ s) :
    a * b ∈ locSet ℓ s := by
  obtain ⟨h1, ⟨R, h2⟩, h3⟩ := ha
  obtain ⟨h4, ⟨R', h5⟩, h6⟩ := hb
  refine ⟨uniformContinuous_mul h1 h4,
    ⟨_, fun t => ((groupBound_toOp (h2 t)).comp (groupBound_toOp (h5 t))).groupProp_le⟩, ?_⟩
  have h7 := h3.add h6
  rw [add_zero] at h7
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h7 (fun _ => bot_le)
    fun t => metricProp_comp_le (S := toOp (a t)) (T := toOp (b t))

/-- Used in the definition of `algLoc`: the set is closed under scalar multiples. -/
theorem smul_mem_locSet (c : ℂ) {a : ℝ≥0 →ᵇ Roe ℓ s} (ha : a ∈ locSet ℓ s) : c • a ∈ locSet ℓ s := by
  obtain ⟨h1, ⟨R, h2⟩, h3⟩ := ha
  refine ⟨h1.const_smul c, ⟨_, fun t => ((groupBound_toOp (h2 t)).smul c).groupProp_le⟩, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => bot_le)
    fun t => metricProp_smul_le (T := toOp (a t)) c

/-- Used in the definition of `algLoc`: the set is closed under adjoints. -/
theorem star_mem_locSet {a : ℝ≥0 →ᵇ Roe ℓ s} (ha : a ∈ locSet ℓ s) : star a ∈ locSet ℓ s := by
  obtain ⟨h1, ⟨R, h2⟩, h3⟩ := ha
  refine ⟨star_isometry.uniformContinuous.comp h1,
    ⟨_, fun t => (groupBound_toOp (h2 t)).adjoint.groupProp_le⟩, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => bot_le)
    fun t => metricProp_adjoint_le (T := toOp (a t))

/-- Used in the definition of `algLoc`: the set contains `0` and is closed under sums, products, multiples and
adjoints. -/
theorem locSet_rules : (0 : ℝ≥0 →ᵇ Roe ℓ s) ∈ locSet ℓ s ∧
    (∀ a ∈ locSet ℓ s, ∀ b ∈ locSet ℓ s, a + b ∈ locSet ℓ s ∧ a * b ∈ locSet ℓ s) ∧
    ∀ a ∈ locSet ℓ s, (∀ c : ℂ, c • a ∈ locSet ℓ s) ∧ star a ∈ locSet ℓ s :=
  ⟨zero_mem_locSet, fun _ ha _ hb => ⟨add_mem_locSet ha hb, mul_mem_locSet ha hb⟩,
    fun _ ha => ⟨fun c => smul_mem_locSet c ha, star_mem_locSet ha⟩⟩

variable (ℓ s)

/-- The *-algebra of all bounded, uniformly continuous functions `a : [0, ∞) → C*(P_s(Γ))` such that the
`Γ`-propagation of `a(t)` is bounded independently of `t` and the metric propagation of `a(t)` tends to `0`
as `t → ∞`. -/
def algLoc : NonUnitalStarSubalgebra ℂ (ℝ≥0 →ᵇ Roe ℓ s) :=
  { carrier := locSet ℓ s, zero_mem' := locSet_rules.1, add_mem' ha hb := (locSet_rules.2.1 _ ha _ hb).1,
    mul_mem' ha hb := (locSet_rules.2.1 _ ha _ hb).2, smul_mem' c _ ha := (locSet_rules.2.2 _ ha).1 c, star_mem' ha := (locSet_rules.2.2 _ ha).2 }

/-- The localization algebra `C*_L(P_s(Γ))`: the completion of `algLoc ℓ s` in the norm
`sup_t ‖a(t)‖`, that is, its closure in the bounded continuous functions `[0, ∞) → C*(P_s(Γ))`. -/
def LocRoe : Type _ := Clos (algLoc ℓ s)

instance : NonUnitalCStarAlgebra (LocRoe ℓ s) :=
  inferInstanceAs (NonUnitalCStarAlgebra (Clos (algLoc ℓ s)))

/-- An element of the localization algebra as a function `[0, ∞) → C*(P_s(Γ))`. -/
def toPath : LocRoe ℓ s →⋆ₙₐ[ℂ] (ℝ≥0 →ᵇ Roe ℓ s) := closIncl (algLoc ℓ s)

/-- Evaluation at zero, `C*_L(P_s(Γ)) → C*(P_s(Γ))`, `a ↦ a(0)`. -/
def evalZero : LocRoe ℓ s →⋆ₙₐ[ℂ] Roe ℓ s := (evalBCF (Roe ℓ s) (0 : ℝ≥0)).comp (toPath ℓ s)

variable {ℓ s}

/-! ## The inclusions for `s ≤ t` -/

variable {t u : ℝ≥0}

/-- The map `((z, m), n, g) ↦ ((z, m), n, g)` from `(Z_s × ℕ) × ℕ × Γ` to `(Z_t × ℕ) × ℕ × Γ`. -/
def inclFun (h : s ≤ t) (i : Idx ℓ s) : Idx ℓ t :=
  ((⟨Rips.incl h i.1.1.1, Rips.incl_mem_ratPoints h i.1.1.2⟩, i.1.2), i.2)

/-- Used in the definition of `inclIdx`: the inclusion of the index sets is injective. -/
theorem inclFun_injective (h : s ≤ t) : Function.Injective (inclFun (ℓ := ℓ) h) := fun i j hij => by
  have h1 : Rips.incl h i.1.1.1 = Rips.incl h j.1.1.1 := congrArg (fun k => k.1.1.1) hij
  have h2 : i.1.2 = j.1.2 := congrArg (fun k => k.1.2) hij
  have h3 : i.2 = j.2 := congrArg (fun k => k.2) hij
  exact Prod.ext (Prod.ext (Subtype.ext ((Rips.isometry_incl h).injective h1)) h2) h3

/-- The inclusion `(Z_s × ℕ) × ℕ × Γ → (Z_t × ℕ) × ℕ × Γ`. -/
def inclIdx (h : s ≤ t) : Idx ℓ s ↪ Idx ℓ t := ⟨inclFun h, inclFun_injective h⟩

theorem pt_inclIdx (h : s ≤ t) (i : Idx ℓ s) : pt (inclIdx h i) = Rips.incl h (pt i) := rfl

/-- Restriction of functions from `P_t(Γ)` to `P_s(Γ)`. -/
def restrict (h : s ≤ t) (f : C₀(Rips ℓ t, ℂ)) : C₀(Rips ℓ s, ℂ) :=
  f.comp ⟨⟨Rips.incl h, (Rips.isometry_incl h).continuous⟩,
    (Rips.isClosedEmbedding_incl h).tendsto_cocompact⟩

theorem mulOp_comp_incl (h : s ≤ t) (f : C₀(Rips ℓ t, ℂ)) :
    mulOp pt f ∘L pushL (inclIdx (ℓ := ℓ) h) = pushL (inclIdx h) ∘L mulOp pt (restrict h f) := by
  refine ext_delta fun i => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, pushL_delta, mulOp_delta,
    mulOp_delta, map_smul, pushL_delta]
  rfl

theorem adjoint_incl_comp_mulOp (h : s ≤ t) (f : C₀(Rips ℓ t, ℂ)) :
    adjoint (pushL (inclIdx (ℓ := ℓ) h)) ∘L mulOp pt f
      = mulOp pt (restrict h f) ∘L adjoint (pushL (inclIdx h)) := by
  have h1 := congrArg ContinuousLinearMap.adjoint (mulOp_comp_incl h (star f))
  have h2 : star (restrict h (star f)) = restrict h f := by
    ext x : 1
    exact star_star (f (Rips.incl h x))
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, adjoint_mulOp, adjoint_mulOp,
    star_star, h2] at h1
  exact h1

theorem rep_comp_incl (h : s ≤ t) (g : Γ) :
    rep g ∘L pushL (inclIdx (ℓ := ℓ) h) = pushL (inclIdx h) ∘L rep g := by
  refine ext_delta fun i => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, pushL_delta, rep, rep, pushL_delta,
    pushL_delta, pushL_delta]
  rfl

theorem isInvariant_conj (h : s ≤ t) {T : Bd ℓ s} (hT : IsInvariant T) :
    IsInvariant (conj (inclIdx h) T) := by
  refine isInvariant_of_comm fun g => ?_
  have h1 := congrArg ContinuousLinearMap.adjoint (rep_comp_incl (ℓ := ℓ) h g⁻¹)
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, adjoint_rep, adjoint_rep,
    inv_inv] at h1
  rw [conj_apply]
  calc rep g ∘L pushL (inclIdx h) ∘L T ∘L adjoint (pushL (inclIdx h))
      = (rep g ∘L pushL (inclIdx h)) ∘L T ∘L adjoint (pushL (inclIdx h)) := rfl
    _ = pushL (inclIdx h) ∘L (rep g ∘L T) ∘L adjoint (pushL (inclIdx h)) := by
        rw [rep_comp_incl]; rfl
    _ = pushL (inclIdx h) ∘L T ∘L (rep g ∘L adjoint (pushL (inclIdx h))) := by rw [hT.comm]; rfl
    _ = (pushL (inclIdx h) ∘L T ∘L adjoint (pushL (inclIdx h))) ∘L rep g := by rw [← h1]; rfl

theorem isLocCompact_conj (h : s ≤ t) {T : Bd ℓ s} (hT : IsLocCompact pt T) :
    IsLocCompact pt (conj (inclIdx h) T) := by
  intro f
  rw [conj_apply]
  constructor
  · have h1 : mulOp pt f ∘L pushL (inclIdx h) ∘L T ∘L adjoint (pushL (inclIdx h))
        = pushL (inclIdx h) ∘L (mulOp pt (restrict h f) ∘L T) ∘L adjoint (pushL (inclIdx h)) := by
      rw [← ContinuousLinearMap.comp_assoc, mulOp_comp_incl]; rfl
    rw [h1]
    exact ((hT (restrict h f)).1.comp_clm (adjoint (pushL (inclIdx h)))).clm_comp (pushL (inclIdx h))
  · have h1 : (pushL (inclIdx h) ∘L T ∘L adjoint (pushL (inclIdx h))) ∘L mulOp pt f
        = pushL (inclIdx h) ∘L (T ∘L mulOp pt (restrict h f)) ∘L adjoint (pushL (inclIdx h)) := by
      rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, adjoint_incl_comp_mulOp]; rfl
    rw [h1]
    exact ((hT (restrict h f)).2.comp_clm (adjoint (pushL (inclIdx h)))).clm_comp (pushL (inclIdx h))

theorem GroupBound.conj (h : s ≤ t) {T : Bd ℓ s} {R : ℕ} (hT : GroupBound T R) :
    GroupBound (conj (inclIdx h) T) R := by
  intro k l hkl a ha b hb
  obtain ⟨i, j, rfl, rfl, hij⟩ := exists_of_entry_conj hkl
  exact hT i j hij a ha b hb

theorem metricProp_conj_le (h : s ≤ t) (T : Bd ℓ s) :
    metricProp pt (Loc.conj (inclIdx h) T) ≤ metricProp pt T := by
  refine metricProp_le_iff.mpr fun k l hkl => ?_
  obtain ⟨i, j, rfl, rfl, hij⟩ := exists_of_entry_conj hkl
  rw [pt_inclIdx, pt_inclIdx, (Rips.isometry_incl h).edist_eq]
  exact edist_le_metricProp hij

/-- The homomorphism `T ↦ V T V*` on bounded operators, where `V` is the inclusion of the Hilbert space for
`s` into that for `t`. -/
def conjOp (ℓ : LengthFunction Γ) (h : s ≤ t) : Op ℓ s →⋆ₙₐ[ℂ] Op ℓ t := Loc.conj (inclIdx h)

/-- Used in the definition of `roeMap`: `T ↦ V T V*` maps the *-algebra for `s` into the one for `t`. -/
theorem conjOp_mem_algRoe (h : s ≤ t) (T : Op ℓ s) (hT : T ∈ algRoe ℓ s) : conjOp ℓ h T ∈ algRoe ℓ t := by
  obtain ⟨h1, h2, h3⟩ := hT
  obtain ⟨R, hR⟩ := (groupProp_lt_top_iff h1).mp h3
  exact ⟨isInvariant_conj h h1, isLocCompact_conj h h2,
    (groupProp_lt_top_iff (isInvariant_conj h h1)).mpr ⟨R, hR.conj h⟩⟩

/-- The inclusion `C*(P_s(Γ)) → C*(P_t(Γ))`, `T ↦ V T V*`. -/
def roeMap (ℓ : LengthFunction Γ) (h : s ≤ t) : Roe ℓ s →⋆ₙₐ[ℂ] Roe ℓ t :=
  closMap (conjOp ℓ h) (algRoe ℓ s) (algRoe ℓ t) (conjOp_mem_algRoe h)

theorem toOp_roeMap (h : s ≤ t) (T : Roe ℓ s) : toOp (roeMap ℓ h T) = conjOp ℓ h (toOp T) := rfl

/-- Used in the definition of `locMap`: applying `roeMap` to every `a(t)` maps the *-algebra for `s` into
the one for `t`. -/
theorem mapBCF_mem_algLoc (h : s ≤ t) (a : ℝ≥0 →ᵇ Roe ℓ s) (ha : a ∈ algLoc ℓ s) :
    mapBCF ℝ≥0 (roeMap ℓ h) a ∈ algLoc ℓ t := by
  obtain ⟨h1, ⟨R, h2⟩, h3⟩ := ha
  refine ⟨(uniformContinuous_starHom (roeMap ℓ h)).comp h1,
    ⟨_, fun x => ((groupBound_toOp (h2 x)).conj h).groupProp_le⟩, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => bot_le)
    fun x => metricProp_conj_le h (toOp (a x))

/-- The inclusion `C*_L(P_s(Γ)) → C*_L(P_t(Γ))`: apply `roeMap` to every `a(t)`. -/
def locMap (ℓ : LengthFunction Γ) (h : s ≤ t) : LocRoe ℓ s →⋆ₙₐ[ℂ] LocRoe ℓ t :=
  closMap (mapBCF ℝ≥0 (roeMap ℓ h)) (algLoc ℓ s) (algLoc ℓ t) (mapBCF_mem_algLoc h)

theorem toPath_locMap (h : s ≤ t) (a : LocRoe ℓ s) (x : ℝ≥0) :
    toPath ℓ t (locMap ℓ h a) x = roeMap ℓ h (toPath ℓ s a x) := rfl

theorem toOp_injective : Function.Injective (toOp : Roe ℓ s → Op ℓ s) := closIncl_injective _

theorem toPath_injective : Function.Injective (toPath ℓ s) := closIncl_injective _

theorem roeMap_refl_apply (T : Roe ℓ s) : roeMap ℓ (le_refl s) T = T :=
  toOp_injective (conj_refl (toOp T))

theorem roeMap_roeMap (h : s ≤ t) (h' : t ≤ u) (T : Roe ℓ s) :
    roeMap ℓ h' (roeMap ℓ h T) = roeMap ℓ (h.trans h') T :=
  toOp_injective (conj_conj (inclIdx h') (inclIdx h) (toOp T))

theorem roeMap_refl : roeMap ℓ (le_refl s) = NonUnitalStarAlgHom.id ℂ (Roe ℓ s) :=
  NonUnitalStarAlgHom.ext roeMap_refl_apply

theorem roeMap_comp (h : s ≤ t) (h' : t ≤ u) :
    (roeMap ℓ h').comp (roeMap ℓ h) = roeMap ℓ (h.trans h') :=
  NonUnitalStarAlgHom.ext (roeMap_roeMap h h')

theorem locMap_refl : locMap ℓ (le_refl s) = NonUnitalStarAlgHom.id ℂ (LocRoe ℓ s) :=
  NonUnitalStarAlgHom.ext fun a => toPath_injective
    (BoundedContinuousFunction.ext fun x => roeMap_refl_apply (toPath ℓ s a x))

theorem locMap_comp (h : s ≤ t) (h' : t ≤ u) :
    (locMap ℓ h').comp (locMap ℓ h) = locMap ℓ (h.trans h') :=
  NonUnitalStarAlgHom.ext fun a => toPath_injective
    (BoundedContinuousFunction.ext fun x => roeMap_roeMap h h' (toPath ℓ s a x))

/-- Evaluation at zero commutes with the inclusions. -/
theorem evalZero_comp_locMap (h : s ≤ t) :
    (evalZero ℓ t).comp (locMap ℓ h) = (roeMap ℓ h).comp (evalZero ℓ s) := rfl

end

end BaumConnesCAT0.Loc

end

section

/-!
# The reduced Baum-Connes conjecture

`ReducedBaumConnes Γ` is the reduced Baum-Connes conjecture with trivial coefficients for a countable
discrete group `Γ`, in the form of localization algebras: the map

`ε₀ : lim_{s → ∞} K_*(C*_L(P_s(Γ))) → lim_{s → ∞} K_*(C*(P_s(Γ)))`

that is induced by evaluation at zero is an isomorphism, for `* = 0` and `* = 1`. Here `P_s(Γ)` is the Rips
complex, `C*` the Roe algebra and `C*_L` the localization algebra.

Source: E. Guentner, R. Willett and G. Yu, *Dynamical complexity and controlled operator K-theory*,
Astérisque 451 (2024), Definition B.1 and Theorem B.3, pp. 67-71, with coefficients `A = ℂ`. Theorem B.3 says
that this map is identified with the Baum-Connes assembly map
`lim_{s → ∞} KK^Γ_*(C₀(P_s(Γ)), ℂ) → K_*(C*_r(Γ))`, for every countable discrete group, with or without
torsion. That theorem is not proved here.

The representation `H_Y` of Definition B.1 is `ℓ²(Z_s × ℕ)`, where `Z_s` is the set of the points of `P_s(Γ)`
with rational coordinates, see the part on the Roe algebra. That all hypotheses of Definition B.1 hold for it, for every
`s ≥ 0` and also for the trivial group, is proved in `Hypotheses.lean`. `Example.lean` shows that the algebras
are never zero.
-/

open scoped NNReal

namespace BaumConnesCAT0

open Loc KTheory

namespace Loc

noncomputable section

variable {Γ : Type*} [Group Γ] (ℓ : LengthFunction Γ)

/-- Used in the definition of `LimLoc₀`: the inclusions give a directed system. -/
instance directedSystem_locRoe₀ : DirectedSystem (fun s : ℝ≥0 => K₀ (LocRoe ℓ s)) fun _ _ h => K₀.map (locMap ℓ h) where
  map_self s x := by rw [locMap_refl, K₀.map_id]
  map_map _ _ _ h h' x := by rw [← K₀.map_comp, locMap_comp]

/-- Used in the definition of `LimRoe₀`: the inclusions give a directed system. -/
instance directedSystem_roe₀ : DirectedSystem (fun s : ℝ≥0 => K₀ (Roe ℓ s)) fun _ _ h => K₀.map (roeMap ℓ h) where
  map_self s x := by rw [roeMap_refl, K₀.map_id]
  map_map _ _ _ h h' x := by rw [← K₀.map_comp, roeMap_comp]

/-- Used in the definition of `LimLoc₁`: the inclusions give a directed system. -/
instance directedSystem_locRoe₁ : DirectedSystem (fun s : ℝ≥0 => K₁ (LocRoe ℓ s)) fun _ _ h => K₁.map (locMap ℓ h) where
  map_self s x := by rw [locMap_refl, K₁.map_id]
  map_map _ _ _ h h' x := by rw [← K₁.map_comp, locMap_comp]

/-- Used in the definition of `LimRoe₁`: the inclusions give a directed system. -/
instance directedSystem_roe₁ : DirectedSystem (fun s : ℝ≥0 => K₁ (Roe ℓ s)) fun _ _ h => K₁.map (roeMap ℓ h) where
  map_self s x := by rw [roeMap_refl, K₁.map_id]
  map_map _ _ _ h h' x := by rw [← K₁.map_comp, roeMap_comp]

/-- Evaluation at zero commutes with the inclusions, in `K₀`. -/
theorem evalZero_comm₀ (s t : ℝ≥0) (h : s ≤ t) (x : K₀ (LocRoe ℓ s)) :
    K₀.map (roeMap ℓ h) (K₀.map (evalZero ℓ s) x) = K₀.map (evalZero ℓ t) (K₀.map (locMap ℓ h) x) := by
  rw [← K₀.map_comp, ← K₀.map_comp, evalZero_comp_locMap]

/-- Evaluation at zero commutes with the inclusions, in `K₁`. -/
theorem evalZero_comm₁ (s t : ℝ≥0) (h : s ≤ t) (x : K₁ (LocRoe ℓ s)) :
    K₁.map (roeMap ℓ h) (K₁.map (evalZero ℓ s) x) = K₁.map (evalZero ℓ t) (K₁.map (locMap ℓ h) x) := by
  rw [← K₁.map_comp, ← K₁.map_comp, evalZero_comp_locMap]

/-- Used in the definitions of `assembly₀` and `assembly₁`: evaluation at zero commutes with the inclusions. -/
theorem evalZero_comm (s t : ℝ≥0) (h : s ≤ t) :
    (∀ x : K₀ (LocRoe ℓ s),
      K₀.map (roeMap ℓ h) (K₀.map (evalZero ℓ s) x) = K₀.map (evalZero ℓ t) (K₀.map (locMap ℓ h) x)) ∧
    ∀ x : K₁ (LocRoe ℓ s),
      K₁.map (roeMap ℓ h) (K₁.map (evalZero ℓ s) x) = K₁.map (evalZero ℓ t) (K₁.map (locMap ℓ h) x) :=
  ⟨evalZero_comm₀ ℓ s t h, evalZero_comm₁ ℓ s t h⟩

/-- `lim_{s → ∞} K₀(C*_L(P_s(Γ)))`. -/
abbrev LimLoc₀ : Type _ := DirectLimit (fun s : ℝ≥0 => K₀ (LocRoe ℓ s)) fun _ _ h => K₀.map (locMap ℓ h)

/-- `lim_{s → ∞} K₀(C*(P_s(Γ)))`. -/
abbrev LimRoe₀ : Type _ := DirectLimit (fun s : ℝ≥0 => K₀ (Roe ℓ s)) fun _ _ h => K₀.map (roeMap ℓ h)

/-- `lim_{s → ∞} K₁(C*_L(P_s(Γ)))`. -/
abbrev LimLoc₁ : Type _ := DirectLimit (fun s : ℝ≥0 => K₁ (LocRoe ℓ s)) fun _ _ h => K₁.map (locMap ℓ h)

/-- `lim_{s → ∞} K₁(C*(P_s(Γ)))`. -/
abbrev LimRoe₁ : Type _ := DirectLimit (fun s : ℝ≥0 => K₁ (Roe ℓ s)) fun _ _ h => K₁.map (roeMap ℓ h)

/-- Evaluation at zero in `K₀`, in the limit over the Rips complexes:
`ε₀ : lim K₀(C*_L(P_s(Γ))) → lim K₀(C*(P_s(Γ)))`. -/
def assembly₀ : LimLoc₀ ℓ →+ LimRoe₀ ℓ :=
  addLimMap (fun _ _ h => K₀.map (locMap ℓ h)) (fun _ _ h => K₀.map (roeMap ℓ h))
    (fun s => K₀.map (evalZero ℓ s)) fun s t h => (evalZero_comm ℓ s t h).1

/-- Evaluation at zero in `K₁`, in the limit over the Rips complexes:
`ε₀ : lim K₁(C*_L(P_s(Γ))) → lim K₁(C*(P_s(Γ)))`. The groups are written multiplicatively. -/
def assembly₁ : LimLoc₁ ℓ →* LimRoe₁ ℓ :=
  limMap (fun _ _ h => K₁.map (locMap ℓ h)) (fun _ _ h => K₁.map (roeMap ℓ h))
    (fun s => K₁.map (evalZero ℓ s)) fun s t h => (evalZero_comm ℓ s t h).2

end

end Loc

/-- The reduced Baum-Connes conjecture with trivial coefficients for the countable discrete group `Γ`: for
every proper length function on `Γ`, evaluation at zero is an isomorphism from
`lim_{s → ∞} K_*(C*_L(P_s(Γ)))` to `lim_{s → ∞} K_*(C*(P_s(Γ)))`, for `* = 0` and `* = 1`.

A countable group has a proper length function (`Loc.nonempty_lengthFunction` in the library), and by Theorem B.3 of
Guentner, Willett and Yu the statement for one of them is the usual conjecture. So it does not depend on the
length function. -/
def ReducedBaumConnes (Γ : Type*) [Group Γ] [Countable Γ] : Prop :=
  ∀ ℓ : LengthFunction Γ, Function.Bijective (assembly₀ ℓ) ∧ Function.Bijective (assembly₁ ℓ)

end BaumConnesCAT0

end

section

namespace BaumConnesCAT0

/-- The segment `[x, y]`: the points on which the triangle inequality is an equality. In a `CAT(0)` space this
is the geodesic segment. -/
def seg {X : Type*} [PseudoMetricSpace X] (x y : X) : Set X := {p | dist x p + dist p y = dist x y}

/-- `CAT(0)` spaces: any two points are joined by a geodesic, and for every point `x` on a geodesic side
`[q, r]` of a triangle `p, q, r` the distance from `p` to `x` is at most the distance in the Euclidean
comparison triangle, which Stewart's formula gives. -/
structure IsCAT0 (X : Type*) [MetricSpace X] : Prop where
  geodesic : ∀ x y : X, ∃ c : ℝ → X, c 0 = x ∧ c (dist x y) = y ∧
    ∀ s ∈ Set.Icc 0 (dist x y), ∀ t ∈ Set.Icc 0 (dist x y), dist (c s) (c t) = |s - t|
  comparison : ∀ p q r x : X, x ∈ seg q r →
    dist q r * dist p x ^ 2 ≤
      dist x r * dist p q ^ 2 + dist q x * dist p r ^ 2 - dist q x * dist x r * dist q r

universe u v

end BaumConnesCAT0

end

section

open scoped Matrix.Norms.L2Operator

namespace BaumConnesCAT0

/-- The scale factor `D(R) = (log log R)^{1/4}`. -/
noncomputable def scaleD (R : ℝ) : ℝ := Real.log (Real.log R) ^ (1 / 4 : ℝ)

/-- The operator `P_S T P_S`, where `P_S` is the projection of `ℓ²(W)` onto the coordinates in `S`. -/
noncomputable def compress {W : Type*} [Fintype W] [DecidableEq W] (S : Set W) (T : Matrix W W ℝ) :
    Matrix W W ℝ :=
  Matrix.diagonal (S.indicator 1) * T * Matrix.diagonal (S.indicator 1)

/-- Definition 2.2 (1) for given constants: every probability measure `π` on a finite set `Y` of diameter
at most `Δ` has a part `Y'` of positive measure and diameter at most `Δ / 4` whose closed
`2R`-neighbourhood in `Y` has measure at most `exp (C₂ R / (log R)²) π(Y')`. -/
def MHBound (X : Type*) [PseudoMetricSpace X] (β C₁ C₂ D₀ R₀ : ℝ) : Prop :=
  ∀ R : ℝ, R₀ ≤ R → ∀ Δ : ℝ, D₀ * scaleD R * R ≤ Δ → Δ ≤ C₁ * R ^ β →
  ∀ Y : Finset X, Y.Nonempty → Metric.diam (Y : Set X) ≤ Δ →
  ∀ π : X → ℝ, (∀ x ∈ Y, 0 ≤ π x) → ∑ x ∈ Y, π x = 1 →
  ∃ Y' ⊆ Y, 0 < ∑ x ∈ Y', π x ∧ Metric.diam (Y' : Set X) ≤ Δ / 4 ∧
    open Classical in
    ∑ x ∈ Y with x ∈ Metric.cthickening (2 * R) (Y' : Set X), π x ≤
      Real.exp (C₂ * R / Real.log R ^ 2) * ∑ x ∈ Y', π x

/-- Definition 2.2 (2) for given constants: for all `R ≥ R₀`, `D₀ D(R) R ≤ Δ ≤ C₁ R^β`, every finite nonempty
pseudometric space `W` with at most `exp (Ccard R^β)` points, every 1-Lipschitz map `ψ : W → X` whose image has
diameter at most `Δ`, and every entrywise nonnegative operator `T` of propagation at most `R`, there is a nonempty part
`W'` whose image has diameter at most `Δ / 3` and which keeps the norm of `T` up to `exp (- C₂ R / (log R)²)`. -/
def ODHBound (X : Type*) [PseudoMetricSpace X] (β C₁ Ccard C₂ D₀ R₀ : ℝ) : Prop :=
  ∀ R : ℝ, R₀ ≤ R → ∀ Δ : ℝ, D₀ * scaleD R * R ≤ Δ → Δ ≤ C₁ * R ^ β →
  ∀ (W : Type) [Fintype W] [DecidableEq W] [Nonempty W] [PseudoMetricSpace W],
    (Fintype.card W : ℝ) ≤ Real.exp (Ccard * R ^ β) →
  ∀ ψ : W → X, LipschitzWith 1 ψ → Metric.diam (Set.range ψ) ≤ Δ →
  ∀ T : Matrix W W ℝ, (∀ y x, 0 ≤ T y x) → (∀ y x, R < dist y x → T y x = 0) →
  ∃ W' : Set W, W'.Nonempty ∧ Metric.diam (ψ '' W') ≤ Δ / 3 ∧
    Real.exp (-(C₂ * R / Real.log R ^ 2)) * ‖T‖ ≤ ‖compress W' T‖

/-- A family of spaces that belongs uniformly to `C_ODH` (Definition 2.2 (3)). -/
def UniformODH {ι : Type*} (P : ι → Type*) [∀ i, PseudoMetricSpace (P i)] : Prop :=
  ∀ β C₁ Ccard : ℝ, 1 ≤ β → 1 ≤ C₁ → 1 ≤ Ccard →
    ∃ C₂ D₀ R₀ : ℝ, 0 < C₂ ∧ 1 ≤ D₀ ∧ 16 ≤ R₀ ∧ ∀ i, ODHBound (P i) β C₁ Ccard C₂ D₀ R₀

/-- The measure-halving class `C_MH` (Definition 2.2 (1)). -/
def MemMH (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ β C₁ : ℝ, 1 ≤ β → 1 ≤ C₁ →
    ∃ C₂ D₀ R₀ : ℝ, 0 < C₂ ∧ 1 ≤ D₀ ∧ 16 ≤ R₀ ∧ MHBound X β C₁ C₂ D₀ R₀

/-- The operator diameter-halving class `C_ODH` (Definition 2.2 (2)). -/
def MemODH (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ β C₁ Ccard : ℝ, 1 ≤ β → 1 ≤ C₁ → 1 ≤ Ccard →
    ∃ C₂ D₀ R₀ : ℝ, 0 < C₂ ∧ 1 ≤ D₀ ∧ 16 ≤ R₀ ∧ ODHBound X β C₁ Ccard C₂ D₀ R₀

end BaumConnesCAT0

end

section

namespace BaumConnesCAT0

variable {Γ ι : Type*} [Group Γ]

/-- The group `Γ` with the word metric of the generating family `P`. -/
def WordSpace (_ : Group.Generators Γ ι) : Type _ := Γ

noncomputable instance (P : Group.Generators Γ ι) : MetricSpace (WordSpace P) :=
  P.normedGroup.toMetricSpace

/-- A point of the metric space as an element of `Γ`. -/
def WordSpace.val {P : Group.Generators Γ ι} (g : WordSpace P) : Γ := g

/-- The subgroup `H` with the restriction of the word metric of `Γ`. -/
def SubgroupSpace (P : Group.Generators Γ ι) (H : Subgroup Γ) : Type _ := {g : WordSpace P // g.val ∈ H}

noncomputable instance (P : Group.Generators Γ ι) (H : Subgroup Γ) : MetricSpace (SubgroupSpace P H) :=
  inferInstanceAs (MetricSpace {g : WordSpace P // g.val ∈ H})

end BaumConnesCAT0

end

section

open Filter Topology
open scoped ENNReal

namespace BaumConnesCAT0

/-- The Hilbert space `ℓ²(Γ)`. -/
abbrev EllTwo (Γ : Type*) : Type _ := lp (fun _ : Γ => ℂ) 2

section regular
variable {Γ : Type*} [Group Γ]

theorem memℓp_translate (g : Γ) (ξ : EllTwo Γ) : Memℓp (fun x => ξ (g⁻¹ * x)) 2 := by
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hξ := (memℓp_gen_iff h2).1 (lp.memℓp ξ)
  exact (memℓp_gen_iff h2).2 (hξ.comp_injective (mul_right_injective g⁻¹))

/-- Used in the definition of `translate`: a translate of `ξ ∈ ℓ²(Γ)` belongs to `ℓ²(Γ)` and has the same norm. -/
theorem translate_rules (g : Γ) (ξ : EllTwo Γ) :
    ∃ h : Memℓp (fun x => ξ (g⁻¹ * x)) 2, ‖(⟨fun x => ξ (g⁻¹ * x), h⟩ : EllTwo Γ)‖ = ‖ξ‖ := by
  refine ⟨memℓp_translate g ξ, ?_⟩
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
  congr 1
  exact (Equiv.mulLeft g⁻¹).tsum_eq fun x => ‖ξ x‖ ^ (2 : ℝ≥0∞).toReal

/-- Left translation `(λ(g) ξ)(x) = ξ(g⁻¹ x)` on `ℓ²(Γ)`. -/
noncomputable def translate (g : Γ) : EllTwo Γ →ₗᵢ[ℂ] EllTwo Γ where
  toFun ξ := ⟨fun x => ξ (g⁻¹ * x), (translate_rules g ξ).fst⟩
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl
  norm_map' ξ := (translate_rules g ξ).snd

/-- The convolution operator `λ(f) = ∑ f(g) λ(g)` of a finitely supported function `f`, an element of the group
algebra `ℂ[Γ]`. -/
noncomputable def leftReg (f : Γ →₀ ℂ) : EllTwo Γ →L[ℂ] EllTwo Γ :=
  f.sum fun g c => c • (translate g).toContinuousLinearMap

end regular

section growth
variable {Γ ι : Type*} [Group Γ]

/-- The values `‖λ(f)‖` for `f` supported in the ball of radius `R` for the word length `w` of `P`, with
`‖f‖₂ = 1`. -/
def growthSet (P : Group.Generators Γ ι) (R : ℝ) : Set ℝ :=
  {t | ∃ f : Γ →₀ ℂ, (∀ g ∈ f.support, (P.wordLength g : ℝ) ≤ R) ∧ ∑ g ∈ f.support, ‖f g‖ ^ 2 = 1 ∧
    t = ‖leftReg f‖}

/-- The convolution norm growth function `C_w(R)`. For a finite generating family and `R ≥ 0` the supremum is
taken over a nonempty bounded set. For an infinite family it can be a supremum of an unbounded set, which Lean
sets to `0`, so every theorem below assumes that the family is finite. -/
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

/-- The conclusion of Peteranderl and Stadler, Proposition 5.7, at level `j = 0`, for the space `X`: there are
`K > 0`, `s₀ ≥ 1` and `α ∈ (0, 1]` such that every nonempty finite `F ⊆ X` has for every `s ≥ s₀` a partition
`v : F → ℝ^I` with `v i ≥ 0`, `∑ v i² = 1`, mesh at most `s`, and squared Lipschitz constant at most `K s^{-α}`.
The source proves this for spaces of finite asymptotic rank, and every proper cocompact `CAT(0)` space has finite
asymptotic rank (first paragraph of the proof of Corollary 2 there, with B. Kleiner, The local structure of length
spaces with curvature bounded above, Theorem C). -/
def HasPolynomialPartitions (X : Type*) [MetricSpace X] : Prop :=
  ∃ K s₀ α : ℝ, 0 < K ∧ 1 ≤ s₀ ∧ 0 < α ∧ α ≤ 1 ∧ ∀ F : Finset X, F.Nonempty → ∀ s : ℝ, s₀ ≤ s →
    ∃ (n : ℕ) (v : Fin n → X → ℝ), (∀ i, ∀ x ∈ F, 0 ≤ v i x) ∧ (∀ x ∈ F, ∑ i, v i x ^ 2 = 1) ∧
      (∀ i, ∀ x ∈ F, ∀ y ∈ F, 0 < v i x → 0 < v i y → dist x y ≤ s) ∧
      ∀ x ∈ F, ∀ y ∈ F, ∑ i, (v i x - v i y) ^ 2 ≤ K * s ^ (-α) * dist x y ^ 2

end BaumConnesCAT0

end

section

open Filter Topology

namespace BaumConnesCAT0

/-- A discrete group is amenable if it has almost invariant finite sets (Følner's condition). -/
def IsAmenableGroup (N : Type*) [Group N] : Prop :=
  ∀ (S : Finset N) (ε : ℝ), 0 < ε → ∃ F : Finset N, F.Nonempty ∧
    ∀ s ∈ S, (({x | x ∈ F ∧ s * x ∉ F} : Set N).ncard : ℝ) ≤ ε * F.card

/-- **Ma, Tiwari and Yu, Lemma 6.4.** Let `π : E → Q` be a surjective homomorphism of finitely generated groups with
amenable kernel `N`. Give `E` the word length of a finite generating family and `Q` the word length of its image. Suppose
that `log C_Q(R) = o(R)` and `log |N ∩ B_E(R)| = o(R)`, and that `Q` embeds in a discrete group `W` that acts properly and
cocompactly by isometries on a proper `CAT(0)` space. Then the reduced assembly map of `E` is an isomorphism. -/
def DecayCriterion.{u, v, w, x, y} : Prop :=
  ∀ (E : Type u) (Q : Type v) (W : Type w) (X : Type x) (ι : Type y) [Group E] [Countable E] [Group Q] [Group W]
    [MetricSpace X] [ProperSpace X] [MulAction W X] [Finite ι] (P : Group.Generators E ι) (π : E →* Q)
    (hπ : Function.Surjective π) (j : Q →* W), Function.Injective j → IsAmenableGroup π.ker → ZeroDecay (P.map π hπ) →
    Tendsto (fun R : ℝ => Real.log (Nat.card {n : E // n ∈ π.ker ∧ (P.wordLength n : ℝ) ≤ R}) / R) atTop (𝓝 0) →
    IsCAT0 X → IsGeometricAction W X → ReducedBaumConnes E

universe uΓ uX uι uE uκ

variable {Γ : Type uΓ} {ι : Type uι} {X : Type uX} [Group Γ] [Countable Γ] [Finite ι] [MetricSpace X] [ProperSpace X] [MulAction Γ X]

end BaumConnesCAT0

end

section

open Filter Topology Bundle
open scoped Manifold ContDiff Bundle

namespace BaumConnesCAT0

universe u v

/-- Some compact set meets every orbit of the isometry group. -/
def IsCocompactSpace (X : Type*) [MetricSpace X] : Prop :=
  ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : X ≃ᵢ X, g x ∈ K

end BaumConnesCAT0

end

section

open Filter Topology

namespace BaumConnesCAT0

/-- The data of an asymptotic cone of `X`: a non-principal ultrafilter on `ℕ`, base points, and scales that tend to
infinity. -/
structure ConeData (X : Type*) where
  ω : Ultrafilter ℕ
  nonprincipal : (ω : Filter ℕ) ≤ atTop
  base : ℕ → X
  scale : ℕ → ℝ
  pos : ∀ n, 0 < scale n
  tendsto : Tendsto scale atTop atTop

section cone
variable {X : Type*} [MetricSpace X]

/-- The asymptotic cone: sequences in `X` at bounded rescaled distance from the base points. Its metric is the limit of the
rescaled distances along the ultrafilter. Sequences at distance zero are not identified. -/
def Cone (D : ConeData X) : Type _ := {y : ℕ → X // ∃ C : ℝ, ∀ n, dist (D.base n) (y n) ≤ C * D.scale n}

/-- The rescaled distance along the sequences. -/
noncomputable def Cone.gap {D : ConeData X} (y z : Cone D) (n : ℕ) : ℝ := dist (y.1 n) (z.1 n) / D.scale n

theorem Cone.gap_nonneg {D : ConeData X} (y z : Cone D) (n : ℕ) : 0 ≤ y.gap z n := div_nonneg dist_nonneg (D.pos n).le

theorem Cone.exists_gap_le {D : ConeData X} (y z : Cone D) : ∃ C, ∀ n, y.gap z n ≤ C := by
  obtain ⟨C, hC⟩ := y.2
  obtain ⟨C', hC'⟩ := z.2
  refine ⟨C + C', fun n => ?_⟩
  rw [Cone.gap, div_le_iff₀ (D.pos n), add_mul]
  exact (dist_triangle_left _ _ (D.base n)).trans (add_le_add (hC n) (hC' n))

/-- The rescaled distances converge along the ultrafilter. -/
theorem Cone.exists_tendsto {D : ConeData X} (y z : Cone D) : ∃ a : ℝ, Tendsto (y.gap z) D.ω (𝓝 a) := by
  obtain ⟨C, hC⟩ := y.exists_gap_le z
  have h1 : (D.ω.map (y.gap z) : Filter ℝ) ≤ 𝓟 (Set.Icc 0 C) := by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    exact univ_mem' fun n => ⟨y.gap_nonneg z n, hC n⟩
  obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds _ h1
  exact ⟨a, by rwa [Ultrafilter.coe_map] at ha⟩

/-- The distance in the cone. -/
noncomputable def Cone.d {D : ConeData X} (y z : Cone D) : ℝ := (y.exists_tendsto z).choose

theorem Cone.tendsto_d {D : ConeData X} (y z : Cone D) : Tendsto (y.gap z) D.ω (𝓝 (y.d z)) :=
  (y.exists_tendsto z).choose_spec

/-- Used in the definition of the metric of the cone: the three rules of a pseudometric. -/
theorem Cone.d_rules (D : ConeData X) : (∀ y : Cone D, y.d y = 0) ∧ (∀ y z : Cone D, y.d z = z.d y) ∧
    ∀ x y z : Cone D, x.d z ≤ x.d y + y.d z := by
  refine ⟨fun y => ?_, fun y z => ?_, fun x y z => ?_⟩
  · refine tendsto_nhds_unique (y.tendsto_d y) ?_
    have h : y.gap y = fun _ => 0 := funext fun n => by rw [Cone.gap, dist_self, zero_div]
    rw [h]; exact tendsto_const_nhds
  · refine tendsto_nhds_unique (y.tendsto_d z) ?_
    have h : y.gap z = z.gap y := funext fun n => by rw [Cone.gap, Cone.gap, dist_comm]
    rw [h]; exact z.tendsto_d y
  · refine le_of_tendsto_of_tendsto' (x.tendsto_d z) ((x.tendsto_d y).add (y.tendsto_d z)) fun n => ?_
    rw [Cone.gap, Cone.gap, Cone.gap, ← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle _ _ _) (D.pos n).le

noncomputable instance (D : ConeData X) : PseudoMetricSpace (Cone D) :=
  { dist := Cone.d, dist_self := (Cone.d_rules D).1, dist_comm := (Cone.d_rules D).2.1, dist_triangle := (Cone.d_rules D).2.2 }

end cone

section cross
variable {Z : Type*} [PseudoMetricSpace Z]

/-- `c` is a line parallel to the line `γ`, with the same direction. -/
def IsParallelLine (γ c : ℝ → Z) : Prop := Isometry c ∧ ∃ C : ℝ, ∀ t, dist (c t) (γ t) ≤ C

/-- The distance of two parallel lines, as sets. The parallel set of a line `γ` in a `CAT(0)` space is the product of `ℝ`
with the cross-section `Y`, the points of `Y` are the lines parallel to `γ` up to translation, and this is the metric of
`Y`. -/
noncomputable def lineDist (c c' : ℝ → Z) : ℝ := ⨅ s : ℝ, dist (c 0) (c' s)

/-- The cross-section of the parallel set of `γ` is locally compact: every line `c` parallel to `γ` has a closed ball around
it in which every sequence has a convergent subsequence. -/
def HasLocallyCompactCrossSection (γ : ℝ → Z) : Prop :=
  ∀ c, IsParallelLine γ c → ∃ ε : ℝ, 0 < ε ∧ ∀ u : ℕ → ℝ → Z, (∀ k, IsParallelLine γ (u k) ∧ lineDist c (u k) ≤ ε) →
    ∃ c', IsParallelLine γ c' ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => lineDist (u (φ k)) c') atTop (𝓝 0)

end cross

section pieces
variable {X : Type*} [MetricSpace X]

/-- `q` is a nearest point of `P` to `x`. -/
def IsNearest (P : Set X) (x q : X) : Prop := q ∈ P ∧ ∀ p ∈ P, dist x q ≤ dist x p

/-- **(P2)** `P` is `D₁`-strongly contracting: the nearest points of a closed ball that is disjoint from `P` form a set of
diameter at most `D₁`. -/
def StronglyContracting (D₁ : ℝ) (P : Set X) : Prop :=
  ∀ (z : X) (r : ℝ), Disjoint (Metric.closedBall z r) P → ∀ x ∈ Metric.closedBall z r, ∀ y ∈ Metric.closedBall z r,
    ∀ q q', IsNearest P x q → IsNearest P y q' → dist q q' ≤ D₁

/-- **(P1*)** For `dist x y = 0.04 Δ` at admissible scales, only finitely many indices `i` have `P i` within `6 R + 9 D₁` of both endpoints `x` and `y`,
and their count is at most `exp (C₃ R / (log R)²)`. -/
def FellowTravelBound {I : Type*} (D₁ : ℝ) (P : I → Set X) : Prop :=
  ∀ β C₁ : ℝ, 1 ≤ β → 1 ≤ C₁ → ∃ C₃ R₀ : ℝ, 0 < C₃ ∧ ∀ R, R₀ ≤ R → ∀ Δ : ℝ, scaleD R * R ≤ Δ → Δ ≤ C₁ * R ^ β →
    ∀ x y : X, dist x y = 0.04 * Δ →
      {i | Metric.infDist x (P i) ≤ 6 * R + 9 * D₁ ∧ Metric.infDist y (P i) ≤ 6 * R + 9 * D₁}.Finite ∧
      ({i | Metric.infDist x (P i) ≤ 6 * R + 9 * D₁ ∧ Metric.infDist y (P i) ≤ 6 * R + 9 * D₁}.ncard : ℝ) ≤
        Real.exp (C₃ * R / Real.log R ^ 2)

/-- **(P3)** In every asymptotic cone every line whose parallel set has a cross-section that is not locally compact lies in
the ultralimit of a sequence of pieces: the points of the line are limits of points that lie in the pieces for almost all `n`. -/
def ConeLocalization {I : Type*} (P : I → Set X) : Prop :=
  ∀ (D : ConeData X) (γ : ℝ → Cone D), Isometry γ → ¬ HasLocallyCompactCrossSection γ →
    ∃ i : ℕ → I, ∀ t, ∃ y : Cone D, (∀ᶠ n in (D.ω : Filter ℕ), y.1 n ∈ P (i n)) ∧ dist (γ t) y = 0

/-- The bad set `B_m(Y; p)` of Proposition 3.1, with `L = m R`: the points `x` of `Y` in the band
`m R ≤ d(p, x) < (m + 1) R` for which the points at distance `L - 0.08 Δ` from `p` on the segments from `p` to the points of
`Y` in the ball of radius `4 R` around `x` are not covered by `exp (R / (log R)²)` balls of radius `R / (log R)²`. In a
`CAT(0)` space, when `0 ≤ L - 0.08 Δ` and `4 R ≤ 0.08 Δ` (for instance `Δ / 10 ≤ m R` and large admissible `R`), every
such segment has a unique point at distance `L - 0.08 Δ` from `p`, the radial projection to the ball of that radius. -/
def badSet (R Δ : ℝ) (Y : Set X) (p : X) (m : ℕ) : Set X :=
  {x | x ∈ Y ∧ m * R ≤ dist p x ∧ dist p x < (m + 1) * R ∧
    ¬ ∃ F : Finset X, (F.card : ℝ) ≤ Real.exp (R / Real.log R ^ 2) ∧ ∀ y ∈ Y, dist x y ≤ 4 * R →
      ∀ q ∈ seg p y, dist p q = m * R - 0.08 * Δ → ∃ z ∈ F, dist q z ≤ R / Real.log R ^ 2}

end pieces

end BaumConnesCAT0

end

section

namespace BaumConnesCAT0

universe u v

/-- A locally finite piecewise Euclidean polygonal complex of dimension at most two on the metric space `X`. The cells are
closed, `edge e` is a segment between two vertices, and `poly P` is a convex polygon in the plane with interior points, which the
chart of the cell `P` maps isometrically into `X`. Edges need not lie in a 2-cell. Every theorem also assumes that `X` is
`CAT(0)`, so that `seg` is the unique geodesic segment and the distance of `X` is the piecewise Euclidean one. -/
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

/-- `φ` is the unfolding of the 2-cell `P` across its boundary 1-cell `e` into the plane of the 2-cell `P'`: it agrees with the
gluing on `e`, and it maps `P` and `P'` to different sides of `e`. -/
def IsUnfolding (P P' : 𝒞.Cell) (e : 𝒞.Edge) (φ : ℂ ≃ᵃⁱ[ℝ] ℂ) : Prop :=
  P ≠ P' ∧ e ∈ 𝒞.bd P ∧ e ∈ 𝒞.bd P' ∧
    (∀ z ∈ 𝒞.poly P, 𝒞.chart P z ∈ 𝒞.edgeSet e → φ z ∈ 𝒞.poly P' ∧ 𝒞.chart P' (φ z) = 𝒞.chart P z) ∧
    Disjoint (φ '' interior (𝒞.poly P)) (interior (𝒞.poly P'))

/-- The flat directions `𝒜_flat(P)` of Definition 5.1: the smallest family of sets of unit vectors in the planes of the 2-cells
that contains both directions of every boundary 1-cell and is invariant under all unfoldings. -/
inductive FlatDir : 𝒞.Cell → ℂ → Prop
  | edge (P : 𝒞.Cell) (e : 𝒞.Edge) (z w : ℂ) : e ∈ 𝒞.bd P → z ∈ 𝒞.poly P → w ∈ 𝒞.poly P → z ≠ w → 𝒞.chart P z ∈ 𝒞.edgeSet e →
      𝒞.chart P w ∈ 𝒞.edgeSet e → FlatDir P ((‖w - z‖⁻¹ : ℝ) • (w - z))
  | unfold (P P' : 𝒞.Cell) (e : 𝒞.Edge) (φ : ℂ ≃ᵃⁱ[ℝ] ℂ) (u : ℂ) : 𝒞.IsUnfolding P P' e φ → FlatDir P u →
      FlatDir P' (φ.linearIsometryEquiv u)

/-- **Finite flat-edge holonomy** (Definition 5.1): every 2-cell has only finitely many flat directions. -/
def HasFiniteHolonomy : Prop := ∀ P, {u | 𝒞.FlatDir P u}.Finite

/-- The group preserves the vertices, the closed 1-cells and the closed 2-cells, and acts by affine isometries of the plane
on 2-cell charts; global isometry of the action on `X` is supplied separately by `IsGeometricAction`. -/
structure IsCellular (Γ : Type v) [Group Γ] [MulAction Γ X] : Prop where
  vertex : ∀ (g : Γ), ∀ x ∈ 𝒞.vertex, g • x ∈ 𝒞.vertex
  edge : ∀ (g : Γ) (e : 𝒞.Edge), ∃ e', (fun x => g • x) '' 𝒞.edgeSet e = 𝒞.edgeSet e'
  cell : ∀ (g : Γ) (P : 𝒞.Cell), ∃ (P' : 𝒞.Cell) (ψ : ℂ ≃ᵃⁱ[ℝ] ℂ), ψ '' 𝒞.poly P = 𝒞.poly P' ∧
    ∀ z ∈ 𝒞.poly P, g • 𝒞.chart P z = 𝒞.chart P' (ψ z)

end PolygonalComplex

end BaumConnesCAT0

end
