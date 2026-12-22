-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.DecayDefs

/-!
# Dyadic paths

A path with `2^l` vertices is stored as a pair of paths with `2^(l-1)` vertices. For a level `j` the path is cut
into blocks with `2^j` vertices. A quantity `q` of blocks, such as the dyadic midpoint or the group label, is
given for all levels at once, so that no block has to be moved between types.
-/

@[expose] public section

namespace BaumConnesCAT0

/-- Paths with `2^l` vertices in `V`. -/
def DPath (V : Type*) : ℕ → Type _
  | 0 => V
  | l + 1 => DPath V l × DPath V l

namespace DPath
variable {V : Type*}

noncomputable instance instFintype [Fintype V] : (l : ℕ) → Fintype (DPath V l)
  | 0 => inferInstanceAs (Fintype V)
  | l + 1 => letI := instFintype l; inferInstanceAs (Fintype (DPath V l × DPath V l))

/-- The first vertex. -/
def first : {l : ℕ} → DPath V l → V
  | 0, v => v
  | _ + 1, p => first p.1

/-- The last vertex. -/
def last : {l : ℕ} → DPath V l → V
  | 0, v => v
  | _ + 1, p => last p.2

/-- All vertices satisfy `Q`. -/
def All (Q : V → Prop) : {l : ℕ} → DPath V l → Prop
  | 0, v => Q v
  | _ + 1, p => All Q p.1 ∧ All Q p.2

/-- The image of a path under a map of the vertices. -/
def map {V' : Type*} (f : V → V') : {l : ℕ} → DPath V l → DPath V' l
  | 0, v => f v
  | _ + 1, p => (map f p.1, map f p.2)

/-- The dyadic midpoint of a path of points, for a midpoint map `mid`. -/
def center {X : Type*} (mid : X → X → X) (pt : V → X) : (l : ℕ) → DPath V l → X
  | 0, v => pt v
  | l + 1, p => mid (center mid pt l p.1) (center mid pt l p.2)

/-- The value of `q` on the first block of level `j`. (For paths shorter than a block: on the whole path.) -/
def firstQ {Y : Type*} (j : ℕ) (q : ∀ l, DPath V l → Y) : (l : ℕ) → DPath V l → Y
  | 0, p => q 0 p
  | l + 1, p => if l + 1 ≤ j then q (l + 1) p else firstQ j q l p.1

/-- The value of `q` on the last block of level `j`. -/
def lastQ {Y : Type*} (j : ℕ) (q : ∀ l, DPath V l → Y) : (l : ℕ) → DPath V l → Y
  | 0, p => q 0 p
  | l + 1, p => if l + 1 ≤ j then q (l + 1) p else lastQ j q l p.2

/-- The sum of `d (q B) (q B')` over all pairs of consecutive blocks `B, B'` of level `j`. -/
def chain {Y : Type*} (j : ℕ) (q : ∀ l, DPath V l → Y) (d : Y → Y → ℝ) : (l : ℕ) → DPath V l → ℝ
  | 0, _ => 0
  | l + 1, p => if l + 1 ≤ j then 0 else
      chain j q d l p.1 + chain j q d l p.2 + d (lastQ j q l p.1) (firstQ j q l p.2)

/-- The weight of a path: the product of the entries `A (x_{i+1}) (x_i)` over its steps. -/
def weight (A : Matrix V V ℝ) : {l : ℕ} → DPath V l → ℝ
  | 0, _ => 1
  | _ + 1, p => weight A p.1 * A (first p.2) (last p.1) * weight A p.2

end DPath

open DPath

/-- The matrix that sums over all blocks of level `j` with label `z`: its entry at `(x', x)` is the sum of the
weights of all blocks that start at `x` and have label `z`, each with one more step to `x'`. -/
noncomputable def blockMat {V G : Type*} [Fintype V] (A : Matrix V V ℝ) (j : ℕ) (lab : DPath V j → G) (z : G) :
    Matrix V V ℝ := fun x' x =>
  open Classical in
  ∑ p : DPath V j with first p = x ∧ lab p = z, weight A p * A x' (last p)

/-- `mid` chooses midpoints, with the inequality of Bruhat and Tits. -/
def IsMidpointMap {X : Type*} [PseudoMetricSpace X] (mid : X → X → X) : Prop :=
  ∀ x y z, dist z (mid x y) ^ 2 ≤ dist z x ^ 2 / 2 + dist z y ^ 2 / 2 - dist x y ^ 2 / 4

/-- The matrix of `P_W λ(f) P_W` for a function `f` with nonnegative real values. -/
def convMat {Γ : Type*} [Group Γ] (f : Γ →₀ ℂ) (W : Finset Γ) : Matrix W W ℝ :=
  fun y x => (f ((y : Γ) * (x : Γ)⁻¹)).re

/-- `f` takes only nonnegative real values. -/
def IsNonneg {Γ : Type*} (f : Γ →₀ ℂ) : Prop := ∀ g, 0 ≤ (f g).re ∧ (f g).im = 0

end BaumConnesCAT0
