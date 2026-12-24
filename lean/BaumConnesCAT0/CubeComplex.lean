-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.Median
public import BaumConnesCAT0.QuasiIsometry

/-!
# Theorem 4.4 (3): `CAT(0)` cube complexes

A cube complex is given as a metric space `X` with a chart `[0,1]^n → X` for every `n`-cube of its 1-skeleton. Points of
the complex are the same as weight functions on the vertices: the point with coordinates `p` in the cube `f` has at the
vertex `f a` the weight `∏ i, (p i or 1 - p i)`. So two charts give the same point exactly if the weights agree, which
says that two cubes meet in a common face, with the same coordinates.
-/

@[expose] public section

namespace BaumConnesCAT0

/-- The unit cube `[0,1]^n` in Euclidean space. -/
def unitCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {p | ∀ i, 0 ≤ p i ∧ p i ≤ 1}

/-- `f` lists the vertices of an `n`-cube of `G`: it is injective and sends the edges of the cube graph to edges. -/
def IsCube {V : Type*} (G : SimpleGraph V) {n : ℕ} (f : (Fin n → Bool) → V) : Prop :=
  Function.Injective f ∧ ∀ a b, (∃ i, a i ≠ b i ∧ ∀ j, j ≠ i → a j = b j) → G.Adj (f a) (f b)

open Classical in
/-- The weight at the vertex `v` of the point with coordinates `p` in the cube `f`. -/
noncomputable def cubeWeight {V : Type*} {n : ℕ} (f : (Fin n → Bool) → V) (p : EuclideanSpace ℝ (Fin n)) (v : V) : ℝ :=
  ∑ a : Fin n → Bool with f a = v, ∏ i, if a i then p i else 1 - p i

/-- `X` is a locally finite `CAT(0)` cube complex of dimension at most `d` and vertex degree at most `q` with 1-skeleton
`G` and charts `χ n f : [0,1]^n → X`. The charts are isometric for the Euclidean metric of the cube, they cover `X`, two
of them agree at a pair of points exactly if the weights on the vertices agree, and a compact set meets only finitely
many cubes. -/
structure IsCubeComplex (d q : ℕ) {X V : Type*} [MetricSpace X] (G : SimpleGraph V)
    (χ : ∀ n : ℕ, ((Fin n → Bool) → V) → EuclideanSpace ℝ (Fin n) → X) : Prop where
  proper : ProperSpace X
  cat0 : IsCAT0 X
  skeleton : IsCubeSkeleton d q G
  isometric : ∀ n f, IsCube G f → ∀ p ∈ unitCube n, ∀ p' ∈ unitCube n, dist (χ n f p) (χ n f p') = dist p p'
  cover : ∀ x : X, ∃ n f, IsCube G f ∧ ∃ p ∈ unitCube n, χ n f p = x
  glue : ∀ n f m g, IsCube G f → IsCube G g → ∀ p ∈ unitCube n, ∀ p' ∈ unitCube m,
    (χ n f p = χ m g p' ↔ ∀ v, cubeWeight f p v = cubeWeight g p' v)
  locallyFinite : ∀ K : Set X, IsCompact K →
    {v : V | ∃ n f, IsCube G f ∧ v ∈ Set.range f ∧ ∃ p ∈ unitCube n, χ n f p ∈ K}.Finite

/-! ### Helper lemmas -/

namespace CubeAux

open Filter Topology

/-- The weight of the vertex `a` of the unit cube at the point `p`. -/
noncomputable def vw {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) (a : Fin n → Bool) : ℝ :=
  ∏ i, if a i then p i else 1 - p i

theorem sum_prod_bool {n : ℕ} (F : Fin n → Bool → ℝ) :
    ∑ a : Fin n → Bool, ∏ i, F i (a i) = ∏ i, (F i true + F i false) := by
  classical
  have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool)) F
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  exact Finset.prod_congr rfl fun i _ => Fintype.sum_bool _

theorem sum_vw {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) : ∑ a, vw p a = 1 := by
  unfold vw
  rw [sum_prod_bool (fun i b => if b then p i else 1 - p i)]
  exact Finset.prod_eq_one fun i _ => by simp

theorem sum_vw_marg {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ∑ a, vw p a * (if a i then 1 else 0) = p i := by
  classical
  have h1 : ∀ a : Fin n → Bool, vw p a * (if a i then 1 else 0) =
      ∏ j, (fun j (b : Bool) => if b then p j else if j = i then 0 else 1 - p j) j (a j) := by
    intro a
    unfold vw
    cases hi : a i
    · simp only [Bool.false_eq_true, ite_false, mul_zero]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
    · simp only [ite_true, mul_one]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simp [hi]
      · simp [hj]
  rw [Finset.sum_congr rfl fun a _ => h1 a,
    sum_prod_bool fun j (b : Bool) => if b then p j else if j = i then 0 else 1 - p j]
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ i) h)]
  simp

theorem sum_vw_affine {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) (c : ℝ) (e : Fin n → ℝ) :
    ∑ a, vw p a * (c + ∑ i, if a i then e i else 0) = c + ∑ i, e i * p i := by
  have h1 : ∀ a : Fin n → Bool, vw p a * (c + ∑ i, if a i then e i else 0) =
      c * vw p a + ∑ i, e i * (vw p a * if a i then 1 else 0) := by
    intro a
    rw [mul_add, Finset.mul_sum, mul_comm c]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_add_distrib, ← Finset.mul_sum, sum_vw, mul_one,
    Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, sum_vw_marg]

section graph
variable {V : Type*} {G : SimpleGraph V}

/-- Opposite edges of a 4-cycle have the same change of the distance to `u`. -/
theorem dist_square (hG : G.Connected) (hm : IsMedian G) {x y z w : V} (hxy : G.Adj x y) (hwz : G.Adj w z)
    (hxw : G.Adj x w) (hyz : G.Adj y z) (hyw : y ≠ w) (hxz : x ≠ z) (u : V) :
    (G.dist u z : ℝ) - G.dist u w = G.dist u y - G.dist u x := by
  have hw : w ∈ half G x y := by
    change G.dist w x < G.dist w y
    have h1 : G.dist w x = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hxw.symm
    have h2 := dist_ne_of_adj hG hm hxy w
    have h3 : G.dist w y ≠ 0 := fun h0 => hyw ((hG.dist_eq_zero_iff).1 h0).symm
    omega
  have hz : z ∈ half G y x := by
    change G.dist z y < G.dist z x
    have h1 : G.dist z y = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hyz.symm
    have h2 := dist_ne_of_adj hG hm hxy z
    have h3 : G.dist z x ≠ 0 := fun h0 => hxz ((hG.dist_eq_zero_iff).1 h0).symm
    omega
  rcases mem_half_or hG hm hxy u with hu | hu
  · have h1 := dist_cross hG hm hxy hw hz hwz hu
    have h2 : G.dist u x < G.dist u y := hu
    have h3 := dist_adj_cases hG hm hxy u
    have h4 : G.dist u y = G.dist u x + 1 := by omega
    rw [h1, h4]; push_cast; ring
  · have h1 := dist_cross hG hm hxy.symm hz hw hwz.symm hu
    have h2 : G.dist u y < G.dist u x := hu
    have h3 := dist_adj_cases hG hm hxy u
    have h4 : G.dist u x = G.dist u y + 1 := by omega
    rw [h1, h4]; push_cast; ring

/-- On the vertices of a cube the distance to `u` is an affine function of the coordinates. -/
theorem dist_affine (hG : G.Connected) (hm : IsMedian G) {n : ℕ} {f : (Fin n → Bool) → V} (hf : IsCube G f)
    (u : V) : ∃ (c : ℝ) (e : Fin n → ℝ), (∀ i, e i ^ 2 = 1) ∧
      ∀ a, (G.dist u (f a) : ℝ) = c + ∑ i, if a i then e i else 0 := by
  classical
  let ind : Finset (Fin n) → Fin n → Bool := fun S i => decide (i ∈ S)
  have hind : ∀ S T, ind S = ind T → S = T := fun S T hST => by
    ext i
    have := congrFun hST i
    simpa [ind] using this
  have hadj : ∀ S i, i ∉ S → G.Adj (f (ind S)) (f (ind (insert i S))) := fun S i hi =>
    hf.2 _ _ ⟨i, by simp [ind, hi], fun j hj => by simp [ind, hj]⟩
  let g : Finset (Fin n) → ℝ := fun S => G.dist u (f (ind S))
  have key : ∀ S : Finset (Fin n), ∀ i ∉ S, g (insert i S) - g S = g {i} - g ∅ := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro i _; rfl
    | insert j S hj ih =>
      intro i hi
      have hij : i ≠ j := fun h0 => hi (h0 ▸ Finset.mem_insert_self _ _)
      have hiS : i ∉ S := fun h0 => hi (Finset.mem_insert_of_mem h0)
      rw [← ih i hiS]
      refine dist_square hG hm (hadj S i hiS) (hadj _ i hi) (hadj S j hj) ?_ ?_ ?_ u
      · rw [Finset.insert_comm]
        exact hadj _ j (by simp [hj, hij.symm])
      · intro h0
        have h1 := hind _ _ (hf.1 h0)
        have h2 : i ∈ insert j S := h1 ▸ Finset.mem_insert_self i S
        exact hi h2
      · intro h0
        have h1 := hind _ _ (hf.1 h0)
        exact hiS (h1 ▸ Finset.mem_insert_self i _)
  refine ⟨g ∅, fun i => g {i} - g ∅, fun i => ?_, fun a => ?_⟩
  · have h1 := hadj ∅ i (by simp)
    rcases dist_adj_cases hG hm h1 u with h2 | h2
    · have h3 : g {i} = g ∅ + 1 := by
        change ((G.dist u (f (ind (insert i ∅))) : ℕ) : ℝ) = (G.dist u (f (ind ∅)) : ℕ) + 1
        rw [h2]; push_cast; ring
      dsimp only
      rw [h3]; ring
    · have h3 : g ∅ = g {i} + 1 := by
        change ((G.dist u (f (ind ∅)) : ℕ) : ℝ) = (G.dist u (f (ind (insert i ∅))) : ℕ) + 1
        rw [h2]; push_cast; ring
      dsimp only
      rw [h3]; ring
  · have hsum : ∀ S : Finset (Fin n), g S = g ∅ + ∑ i ∈ S, (g {i} - g ∅) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert j S hj ih =>
        rw [Finset.sum_insert hj]
        have := key S j hj
        linarith
    have ha : a = ind (Finset.univ.filter fun i => a i = true) := by
      funext i; simp [ind]
    have h1 := hsum (Finset.univ.filter fun i => a i = true)
    rw [Finset.sum_filter] at h1
    rw [← h1]
    change (G.dist u (f a) : ℝ) = G.dist u (f (ind _))
    rw [← ha]

/-- The dimension of the cubes is bounded. -/
theorem dim_le {d q : ℕ} (hs : IsCubeSkeleton d q G) {n : ℕ} {f : (Fin n → Bool) → V} (hf : IsCube G f) :
    n ≤ d := by
  by_contra hlt
  have hlt : d + 1 ≤ n := by omega
  let ext : (Fin (d + 1) → Bool) → Fin n → Bool := fun a i => if h : i.1 < d + 1 then a ⟨i.1, h⟩ else false
  have hext : ∀ a (i : Fin (d + 1)), ext a ⟨i.1, i.2.trans_le hlt⟩ = a i := fun a i =>
    dite_eq_left i.2
  refine hs.dimension ⟨fun a => f (ext a), fun a b hab => ?_, ?_⟩
  · funext i
    rw [← hext a, ← hext b, hf.1 hab]
  · rintro a b ⟨i, hi, hj⟩
    refine hf.2 _ _ ⟨⟨i.1, i.2.trans_le hlt⟩, by rw [hext, hext]; exact hi, fun j hji => ?_⟩
    by_cases h : j.1 < d + 1
    · simp only [ext, h, dite_true]
      exact hj _ fun h0 => hji (Fin.ext (by rw [← h0]))
    · simp only [ext, h, dite_false]

end graph

/-! ### The line -/

theorem line_lipschitz {l K : ℝ} (hl : 0 ≤ l) (F : ℝ → ℝ)
    (hF : ∀ s ∈ Set.Icc 0 l, ∀ᶠ t in 𝓝[Set.Icc 0 l] s, |F s - F t| ≤ K * |s - t|) : |F 0 - F l| ≤ K * l := by
  have hcont : ContinuousOn F (Set.Icc 0 l) := by
    intro s hs
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (g := fun t => K * |s - t|) ?_ ?_)
    · filter_upwards [hF s hs] with t ht
      rw [dist_comm, Real.dist_eq]; exact ht
    · have h1 : Continuous fun t : ℝ => K * |s - t| := by fun_prop
      have h2 := h1.tendsto s
      simp only [sub_self, abs_zero, mul_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
  have hsub : Set.Icc 0 l ⊆ {t | |F 0 - F t| ≤ K * t} := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ (by simp) ?_
    · have h1 : ContinuousOn (fun t => |F 0 - F t| - K * t) (Set.Icc 0 l) := by fun_prop
      have h2 := h1.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (0 : ℝ)))
      convert h2 using 1
      ext t
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, sub_nonpos]
      exact and_comm
    · rintro x ⟨hx, hx0, hxl⟩ y hy
      have hle : 𝓝[>] x ≤ 𝓝[Set.Icc 0 l] x :=
        nhdsWithin_le_of_mem (mem_of_superset (Ioc_mem_nhdsGT hxl) fun t ht => ⟨hx0.trans ht.1.le, ht.2⟩)
      have hev : ∀ᶠ t in 𝓝[>] x, |F x - F t| ≤ K * |x - t| := hle (hF x ⟨hx0, hxl.le⟩)
      have hy' : ∀ᶠ t in 𝓝[>] x, t ∈ Set.Ioc x y := Ioc_mem_nhdsGT hy
      obtain ⟨t, ht1, ht2⟩ := (hev.and hy').exists
      refine ⟨t, ?_, ht2⟩
      have h1 : |F 0 - F x| ≤ K * x := hx
      have h2 : |x - t| = t - x := by rw [abs_sub_comm, abs_of_pos (sub_pos.2 ht2.1)]
      have h3 := abs_sub_le (F 0) (F x) (F t)
      change |F 0 - F t| ≤ K * t
      change |F x - F t| ≤ K * |x - t| at ht1
      rw [h2] at ht1
      linarith
  exact hsub ⟨hl, le_refl l⟩

/-! ### The unit cube -/

theorem isCompact_unitCube (n : ℕ) : IsCompact (unitCube n) := by
  have h1 : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have h2 := (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isCompact_preimage.2 h1
  convert h2 using 1
  ext p
  rw [Set.mem_preimage, Set.mem_univ_pi]
  rfl

/-- The corner of the unit cube with the coordinates `a`. -/
noncomputable def corner {n : ℕ} (a : Fin n → Bool) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => if a i then 1 else 0

theorem corner_apply {n : ℕ} (a : Fin n → Bool) (i : Fin n) : corner a i = if a i then 1 else 0 := rfl

theorem corner_mem {n : ℕ} (a : Fin n → Bool) : corner a ∈ unitCube n := fun i => by
  rw [corner_apply]; split_ifs <;> norm_num

theorem vw_corner {n : ℕ} (a b : Fin n → Bool) : vw (corner a) b = if b = a then 1 else 0 := by
  unfold vw
  split_ifs with h
  · subst h
    refine Finset.prod_eq_one fun i _ => ?_
    rw [corner_apply]
    cases b i <;> simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [corner_apply]
    revert hi
    cases a i <;> cases b i <;> simp

theorem dist_unitCube_le {n : ℕ} {p p' : EuclideanSpace ℝ (Fin n)} (hp : p ∈ unitCube n) (hp' : p' ∈ unitCube n) :
    dist p p' ≤ √n := by
  rw [EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, dist (p i) (p' i) ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        rw [Real.dist_eq, sq_abs]
        have h1 := hp i
        have h2 := hp' i
        nlinarith
    _ = n := by simp

section complex
variable {d q : ℕ} {X V : Type*} [MetricSpace X] {G : SimpleGraph V}
  {χ : ∀ n : ℕ, ((Fin n → Bool) → V) → EuclideanSpace ℝ (Fin n) → X}

theorem cubeWeight_eq {n : ℕ} [DecidableEq V] (f : (Fin n → Bool) → V) (p : EuclideanSpace ℝ (Fin n)) (v : V) :
    cubeWeight f p v = ∑ a, if f a = v then vw p a else 0 := by
  unfold cubeWeight vw
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr

theorem sum_weight {n : ℕ} (f : (Fin n → Bool) → V) (p : EuclideanSpace ℝ (Fin n)) (φ : V → ℝ) (S : Finset V)
    (hS : ∀ a, f a ∈ S) : ∑ a, vw p a * φ (f a) = ∑ v ∈ S, cubeWeight f p v * φ v := by
  classical
  simp_rw [cubeWeight_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a) (fun v _ hv => by rw [ite_eq_right hv.symm, zero_mul])
    (fun h => absurd (hS a) h)]
  simp

theorem glue_sum (h : IsCubeComplex d q G χ) {n m : ℕ} {f : (Fin n → Bool) → V} {g : (Fin m → Bool) → V}
    (hf : IsCube G f) (hg : IsCube G g) {p : EuclideanSpace ℝ (Fin n)} {p' : EuclideanSpace ℝ (Fin m)}
    (hp : p ∈ unitCube n) (hp' : p' ∈ unitCube m) (heq : χ n f p = χ m g p') (φ : V → ℝ) :
    ∑ a, vw p a * φ (f a) = ∑ a, vw p' a * φ (g a) := by
  classical
  have h1 := (h.glue n f m g hf hg p hp p' hp').1 heq
  rw [sum_weight f p φ (Finset.univ.image f ∪ Finset.univ.image g) (fun a => by simp),
    sum_weight g p' φ (Finset.univ.image f ∪ Finset.univ.image g) (fun a => by simp)]
  exact Finset.sum_congr rfl fun v _ => by rw [h1 v]

/-- A function on the vertices extends to the complex, affinely on the cubes. -/
theorem exists_extension (h : IsCubeComplex d q G χ) (φ : V → ℝ) :
    ∃ D : X → ℝ, ∀ n f, IsCube G f → ∀ p ∈ unitCube n, D (χ n f p) = ∑ a, vw p a * φ (f a) := by
  choose n f hf p hp hx using h.cover
  exact ⟨fun x => ∑ a, vw (p x) a * φ (f x a), fun m g hg p' hp' =>
    glue_sum h (hf _) hg (hp _) hp' (hx _) φ⟩

theorem isClosed_image (h : IsCubeComplex d q G χ) {n : ℕ} {f : (Fin n → Bool) → V} (hf : IsCube G f) :
    IsClosed (χ n f '' unitCube n) := by
  refine ((isCompact_unitCube n).image_of_continuousOn ?_).isClosed
  refine LipschitzOnWith.continuousOn (K := 1) (LipschitzOnWith.of_dist_le_mul fun p hp p' hp' => ?_)
  rw [h.isometric n f hf p hp p' hp', NNReal.coe_one, one_mul]

/-- Every point near `x` lies in a common cube with `x`. -/
theorem eventually_common (h : IsCubeComplex d q G χ) (x : X) :
    ∀ᶠ y in 𝓝 x, ∃ n f, IsCube G f ∧ ∃ p ∈ unitCube n, ∃ p' ∈ unitCube n, χ n f p = x ∧ χ n f p' = y := by
  have := h.proper
  have hS := h.locallyFinite (Metric.closedBall x 1) (isCompact_closedBall x 1)
  set S := {v : V | ∃ n f, IsCube G f ∧ v ∈ Set.range f ∧ ∃ p ∈ unitCube n, χ n f p ∈ Metric.closedBall x 1}
    with hSdef
  let I : Set (Σ n : ℕ, (Fin n → Bool) → V) :=
    {c | IsCube G c.2 ∧ ∃ p ∈ unitCube c.1, χ c.1 c.2 p ∈ Metric.closedBall x 1}
  have hI : I.Finite := by
    refine Set.Finite.subset (s := ⋃ n ∈ Set.Iic d, Sigma.mk n '' (Set.pi Set.univ fun _ => S))
      ((Set.finite_Iic d).biUnion fun n _ => (Set.Finite.pi fun _ => hS).image _) ?_
    rintro ⟨n, f⟩ ⟨hf, hp⟩
    simp only [Set.mem_iUnion]
    exact ⟨n, dim_le h.skeleton hf, f, fun a _ => ⟨n, f, hf, ⟨a, rfl⟩, hp⟩, rfl⟩
  have h1 : ∀ᶠ y in 𝓝 x, ∀ c ∈ I, y ∈ χ c.1 c.2 '' unitCube c.1 → x ∈ χ c.1 c.2 '' unitCube c.1 := by
    refine (Filter.eventually_all_finite hI).2 fun c hc => ?_
    by_cases hx : x ∈ χ c.1 c.2 '' unitCube c.1
    · exact Eventually.of_forall fun _ _ => hx
    · filter_upwards [(isClosed_image h hc.1).isOpen_compl.mem_nhds hx] with y hy hy'
      exact absurd hy' hy
  filter_upwards [h1, Metric.closedBall_mem_nhds x one_pos] with y hy hyb
  obtain ⟨n, f, hf, p, hp, rfl⟩ := h.cover y
  obtain ⟨p', hp', hx⟩ := hy ⟨n, f⟩ ⟨hf, p, hp, hyb⟩ ⟨p, hp, rfl⟩
  exact ⟨n, f, hf, p', hp', p, hp, hx, rfl⟩

/-- The extension of the distance to a vertex is Lipschitz on every cube. -/
theorem lipschitz_cube (h : IsCubeComplex d q G χ) (u : V) {D : X → ℝ}
    (hD : ∀ n f, IsCube G f → ∀ p ∈ unitCube n, D (χ n f p) = ∑ a, vw p a * (G.dist u (f a) : ℝ))
    {n : ℕ} {f : (Fin n → Bool) → V} (hf : IsCube G f) {p p' : EuclideanSpace ℝ (Fin n)} (hp : p ∈ unitCube n)
    (hp' : p' ∈ unitCube n) : |D (χ n f p) - D (χ n f p')| ≤ √d * dist (χ n f p) (χ n f p') := by
  obtain ⟨c, e, he, hce⟩ := dist_affine h.skeleton.connected h.skeleton.median hf u
  have h1 : ∀ r ∈ unitCube n, D (χ n f r) = c + ∑ i, e i * r i := fun r hr => by
    rw [hD n f hf r hr, ← sum_vw_affine]
    exact Finset.sum_congr rfl fun a _ => by rw [hce a]
  rw [h1 p hp, h1 p' hp', h.isometric n f hf p hp p' hp', EuclideanSpace.dist_eq, ← Real.sqrt_mul (by positivity)]
  refine Real.abs_le_sqrt ?_
  have h2 : c + ∑ i, e i * p i - (c + ∑ i, e i * p' i) = ∑ i, e i * (p i - p' i) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]; ring
  rw [h2]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  have h3 : ∑ i, e i ^ 2 = n := by simp [he]
  have h4 : (n : ℝ) ≤ d := by exact_mod_cast dim_le h.skeleton hf
  rw [h3]
  simp_rw [Real.dist_eq, sq_abs]
  exact mul_le_mul_of_nonneg_right h4 (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- The extension of the distance to a vertex is Lipschitz. -/
theorem lipschitz_extension (h : IsCubeComplex d q G χ) (u : V) {D : X → ℝ}
    (hD : ∀ n f, IsCube G f → ∀ p ∈ unitCube n, D (χ n f p) = ∑ a, vw p a * (G.dist u (f a) : ℝ)) (x y : X) :
    |D x - D y| ≤ √d * dist x y := by
  obtain ⟨c, hc0, hc1, hc⟩ := h.cat0.geodesic x y
  have h1 := line_lipschitz (K := √d) dist_nonneg (fun s => D (c s)) (l := dist x y) fun s hs => by
    have h2 : Tendsto c (𝓝[Set.Icc 0 (dist x y)] s) (𝓝 (c s)) := by
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
        (g := fun t => |t - s|) ?_ ?_)
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact (hc t ht s hs).le
      · have h1 : Continuous fun t : ℝ => |t - s| := by fun_prop
        have h2 := h1.tendsto s
        simp only [sub_self, abs_zero] at h2
        exact h2.mono_left nhdsWithin_le_nhds
    filter_upwards [h2.eventually (eventually_common h (c s)), self_mem_nhdsWithin] with t ht ht'
    obtain ⟨n, f, hf, p, hp, p', hp', hs', ht''⟩ := ht
    rw [← hc s hs t ht', ← hs', ← ht'']
    exact lipschitz_cube h u hD hf hp hp'
  simp only [hc0, hc1] at h1
  exact h1

theorem isCube_const (v : V) : IsCube G fun _ : Fin 0 → Bool => v :=
  ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ _ ⟨i, _⟩ => i.elim0⟩

/-- The point of the complex that belongs to a vertex. -/
def vert (χ : ∀ n : ℕ, ((Fin n → Bool) → V) → EuclideanSpace ℝ (Fin n) → X) (v : V) : X :=
  χ 0 (fun _ => v) 0

theorem zero_mem_unitCube (n : ℕ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ unitCube n := fun i => by simp

/-- The corners of a cube are its vertices. -/
theorem chart_corner (h : IsCubeComplex d q G χ) {n : ℕ} {f : (Fin n → Bool) → V} (hf : IsCube G f)
    (a : Fin n → Bool) : χ n f (corner a) = vert χ (f a) := by
  classical
  refine (h.glue _ _ _ _ hf (isCube_const (f a)) _ (corner_mem a) _ (zero_mem_unitCube 0)).2 fun v => ?_
  rw [cubeWeight_eq, cubeWeight_eq]
  simp_rw [vw_corner]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ a) h)]
  simp [vw]

omit [MetricSpace X] in
theorem extension_vert {φ : V → ℝ} {D : X → ℝ}
    (hD : ∀ n f, IsCube G f → ∀ p ∈ unitCube n, D (χ n f p) = ∑ a, vw p a * φ (f a)) (v : V) :
    D (vert χ v) = φ v := by
  unfold vert
  rw [hD 0 _ (isCube_const v) 0 (zero_mem_unitCube 0)]
  simp [vw]

theorem dist_le_vert (h : IsCubeComplex d q G χ) (u v : V) :
    (G.dist u v : ℝ) ≤ √d * dist (vert χ u) (vert χ v) := by
  obtain ⟨D, hD⟩ := exists_extension h fun v => (G.dist u v : ℝ)
  have h1 := lipschitz_extension h u hD (vert χ u) (vert χ v)
  rw [extension_vert (φ := fun v => (G.dist u v : ℝ)) hD, extension_vert (φ := fun v => (G.dist u v : ℝ)) hD,
    SimpleGraph.dist_self, abs_sub_comm] at h1
  simpa using h1

theorem dist_vert_adj (h : IsCubeComplex d q G χ) {u v : V} (huv : G.Adj u v) :
    dist (vert χ u) (vert χ v) ≤ 1 := by
  let f : (Fin 1 → Bool) → V := fun b => if b 0 then v else u
  have hf : IsCube G f := by
    refine ⟨fun b b' hbb => ?_, ?_⟩
    · funext i
      obtain rfl : i = 0 := Fin.ext (by omega)
      cases h0 : b 0 <;> cases h0' : b' 0 <;>
        simp only [f, h0, h0', ite_true, ite_false, Bool.false_eq_true] at hbb ⊢
      · exact absurd hbb huv.ne
      · exact absurd hbb huv.ne'
    · rintro b b' ⟨i, hi, _⟩
      obtain rfl : i = 0 := Fin.ext (by omega)
      cases h0 : b 0 <;> cases h0' : b' 0 <;> simp only [f, h0, h0', ite_true, ite_false, Bool.false_eq_true]
      · exact absurd (h0.trans h0'.symm) hi
      · exact huv
      · exact huv.symm
      · exact absurd (h0.trans h0'.symm) hi
  have h1 : vert χ u = χ 1 f (corner fun _ => false) := by rw [chart_corner h hf]; simp [f]
  have h2 : vert χ v = χ 1 f (corner fun _ => true) := by rw [chart_corner h hf]; simp [f]
  rw [h1, h2, h.isometric 1 f hf _ (corner_mem _) _ (corner_mem _)]
  exact (dist_unitCube_le (corner_mem _) (corner_mem _)).trans (by simp)

theorem dist_vert_le (h : IsCubeComplex d q G χ) (u v : V) :
    dist (vert χ u) (vert χ v) ≤ G.dist u v := by
  obtain ⟨w, hw⟩ := h.skeleton.connected.exists_walk_length_eq_dist u v
  rw [← hw]
  clear hw
  induction w with
  | nil => simp
  | cons hadj w ih =>
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    have h1 := dist_vert_adj h hadj
    have h2 := dist_triangle (vert χ _) (vert χ _) (vert χ _) |>.trans (add_le_add h1 ih)
    linarith

/-- Every point is near a vertex. -/
theorem exists_vert (h : IsCubeComplex d q G χ) (x : X) : ∃ v, dist x (vert χ v) ≤ √d := by
  obtain ⟨n, f, hf, p, hp, rfl⟩ := h.cover x
  refine ⟨f fun _ => false, ?_⟩
  rw [← chart_corner h hf, h.isometric n f hf p hp _ (corner_mem _)]
  refine (dist_unitCube_le hp (corner_mem _)).trans (Real.sqrt_le_sqrt ?_)
  exact_mod_cast dim_le h.skeleton hf

end complex

end CubeAux

/-- **Theorem 4.4 (3).** Every locally finite `CAT(0)` cube complex of finite dimension and bounded vertex degree, with
its `CAT(0)` metric, belongs to `C_ODH`. -/
theorem thm_4_4_3 (d q : ℕ) {X V : Type*} [MetricSpace X] {G : SimpleGraph V}
    {χ : ∀ n : ℕ, ((Fin n → Bool) → V) → EuclideanSpace ℝ (Fin n) → X} (h : IsCubeComplex d q G χ) : MemODH X := by
  choose τ hτ using CubeAux.exists_vert h
  let f : X → GraphSpace G h.skeleton.connected Set.univ := fun x => ⟨τ x, trivial⟩
  have hd0 : (0 : ℝ) ≤ √d := Real.sqrt_nonneg _
  have hdd : √d * √d = d := Real.mul_self_sqrt (Nat.cast_nonneg d)
  have hf : IsQIEmbedding (max 1 √d) (2 * d + 2 * √d) f := by
    refine ⟨le_max_left _ _, by positivity, fun x y => ?_⟩
    have h1 : dist (f x) (f y) = G.dist (τ x) (τ y) := rfl
    have h2 := CubeAux.dist_le_vert h (τ x) (τ y)
    have h3 := CubeAux.dist_vert_le h (τ x) (τ y)
    have hx := hτ x
    have hy := hτ y
    have h4 := dist_triangle4 x (CubeAux.vert χ (τ x)) (CubeAux.vert χ (τ y)) y
    have h5 := dist_triangle4 (CubeAux.vert χ (τ x)) x y (CubeAux.vert χ (τ y))
    rw [dist_comm (CubeAux.vert χ (τ y)) y] at h4
    rw [dist_comm (CubeAux.vert χ (τ x)) x] at h5
    have hd1 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    rw [h1]
    constructor
    · have h6 : (max 1 √d)⁻¹ * dist x y ≤ dist x y :=
        mul_le_of_le_one_left dist_nonneg (inv_le_one_of_one_le₀ (le_max_left _ _))
      linarith
    · have h6 : √d * dist x y ≤ max 1 √d * dist x y :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
      have h7 : √d * dist (CubeAux.vert χ (τ x)) (CubeAux.vert χ (τ y)) ≤ √d * (√d + dist x y + √d) :=
        mul_le_mul_of_nonneg_left (by linarith) hd0
      nlinarith
  exact prop_2_4_1 hf h.skeleton.memODH

end BaumConnesCAT0
