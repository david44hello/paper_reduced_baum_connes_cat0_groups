-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BaumConnesCAT0.SpacesDefs
public import BaumConnesCAT0.FiniteFamily
public import BaumConnesCAT0.Graphs

/-!
# Median graphs of bounded degree and dimension belong to `C_ODH`

The proof goes by induction on the dimension, over all interval-closed vertex sets `A` of one median graph `G`. In
every stage a centroid `v` in `A` is chosen, and the pieces are `{v}` and the carriers `N_A(v, w)` of the at most
`q` edges `v w` in `A`: the vertices of `A` on the side of `v` that have a neighbour in `A` across the hyperplane.
A carrier is interval-closed again and contains no cube of the dimension of `A`.
-/

@[expose] public section

namespace BaumConnesCAT0

/-- A point with the smallest sum of distances. Every set `F` of points to which another point `w` is closer by one
has at most half of the points, if `w` is nowhere worse by more than one. -/
theorem exists_min_center {U W : Type*} [Nonempty U] [Finite W] (D : U → W → ℕ) (C : Set W) :
    ∃ v, ∀ w (F : Set W), F ⊆ C → (∀ x ∈ F, D w x + 1 ≤ D v x) → (∀ x ∈ C, D w x ≤ D v x + 1) →
      2 * F.ncard ≤ C.ncard := by
  classical
  set S := (Set.toFinite C).toFinset with hS
  have hSC : ∀ x, x ∈ S ↔ x ∈ C := fun x => by simp [hS]
  obtain ⟨v, hv⟩ : ∃ v, ∀ w, ∑ x ∈ S, D v x ≤ ∑ x ∈ S, D w x := by
    obtain ⟨v, hv⟩ := WellFounded.has_min (measure fun v => ∑ x ∈ S, D v x).wf Set.univ Set.univ_nonempty
    exact ⟨v, fun w => not_lt.1 (hv.2 w (Set.mem_univ w))⟩
  refine ⟨v, fun w F hFC hF hC => ?_⟩
  have hFc : F.ncard = (S.filter fun x => x ∈ F).card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext x
    simp only [Finset.coe_filter, hSC, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨hFC h, h⟩, fun h => h.2⟩
  have hCc : C.ncard = S.card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext x
    rw [Finset.mem_coe, hSC]
  have h1 := hv w
  have hsplit : ∀ z, ∑ x ∈ S, D z x = ∑ x ∈ S with x ∈ F, D z x + ∑ x ∈ S with x ∉ F, D z x := fun z =>
    (Finset.sum_filter_add_sum_filter_not S _ _).symm
  rw [hsplit v, hsplit w] at h1
  have h2 : ∑ x ∈ S with x ∈ F, D w x + (S.filter fun x => x ∈ F).card ≤ ∑ x ∈ S with x ∈ F, D v x := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x hx => hF x (Finset.mem_filter.1 hx).2
  have h3 : ∑ x ∈ S with x ∉ F, D w x ≤ ∑ x ∈ S with x ∉ F, D v x + (S.filter fun x => x ∉ F).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x hx => hC x ((hSC x).1 (Finset.mem_filter.1 hx).1)
  have h4 := Finset.card_filter_add_card_filter_not (s := S) (fun x => x ∈ F)
  omega

section median
variable {V : Type*} {G : SimpleGraph V}

/-- `m` lies on a shortest path from `x` to `y`. -/
def Btw (G : SimpleGraph V) (x m y : V) : Prop := G.dist x m + G.dist m y = G.dist x y

/-- Any three vertices have exactly one median. -/
def IsMedian (G : SimpleGraph V) : Prop :=
  ∀ x y z, ∃! m, G.dist x m + G.dist m y = G.dist x y ∧ G.dist y m + G.dist m z = G.dist y z ∧
    G.dist x m + G.dist m z = G.dist x z

/-- A vertex set that contains all shortest paths between its points. -/
def IntervalClosed (G : SimpleGraph V) (A : Set V) : Prop := ∀ x ∈ A, ∀ y ∈ A, ∀ z, Btw G x z y → z ∈ A

/-- `A` contains the vertices of an `n`-cube of `G`. -/
def HasCube (G : SimpleGraph V) (A : Set V) (n : ℕ) : Prop :=
  ∃ f : (Fin n → Bool) → V, Function.Injective f ∧
    (∀ a b, (∃ i, a i ≠ b i ∧ ∀ j, j ≠ i → a j = b j) → G.Adj (f a) (f b)) ∧ ∀ a, f a ∈ A

/-- The median of `x, y, w` lies between `w` and every point between `x` and `y`. -/
theorem median_btw (hG : G.Connected) (hm : IsMedian G) {x y z w m : V} (hz : Btw G x z y) (h1 : Btw G x m y)
    (h2 : Btw G y m w) (h3 : Btw G x m w) : Btw G z m w := by
  unfold Btw at *
  obtain ⟨a, ⟨a1, a2, a3⟩, _⟩ := hm x z w
  obtain ⟨b, ⟨b1, b2, b3⟩, _⟩ := hm y z w
  obtain ⟨c, ⟨c1, c2, c3⟩, _⟩ := hm a b w
  have t := fun x y z => hG.dist_triangle (u := x) (v := y) (w := z)
  have s := fun x y => G.dist_comm (u := x) (v := y)
  have hc : c = m := by
    refine (hm x y w).unique ⟨?_, ?_, ?_⟩ ⟨h1, h2, h3⟩
    · have := t a z b; have := t x a c; have := t c b y; have := t x c y
      have := s y b; have := s y z; have := s b z
      omega
    · have := t y b c; have := t y c w
      omega
    · have := t x a c; have := t x c w
      omega
  subst hc
  have := t z a c; have := t z c w
  omega

theorem dist_ne_of_adj (hG : G.Connected) (hm : IsMedian G) {v w : V} (h : G.Adj v w) (u : V) :
    G.dist u v ≠ G.dist u w := by
  intro heq
  obtain ⟨m, ⟨h1, h2, h3⟩, _⟩ := hm u v w
  have h4 : G.dist v w = 1 := SimpleGraph.dist_eq_one_iff_adj.2 h
  have h5 : G.dist v m = 0 ∨ G.dist m w = 0 := by omega
  rcases h5 with h5 | h5
  · rw [hG.dist_eq_zero_iff] at h5
    subst h5; omega
  · rw [hG.dist_eq_zero_iff] at h5
    subst h5
    rw [SimpleGraph.dist_comm (u := m) (v := v)] at h1
    omega

theorem dist_adj_cases (hG : G.Connected) (hm : IsMedian G) {v w : V} (h : G.Adj v w) (u : V) :
    G.dist u w = G.dist u v + 1 ∨ G.dist u v = G.dist u w + 1 := by
  have h1 := dist_ne_of_adj hG hm h u
  have h2 := h.diff_dist_adj (u := u)
  omega

theorem mem_half_or (hG : G.Connected) (hm : IsMedian G) {v w : V} (h : G.Adj v w) (u : V) :
    u ∈ half G v w ∨ u ∈ half G w v := lt_or_gt_of_ne (dist_ne_of_adj hG hm h u)

theorem notMem_half {v w u : V} (h : u ∈ half G v w) : u ∉ half G w v := fun h' =>
  lt_asymm (show G.dist u v < G.dist u w from h) (show G.dist u w < G.dist u v from h')

/-- The halves are interval-closed. -/
theorem half_closed (hG : G.Connected) (hm : IsMedian G) {v w : V} (h : G.Adj v w) :
    IntervalClosed G (half G v w) := by
  intro x hx y hy z hz
  by_contra hzn
  have hz' : G.dist z w < G.dist z v := (mem_half_or hG hm h z).resolve_left hzn
  change G.dist x v < G.dist x w at hx
  change G.dist y v < G.dist y w at hy
  obtain ⟨p, ⟨p1, p2, p3⟩, _⟩ := hm x y v
  have t := fun x y z => hG.dist_triangle (u := x) (v := y) (w := z)
  have h4 : G.dist v w = 1 := SimpleGraph.dist_eq_one_iff_adj.2 h
  have hx' := dist_adj_cases hG hm h x
  have hy' := dist_adj_cases hG hm h y
  have h5 := t p v w
  have h6 := median_btw hG hm (w := w) hz p1 (show G.dist y p + G.dist p w = G.dist y w by
    have := t y p w; omega) (show G.dist x p + G.dist p w = G.dist x w by have := t x p w; omega)
  unfold Btw at h6
  have := t z p v; have := t y p w
  omega

/-- An edge across a hyperplane defines the same halves. -/
theorem dist_cross (hG : G.Connected) (hm : IsMedian G) {v w x x' u : V} (h : G.Adj v w) (hx : x ∈ half G v w)
    (hx' : x' ∈ half G w v) (hxx' : G.Adj x x') (hu : u ∈ half G v w) : G.dist u x' = G.dist u x + 1 := by
  rcases dist_adj_cases hG hm hxx' u with h1 | h1
  · exact h1
  · exfalso
    refine notMem_half hx' (half_closed hG hm h u hu x hx x' ?_)
    have h2 : G.dist x' x = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hxx'.symm
    unfold Btw; omega

/-- The vertices of `A` on the side of `v` that have a neighbour in `A` across the hyperplane of `v w`. -/
def carrier (G : SimpleGraph V) (A : Set V) (v w : V) : Set V :=
  {x | x ∈ A ∧ x ∈ half G v w ∧ ∃ x' ∈ A, x' ∈ half G w v ∧ G.Adj x x'}

/-- Crossing edges between two pairs keep the distance. -/
theorem dist_partner (hG : G.Connected) (hm : IsMedian G) {v w x x' y y' : V} (h : G.Adj v w)
    (hx : x ∈ half G v w) (hx' : x' ∈ half G w v) (hxx' : G.Adj x x') (hy : y ∈ half G v w)
    (hy' : y' ∈ half G w v) (hyy' : G.Adj y y') : G.dist x' y' = G.dist x y := by
  have h1 := dist_cross hG hm h hx hx' hxx' hy
  have h2 := dist_cross hG hm h.symm hy' hy hyy'.symm hx'
  rw [SimpleGraph.dist_comm (u := y) (v := x'), SimpleGraph.dist_comm (u := y) (v := x)] at h1
  omega

theorem carrier_closed (hG : G.Connected) (hm : IsMedian G) {A : Set V} (hA : IntervalClosed G A) {v w : V}
    (h : G.Adj v w) : IntervalClosed G (carrier G A v w) := by
  rintro x ⟨hxA, hx, x', hxA', hx', hxx'⟩ y ⟨hyA, hy, y', hyA', hy', hyy'⟩ z hz
  have hzA := hA x hxA y hyA z hz
  have hzh := half_closed hG hm h x hx y hy z hz
  obtain ⟨z', ⟨m1, m2, m3⟩, _⟩ := hm x' y' z
  have hzA' := hA x' hxA' y' hyA' z' m1
  have hzh' := half_closed hG hm h.symm x' hx' y' hy' z' m1
  refine ⟨hzA, hzh, z', hzA', hzh', ?_⟩
  have h1 := dist_partner hG hm h hx hx' hxx' hy hy' hyy'
  have t := fun x y z => hG.dist_triangle (u := x) (v := y) (w := z)
  have s := fun x y => G.dist_comm (u := x) (v := y)
  have h2 : G.dist x' x = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hxx'.symm
  have h3 : G.dist y' y = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hyy'.symm
  have h4 : G.dist z' z ≠ 0 := fun h0 => by
    rw [hG.dist_eq_zero_iff] at h0
    exact notMem_half hzh (h0 ▸ hzh')
  unfold Btw at hz
  refine (SimpleGraph.dist_eq_one_iff_adj.1 ?_).symm
  have := t x' x z; have := t y' y z; have := s y z; have := s y' z'
  omega

theorem hasCube_of_carrier (hG : G.Connected) (hm : IsMedian G) {A : Set V} {v w : V} (h : G.Adj v w) {n : ℕ}
    (hc : HasCube G (carrier G A v w) n) : HasCube G A (n + 1) := by
  obtain ⟨f, finj, fadj, fA⟩ := hc
  choose p hpA hph hpadj using fun a => (fA a).2.2
  have hf : ∀ a, f a ∈ half G v w := fun a => (fA a).2.1
  have hdist : ∀ a b, G.dist (p a) (p b) = G.dist (f a) (f b) := fun a b =>
    dist_partner hG hm h (hf a) (hph a) (hpadj a) (hf b) (hph b) (hpadj b)
  have hne : ∀ a b, p a ≠ f b := fun a b hab => notMem_half (hf b) (hab ▸ hph a)
  refine ⟨fun b => if b 0 then p (Fin.tail b) else f (Fin.tail b), ?_, ?_, ?_⟩
  · intro b b' hbb
    have hcons : ∀ c : Fin (n + 1) → Bool, c = Fin.cons (c 0) (Fin.tail c) := fun c => (Fin.cons_self_tail c).symm
    rw [hcons b, hcons b']
    cases h0 : b 0 <;> cases h0' : b' 0 <;> simp only [h0, h0', ite_true, ite_false, Bool.false_eq_true] at hbb
    · rw [finj hbb]
    · exact absurd hbb.symm (hne _ _)
    · exact absurd hbb (hne _ _)
    · have h1 := hdist (Fin.tail b) (Fin.tail b')
      rw [hbb, SimpleGraph.dist_self] at h1
      rw [finj ((hG.dist_eq_zero_iff).1 h1.symm)]
  · rintro b b' ⟨i, hi, hj⟩
    refine Fin.cases (motive := fun i => b i ≠ b' i → (∀ j, j ≠ i → b j = b' j) → _) ?_ ?_ i hi hj
    · intro hi hj
      have ht : Fin.tail b = Fin.tail b' := funext fun k => hj k.succ (Fin.succ_ne_zero k)
      cases h0 : b 0 <;> cases h0' : b' 0 <;> simp only [h0, h0', ite_true, ite_false, Bool.false_eq_true, ht]
      · exact absurd (h0.trans h0'.symm) hi
      · exact hpadj _
      · exact (hpadj _).symm
      · exact absurd (h0.trans h0'.symm) hi
    · intro k hi hj
      have h0 : b 0 = b' 0 := hj 0 (Fin.succ_ne_zero k).symm
      have h1 : G.Adj (f (Fin.tail b)) (f (Fin.tail b')) :=
        fadj _ _ ⟨k, hi, fun l hl => hj l.succ fun h => hl (Fin.succ_injective _ h)⟩
      cases h0' : b' 0 <;> simp only [h0, h0', ite_true, ite_false, Bool.false_eq_true]
      · exact h1
      · rw [← SimpleGraph.dist_eq_one_iff_adj, hdist, SimpleGraph.dist_eq_one_iff_adj]
        exact h1
  · intro b
    dsimp only
    split_ifs
    · exact hpA _
    · exact (fA _).1

/-- The first step on a shortest path. -/
theorem exists_step (hG : G.Connected) {x y : V} (h : x ≠ y) : ∃ x', G.Adj x x' ∧ G.dist x' y + 1 = G.dist x y := by
  obtain ⟨x', hadj, h1⟩ := exists_adj_side hG (u := y) (v := x) h.symm
  refine ⟨x', hadj, ?_⟩
  change G.dist y x' < G.dist y x at h1
  have h2 := hadj.diff_dist_adj (u := y)
  rw [SimpleGraph.dist_comm (u := x') (v := y), SimpleGraph.dist_comm (u := x) (v := y)]
  omega

/-- A shortest path from one half to the other crosses the hyperplane in an edge. -/
theorem exists_cross (hG : G.Connected) (hm : IsMedian G) {v w u u' : V} (h : G.Adj v w) (hu : u ∈ half G v w)
    (hu' : u' ∈ half G w v) : ∃ x x', Btw G u x u' ∧ Btw G u x' u' ∧ G.Adj x x' ∧ x ∈ half G v w ∧
      x' ∈ half G w v := by
  obtain ⟨x, ⟨hx, hxh⟩, hmin⟩ := WellFounded.has_min (measure fun x => G.dist x u').wf
    {x | Btw G u x u' ∧ x ∈ half G v w} ⟨u, by unfold Btw; simp, hu⟩
  have hne : x ≠ u' := fun h0 => notMem_half hxh (h0 ▸ hu')
  obtain ⟨x', hadj, h1⟩ := exists_step hG hne
  have hx' : Btw G u x' u' := by
    unfold Btw at *
    have h2 := hG.dist_triangle (u := u) (v := x) (w := x')
    have h3 := hG.dist_triangle (u := u) (v := x') (w := u')
    have h4 : G.dist x x' = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hadj
    omega
  refine ⟨x, x', hx, hx', hadj, hxh, (mem_half_or hG hm h x').resolve_left fun h5 => ?_⟩
  exact hmin x' ⟨hx', h5⟩ (show G.dist x' u' < G.dist x u' by omega)

/-! ### The metric spaces -/

/-- The vertex set `A` with the graph metric of `G`. -/
def GraphSpace (G : SimpleGraph V) (_ : G.Connected) (A : Set V) : Type _ := {v // v ∈ A}

/-- The vertex of a point. -/
def GraphSpace.val {hG : G.Connected} {A : Set V} (x : GraphSpace G hG A) : V := x.1

theorem GraphSpace.val_mem {hG : G.Connected} {A : Set V} (x : GraphSpace G hG A) : x.val ∈ A := x.2

noncomputable instance (hG : G.Connected) (A : Set V) : PseudoMetricSpace (GraphSpace G hG A) where
  dist x y := G.dist x.val y.val
  dist_self x := by simp
  dist_comm x y := by rw [SimpleGraph.dist_comm]
  dist_triangle x y z := by exact_mod_cast hG.dist_triangle

theorem GraphSpace.dist_eq {hG : G.Connected} {A : Set V} (x y : GraphSpace G hG A) :
    dist x y = G.dist x.val y.val := rfl

/-- The interval-closed vertex sets without an `(n + 1)`-cube. -/
def ClosedSets (G : SimpleGraph V) (n : ℕ) : Type _ := {A : Set V // IntervalClosed G A ∧ ¬ HasCube G A (n + 1)}

theorem singleton_closed (hG : G.Connected) (v : V) : IntervalClosed G {v} := by
  rintro x rfl y rfl z hz
  unfold Btw at hz
  rw [SimpleGraph.dist_self] at hz
  exact ((hG.dist_eq_zero_iff).1 (by omega : G.dist y z = 0)).symm

theorem singleton_not_hasCube (v : V) (n : ℕ) : ¬ HasCube G {v} (n + 1) := by
  rintro ⟨f, finj, _, fA⟩
  have h1 : f (fun _ => true) = f (fun _ => false) := (fA _).trans (fA _).symm
  have h2 := congrFun (finj h1) 0
  simp at h2

theorem hasCuts_closed (hG : G.Connected) (hm : IsMedian G) {q : ℕ}
    (hdeg : ∀ v, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard ≤ q) {d : ℕ} (A : ClosedSets G (d + 1)) :
    HasCuts (q + 1) 0 (fun B : ClosedSets G d => GraphSpace G hG B.1) (GraphSpace G hG A.1) := by
  classical
  obtain ⟨A, hA, hAc⟩ := A
  intro R hR W _ _ ψ hψ C hC
  have hR0 : (0 : ℝ) ≤ 4 * R := by linarith
  let τ : W → V := fun x => (ψ x).val
  have hτA : ∀ x, τ x ∈ A := fun x => (ψ x).val_mem
  have hτd : ∀ x y, (G.dist (τ x) (τ y) : ℝ) ≤ dist x y := fun x y => by
    have h1 := hψ.dist_le_mul x y
    rw [NNReal.coe_one, one_mul] at h1
    exact h1
  have hne : Nonempty A := ⟨⟨τ hC.some, hτA _⟩⟩
  obtain ⟨⟨v, hvA⟩, hv⟩ := exists_min_center (U := A) (fun v x => G.dist (τ x) v) C
  -- number the neighbours of `v`
  obtain ⟨hNfin, hNcard⟩ := hdeg v
  obtain ⟨e, he⟩ : ∃ e : Fin q → Option (G.neighborSet v), ∀ z, ∃ i, e i = some z := by
    have _ := hNfin.fintype
    have hc : Fintype.card (G.neighborSet v) ≤ q := by
      rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    let f := Fintype.equivFin (G.neighborSet v)
    refine ⟨fun i => if hi : i.1 < Fintype.card (G.neighborSet v) then some (f.symm ⟨i.1, hi⟩) else none,
      fun z => ⟨⟨(f z).1, (f z).2.trans_le hc⟩, ?_⟩⟩
    have h1 : (f z).1 < Fintype.card (G.neighborSet v) := (f z).2
    exact (dite_eq_left h1).trans (by simp)
  -- the set that belongs to each of the `q + 1` numbers
  let s : Fin (q + 1) → Option {B : ClosedSets G d // B.1 ⊆ A} :=
    Fin.cons (some ⟨⟨{v}, singleton_closed hG v, singleton_not_hasCube v d⟩, Set.singleton_subset_iff.2 hvA⟩)
      fun i => (e i).map fun z : G.neighborSet v => ⟨⟨carrier G A v z, carrier_closed hG hm hA z.2,
        fun hc => hAc (hasCube_of_carrier hG hm z.2 hc)⟩, fun x hx => hx.1⟩
  refine ⟨fun i => {x | x ∈ C ∧ ∃ B, s i = some B ∧ ∃ p ∈ B.1.1, (G.dist (τ x) p : ℝ) ≤ 4 * R},
    ⟨fun i x hx => hx.1, fun x hx hxL => ?_⟩, fun i ⟨x₀, _, B, hB, _⟩ => ?_⟩
  · have hne : v ≠ τ x := fun hxv =>
      hxL 0 ⟨hx, _, rfl, v, rfl, by rw [← hxv, SimpleGraph.dist_self]; simpa using hR0⟩
    obtain ⟨z, hvz, hz⟩ := exists_step hG hne
    have hvz1 : G.dist v z = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hvz
    have hzA : z ∈ A := hA v hvA (τ x) (hτA x) z (by unfold Btw; omega)
    have hxh : τ x ∈ half G z v := by
      change G.dist (τ x) z < G.dist (τ x) v
      rw [SimpleGraph.dist_comm (u := τ x) (v := z), SimpleGraph.dist_comm (u := τ x) (v := v)]
      omega
    refine ⟨{y | y ∈ C ∧ τ y ∈ half G z v}, fun y hy => hy.1, ⟨hx, hxh⟩,
      hv ⟨z, hzA⟩ _ (fun y hy => hy.1) (fun y hy => hy.2) (fun y _ => ?_), ?_⟩
    · have := hG.dist_triangle (u := τ y) (v := v) (w := z)
      change G.dist (τ y) z ≤ G.dist (τ y) v + 1
      omega
    intro a ha haL y hy _ hay
    refine ⟨hy, ?_⟩
    by_contra hys
    have hys' : τ y ∈ half G v z := (mem_half_or hG hm hvz (τ y)).resolve_right hys
    obtain ⟨p, p', hp, hp', hpp', hph, hph'⟩ := exists_cross hG hm hvz hys' ha.2
    obtain ⟨i, hi⟩ := he ⟨z, hvz⟩
    have hpc : p ∈ carrier G A v z :=
      ⟨hA _ (hτA y) _ (hτA a) p hp, hph, p', hA _ (hτA y) _ (hτA a) p' hp', hph', hpp'⟩
    have hsi : s i.succ = some ⟨⟨carrier G A v z, carrier_closed hG hm hA hvz,
        fun hc => hAc (hasCube_of_carrier hG hm hvz hc)⟩, fun x hx => hx.1⟩ := by
      simp only [s, Fin.cons_succ, hi, Option.map_some]
    refine haL i.succ ⟨ha.1, _, hsi, p, hpc, ?_⟩
    have h1 := hτd a y
    have h2 : G.dist (τ a) p ≤ G.dist (τ a) (τ y) := by
      unfold Btw at hp
      rw [SimpleGraph.dist_comm (u := τ a) (v := p), SimpleGraph.dist_comm (u := τ a) (v := τ y)]
      omega
    have h3 : (G.dist (τ a) p : ℝ) ≤ G.dist (τ a) (τ y) := by exact_mod_cast h2
    linarith
  · refine ⟨B.1, fun p => ⟨p.1, B.2 p.2⟩, Isometry.of_dist_eq fun p p' => rfl, ?_⟩
    rintro x ⟨_, B', hB', p, hp, hd⟩
    rw [hB] at hB'
    obtain rfl := Option.some.inj hB'
    exact ⟨⟨p, hp⟩, hd⟩

/-- **Bounded median graphs.** The interval-closed vertex sets without an `(n + 1)`-cube in a median graph of degree at
most `q` belong uniformly to `C_ODH`. -/
theorem uniformODH_closedSets (hG : G.Connected) (hm : IsMedian G) {q : ℕ}
    (hdeg : ∀ v, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard ≤ q) (n : ℕ) :
    UniformODH fun A : ClosedSets G n => GraphSpace G hG A.1 := by
  induction n with
  | zero =>
    refine uniformODH_of_dist_le 0 fun A x y => ?_
    by_contra hlt
    have hne : x.val ≠ y.val := fun h => hlt (by rw [GraphSpace.dist_eq, h]; simp)
    obtain ⟨z, hz, hd⟩ := exists_step hG hne
    have hz1 : G.dist x.val z = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hz
    have hzA : z ∈ A.1 := A.2.1 _ x.val_mem _ y.val_mem z (by unfold Btw; omega)
    refine A.2.2 ⟨fun b => if b 0 then z else x.val, ?_, ?_, ?_⟩
    · intro b b' hbb
      funext i
      obtain rfl : i = 0 := Fin.ext (by omega)
      cases h0 : b 0 <;> cases h0' : b' 0 <;> simp only [h0, h0', ite_true, ite_false, Bool.false_eq_true] at hbb ⊢
      · exact absurd hbb hz.ne
      · exact absurd hbb hz.ne'
    · rintro b b' ⟨i, hi, _⟩
      obtain rfl : i = 0 := Fin.ext (by omega)
      cases h0 : b 0 <;> cases h0' : b' 0 <;> simp only [h0, h0', ite_true, ite_false, Bool.false_eq_true]
      · exact absurd (h0.trans h0'.symm) hi
      · exact hz
      · exact hz.symm
      · exact absurd (h0.trans h0'.symm) hi
    · intro b
      dsimp only
      split_ifs
      · exact hzA
      · exact x.val_mem
  | succ n ih => exact UniformODH.of_hasCuts ih fun A => hasCuts_closed hG hm hdeg A

/-- The 1-skeleton of a `CAT(0)` cube complex of dimension at most `d` and degree at most `q`, with the graph metric,
belongs to `C_ODH`. -/
theorem IsCubeSkeleton.memODH {d q : ℕ} (h : IsCubeSkeleton d q G) :
    MemODH (GraphSpace G h.connected Set.univ) := by
  have hA : IntervalClosed G Set.univ ∧ ¬ HasCube G Set.univ (d + 1) :=
    ⟨fun _ _ _ _ _ _ => trivial, fun ⟨f, h1, h2, _⟩ => h.dimension ⟨f, h1, h2⟩⟩
  exact ((uniformODH_closedSets h.connected h.median h.degree d).comp
    fun _ : Unit => (⟨Set.univ, hA⟩ : ClosedSets G d)).mem ()

end median

end BaumConnesCAT0
