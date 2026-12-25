# What to read

This guide belongs to the Lean 4 formalization of *Reduced Baum–Connes Conjecture Proven for New Families of CAT(0) Groups* (doi:10.5281/zenodo.25533818, all versions). Numbers of theorems follow version 1.

Comments in the library, including those above the compared theorems and at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## The main results

All names are in the namespace `BaumConnesCAT0`. "Membership" means that the space belongs to the class `C_ODH` (`MemODH`) or to the included class `C_MH` (`MemMH`, with `C_MH ⊆ C_ODH`; strict containment is not asserted by the compared theorems). The library maps 46 declarations (20 unconditional, 26 conditional): 15 of them (7 unconditional, 8 conditional) are compared by `lake comparator` in `RegistryChallenge.lean`, and the remaining 31 (13 unconditional, 18 conditional) are companion library theorems.

| Paper | Membership | Zero decay | Reduced Baum–Connes | File |
|---|---|---|---|---|
| Theorem 2.5 | hypothesis | `thm_2_5_decay` | `thm_2_5_baumConnes` | `DecayTheorem.lean`, `Assembly.lean` |
| Corollary 2.6, subgroups | | `cor_2_6_subgroup_decay` | `cor_2_6_subgroup_baumConnes` | same |
| Corollary 2.6, extensions | | `cor_2_6_extension_decay` | `cor_2_6_extension_baumConnes` | same |
| Theorem 3.3 (1) | `thm_3_3_1_badSet`, `thm_3_3_1_mh` | | | `ConeTheorem.lean` |
| Theorem 3.3 (2) | `thm_3_3_2` | | | `ConeTheorem.lean` |
| Corollary 3.4 | `cor_3_4_odh` | `cor_3_4_decay` | `cor_3_4_baumConnes` | `RelativelyHyperbolic.lean` |
| Theorem 3.6 (1) | `thm_3_6_1_mh` | `thm_3_6_1_decay` | `thm_3_6_1_baumConnes` | `HigherRank.lean` |
| Theorem 3.6 (2) | `thm_3_6_2_odh` | `thm_3_6_2_decay` | `thm_3_6_2_baumConnes` | `HigherRank.lean` |
| Corollary 3.7, products | `cor_3_7_odh` | `cor_3_7_decay` | `cor_3_7_baumConnes` | `FourManifold.lean` |
| Corollary 3.7, four-manifolds | `cor_3_7_fourManifold_odh` | `cor_3_7_fourManifold` | `cor_3_7_fourManifold` | `FourManifold.lean` |
| Theorem 4.1 | `thm_4_1`, `thm_4_1_finite` | | | `Products.lean` |
| Theorem 4.2 | `thm_4_2_odh`, `thm_4_2_odh_undistorted` | `thm_4_2_decay` | `thm_4_2_baumConnes` | `TreeAction.lean`, `Assembly.lean` |
| Theorem 4.4 (1), (2) | `thm_4_4_1`, `thm_4_4_2` | | | `SpacesOver.lean` |
| Theorem 4.4 (3) | `thm_4_4_3` | | | `CubeComplex.lean` |
| Theorem 4.5 | `thm_4_5_odh` | `thm_4_5_decay` | `thm_4_5_baumConnes` | `CoxeterTheorem.lean`, `Assembly.lean` |
| Theorem 5.7 | `thm_5_7_mh` | `thm_5_7_decay` | `thm_5_7_baumConnes` | `TwoComplex.lean` |

Also in Lean: Lemma 2.3 (`lem_2_3`), Proposition 2.4 (`prop_2_4_1`, `prop_2_4_1_invariant`, `prop_2_4_2`), Proposition 3.1 (1) for one layer (`exists_layer`), Lemma 3.2 (`lem_3_2_1`, `lem_3_2_2`), and the sentence on rational angles in Definition 5.1 (`PolygonalComplex.hasFiniteHolonomy_of_rationalAngles`).

**Not formalized:** Theorem 6.1, Propositions 3.1 (2), 3.5, 7.1 and 7.2, and Lemmas 5.2 to 5.6. The abstract of the paper mentions Theorem 6.1, Proposition 3.5 and Propositions 7.1 and 7.2.

## The cited results

Each is a proposition in Lean and appears as a hypothesis of the theorems that use it. None of them is a result of the paper.

| Hypothesis | Content | Source | Used in |
|---|---|---|---|
| `HasPolynomialPartitions X` | finite subsets of `X` have partitions of mesh `s` whose squared Lipschitz constant decays like a power of `s` | [PS1], Proposition 5.7 | every zero decay and Baum–Connes conclusion |
| `DecayCriterion` | a finitely generated group `E` surjecting onto `Q` satisfies the reduced Baum–Connes conjecture if `Q` has zero decay for the image generating family, the kernel `N` is amenable, `log card(N ∩ B_E(R)) = o(R)` for `E`'s word metric, and `Q` embeds in a group acting geometrically on a proper CAT(0) space | [MTY], Lemma 6.4 (Theorems 1.6 and 5.1 for trivial kernel) | every Baum–Connes conclusion |
| `RankRigidityA`, `RankRigidityB` | a nontrivial Hadamard space with a geometric action (A), or a nontrivial cocompact Hadamard space with a group of isometries satisfying the duality condition (B), has a periodic line of rank one, or is a symmetric space or Euclidean building of higher rank, or is a product | [CLS], Theorems A and B | Theorem 3.6 (companion library) |
| `BuildingDimension`, `HomogeneousDimension` | Euclidean buildings and homogeneous Hadamard manifolds have finite asymptotic Assouad–Nagata dimension (`AsdimANLE`, with a lower scale threshold `s₀`, implied by the stronger all-scale finite Nagata dimension of [LS]) | [LS], Propositions 3.3 and 3.6 | Theorem 3.6, Corollary 3.7 (companion library) |
| `ProductIsometries` | an isometry of a finite `ℓ²` product of a finite-dimensional Euclidean space and nontrivial irreducible geodesic spaces not isometric to `ℝ` permutes those factors, provided the product has finite affine rank | [FL], Corollary 1.3 | Theorem 3.6 (2) (companion library) |
| `CompactEmbedding` | a compact subset of a Hadamard space has a bi-Lipschitz embedding in a Euclidean space | [LN], Section 1.2, Proposition 5.3, Corollary 5.4 | Theorem 3.6 (2) (companion library) |
| `TreeGradedOrbits` | if a finitely generated relatively hyperbolic group acts geometrically on a proper CAT(0) space `X`, then `X` is asymptotically tree-graded with respect to the orbits of the peripheral cosets | [DS], Theorem 5.1 (3), for the orbit map | Corollary 3.4 (companion library) |
| `ProjectionSystems` | such a family of subsets has an almost-projection system | [S], Theorem 2.14, one direction | Corollary 3.4 (companion library) |
| `ThreeManifoldDimension` | a proper CAT(0) manifold of dimension three has asymptotic Assouad–Nagata dimension at most three | [PS2], Theorem 4.4 | Corollary 3.7 (companion library) |

Theorem 3.3 and the theorems of Section 4 on membership, and `thm_5_7_mh`, take none of these.

## How the objects are modeled

1. **The classes.** `MemMH` and `MemODH` are Definition 2.2 with its constants in the printed order, for pseudometric spaces. Operators on `ℓ²` of a finite set are real matrices with the operator norm.
2. **CAT(0) spaces.** `IsCAT0 X`: any two points are joined by a geodesic, and the distance from a vertex of a triangle to a point on the opposite side is at most the one in the Euclidean comparison triangle. `seg x y` is the geodesic segment. `IsGeometricAction` is a proper cocompact action by isometries on a nonempty space. `IsHadamard` means a proper CAT(0) space in which every segment between distinct points extends to a line.
3. **Decay.** For a finite generating family `P` and `R ≥ 0`, `convGrowth P R` is `C_w(R)` for the word length of `P`: the supremum of `‖λ(f)‖` on `ℓ²(Γ)` over the finitely supported complex functions `f` with support in the ball of radius `R` and `‖f‖₂ = 1`. For such a finite generating family, `ZeroDecay P` says that `log C_w(R) / R` has the limit zero.
4. **The reduced Baum–Connes conjecture.** `ReducedBaumConnes Γ` (`Definitions.lean`) follows Definition B.1 of [GWY]: evaluation at zero, from the localization algebras of the Rips complexes of `Γ` to their equivariant Roe algebras, is an isomorphism on `K₀` and `K₁` in the limit over the Rips parameter. By Theorem B.3 of [GWY] this is equivalent to the usual form with trivial complex coefficients. This equivalence is cited and not proved here.
5. **Asymptotic cones.** `Cone D` consists of the sequences at bounded rescaled distance from the base points, for a non-principal ultrafilter and scales tending to infinity, with the limit distance. Sequences at distance zero are not identified. A cross-section of a parallel set is the set of lines parallel to the given one, with their distance.
6. **Relative hyperbolicity.** `IsHyperbolicRelativeTo` says that the group with its word metric is asymptotically tree-graded with respect to the left cosets of the subgroups ([S], Definition 1.8). Different cosets count as different pieces, also if their limits in a cone agree. The list of subgroups must not be empty. A hyperbolic group is covered with the trivial subgroup.
7. **Trees.** Theorem 4.2 is stated for a group acting on a tree. For the Bass–Serre tree of a finite graph of groups this is the printed statement. The construction of this tree is not part of the files.
8. **Cube complexes.** For Definition 4.3 the cube complex is given by its 1-skeleton, a median graph. By a theorem of Chepoi these are exactly the 1-skeleta of CAT(0) cube complexes. In Theorem 4.4 (3) the space `X` itself is covered by isometric unit cubes that are glued along faces.
9. **Coxeter groups.** Theorem 4.5 is stated for every proper CAT(0) space with a geometric action of the Coxeter group. The Davis complex is such a space by theorems of Davis and Moussong. It is not defined here.
10. **Manifolds.** In Corollary 3.7 the universal cover of the four-manifold is a proper CAT(0) space that is a product of two topological manifolds. The passage from a closed Riemannian manifold to this metric space, by the theorems of Cartan–Hadamard and de Rham, is not part of the files.
11. **Two-dimensional complexes.** `PolygonalComplex X` describes `X` by vertices, edges and closed 2-cells, each 2-cell with an isometric chart from a convex polygon in the plane. Edges need not lie in a 2-cell. `FlatDir` is the smallest family of directions that contains the boundary directions and is invariant under all unfoldings, and `HasFiniteHolonomy` says that each 2-cell has finitely many of them. Definition 5.1 of the paper defines a complex to be cellularly cocompact when a discrete group acts properly, cocompactly and cellularly by isometries (`IsGeometricAction Γ X` and `𝒞.IsCellular Γ`); `thm_5_7_mh` additionally takes `[ProperSpace X]` explicitly (derived in the paper from the locally finite cocompact piecewise Euclidean CAT(0) structure, not derived in Lean), while `hasFiniteHolonomy_of_rationalAngles` takes `IsCAT0`, `IsGeometricAction` and `IsCellular` without an explicit `[ProperSpace X]`.

`Example.lean` shows that `C_ODH` contains Euclidean spaces and that the diameter interval `[D₀ D(R) R, C₁ R^β]` in Definition 2.2 is nonempty for all large `R` when `β > 1`, `C₁ ≥ 1` and `D₀ ≥ 1` (for `β = 1` the interval is eventually empty). `SquareTiling.lean` verifies that all space, complex and action hypotheses of the membership statement `thm_5_7_mh` hold together for the plane tiled by unit squares with the translations by `ℤ²`.

## Proof outline and where the proofs differ from the paper

The core reduction (`DecayCore.lean`, `Transfer.lean`, `TraceEstimate.lean`) iterates the diameter-halving property of `C_ODH` logarithmically many times against the polynomial partitions of [PS1] to bound `C_w(R)` subexponentially. For Theorem 3.3 (`Layers.lean`, `Fan.lean`, `ConeSpace.lean`, `CrossSection.lean`, `ConeTheorem.lean`), a heavy bad radial layer produces separated segments whose ultralimit yields a parallel-set cross-section that is not locally compact. Where individual proofs differ from the paper:

1. **Theorem 3.6** does not use Proposition 3.5. Symmetric spaces and Euclidean buildings have finite Nagata dimension by [LS], and Proposition 2.4 (2) applies.
2. **Corollary 3.4** gets the contraction property directly from Sisto's projections, without the theorem of Cashen that the paper cites.
3. **Theorem 4.4 (3)** is proved for median graphs by induction over convex subsets, and then transferred to the CAT(0) metric.
4. **Theorem 4.5** uses the geometric representation. The reflections are coloured by a finite quotient of the group, so that walls of one colour are nested. Each colour gives a tree-like pseudometric, and the word metric is their sum.
5. **Theorem 5.7** uses no disk diagrams and no angle sums. A finite set is cut at a point `v` where the sum of the distances to it is minimal. The segments from `v` in flat directions, and in directions at multiples of 45 degrees to them, form a tree. Each part of the complement contains at most three fifths of the set. Repeating the cut gives the class `C_MH`. The steps are in `MedianCut.lean`, `DirectionTree.lean`, `Transport.lean`, `PolyLabels.lean`, `PolyDiverge.lean` and `CutsMH.lean`.

## Checks

`bash scripts/check.sh` checks the hashes in `FROZEN_STATEMENTS_SHA256SUMS`, scans the sources, builds the library and compares the axioms of every declaration in `CLAIM_MAP.tsv` with `AUDIT.md`. `lake env lean PrintAxioms.lean` prints the main statements with their axioms.

`lake comparator` checks that the library proves exactly the statements in `RegistryChallenge.lean`:

```bash
lake comparator --config=comparator.json
lake comparator --paranoid --config=comparator.json
```

## References

- [CLS] N. Cavallucci, A. Lytchak and S. Stadler, *Rank rigidity for Hadamard spaces*, arXiv:2612.31289v1.
- [DS] C. Druţu and M. V. Sapir, *Tree-graded spaces and asymptotic cones of groups*, Topology **44** (2005), 959–1058.
- [FL] T. Foertsch and A. Lytchak, *The de Rham decomposition theorem for metric spaces*, Geometric and Functional Analysis **18** (2008), 120–143.
- [GWY] E. Guentner, R. Willett and G. Yu, *Dynamical complexity and controlled operator K-theory*, Astérisque **451** (2024).
- [LN] A. Lytchak and K. Nagano, *Geodesically complete spaces with an upper curvature bound*, Geometric and Functional Analysis **29** (2019), 295–342.
- [LS] U. Lang and T. Schlichenmaier, *Nagata dimension, quasisymmetric embeddings, and Lipschitz extensions*, International Mathematics Research Notices (2005), no. 58, 3625–3655.
- [MTY] Q. Ma, S. Tiwari and G. Yu, *Decay rate and the Baum–Connes conjecture for high rank cocompact lattices*, arXiv:2612.24252v1.
- [PS1] J. W. Peteranderl and S. Stadler, *Linear isoperimetric inequalities in cocompact Hadamard spaces*, arXiv:2612.22848v1.
- [PS2] P. Papasoglu and E. Swenson, *Asymptotic dimension of 3-dimensional CAT(0) manifolds*, arXiv:2609.01819v2.
- [S] A. Sisto, *Projections and relative hyperbolicity*, L'Enseignement Mathématique **59** (2013), 165–181.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
