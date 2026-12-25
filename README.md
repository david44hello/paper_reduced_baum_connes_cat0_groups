# Reduced Baum–Connes Conjecture Proven for New Families of CAT(0) Groups

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/ZBNFZ.DTBRF  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25588521  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25533818

## Abstract

Let Γ be a finitely generated discrete group acting properly and cocompactly by isometries on a proper CAT(0) space X. By Ma, Tiwari, and Yu and Lafforgue, the reduced Baum–Connes conjecture with trivial complex coefficients holds for Γ whenever Γ has zero lower convolution decay rate, liminf_{R→∞} R^{-1} log C_w(R) = 0; previously, this was established for CAT(0) groups under the additional assumption of finite asymptotic Assouad–Nagata dimension of X.

We remove the finite asymptotic Assouad–Nagata dimension hypothesis across a broad, quasi-isometry-invariant, recursively closed class C_ODH of metric spaces defined by one-step operator diameter-halving. Combining the polynomial localization of Peteranderl and Stadler with iterative Perron-eigenvector re-computation and an explicit variable-scale refinement of Ma–Tiwari–Yu's midpoint trace estimate, we prove that every cocompact CAT(0) group acting on X ∈ C_ODH has zero decay rate and satisfies the reduced Baum–Connes conjecture, and that the same holds unconditionally for every finitely generated subgroup H ≤ Γ (even distorted or non-CAT(0)) and every finitely generated group E sitting in an extension 1 → N → E → H → 1 with amenable kernel N satisfying log|N ∩ B_E(R)| = o(R). We prove that C_ODH contains all spaces of finite asymptotic Assouad–Nagata dimension and is closed under quasi-isometric embeddings, finite metric products, finite graphs of finitely generated groups (with arbitrary edge groups, no convexity hypothesis, and vertex groups in C_ODH for the ambient word metric), CAT(0) trees of spaces, uniform recursive bounded-degree CAT(0) cube complexes of spaces, and relative hyperbolicity for CAT(0) groups with arbitrary (not necessarily convex) C_ODH peripherals. Beyond the classes for which finite asymptotic Assouad–Nagata dimension is known, we establish membership in C_ODH for: every proper cocompact CAT(0) space whose asymptotic cones have locally compact parallel-set cross-sections; the universal cover of every closed real-analytic nonpositively curved Riemannian 4-manifold (with arbitrary intersecting higher-rank submanifolds, wall cycles, and singular angles, extending beyond the disjoint-wall relatively hyperbolic regime of Hindawi); and every locally finite cellularly cocompact 2-dimensional piecewise-Euclidean CAT(0) polygonal complex with finite flat-edge holonomy (covering all locally finite cellularly cocompact rational-angle 2-dimensional CAT(0) complexes, including rational-angle examples carrying geometric actions of Property (T) groups). We also give direct, asdim_AN-free proofs of membership in C_ODH for every irreducible higher-rank Hadamard space with a geometric group action (via Cavallucci–Lytchak–Stadler and a direct regular ideal point theorem for symmetric spaces and arbitrary-rank Euclidean buildings), the Moussong–Davis complex of every finitely generated Coxeter group, and all finite-dimensional bounded-degree CAT(0) cube complexes. Finally, we show on both T_3 × ℝ³ and the 4-dimensional smooth Riemannian manifold ℍ² × ℍ² that recursive operator diameter-halving strictly extends single-basepoint finite radial contraction.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_reduced_baum_connes_cat0_groups/tree/main/lean (checked with lake comparator using nanoda 0.4.32 on 15 statements covering Theorem 2.5, Corollary 2.6, Theorem 3.3, Theorem 4.1 for two factors, membership in Theorems 4.2 and 4.5, and Theorem 5.7). Of 46 mapped statements covering eight of the nine main theorems (Theorems 2.5, 3.3, 3.6, 4.1, 4.2, 4.4, 4.5, and 5.7) together with Corollaries 2.6, 3.4, and 3.7, Lemma 2.3, Proposition 2.4, Proposition 3.1(1) in one-layer form, Lemma 3.2, and the rational-angle criterion of Definition 5.1, 20 are proved unconditionally (including all membership results of Theorems 3.3, 4.1, 4.2, 4.4, 4.5, and 5.7) and 26 are proved conditionally from explicit published results passed as theorem parameters (not formalized in Lean, and not custom Lean axioms): Peteranderl–Stadler (Prop. 5.7) for all zero-decay conclusions; Ma–Tiwari–Yu (Lemma 6.4) for all reduced Baum–Connes conclusions (using the localization-algebra formulation of Guentner–Willett–Yu, Def. B.1, whose equivalence with the standard assembly map is cited from their Thm. B.3); Cavallucci–Lytchak–Stadler (Thms. A and B), Lang–Schlichenmaier (Props. 3.3 and 3.6), Foertsch–Lytchak (Cor. 1.3), and Lytchak–Nagano (§1.2, Prop. 5.3, Cor. 5.4) for Theorem 3.6 (with the de Rham splitting given as a hypothesis in part (2)); Druţu–Sapir (Thm. 5.1(3)) and Sisto (Thm. 2.14) for Corollary 3.4; and Papasoglu–Swenson (Thm. 4.4) for Corollary 3.7. No step proved by this paper is assumed; Theorems 3.6, 4.4(3), 4.5, and 5.7 use alternate formal proofs documented in the repository guide, and standard bridges (Bass–Serre trees, Chepoi's median-graph theorem, the Davis–Moussong complex, Cartan–Hadamard/de Rham splitting, and properness in Theorem 5.7) are cited or passed as explicit hypotheses rather than derived in Lean. Theorem 6.1 (irreducible rank-1 real-analytic 4-manifolds), Proposition 3.5 (direct regular ideal point theorem), and Propositions 7.1 and 7.2 (strict separation on T_3 × R^3 and H^2 × H^2), together with Proposition 3.1(2) and Lemmas 5.2–5.6, are not formalized.

Theorem numbers as in version 2 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000318&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_reduced_baum_connes_cat0_groups/

## Contents

- `paper/reduced_baum_connes_cat0_groups_v2.pdf`: the paper (v2, 42 pages).
- `paper/reduced_baum_connes_cat0_groups_v2.tex`: its LaTeX source.
- `lean/` and `comparator/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_reduced_baum_connes_cat0_groups/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_reduced_baum_connes_cat0_groups/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 16:11:40 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981196** (`2026-12-22 17:27:13 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_reduced_baum_connes_cat0_groups/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_reduced_baum_connes_cat0_groups/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 05:36:11 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981399** (`2026-12-24 05:59:36 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
