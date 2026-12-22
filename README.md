# Reduced Baum–Connes Conjecture Proven for New Families of CAT(0) Groups

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))
**Preprint (MathPreprints):** [https://mathpreprints.org/ZBNFZ.DTBRF](https://mathpreprints.org/ZBNFZ.DTBRF)
**Zenodo (v1):** https://doi.org/10.5281/zenodo.25533819 (all versions: https://doi.org/10.5281/zenodo.25533818)
**GitHub (v1):** [https://github.com/david44hello/paper_reduced_baum_connes_cat0_groups/tree/v1](https://github.com/david44hello/paper_reduced_baum_connes_cat0_groups/tree/v1)

## Abstract

Let Γ be a finitely generated discrete group acting properly and cocompactly by isometries on a proper CAT(0) space X. By Ma, Tiwari, and Yu and Lafforgue, the reduced Baum–Connes conjecture with trivial complex coefficients holds for Γ whenever Γ has zero lower convolution decay rate, liminf_{R→∞} R^{-1} log C_w(R) = 0; previously, this was established for CAT(0) groups under the additional assumption of finite asymptotic Assouad–Nagata dimension of X.

We remove the finite asymptotic Assouad–Nagata dimension hypothesis across a broad, quasi-isometry-invariant, recursively closed class C_ODH of metric spaces defined by one-step operator diameter-halving. Combining the polynomial localization of Peteranderl and Stadler with iterative Perron-eigenvector re-computation and an explicit variable-scale refinement of Ma–Tiwari–Yu's midpoint trace estimate, we prove that every cocompact CAT(0) group acting on X ∈ C_ODH has zero decay rate and satisfies the reduced Baum–Connes conjecture, and that the same holds unconditionally for every finitely generated subgroup H ≤ Γ (even distorted or non-CAT(0)) and every finitely generated group E sitting in an extension 1 → N → E → H → 1 with amenable kernel N satisfying log|N ∩ B_E(R)| = o(R). We prove that C_ODH contains all spaces of finite asymptotic Assouad–Nagata dimension and is closed under quasi-isometric embeddings, finite metric products, finite graphs of finitely generated groups (with arbitrary edge groups, no convexity hypothesis, and vertex groups in C_ODH for the ambient word metric), CAT(0) trees of spaces, uniform recursive bounded-degree CAT(0) cube complexes of spaces, and relative hyperbolicity for CAT(0) groups with arbitrary (not necessarily convex) C_ODH peripherals. Beyond the classes for which finite asymptotic Assouad–Nagata dimension is known, we establish membership in C_ODH for: every proper cocompact CAT(0) space whose asymptotic cones have locally compact parallel-set cross-sections; the universal cover of every closed real-analytic nonpositively curved Riemannian 4-manifold (with arbitrary intersecting higher-rank submanifolds, wall cycles, and singular angles, extending beyond the disjoint-wall relatively hyperbolic regime of Hindawi); and every locally finite cellularly cocompact 2-dimensional piecewise-Euclidean CAT(0) polygonal complex with finite flat-edge holonomy (covering all locally finite cellularly cocompact rational-angle 2-dimensional CAT(0) complexes, including rational-angle examples carrying geometric actions of Property (T) groups). We also give direct, asdim_AN-free proofs of membership in C_ODH for every irreducible higher-rank Hadamard space with a geometric group action (via Cavallucci–Lytchak–Stadler and a direct regular ideal point theorem for symmetric spaces and arbitrary-rank Euclidean buildings), the Moussong–Davis complex of every finitely generated Coxeter group, and all finite-dimensional bounded-degree CAT(0) cube complexes. Finally, we show on both T_3 × ℝ³ and the 4-dimensional smooth Riemannian manifold ℍ² × ℍ² that recursive operator diameter-halving strictly extends single-basepoint finite radial contraction.

## Contents

- `paper/reduced_baum_connes_cat0_groups_v1.pdf`: compiled PDF (42 pages, v1)
- `paper/reduced_baum_connes_cat0_groups.tex`: standalone LaTeX source (the bibliography is inside the file, no external figures)
- `timestamps/`: cryptographic timestamp proofs (RFC 3161 and OpenTimestamps)

## Build

```bash
cd paper
pdflatex -interaction=nonstopmode reduced_baum_connes_cat0_groups.tex
pdflatex -interaction=nonstopmode reduced_baum_connes_cat0_groups.tex
pdflatex -interaction=nonstopmode reduced_baum_connes_cat0_groups.tex
```

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 16:11:40 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981196** (`2026-12-22 17:27:13 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

## Rights

All rights reserved. Copyright (C) 2026 Dave Goel.
