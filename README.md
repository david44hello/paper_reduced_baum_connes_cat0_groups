# The Reduced Baum–Connes Conjecture Holds for Broad Classes of CAT(0) Groups Beyond Finite Assouad–Nagata Dimension

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/ZBNFZ.DTBRF  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25533818  
**Hexagon Math:** https://hexagonmath.org/2612.07013

## Abstract

We prove the reduced Baum–Connes conjecture with trivial complex coefficients and zero convolution decay rate for broad classes of cocompact CAT(0) groups without assuming finite asymptotic Assouad–Nagata dimension. We introduce a quasi-isometry-invariant class of metric spaces defined by one-step operator diameter-halving. Any discrete group acting properly and cocompactly by isometries on a proper CAT(0) space in this class satisfies the conjecture, as do its finitely generated subgroups and finitely generated amenable-kernel extensions with subexponential ambient kernel growth. Our class contains all finite asymptotic Assouad–Nagata dimension spaces and is closed under finite products, geodesic-separating CAT(0) trees, and recursive bounded-degree cube complexes of spaces; for groups, it persists under finite graphs of groups (with ambient-metric vertex groups) and relative hyperbolicity within CAT(0) groups. Further examples — where finiteness of this dimension remains open — are the universal covers of all closed real-analytic nonpositively curved 4-manifolds (allowing arbitrary intersecting walls) and all locally finite, cellularly cocompact two-dimensional piecewise-Euclidean CAT(0) polygonal complexes with finite flat-edge holonomy.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_reduced_baum_connes_cat0_groups/tree/main/lean (checked with lake comparator using nanoda 0.4.32 on 15 statements covering Theorem 2.5, Corollary 2.6, Theorem 3.3, Theorem 4.1 for two factors, membership in Theorems 4.2 and 4.5, and Theorem 5.7). Of 46 mapped statements covering eight of the nine main theorems (Theorems 2.5, 3.3, 3.6, 4.1, 4.2, 4.4, 4.5, and 5.7) together with Corollaries 2.6, 3.4, and 3.7, Lemma 2.3, Proposition 2.4, Proposition 3.1(1) in one-layer form, Lemma 3.2, and the rational-angle criterion of Definition 5.1, 20 are proved unconditionally (including all membership results of Theorems 3.3, 4.1, 4.2, 4.4, 4.5, and 5.7) and 26 are proved conditionally from explicit published results passed as theorem parameters (not formalized in Lean, and not custom Lean axioms): Peteranderl–Stadler (Prop. 5.7) for all zero-decay conclusions; Ma–Tiwari–Yu (Lemma 6.4) for all reduced Baum–Connes conclusions (using the localization-algebra formulation of Guentner–Willett–Yu, Def. B.1, whose equivalence with the standard assembly map is cited from their Thm. B.3); Cavallucci–Lytchak–Stadler (Thms. A and B), Lang–Schlichenmaier (Props. 3.3 and 3.6), Foertsch–Lytchak (Cor. 1.3), and Lytchak–Nagano (§1.2, Prop. 5.3, Cor. 5.4) for Theorem 3.6 (with the de Rham splitting given as a hypothesis in part (2)); Druţu–Sapir (Thm. 5.1(3)) and Sisto (Thm. 2.14) for Corollary 3.4; and Papasoglu–Swenson (Thm. 4.4) for Corollary 3.7. No step proved by this paper is assumed; Theorems 3.6, 4.4(3), 4.5, and 5.7 use alternate formal proofs documented in the repository guide, and standard bridges (Bass–Serre trees, Chepoi's median-graph theorem, the Davis–Moussong complex, Cartan–Hadamard/de Rham splitting, and properness in Theorem 5.7) are cited or passed as explicit hypotheses rather than derived in Lean. Theorem 6.1 (irreducible rank-1 real-analytic 4-manifolds), Proposition 3.5 (direct regular ideal point theorem), and Propositions 7.1 and 7.2 (strict separation on T_3 × R^3 and H^2 × H^2), together with Proposition 3.1(2) and Lemmas 5.2–5.6, are not formalized.

Theorem numbers above are as in version 2 of the paper. In version 3, technical proofs were moved into Appendices A–D without changing any formalized statement; the numbering crosswalk is:

- `v3` Theorem 5.4 = `v2` Theorem 5.7; `v3` Proposition 5.2 = `v2` Proposition 5.5; `v3` Lemma 5.3 = `v2` Lemma 5.6
- `v3` Proposition 6.3 = `v2` Proposition 6.5
- `v3` Appendix B Lemmas B.1–B.3 = `v2` Lemmas 5.2–5.4
- `v3` Appendix C Lemmas C.1–C.2 = `v2` Lemmas 6.3–6.4 (with an explicit subsequence-extraction step added inside Lemma C.2)
- `v3` Appendix D Propositions D.1–D.2 = `v2` Propositions 7.1–7.2

All other theorem, proposition, corollary, and definition numbers in Sections 2–6 match version 2 verbatim (version 3 also adds overview Theorems 1.1–1.2 in Section 1 and Conjectures 7.1–7.2 / Open Questions 7.3–7.4 in Section 7), and `lean/` and `comparator/` are unchanged from version 2.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_reduced_baum_connes_cat0_groups/

## Contents

- `paper/reduced_baum_connes_cat0_groups_v3.pdf`: the paper (v3, 48 pages).
- `paper/reduced_baum_connes_cat0_groups_v3.tex`: its LaTeX source.
- `paper/fig1_scale_compression.pdf, paper/fig2_4manifold_walls.pdf`: the figures.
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
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_reduced_baum_connes_cat0_groups/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_reduced_baum_connes_cat0_groups/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 13:30:09 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982007** (`2026-12-28 13:51:37 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
