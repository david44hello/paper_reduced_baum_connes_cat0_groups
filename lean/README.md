<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-24-000318](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000318&version=1).**

The formalized main theorems are proved, given cited theorems from the literature (cited inputs and scope exceptions listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again for the theorems in its entry | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_reduced_baum_connes_cat0_groups/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_reduced_baum_connes_cat0_groups).

This folder proves eight of the nine main theorems of *Reduced Baum–Connes Conjecture Proven for New Families of CAT(0) Groups* in Lean 4, with Corollaries 2.6, 3.4 and 3.7:

- **Theorem 2.5**: a group that acts properly and cocompactly by isometries on a nonempty proper CAT(0) space in the class `C_ODH` has zero convolution decay rate and satisfies the reduced Baum–Connes conjecture.
- **Theorem 3.3**: proper cocompact CAT(0) spaces whose asymptotic cones have locally compact parallel-set cross-sections, and those with nonempty closed subsets uniformly in `C_ODH` satisfying (P1*), (P2) and (P3), with a common positive contraction constant.
- **Theorem 3.6**: irreducible higher-rank Hadamard spaces with geometric group actions, and the finite `ℓ²` products satisfying the explicit splitting and factor hypotheses of `thm_3_6_2_odh`.
- **Theorems 4.1, 4.2, 4.4, 4.5**: finite `ℓ²` products, finitely generated groups acting on trees with `C_ODH` vertex stabilizers, trees and cube complexes of spaces, CAT(0) cube complexes, and proper CAT(0) spaces with geometric actions of finitely generated Coxeter groups.
- **Theorem 5.7**: proper, locally finite two-dimensional piecewise Euclidean CAT(0) complexes with a geometric cellular group action and finite flat-edge holonomy. Complexes of this kind whose corner angles are rational multiples of `π` have finite flat-edge holonomy.

**Not formalized:** Theorem 6.1 (real-analytic four-manifolds), Proposition 3.5 (the regular ideal point theorem) and Propositions 7.1 and 7.2 (strict separation).

**Cited results as hypotheses.** Theorems 3.3, 4.1 and 4.4 and the membership parts of Theorems 4.2, 4.5 and 5.7 need none. Zero decay takes one result of Peteranderl and Stadler. The Baum–Connes conclusions also take one of Ma, Tiwari and Yu. Theorem 3.6 and Corollaries 3.4 and 3.7 take further published results. Each of them is a visible hypothesis of the theorem. [WHAT_TO_READ.md](WHAT_TO_READ.md) lists them with their sources, and explains the definitions.

Every checked declaration uses only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The one file with open proofs is `RegistryChallenge.lean`, which holds the 15 compared main statements (Theorem 2.5, Corollary 2.6, Theorem 3.3, Theorem 4.1 for two factors, membership in Theorems 4.2 and 4.5, and Theorem 5.7) and their supporting definition lemmas for `lake comparator`; the remaining 31 mapped declarations stand in the companion library `BaumConnesCAT0`.

## How to verify

Install Lean with `elan` (the version is pinned in `lean-toolchain`) and run this in the `lean/` folder:

```bash
bash scripts/check.sh
```

The script checks the hashes of the statement files, scans all sources, builds the library and compares the reported axioms with `AUDIT.md`. The last line reads `PASS Build, source scan and mapped declaration audit.` The comparison with `RegistryChallenge.lean` is a separate command, `lake comparator --config=comparator.json`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
