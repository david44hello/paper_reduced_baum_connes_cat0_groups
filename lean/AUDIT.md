# Kernel axiom audit

Lean reported dependencies for 46 distinct declarations in 46 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 6.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `BaumConnesCAT0.PolygonalComplex.hasFiniteHolonomy_of_rationalAngles` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.cor_2_6_extension_baumConnes` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.cor_2_6_extension_decay` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.cor_2_6_subgroup_baumConnes` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.cor_2_6_subgroup_decay` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.cor_3_4_baumConnes` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.cor_3_4_decay` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.cor_3_4_odh` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.cor_3_7_baumConnes` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.cor_3_7_decay` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.cor_3_7_fourManifold` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.cor_3_7_fourManifold_odh` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.cor_3_7_odh` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.exists_layer` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.lem_2_3` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.lem_3_2_1` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.lem_3_2_2` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.prop_2_4_1` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.prop_2_4_1_invariant` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.prop_2_4_2` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.thm_2_5_baumConnes` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.thm_2_5_decay` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.thm_3_3_1_badSet` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.thm_3_3_1_mh` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.thm_3_3_2` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.thm_3_6_1_baumConnes` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.thm_3_6_1_decay` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.thm_3_6_1_mh` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.thm_3_6_2_baumConnes` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.thm_3_6_2_decay` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.thm_3_6_2_odh` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.thm_4_1` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.thm_4_1_finite` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.thm_4_2_baumConnes` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.thm_4_2_decay` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.thm_4_2_odh` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.thm_4_2_odh_undistorted` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.thm_4_4_1` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.thm_4_4_2` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.thm_4_4_3` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.thm_4_5_baumConnes` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.thm_4_5_decay` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.thm_4_5_odh` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.thm_5_7_baumConnes` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.thm_5_7_decay` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `BaumConnesCAT0.thm_5_7_mh` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
