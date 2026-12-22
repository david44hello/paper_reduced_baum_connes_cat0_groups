# Comparator configuration

`Challenge.lean` states Theorem 2.5, Corollary 2.6, Theorem 3.3, Theorem 4.1 (two factors), Theorem 4.2 (membership), Theorem 4.5 (membership) and Theorem 5.7 (15 compared main statements), with all definitions behind them and with the proofs left open.
It is the same file as `../lean/RegistryChallenge.lean`. `lake comparator`
checks that the library `BaumConnesCAT0` proves each of these statements exactly, using only the axioms
`propext`, `Classical.choice` and `Quot.sound`.

## How to verify

Copy the contents of `../lean/` into one workspace, put this folder's files beside them (this folder's
`lakefile.toml` replaces the one from `../lean/`), then run:

```bash
lake comparator --config=comparator.json
```

With `--paranoid` added, the exported solution is also checked by Lean's kernel in paranoid mode, Lean4Lean,
the NanoDa bundled with `lake comparator`, con-leche and con-ron.

`comparator.json` selects the NanoDa bundled with `lake comparator` (`enable_nanoda`). To use a standalone NanoDa
0.4.32 instead, in a local copy of `comparator.json` omit `enable_nanoda` and set
`"external_kernels": {"nanoda": ["/absolute/path/to/nanoda_bin"]}`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
