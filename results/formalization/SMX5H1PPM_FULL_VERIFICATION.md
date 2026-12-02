# Sixth-wave full verification

Source commit: `90bbd11e2b2a9c7118c4478778846703af6acebc`.
Lean 4.33.1; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

The HLFET exact-cache build at `--jobs 2 --memory-mib 14336` passed with all
**1,977 modules valid for the exact cache key**. Each new module had previously
been freshly elaborated in independent reviews and in canonical targeted
builds. The full gate is not described as cache-free.

The complete batched registry exited 0 in **26m57.42s**, making **254 Lean
invocations**. It verified **1,242 audits**, scanned all **1,977 sources**,
and allowed only `propext`, `Classical.choice` and `Quot.sound`.

- 1,026 safe audits in 33 bundles; 216 independently; no bundle fallbacks.
- All 864 reference-covered logs matched after five independent replays;
  378 further fresh audits had no independent reference.
- `verification/run-SMX5H1PPM-full.log.xz`, raw SHA
  `7732a5742dee9af045c49d3caead77c8e36ade6be0e10d855114bbad21c8bb05`.
- `SMX5H1PPM_FULL_VERIFICATION.sha256` covers all 1,242 registered audit
  receipts. `SMX5H1PPM_COMPRESSED_LOGS.tsv` records handling of large logs;
  existing compressed logs were not overwritten.

The five accepted bounded packages are conditional exterior-cell
factorization; regularized band-current summation; original-law fixed-
interval qcur reduction retaining the original backward hypothesis; literal
physical residual fourth moments/clipping; and the periodic mass-zero B2A2
finite-spectral functional calculus. Their mathematical boundaries and
reproduction evidence are in `SMX5H1PPM_M2_M5_M7_M8_INTEGRATION.md` and
`SMX5H1PPM_M6_PHASE_INTEGRATION.md`. The phase audit records 103 module-index
entries: 61 available signatures and 42 explicitly labelled compiler
artifacts without ConstantInfo.

Original-law reflection, changing-cell scale recursion and exterior Jordan
identification ended without a solution in this run. Full plane covariance,
native-band vanishing limits, nonperiodic action, actual full qmom/qcur, QIP,
`MainMomentStatement` and `thm:main` remain open. The main branch and O4
workspace are not advanced; this is not a cache-free final release.
