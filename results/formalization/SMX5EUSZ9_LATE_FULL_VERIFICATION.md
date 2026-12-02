# Fifth-wave full verification

Source commit: `e3cb9b91477aaebda2cbea3b697e28a9dc610267`.
Lean 4.33.1; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

The HLFET exact-cache build at `--jobs 2 --memory-mib 14336` passed with all
**1,970 modules valid for the exact cache key**. The accepted new modules had
also been freshly built in independent member reviews and in the canonical
`BUILD_SMX5EUSZ9_M1_M5_M7.log`. This was not a cold build.

The complete `verify_square_ice_additions_batched.py --jobs 2 --batch-size 32`
registry exited 0 in **27m57.31s** with **249 Lean invocations**. It verified
**1,237 audits**, scanned all **1,970 sources**, and found only permitted
axioms: `propext`, `Classical.choice`, `Quot.sound`.

- 1,026 safe audits in 33 bundles; 211 independently; no bundle fallbacks.
- 864 reference-covered logs byte-identical after the required five
  independent replays; 373 further fresh audits without references.
- `verification/run-SMX5EUSZ9-late-full.log.xz`, raw SHA
  `bc681f0f72d29ea022dc077711b6322efc95bee344c2c0984142e622d2d712b3`.
- `SMX5EUSZ9_LATE_FULL_VERIFICATION.sha256` has one hash-checked receipt for
  every one of the 1,237 registered audits. Large-output raw/compressed
  records are in `SMX5EUSZ9_LATE_COMPRESSED_LOGS.tsv`; pre-existing compressed
  artifacts were not overwritten.

The three new packages are: mixed natural-time compensated products on the
actual observed filtration/kernel, disjoint finite sign-cylinder
factorization, and native colour-box arrow locality. Their exact conditional
scope is recorded in `SMX5EUSZ9_M1_M5_M7_INTEGRATION.md`. They do not prove
continuous-time covariation, separated-cell covariance decay, an actual
full-plane sign coupling, or QIP/main. The later five-package sixth candidate
is separate from the counts in this receipt. Development and O4 worktrees
were not changed. No cache-free final release or main-branch advance is
asserted.
