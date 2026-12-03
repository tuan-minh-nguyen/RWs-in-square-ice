# SMX75C2I1 adaptive/source-geometry checkpoint — complete verification

Mathematical source: `83a5527b5eef55e0e086d33ca8c03e7d7acaba29`.
A complete dependency-assisted build and registered audit registry completed
in 33m43s. It establishes the bounded adaptive transition and bounded
source-domain return estimates, not the finite power law or changing-cell
contraction.

## Complete gate

* **2,205 modules are valid for the exact dependency-aware cache key.**
* **1,359 registered audits passed**, with only `propext`,
  `Classical.choice` and `Quot.sound`.
* **371 Lean invocations** including fallback/reference repair: 1,026 safe
  audits into 33 bundles and 333 independent audits; no bundles were replayed.
* **495 additional audits without references.**
* All **864 reference-covered logs matched after five independent mismatch
  replays**, including byte-identical recovered outputs.

`BUILD_SMX75C2I1_FULL_HLFET.log` explicitly reports
`All 2205 modules are already valid for this exact cache key.` The build state
contains 2,198+7 = 2,205 modules and SHA-256
`45afd67e9189e5d70b0777e5f57bc5384e2bf260e743a8f521d561d0fde486b8`.
The actual registry took 33:12.22 and reached 8,033,564 KiB peak RSS. This is
cache-assisted, not cold or hosted CI evidence. Mathematical sources, registry,
manuscript and dependency pins remained unchanged; O4 was not resumed.

## Registry archive and receipt

| Field | Value |
|---|---|
| Raw bytes / lines | 220,735,581 / 2,889,405 |
| Raw SHA-256 | `263756f17b9729d45d2b03399dd509bbfc2fa63c5ec7c18f5a9772ebdfb48aff` |
| Compressed bytes | 2,371,288 |
| Compressed SHA-256 | `020769f9fac4b63dbdb53d7e771516e7eba8a2c703f67a3c5c0e03e8ed8f5d4e` |

`xz -t` passed and archive decompression gives the raw SHA above.
`verification/run-SMX75C2I1-full.sha256` records raw and archive hashes.
`SMX75C2I1_FULL_VERIFICATION.sha256` records one SHA per registered audit; all
1,359 entries pass `verification/SMX75C2I1-full-sha256-check.log`.

Lean remains 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), Mathlib
remains `0df444a360eaa60ab8c11dca51a86af692955474`. Toolchain, manifest and
manuscript retain hashes `3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71`,
`13443a4f7f6cd5ff256ad0a3e064e3b153a0c55d7090777bba25d3c2de27cf56`,
`84b7ab36fa9f5f3a57cd8224d9e6e914bf9c80ec72ac6440dfc20361012dda63`.

## What this does not discharge

The exact source-faithful essential-height selector, adaptive absolute
Domination, global loop-count and joint protected-scale statistics,
source-domain implementation of arbitrary Q_r selection, second large-domain
resampling, whole-region power, `celcoupl`/`celmix`, canonical mean defect,
`celnewl2`, `celnewgd`, full `celdec`, `celshort`, `celwide.variance`, `celwide`,
`celall`, `qrate`, `qip`, `MainMomentStatement` and `thm:main` remain open.
The bounded one-transition and source-geometry results are not a completed
adaptive height recursion or covariance application.
