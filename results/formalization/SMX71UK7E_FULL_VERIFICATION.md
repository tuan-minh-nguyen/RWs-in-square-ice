# SMX71UK7E finite-coupling checkpoint — complete verification

Mathematical source: `8d3ed17d20fe64a3ce18b8d9a7e78a8ddc32c4d9`.
The complete cache-assisted gate passed in 33m43s. This report confirms a
bounded finite common-circuit and Corollary-4.3 return stage, not the power
law, changing-cell recursion, `qip`, `MainMomentStatement` or `thm:main`.

## Complete result

* **2,198 modules** are valid for the exact dependency-aware cache key.
* **1,355 + 2 = 1,357 registered audits passed**, with only `propext`,
  `Classical.choice` and `Quot.sound`.
* **369 Lean invocations**, including reference repair: 1,026 safe audits in
  33 bundles and 331 independent audits, with no bundle replay required.
* **493 audits without references** executed freshly; every one of the other
  864 reference-covered logs matched after five independent mismatch replays.

The actual registry took 33:28.70, peak RSS 8,002,148 KiB. Source, tests,
registry, dependencies and manuscript did not change during the complete
registry phase. `BUILD_SMX71UK7E_RETRY_FULL_HLFET.log` explicitly reports:
`All 2198 modules are already valid for this exact cache key.` The build state
contains 2,198 modules and has SHA-256
`a2dc6159db73b2f0746ccfc0b2a5c9ee0c5bb0e4ebb0b6ddcbab27e174b98772`.

An initial tag-selection error and a subsequent foreground timeout interrupted
one replay before registry completion. Those incomplete artefacts were excluded
and the retry has a separate `SMX71UK7E_RETRY` manifest and archive. Only the
complete background retry supports this report; the older initial build log is
retained as process provenance but is not a completed registry claim. No O4
work was performed. Hosted CI is not inferred from this local gate.

## Registry archive and hashes

| Field | Value |
|---|---|
| Raw bytes / lines | 218,009,979 / 2,855,404 |
| Raw SHA-256 | `dee3ed969e0101be9820a7bf6137811bef3996d620c00af33acedf0477d887e5` |
| Compressed bytes | 2,342,232 |
| Compressed SHA-256 | `d717756dc21527b017d919573f3595bca32110ca9c08d959c478caf7adb618db` |

`xz -t` passes and archive decompression reproduces the raw SHA above.
`verification/run-SMX71UK7E_RETRY-full.sha256` records raw/archive SHA-256.
`SMX71UK7E_RETRY_FULL_VERIFICATION.sha256` contains one entry per registered
audit; all 1,357 checks in `verification/SMX71UK7E_RETRY-full-sha256-check.log`
pass. The full audit is batched and reference-compared where available; this
is **cache-assisted and not a cold build**.

Toolchain remains Lean 4.33.1/compiler
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
Mathlib remains `0df444a360eaa60ab8c11dca51a86af692955474`.
Toolchain, manifest and manuscript hashes remain
`3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71`,
`13443a4f7f6cd5ff256ad0a3e064e3b153a0c55d7090777bba25d3c2de27cf56`,
`84b7ab36fa9f5f3a57cd8224d9e6e914bf9c80ec72ac6440dfc20361012dda63`.

The adaptive iteration, loop-count estimate and source-domain instantiation,
absolute domination, observation-box enclosure, second large-domain
resampling, and full quantitative power remain open. The finite package,
`smx71uk7e`'s two accepted directions, must not be read as proof of the full
source proposition or complete changing-cell recursion.
