# SMX7SCNX7 complete verification — 2,266 modules / 1,389 audits

## Source and scope

Mathematical source: `7430355c2766aadcb424203dbe0f0bd0b637051a` on `main`.
Toolchain: Lean 4.33.1, pinned Mathlib unchanged. O4 was not resumed.

This checkpoint covers the seven bounded packages integrated through contiguous
cell-matrix covariance. **The later scalar-trial integration at
`4feddf03f16a49c67e62a4d593be33928e823084` has only focused audit coverage to
2,269 modules/1,390 audits at this stage; it is not included in this full gate.**

## Completed registry

The exact dependency-aware build was followed by a complete registered audit
pass. It establishes **2,266 local modules** and **1,389 unique registered
audits**, scanning every local source for forbidden declarations and checking
that only `propext`, `Classical.choice` and `Quot.sound` occur in audited
declarations.

The original foreground wrapper stopped twice at its one-hour limit before
per-file outputs were emitted. The completed 33 bundle logs were preserved;
their 1,029 sections were recovered by generated boundary tokens, with 1,024
already matching independent reference logs. The remaining 365 entries were
then freshly elaborated in the background, including those mismatches.

The resumed selected run took about 61 minutes. It used one batch and 360
independent invocations, plus one independent reference repair: **362
invocations** in that run. It passed all 365 selected audits and all 2,266 local
source scans. Its short summary is
`verification/run-SMX7SCNX7-full-summary.log`; its complete text appears in the
compressed archive, not an oversized Git blob.

Afterward, every per-file log was again compared directly against its preserved
reference: **1,389 recovered files, 1,389 exact matches, zero mismatches**.
The separate hash manifest contains one entry per audit;
`verification/SMX7SCNX7-full-sha256-check.log` passes all 1,389 entries.
There is no single combined elapsed/peak-RSS figure for the interrupted runs:
only the resumed run's elapsed time is quoted. This is cache-assisted local
verification, not a clean/from-empty rebuild or hosted CI.

## Archive and integrity

| Item | Value |
|---|---|
| Raw transcript | 241,994,067 bytes, 3,152,191 lines |
| Raw SHA-256 | `4f12fcf42d04854b0a77c1e50d7d73f6878f26b30e326acf38a116bdb54d66f4` |
| Compressed archive | `verification/run-SMX7SCNX7-full.log.xz` |
| Archive bytes | 2,500,044 |
| Audit hashes | `SMX7SCNX7_FULL_VERIFICATION.sha256` |
| Transcript/archive hashes | `verification/run-SMX7SCNX7-full.sha256` |

The transcript concatenates the 33 successful bundle logs and the complete
resumed run; lost output from the stopped invocations is not fabricated.
`xz -t` passes, and decompression reproduces the exact raw hash above.
The manifest hashes were compared with both recovered per-file outputs and the
preserved references, not inferred from worker reports.

## Mathematical nonclaims

This is a full registry on the named source revision, not proof completion. It
does not establish the global controlled-loop probability, arbitrary-depth
adaptive history and true protected-process estimates, whole-region coupling,
local mixing, complete `celnewl2`/`celnewgd`/`celdec`/`celshort`, scalar
comparison/correctors, full Proposition `celwide`, `celall`, `qrate`, QIP,
`MainMomentStatement` or `thm:main`. The literal wide variance client and all
other accepted packages retain the interfaces and quantitative/statistical
inputs documented in their integration receipts.
