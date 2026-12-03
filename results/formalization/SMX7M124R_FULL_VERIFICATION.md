# SMX7M124R complete verification — recursion, real wide, insertion and boundary checkpoint

Source: `ae255173e038503e80d6d858b2aa7ed218988ad8` on `main`.
Toolchain: Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
O4 was not resumed.

## Complete gate

A fresh dependency-aware build of the integrated tree and a complete registered
audit pass establish **2,246 local modules and 1,380 registered audits**.
Only `propext`, `Classical.choice` and `Quot.sound` occur. All 2,246 local
sources were scanned for placeholders/forbidden declarations.

The gate is the union of 33 completed batched runs and a resumed selected pass.
The first foreground wrapper reached its one-hour limit after generating all
33 bundle logs but before writing per-file outputs. The coordinator recovered
their 1,029 sections using the generated boundary tokens. Of those, 1,024 were
already byte-identical to the preserved independent references.

The remaining 356 entries (the five mismatches included) were then freshly
elaborated by `verify_square_ice_additions_batched.py`. The resumed run used one
bundle and 351 independent invocations, plus one reference repair: **353
invocations**, 0 ordinary bundle replays and 1 reference-mismatch replay. It
passed every selected audit and every local-source scan. Its short summary is
`verification/run-SMX7M124R-full-summary.log`; the complete 187 MiB text is
preserved in the compressed transcript, not added as a GitHub-oversize blob.

The final per-file comparison gives **1,380 exact reference matches out of
1,380**, independently recomputed after the resumed run. The aggregate sha
manifest has exactly 1,380 distinct registered entries;
`verification/SMX7M124R-full-sha256-check.log` passes all of them. This is an
interrupted-and-resumed, cache-assisted local verification, not a single
uninterrupted wall-clock run, a cold/from-empty build or hosted CI. No aggregate
elapsed-time or peak-RSS claim is made for the interrupted pair of runs.

The raw preserved transcript concatenates the 33 successful bundle logs and the
complete resumed run, not lost output from the stopped foreground process.
The isolated recovered per-audit outputs and the preserved reference directory
remain the comparison witnesses.

## Archive and integrity

| Field | Value |
|---|---|
| Raw transcript bytes / lines | 236,145,255 / 3,082,177 |
| Raw SHA-256 | `55435bc2079a9388d8e5c8abf824854e9f2558fb96158ef3f59dc8ef7b2a1697` |
| Archive | `verification/run-SMX7M124R-full.log.xz` |
| Audit hashes | `SMX7M124R_FULL_VERIFICATION.sha256` |
| Transcript/archive hashes | `verification/run-SMX7M124R-full.sha256` |

`xz -t` passed. The archive is about 2.4 MiB. Exact archive size and SHA-256 are
in the transcript/archive hash file. The individual audit hashes were compared
against the recovered per-file logs and the preserved references, not inferred
from member reports.

## Mathematical boundary

This gate covers the independently reviewed paired stopped recursion, the real
fixed-ratio native transverse bound, the centered weighted insertion-defect
fourth-moment budget and the exact macro boundary comparison/absorption, each
with the retained inputs documented in `SMX7M124R_INTEGRATION.md`.

It does **not** establish positive paired-survival probability, fresh conditional
laws at every adaptive depth, the whole-region quantitative coupling, local
mixing, `celnewl2`, `celnewgd`, `celdec`, `celshort`, full `celwide.variance`,
`celwide`, `celall`, `qrate`, QIP, `MainMomentStatement` or `thm:main`.
Full revelation-history identification, the macro/fine-cell statistical bounds
and final scalar/corrector spectral assembly remain open.
