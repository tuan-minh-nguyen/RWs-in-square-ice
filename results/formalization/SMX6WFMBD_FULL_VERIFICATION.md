# SMX6WFMBD full priority checkpoint verification

## Result and boundary

The complete cache-assisted priority gate passed at mathematical source
`bc223aa3b1dffa74659528933492e6c53e526308`.

**2,194 modules are valid for their exact dependency-aware cache keys;
1,355 registered audits passed.** This is a full registry replay, not a cold
build, hosted CI result, proof of the coupling/recursion bottlenecks, or proof
of `qip`, `MainMomentStatement`, `thm:main` or the manuscript. The three
accepted packages and three independently reviewed salvage modules retain
explicit finite-coupling, fine-cell statistics and wide-scale inputs. The raw
Ray–Spinka power and the complete changing-cell recursion remain open.

## Build and complete audit registry

`BUILD_SMX6WFMBD_FULL_HLFET.log` reports
`All 2194 modules are already valid for this exact cache key`, exit 0. Each
source/client package had a fresh native elaboration on its stated base before
integration, with the compatibility repairs and source-only whitespace
normalizations documented in the earlier integration records. The full build
state has format 1, 2,194 module entries and SHA-256
`4da636ae9009cc060cf48873d67a2a1ca632a95ec2f157188d8a225a79a320be`.

The actual batched registry
`verification/run-SMX6WFMBD-full.log.xz` establishes:

| Item | Result |
|---|---:|
| Registered audits | 1,355 |
| Lean invocations incl. fallback/reference repair | 367 |
| Safe audits bundled | 1,026 into 33 bundles |
| Independent audits | 329 |
| Bundles replayed | 0 |
| Reference-covered logs compared | 864 |
| New audits without references | 491 |
| Reference mismatches repaired by independent replay | 5 |
| Axioms | only `propext`, `Classical.choice`, `Quot.sound` |
| Registry wall time | 34:40.98 (whole job 34m55s) |
| Maximum resident set | 8,065,536 KiB |

Every one of the 864 reference-covered recovered logs is byte-identical to the
reference set. All 1,355 audit-log hashes pass
`verification/SMX6WFMBD-full-sha256-check.log`; the manifest is
`SMX6WFMBD_FULL_VERIFICATION.sha256`. The full run refreshed
`verification/DKKLMSquareEnclosureAudit.log`, which was not in the older
reference set. The refreshed output is retained in this evidence commit.

## Full-log archive and integrity

| Field | Value |
|---|---|
| Raw bytes / lines | 216,439,680 / 2,834,990 |
| Raw SHA-256 | `3e20a41610cda04a41581320597e10ab5a51c6a0a1adda952506415e535c661c` |
| Compressed bytes | 2,321,712 |
| Compressed SHA-256 | `47be8352729e5ba99e4273504c9c5b1267beaa25688aaa31a978412c464357eb` |

`xz -t` passed, decompressing the archive reproduces the raw hash above.
`verification/run-SMX6WFMBD-full.sha256` records both hashes. The raw log is
kept in scratch outside the published tree; the compressed archive and byte
covered audit logs form the published verification record.

Lean remains 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`).
Mathlib remains `0df444a360eaa60ab8c11dca51a86af692955474`. Manuscript,
`lean-toolchain` and `lake-manifest.json` hashes respectively remain
`84b7ab36fa9f5f3a57cd8224d9e6e914bf9c80ec72ac6440dfc20361012dda63`,
`3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71`,
`13443a4f7f6cd5ff256ad0a3e064e3b153a0c55d7090777bba25d3c2de27cf56`.

No mathematical Lean source, test source, registry, dependency pin or
manuscript changed during the complete gate. O4 was not resumed. Separate
GitHub-hosted CI is not checked or claimed by this local full gate. Committing
and pushing this evidence does not strengthen the open mathematical scopes in
the earlier integration documents.
