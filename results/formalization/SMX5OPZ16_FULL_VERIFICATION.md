# SMX5OPZ16 full verification

Verified mathematical source:
`46473b55276daa6be1eb39cfa623f4d0d9a73baa`, a direct descendant of the
published `main` consolidation `8f6252a05324672f064ca6ae2ca22b2d278da8ec`.

The commit containing this document adds verification receipts and
documentation only. It does not change Lean sources, audit sources, verifier
registration or dependency pins. The exact integrated mathematics and its
boundaries are in [SMX5OPZ16_INTEGRATION.md](SMX5OPZ16_INTEGRATION.md).
Neither a solved swarm board nor this gate completes the manuscript, O1--O3,
QIP, `MainMomentStatement`, or `thm:main`.

## Complete gate

`BUILD_SMX5OPZ16_FULL_HLFET.log` and
`verification/run-SMX5OPZ16-full.log` record the complete gate at the source
revision, with no tracked source or evidence changes during the run:

* **1,994 modules** valid for dependency-aware exact cache keys;
* **1,259 registered audits** executed and passed;
* **271 Lean invocations**, including fallback/reference replays;
* **1,026 safe audits in 33 bundles**, **233 independent audits**, no suspect
  bundle replayed;
* **864 reference-covered logs** byte-identical after **five** required
  independent replays;
* **395 additional fresh audits** without independent reference logs;
* only `propext`, `Classical.choice` and `Quot.sound`;
* elapsed verification time **27m51.60s**, two workers.

All eight new modules were already independently reproduced by the coordinator
and were freshly elaborated in the canonical targeted build. The complete build
reused exact dependency-aware keys. This is not a cold/cache-free release.

`SMX5OPZ16_FULL_VERIFICATION.sha256` contains one receipt per audit log. A
separate `sha256sum -c` from this worktree verified all **1,259** entries.

## Full-log archive

| Field | Value |
|---|---|
| Raw path | `verification/run-SMX5OPZ16-full.log` |
| Raw bytes / lines | 153,552,363 / 2,027,602 |
| Raw SHA-256 | `c9386cd07473789d1f79ff37ce7c7f32b432e495c2c37075d7e8d0232e8eb342` |
| Compressed path | `verification/run-SMX5OPZ16-full.log.xz` |
| Compressed bytes | 2,113,520 |
| Compressed SHA-256 | `dc2f7388909474fcf1c23ac64ee0d68d8965d122be871a3e08d0e0c981dadd0c` |

`xz -t` and a fresh decompressed SHA-256 comparison passed. The raw/compressed
receipt is `verification/run-SMX5OPZ16-full.sha256`, and the extracted terminal
record is `verification/run-SMX5OPZ16-full-summary.log`.

Lean remains 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`, and the manuscript SHA-256 is
`84b7ab36fa9f5f3a57cd8224d9e6e914bf9c80ec72ac6440dfc20361012dda63`.

## Review and preservation

All eight reports were read mathematically and independently replayed. m6's
first reproduction failed because absolute-path elaboration changed private
name origins. The failure was rejected, repaired by canonical relative-path
elaboration, and independently rerun from `/` with the same mathematical source
bytes and the full 256-entry audit. That did not change the radius-three
statements or their conditional planar client.

`development/` and all suspended workspaces remain present. The root O4
workspace still has **36 tracked modifications**, **639 untracked files** and
**120 untracked Lean files**; it was not edited, reverted, stashed, reset or
integrated. No legacy E3 input, dependency update, foreign OLean or hidden
`sorry`/custom axiom was introduced.

## Remaining mathematical obligations

The accepted packages establish bounded fragments, not the remaining principal
results. Still open are:

1. positive-count original backward control and unconditional `hback`;
2. normalized predictable physical brackets, their convergence and genuine
   tightness/corrector-removal/FCLT/J1 assembly;
3. nonperiodic phase action, raw/phase transference, general singular Mikhlin,
   and augmented-action CCW approximation;
4. upper and unconditional small-mass response bounds, including the retained
   covariance-sign and dual-skew statistical inputs;
5. scale-uniform changing-cell/celstart/celiso/celshort/celall recursion and
   actual Gibbs/DKKLM/DCHLRR statistical inputs;
6. the radius-three planar external-boundary identification and general
   external/Jordan/nesting inputs;
7. full qmom/qcur, QIP, `MainMomentStatement`, and `thm:main`.

A green compile/audit receipt does not remove any of those hypotheses.
