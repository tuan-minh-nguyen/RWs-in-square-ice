# SMX5R7NIV eight-package full verification

Verified mathematical source:
`2a6b9e4479eadd6c9b7f8a602be1660e91c3d439`, a descendant of the published
`main` revision `d8130a09725dc97cf29f90eaa39649cd94fcdbb4`.

This record commits verification receipts and documentation only. It changes
no Lean source, audit source, verifier registration or dependency pin. The
mathematical scope is in [SMX5R7NIV_INTEGRATION.md](SMX5R7NIV_INTEGRATION.md)
and [SMX5R7NIV_POSITIVE_MOMENT_INTEGRATION.md](SMX5R7NIV_POSITIVE_MOMENT_INTEGRATION.md).

The eight independently reproduced packages do not complete O1--O3, QIP,
`MainMomentStatement`, `thm:main`, or the manuscript.

## Complete gate

`BUILD_SMX5R7NIV_EIGHT_FULL_HLFET.log` and
`verification/run-SMX5R7NIV-full.log` record the gate:

* **2,002 modules** valid for exact dependency-aware cache keys;
* **1,267 audits** executed and passed;
* **279 Lean invocations**, including reference replays;
* 1,026 safe audits in 33 bundles, 241 independent audits;
* 864 reference-covered logs byte-identical after five independent replays;
* 403 additional fresh audits;
* only `propext`, `Classical.choice`, `Quot.sound`;
* runtime **27m11.92s**, two workers.

The build reused matching exact cache keys and is not a cold/cache-free
release. All eight new modules also had independent fresh native elaboration
and canonical targeted audits. No tracked source/evidence changed during the
gate.

`SMX5R7NIV_FULL_VERIFICATION.sha256` has one entry per audit log;
`sha256sum -c` independently passed all **1,267** entries.

### Final full-log archive

| Field | Value |
|---|---|
| Raw path | `verification/run-SMX5R7NIV-full.log` |
| Raw bytes / lines | 155,982,665 / 2,057,449 |
| Raw SHA-256 | `ba8f36c2fb870674c987a10c007421dec9be36d2b15732f8aba7605981538120` |
| Compressed path | `verification/run-SMX5R7NIV-full.log.xz` |
| Compressed bytes | 2,133,976 |
| Compressed SHA-256 | `1fecf63e068ffd733ae8b12f1eeb2eaf3bc87f4bbe86b7c665d88f9b816dfc13` |

`xz -t` and fresh decompressed hashing passed. See
`verification/run-SMX5R7NIV-full.sha256` and
`verification/run-SMX5R7NIV-full-summary.log`.

The separate seven-package serial gate at
`7e1a59ae30bc8c6d2430684b993782b78dca2a3f` passed 2,001 modules / 1,266 audits
in 52m17.98s. Its preserved archive is
`verification/run-SMX5R7NIV-seven-full.log.xz`, with raw SHA-256
`c17050ac74252e0321ef565f38c718e38e601fdce791cd0907eb67e232b361f2` and
compressed SHA-256
`9730a8499196ac6e5bc1a463e7cb822ea26d634ec724e86f6a9add9add062ad3`.

Lean remains 4.33.1, Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`, and the manuscript hash remains
`84b7ab36fa9f5f3a57cd8224d9e6e914bf9c80ec72ac6440dfc20361012dda63`.

## Mathematical boundary and next priority

New verified mechanisms include the exact radius-three annulus/external
boundary, residual-free normalized occupation mesh bounds, raw and finite-
period mass-zero approximation, a full-plane dual-skew covariance reduction,
finite changing-datum celstart iteration, canonical current/density cross-
moments, phase-mean regularized-current summability, and positive-count
terminal/Poisson control with explicit reversed-cell terms.

They do not close the priority completion tests:

1. **O1:** a simultaneous intended-model AE realization, with E1/E3/E4/E5,
   DKKLM (330)/(331), general highest crossings, protective fibres and radius
   laws;
2. **O2:** the actual vector/matrix `eq:mul1`/`mul2`/`mul3` consumers,
   nonperiodic singular symbol/augmented-action transference and physical norms;
3. **O3:** the changing-cell Moser/statistical recursion, celiso/celshort/
   celwide/celall and its probabilistic realization;
4. sharp positive-count `hpositive`, unconditional `hback`, predictable
   brackets/tightness, full physical small-mass response, QIP and the final
   theorem statements.

In particular, the new positive-count estimate deliberately retains the
reversed-cell maxima and is not the sharp positive-count input promised by
those labels.

`development/` and all suspended workspaces remain preserved. The root O4
workspace is unchanged at 36 tracked modifications, 639 untracked files and
120 untracked Lean files. No new hidden axiom, foreign OLean, legacy E3 input,
or dependency upgrade was used.
