# SMX54LY3V m3 integration: periodic-grid canonical mean

## Scope

Integrated `SquareIce.Analysis.O3ActualCellCanonicalMean` and its independent
audit. The module proves constancy of the actual mean on the explicit periodic
cell grid, the raw-cross-moment covariance identity, and a conditional near/far
client. The signed far-covariance estimate and an explicit nonnegative `B`
remain hypotheses. This is not a numerical `hfar` theorem, a scale-uniform O3
result, or a main-theorem completion claim.

## Base and provenance

- Frozen base: `dbaf4e798e0f6cfb4da4307843dfb51c5a751327`.
- Fresh coordinator fetches on 2026-12-01: remote `main`
  `40e4e3e0a4864861c85c0e4225175f1f7300ded0`; remote O1--O3 branch `dbaf4e7`.
- Member: `smx54ly3v/m3`, accepted after coordinator review.
- Source SHA-256: `1a56517ac04652f59663c0d1ea4c4de279fb75f4f7586fb266c4d56141a63b5e`.
- Audit SHA-256: `4cf8a39ed715f2f769f1ee1eaa91618167f0f1fe4893ad1007aab936da9ab500`.

## Independent review

Coordinator `./reproduce.sh` replay exited 0. Direct warning-as-error Lean
compiled the copied regular source and audit. The dynamic inventory contained
6 public and 2 generated declarations, with 8 full explicit signatures and 8
individual axiom reports. Only `propext`, `Classical.choice` and `Quot.sound`
occurred. Frozen HEAD, status and accepted dependency hashes were unchanged.

## Integration checks

Added the root import and registered `O3ActualCellCanonicalMeanAudit.lean`.
The integration build passed:

```
Built 1922 local SquareIce/Carleson/PicksTheorem modules (using the verified local cache where eligible).
```

The targeted batched verifier selected 1 of 1206 registered audits, scanned
1922 sources, ran the custom audit independently, and reported only the three
standard axioms. Its exit status was 0. See
`BUILD_SMX54LY3V_M3.log`, `O123_SMX54LY3V_M3_TARGETED.log`, and
`verification/O3ActualCellCanonicalMeanAudit.log`.

This is a green targeted integration checkpoint. The complete parallel build,
complete registry, development promotion and final push to `main` remain
release-gate work; no cache-free final acceptance is claimed here.
