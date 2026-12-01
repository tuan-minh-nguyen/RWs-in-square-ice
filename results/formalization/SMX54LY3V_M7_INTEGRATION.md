# SMX54LY3V m7 integration: actual-cell covariance pairs

## Scope and remaining hypotheses

Integrated `O3ActualCellCovariancePair`, its literal native client and the
independent dynamic audit. Four general declarations prove centered-product
symmetry and absolute/squared Cauchy--Schwarz at arbitrary deterministic
centers, then the raw covariance bound at the two actual means. Two clients
specialize the `actualOddFiniteField`/`cellCoarse` observables without assuming
equal or zero means. This does not prove periodic mean constancy, `hfar`, a
covariance rate, a near/far average bound, or global O3.

## Verification evidence

- Base: `dbaf4e798e0f6cfb4da4307843dfb51c5a751327`.
- Member `smx54ly3v/m7`, accepted after mathematical review and an independent
  `./reproduce.sh coordinator` replay.
- That replay passed warning-fatal source/client/audit builds, six dynamic full
  signatures and six individual axiom reports; only `propext`,
  `Classical.choice` and `Quot.sound` occurred. Status, tracked-input and
  artifact hashes were unchanged.
- SHA-256:
  - source: `e05a4f3f178f5da9967d089f9447dd0ee2552d3a558bf35439fe9d52196530af`;
  - client: `1583d05885e4ae63c706263841ef8696cd7da014022b8279f534c5a730d65351`;
  - audit: `63cfb3bf9b38656e69bb9a06614946fb3bcba63cdf88fdf081d19d90419c697e`.

## Integration checks

The two root imports and `O3ActualCellCovariancePairAudit.lean` registry entry
were added. The incremental integration build passed with 1924 local modules.
The targeted batched verifier selected 1 of 1207 audits, scanned all 1924 local
sources, ran the dynamic audit independently, and exited 0 with standard
axioms only. Logs: `BUILD_SMX54LY3V_M7.log`,
`O123_SMX54LY3V_M7_TARGETED.log`, and
`verification/O3ActualCellCovariancePairAudit.log`.

The complete release build/registry and development-folder consolidation are
still required before final acceptance on `main`.
