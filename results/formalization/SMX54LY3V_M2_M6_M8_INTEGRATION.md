# SMX54LY3V m2/m6/m8 integration checkpoint

## Accepted scopes

- **m2 / d6, least squares:** exact `Q(c)=V+(c-μ)^2` for an actual-cell
  observable and the native coarse-response corollary with `C` chosen before
  `∀ c`. The native client retains the accepted base-client inputs, including
  legacy `E3PhysicalComponentSignInput`; it does not discharge the corrected
  coherent-sign applicability obligation. No grid covariance or `hfar` result.
- **m6 / d7, covariance translation:** raw and centered covariance transport
  under an arbitrary even translation, retaining `θ-offsetCast U z` and the
  product of the two translated first moments. No same-offset statement without
  `offsetCast U z=0`, periodic mean constancy, `hfar` or numerical rate.
- **m8 / d2, forward real grid:** integrability and second-moment control of
  the maximum over a nonempty finite real-time grid, with coefficient eight on
  the first-arrival terminal bracket and coefficient two on the literal
  unfinished-drift maximum. The explicit corollary adds `2*(4BT)^2`. This is
  not an uncountable-interval supremum, dense-grid/right-continuity theorem,
  stationary-bracket evaluation or `qcur` result.

Each package was read mathematically and independently replayed by the
coordinator. All direct warning-fatal source/client/audit runs passed; dynamic
inventories and full signatures were checked with only `propext`,
`Classical.choice` and `Quot.sound`.

## Source hashes

| File | SHA-256 |
|---|---|
| `O3ActualCellSecondMomentLeastSquares.lean` | `9f66e593d36200620c420f1e08916bd5a4dd3e8550b44060b26abe4490bcb548` |
| `O3ActualCellSecondMomentLeastSquaresAudit.lean` | `e2b777754730ae8a5421776539cd9b8f4a61c508e0b1d22f80e59266d0a775de` |
| `O3ActualCellCovarianceTranslation.lean` | `4157938e9f30a7ace6321e6a299668317e7115a3a813378d3c1b5a14f4336d50` |
| `O3ActualCellCovarianceTranslationClient.lean` | `0d6a44902f07ee084c73b35b8dae7d7fae1ecb35bc02c1dff17304214f973df4` |
| `O3ActualCellCovarianceTranslationAudit.lean` | `19b0b39b3e3dc866bc4447b25f68eb925533cd2d2a11fab86088fb226468a9c7` |
| `O2ForwardRealTimeGridMaximal.lean` | `8abdce02e993fd7eb5aec094e8bc5a744ebef1d848f7e5bf8c671d742a74ffd2` |
| `O2ForwardRealTimeGridMaximalClient.lean` | `b3b30ee65750cdc4cc3e68107c02ee174300a48ba96b1deb2e623c01c3085bf3` |
| `O2ForwardRealTimeGridMaximalAudit.lean` | `ef377d0d22ee31c538cb2b1515b5414420cde68add27d424dead495520c1fb79` |

## Canonical integration and rechecks

Added five source modules, three independent audits, their umbrella imports
and unique registry entries. The incremental integration build passed with
**1929 local modules**. The targeted batched verifier selected five of **1210**
registered audits: the three new audits plus `CellLocalEnergyMomentsAudit` and
`NativeO3LocalMomentsAudit`, whose entries in the older repair-hash manifest
had been superseded. All five ran independently and passed; all 1929 sources
were scanned, with standard axioms only.

Evidence: `BUILD_SMX54LY3V_M2_M6_M8.log`,
`O123_SMX54LY3V_M2_M6_M8_AND_HASH_RECHECK_TARGETED.log`, and the five recovered
files under `verification/`. This is a cache-assisted targeted integration
checkpoint. The full parallel build, complete registry, cache-free release
verification and final `main` push remain outstanding.
