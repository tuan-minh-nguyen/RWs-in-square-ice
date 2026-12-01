# O1/O2/O3 accepted integration (smx4w297o)

## Bounded results

Three additive packages were independently replayed and accepted on frozen
base commit `38596d60cf234508a4e43326224d78d5bfe2d4c0`.

### O2 finite budgets and manuscript logarithm

`O2ActualManuscriptBudget` proves `∫ phaseScalarRep^8 ≤ ‖w‖^8` and
`∫ phaseCurrentBudget^8 ≤ (2*4^7) * ∑i ‖translateLp(step i) w-w‖^8`.
The real-part contractions use the same accepted `potentialRep`; backward
incident moments are transported exactly by augmented-translation measure
preservation. For the actual summed low-frequency corrector this gives a
whole-horizon occupation bound at the manuscript logarithm:

`ofReal (C' * (T^4 * manuscriptEll N T ^ 8))`.

In the construction `C' = C*(4^8+1)*K^8`, from the two-axis current bound and
`‖w‖ ≤ K*sqrt(T)*manuscriptEll N T`. The literal client preserves summability,
the exact massive/half-Dirichlet right inverse, both norm bounds, real-source
a.e. identity and all scale/horizon/start premises. No new declaration named
`qlow8`, qtnorm/qcur relation, singular transference or physical response is
asserted, and the constants are not claimed sharp.

### O3 actual-cell covariance and finite-arrow locality

`O3ActualCellMixingAverage` specializes the verified covariance sum to literal
`cumulativeCellObservable` on `D.π`. It proves the exact per-cell-centered
N⁻⁴ expansion and the `A*((2*d+1)/N)^2+B` inequality using only the previously
proved finite-range centered-product integrability plus explicit signed
hnear/hfar hypotheses. Centering values need not yet be identified as means.

The same module transports the accepted finite-arrow cell determination to
each scalar observable and to the exact centered pair products used by
hnear/hfar. Observation centers are within one lattice step of the anchors;
the radius is unchanged. This is locality, not conditional independence or
covariance decay. A native client uses `actualOddFiniteField` and literal
`CelisoDuality.cellCoarse`, retaining all statistical hypotheses.

### O1 duplicate-free components and conditional rectangle assembly

`ActualSameScaleCrossingBridge` proves
`sourceSameScaleCount_eq_card_component_image`: for seed-complete actual band
data, the source quotient count is the number of distinct physical
`complementComponent`s represented by active marked seeds. The native client
uses `actualOddFiniteField`/`actualSaturatedBandData`.

With an actual ordered path family of length `sourceSameScaleCount`, the
arbitrary-initial-sign deletion theorem gives deletion of at most two end
paths and the literal `actualOrderedCrossingZ` bound. Summing over four
rectangles and assuming separately that `E.Z = actualOrderedCrossingZ` gives
the exact `ActualSameScaleCrossingInterface`. Both hpaths and hZ remain
explicit, undischarged premises. No external-circuit/two-arc path extraction,
E4 nesting, CrossingArmTails realization or probability tail is constructed.

## Installation and preserved evidence

Installed six source/client modules, three independent registered audits and
six umbrella imports, with no change to accepted source statements. The
original member proof reports and all three coordinator replay logs are in
`O123_SMX4W297O/`. Accepted file hashes are in
`O123_SMX4W297O_ACCEPTED.sha256`.

The coordinator fetched GitHub main before installation:
`40e4e3e0a4864861c85c0e4225175f1f7300ded0`, `up_to_date`. The
`o3-formalisation-repairs` fetch was at the frozen 38596d parent. The unrelated
suspended root, pre-existing batched-verifier modification and O4--O6 were
untouched.

## Verification status

Targeted coordinator replays passed all nine fresh warning-fatal source,
literal-client and audit builds. Dynamic checks cover m1's 19 entries + four
explicit public reports, m2's 7 source/client declarations and m3's 6
source/client declarations. All use only propext/Classical.choice/Quot.sound.
Forbidden scans and accepted/private hashes before/after passed.

The combined canonical gates then passed:

- `BUILD_O123_SMX4W297O_HLFET.log`: the two-worker HLFET build covered 1,878
  local modules and exited 0;
- `verification/run-SMX4W297O-summary.log`: the compact summary records
  1,191 passing audits and all 1,878 local Lean source files scanned. The
  three complete new audit logs are preserved. The registry independently
  elaborated 167 audits, batched the safe remainder, replayed every reference
  mismatch, and byte-compared 864 reference-covered recovered logs. Only
  propext/Classical.choice/Quot.sound occurred.

This is a completed local fragment-integration gate, not O1/O2/O3 completion,
qip, MainMomentStatement or thm:main.
