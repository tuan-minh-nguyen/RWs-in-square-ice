# Coordinator rescue: high-exponent first-family duality

The abandoned `smwrkz6ad/m3` direction contained useful but incomplete work.
This is **not** an accepted member solution or a revived board direction. The
coordinator inspected, repaired and validated it separately alongside five
independently accepted directions.

## Mathematical result

`SquareIce/Analysis/FirstFamilyStrongLpActual.lean` proves

```
hasStrongType_kernelConvolution_massiveB1A2_two_lt_actual
```

for every finite `2 < p < ∞`, on the literal raw `massiveB1A2Kernel`
with counting measure. Its explicit constant is

```
C_realInterpolation 1 2 1 2 (ENNReal.conjExponent p)
  b1A2MassiveWeakConstantNN 2 1
  (interpolationParameterOneTwo (ENNReal.conjExponent p))
```

The proof uses the actual reversed-conjugate adjoint weak-(1,1) endpoint of
m1, the positive finite NNReal witness of m2, exact adjoint Marcinkiewicz
interpolation in `(1,2)`, and the raw convolution/Hilbert duality. The
finite-support pairing proves that only finite dual multipliers and finite
sums enter the optimality argument, before extending against summable primal
kernel and conjugate exponent. There is no residual weak-endpoint premise.

Together with the accepted primal `1<p<2` result and the existing strong
`(2,2)` bound, this covers the three scalar exponent regimes. It does not yet
by itself package the full strong-Lp response operator/source `eq:mul1`,
nor prove `mul2`, `mul3`, `μ^(-1/2)`, or any main square-ice theorem.

## Corrections to the abandoned artifact

Its source hash was
`847a205570a8698dfbc514f660998150a759cd996f559a765d79bd19be69640d`.
Independent compilation exposed three arithmetic application errors:

1. unknown `ENNReal.sub_add_cancel`;
2. generic `one_lt_two`, requiring an unavailable ENNReal instance in the
   conjugate-exponent relation and the final high-exponent application.

The changes are precisely `ENNReal.sub_add_cancel → tsub_add_cancel_of_le`
and two instances `one_lt_two → ENNReal.one_lt_two`. No mathematical
statement, constant or quantifier was altered. These edits are retained in
`STRONG_LP_DUAL_RESCUE.diff`. Import paths were changed separately for root
integration.

## Independent validation

`RawAdjointPairing.lean` and `DualWeight.lean` were rebuilt before the corrected
module compiled. The actual composition with the accepted adjoint endpoint
then compiled afresh. Its separate-import audit prints all eight principal
results with only `propext`, `Classical.choice` and `Quot.sound`. A concrete
`p=5` application compiles with the exact same constant and no added input.

A reviewer reproduction is retained under `.scratch/review-smwrkz6ad-p2/`;
that scratch directory is temporary and not authoritative. The authoritative
integrated sources are `Analysis/RawAdjointPairing.lean`,
`Analysis/DualWeight.lean`, `Analysis/FirstFamilyStrongLpDual.lean`, and
`Analysis/FirstFamilyStrongLpActual.lean`; the independent audit is
`tests/square_ice/FirstFamilyStrongLpActualAudit.lean`.

The rescue is part of the next checkpoint. Existing fully verified stronger
claims must not be inferred from this component alone.
