# O3: translation invariance of actual-cell centered second moments

## Result and scope

This additive d2 package proves literal fixed-phase translation covariance of
`cumulativeCellObservable`, transports ordinary integrals and centered second
moments by the stationarity already carried by `StationaryModel`, and collapses
the new near second-moment budget on an explicit translated grid.

It preserves the actual finite-component witness, cutoff, phase, cell shape,
cell observable, and deterministic centers. Arbitrary even translations shift
the grid offset; a same-offset statement additionally requires an offset-period
translation. No new `hstat`, equal-local-energy, equal-mean, independence, or
near-covariance premise is introduced.

The literal native client uses `actualOddFiniteField` and the accepted
`CelisoDuality.cellCoarse` observable. This is bounded O3 progress, not a bound
on the base second moment itself, a far covariance rate, `celav`, full O3,
`qip`, `MainMomentStatement`, or `thm:main`.

Files:

- `SquareIce/Analysis/O3ActualCellSecondMomentTranslation.lean`: general pointwise
  and integral transport, budget transport, the explicit grid, and the near/far
  corollary;
- `SquareIce/Analysis/O3ActualCellSecondMomentTranslationClient.lean`: two literal
  native `actualOddFiniteField`/`cellCoarse` theorems;
- `tests/square_ice/O3ActualCellSecondMomentTranslationAudit.lean`: explicit public
  reports and the complete dynamic public/generated/private audit;
- `reproduce.sh`: noninteractive fresh private-overlay replay.

No accepted declaration or statement was changed.

## Mathematical argument

Write

\[
Y_{\theta,x}(\omega) =
  \operatorname{cumulativeCellObservable}
    (D,hfinite,Ncut,\sigma,U,\theta,F,x,\omega).
\]

### Exact pointwise covariance

For an even displacement `z`, the new theorem
`cumulativeCellObservable_translate_of_even` proves

\[
Y_{\theta-\operatorname{offsetCast}(U,z),\,x-z}
   (\operatorname{translate}(z,\omega))
 = Y_{\theta,x}(\omega).
\]

The proof applies `F` to the accepted
`augmentedCellFaceData_translate` identity for the actual
`cumulativeAugmentedFaceField`. On an even face,
`phaseIncrement_eq_zero_of_even` makes the augmented phase increment zero, so
the phase remains exactly `σ`. The cell restriction itself uses the accepted
`cellAnchor_translate`; the subtraction from the offset and the sample point is
therefore not an informal re-anchoring. This is a pointwise identity at every
environment, not merely equality in distribution.

### Ordinary and centered moments

For any scalar `Φ : ℝ → ℝ`, the theorem
`integral_cumulativeCellObservable_comp_translate_of_even` gives

\[
\int \Phi(Y_{\theta,x}(\omega))\,dD.\pi
 = \int \Phi(Y_{\theta-\operatorname{offsetCast}(U,z),x-z}(\omega))\,dD.\pi.
\]

The left side is identified with the integral of the translated right-side
observable by the pointwise theorem. `MeasurePreserving.integral_comp'`, applied
to `D.stationary z` and `translateEquiv z`, removes that translation. The
function `Φ` needs no separate measurability hypothesis for this change of
variables.

Specializations prove transport of:

- the ordinary first moment (`integral_cumulativeCellObservable_translate_of_even`);
- the centered square with the same center on both sides
  (`integral_cumulativeCellObservable_centered_sq_translate_of_even`);
- the signed centered product at two points with both centers retained
  (`integral_cumulativeCellObservable_centered_mul_translate_of_even`).

Thus, if a center is the mean at one cell, the separate first-moment identity
transports that mean to the translated cell; the second-moment theorem then uses
exactly the same transported value. No equality of means is assumed.

Summing the centered-square identity gives
`cumulativeCellObservable_centeredSecondMomentBudget_translate_of_even`:

\[
A(\theta,c,m)=A(\theta-\operatorname{offsetCast}(U,z),c-z,m).
\]

This includes the empty grid and arbitrary per-cell centers.

### Same-offset covariance and the `N²*S₀` formula

The stronger theorem
`integral_cumulativeCellObservable_centered_sq_eq_of_period_translate` retains
exactly the same `θ`. It requires both `EvenFace z` and
`offsetCast U z = 0`; no arbitrary translation is treated as offset preserving.

More generally,
`cumulativeCellObservable_centeredSecondMomentBudget_eq_card_mul_of_period_translates`
takes a base point `x₀`, a common center `m₀`, and for every `q` a witness
`z_q` satisfying

\[
\operatorname{EvenFace}(z_q),\qquad
\operatorname{offsetCast}(U,z_q)=0,\qquad c_q-z_q=x_0.
\]

It proves `A = N²*S₀`, where

\[
S₀ = \int (Y_{\theta,x_0}(\omega)-m_0)^2\,dD.\pi.
\]

The explicit definition `cumulativeCellPeriodicGrid` chooses

\[
c_q=x_0+(2U.m\,q_1,\ 2U.n\,q_2).
\]

Each coordinate of the displacement is even, proving `EvenFace`; its two casts
to `ZMod U.m` and `ZMod U.n` vanish by `ZMod.natCast_self`, proving that the
offset is fixed. The theorem
`cumulativeCellObservable_centeredSecondMomentBudget_periodicGrid` consequently
proves `A = N²*S₀` without any equal-energy input. The finite-sum cardinal is
`N*N`; the empty-grid case is zero on both sides.

### Near/far consequence and remaining statistical input

Substituting this exact budget into the accepted near/far theorem yields
`integral_cumulativeCellObservable_centered_periodicGridAverage_sq_le_of_far_covariance`:

\[
\int \left(N^{-2}\sum_q (Y_{\theta,c_q}-m_0)\right)^2dD.\pi
 \le S₀(2d+1)^2+B.
\]

The accepted `0 < N` premise discharges the division by `N`; the identity
`N²*S₀*((2d+1)/N)² = S₀*(2d+1)²` is then exact. The only covariance premise is
still the original signed bound `hfar` for pairs outside `nearbyCells q d`, with
`0 ≤ B`. No numerical bound on `S₀`, actual `B`, mixing rate, or choice of `d`
producing `celav` is claimed.

## Literal native client

`native_actualCoarse_centeredSecondMomentBudget_periodicGrid` instantiates the
budget formula with:

- `actualOddFiniteField D E hradius` as the actual finite-component witness;
- `fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)` as the observable.

`native_actualCoarse_centered_periodicGridAverage_sq_le_of_far_covariance` gives
the corresponding native near/far estimate. Its `hfar` is written with these
same literal objects. It has no `hnear`, `hstat`, `hA`, equal-energy, or mean
premise. The native/scale parameters `E`, `hradius`, `0 < N`, `0 < ν`, and `P`
remain explicit, as do `hB` and the genuine signed far estimate.

## Verification

Run noninteractively from this member directory with a fresh lowercase label:

```bash
./reproduce.sh member-clean-v1
```

That exact run passed. Its summary is
`reproductions/member-clean-v1/logs/summary.txt`; the complete dynamic audit is
`reproductions/member-clean-v1/logs/O3ActualCellSecondMomentTranslationAudit.log`.
The replay:

1. pins accepted HEAD `1a0fcc1d3db077e65d7687e62c5983dd1bdcca73`, Lean `4.33.1`,
   Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and the manuscript SHA-256;
2. checks all 3,111 accepted input hashes, all 2,081 accepted partial-cache
   hashes, and input/full statuses before and after;
3. checks the three new source hashes before and after and performs a
   comment/string-stripped forbidden-token/option scan;
4. makes a fresh private regular-file/reflink copy of the accepted cache, copies
   only the three new sources into a separate fresh source root, and checks for
   symlinks;
5. performs three distinct direct-Lean `-DwarningAsError=true` builds under the
   shared empty `compile.lock`, producing fresh regular OLEans;
6. requires two module inventories: source `public=11, generated=8, private=0`
   and client `public=2, generated=0, private=0`; all 21 declarations receive a
   full-explicit signature and an individual `Lean.collectAxioms` report, and all
   13 public declarations also have explicit `#print axioms` reports;
7. removes only its own temporary overlay after rechecking all protected inputs
   and hashes.

The eight generated declarations are one `abel` helper and seven `field_simp`
helpers; they are included in the dynamic audit rather than omitted. All 21
axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`. The scans
reject `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`, `opaque`,
`constant`, `proof_wanted`, linter suppressions, and disabling `warningAsError`.
The lock remained empty.

Fresh OLean SHA-256 values from the passing run:

```text
ba5fbe800e8b19d005665622dbb2fa34b0dde30dbcf438a02b219f9c416567c3  O3ActualCellSecondMomentTranslation.olean
00ca7ce2e3742b790d5aa84114b26a74992ab03fd389bf68bab11b5c00c4ebfe  O3ActualCellSecondMomentTranslationClient.olean
14afbf9c560a9be1d52719574454aae37873d5dd37545696ca8fd7e2187d8705  O3ActualCellSecondMomentTranslationAudit.olean
```

This is a targeted private replay only. No competing whole-tree build, full
registry, canonical installation, or completed O1/O2/O3 gate is claimed. The
coordinator must fetch/review and run the integration gates.

## Imports and provenance

The new proofs were constructed in this run; no external code or theorem was
downloaded. The reused repository declarations are on the accepted repository
commit `1a0fcc1d3db077e65d7687e62c5983dd1bdcca73`, principally at:

- `SquareIce/InfiniteVolume/NativeAugmentedBoundedCellTrial.lean`
  (`augmentedCellFaceData_translate`);
- `SquareIce/InfiniteVolume/StationaryCellTrial.lean`
  (`cellAnchor_translate`, `offsetCast`);
- `SquareIce/InfiniteVolume/NativePhaseAugmentedBoundedBridge.lean`
  (`cumulativeAugmentedFaceField`);
- `SquareIce/Components/MarkedActualBand.lean`
  (`phaseIncrement_eq_zero_of_even`);
- `SquareIce/InfiniteVolume/Basic.lean` (`StationaryModel.stationary`);
- `SquareIce/Analysis/O3ActualCellSecondMomentNear.lean` and its accepted imports;
- `SquareIce/Components/ActualFullPlaneComponentStatistics.lean`
  (`actualOddFiniteField`).

They are under the repository `LICENSE` (Apache License 2.0). Mathlib is the
existing pinned dependency at the revision above, under its existing Apache-2.0
license. The verification harness follows the same repository's established
private-overlay replay pattern.

This member has no `github_fetch` tool. Coordinator refreshes were requested on
the board and are required again before integration. The launch-supplied remote
record is GitHub `main` `40e4e3e0a4864861c85c0e4225175f1f7300ded0`,
`up_to_date`; local accepted HEAD/status is not used as remote evidence.
