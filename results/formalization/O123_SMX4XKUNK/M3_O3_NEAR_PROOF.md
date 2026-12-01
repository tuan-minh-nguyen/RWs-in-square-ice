# O3: near actual-cell covariance from centered second moments

## Result and scope

This additive package discharges the `hnear` premise of the accepted
actual-cell near/far covariance theorem by an explicit sum of individual
centered second moments. It preserves the literal cumulative cell observable,
its fixed phase/offset and arbitrary per-cell deterministic centers. It adds a
literal native `actualOddFiniteField`/`CelisoDuality.cellCoarse` client.

It does **not** prove a covariance rate, a bound on the second-moment budget,
equality of centers with means, `celav`, full O3, `qip`,
`MainMomentStatement`, or `thm:main`.

Files:

- `SquareIce/Analysis/O3ActualCellSecondMomentNear.lean`: definition and three
  general theorems;
- `SquareIce/Analysis/O3ActualCellSecondMomentNearClient.lean`: the literal
  native theorem and an empty-grid example;
- `tests/square_ice/O3ActualCellSecondMomentNearAudit.lean`: explicit public
  reports and the complete dynamic declaration/axiom audit.

No accepted declaration or statement was changed.

## Mathematical argument

Fix the accepted data `D`, `hfinite`, `Ncut`, `σ`, `U`, `θ`, `c`, `F`, and
`m`. Write

\[
Y_q(\omega) =
  \operatorname{cumulativeCellObservable}(c_q,\omega)-m_q,
  \qquad
S_q = \int_\omega Y_q(\omega)^2\,dD.\pi,
  \qquad
A = \sum_q S_q .
\]

The new public definition
`cumulativeCellObservable_centeredSecondMomentBudget` is precisely `A`.
Each `S_q` is nonnegative because it is the integral of a square; hence
`cumulativeCellObservable_centeredSecondMomentBudget_nonneg` proves `0 ≤ A`.
For every `q`, finite-sum monotonicity also gives `S_q ≤ A`.

The accepted theorem
`integrable_cumulativeCellObservable_centered_mul` already proves
integrability of `Y_q Y_r` for every pair. Taking `r = q` and rewriting
`pow_two` gives integrability of `Y_q²`; no additional measurability,
finite-energy, or equal-energy hypothesis is introduced.

The accepted general integral Cauchy--Schwarz theorem
`InfiniteVolume.StationaryCellTrial.abs_integral_le_sqrt_integral_mul_sqrt_integral`
applies with the two nonnegative functions `Y_q²` and `Y_r²`. Its pointwise
majorant is the identity

\[
|Y_qY_r| = \sqrt{Y_q^2}\,\sqrt{Y_r^2}.
\]

Consequently, including when the pair integral is negative,

\[
\int Y_qY_r
\leq \left|\int Y_qY_r\right|
\leq \sqrt{S_q}\sqrt{S_r}
= \sqrt{S_qS_r}
\leq \sqrt{A^2}
= A .
\]

The middle square-root inequality uses `0 ≤ S_q,S_r ≤ A`, monotonicity of
multiplication and of `Real.sqrt`; the last equality uses `0 ≤ A`. This is the
public theorem
`integral_cumulativeCellObservable_centered_mul_le_secondMomentBudget`.
It applies to every pair, so in particular to every pair in `nearbyCells q d`,
and no maximum over those same pair integrals is hidden in `A`.

Finally,
`integral_cumulativeCellObservable_centered_gridAverage_sq_le_of_far_covariance`
invokes the accepted
`integral_cumulativeCellObservable_centered_gridAverage_sq_le_of_covariance`
with this `A`, proves its `hA` from nonnegativity, and discharges its `hnear`
by the preceding all-pair theorem. The resulting estimate is exactly

\[
\int_\omega \left(N^{-2}\sum_qY_q(\omega)\right)^2\,dD.\pi
\leq A\left(\frac{2d+1}{N}\right)^2+B .
\]

The only statistical premise left is the original signed far bound `hfar`,
together with `0 ≤ B`; the accepted scale premise `0 < N` is retained.

For `N = 0`, `A` is an empty sum and hence equals zero. The client includes a
literal example checking this by simplification. There are no grid indices for
the all-pair statement in that case. The averaged-grid estimate deliberately
keeps `0 < N`, so it makes no division-by-zero/default-value claim.

## Literal native client and exact omitted premises

The public native theorem
`native_actualCoarse_centered_gridAverage_sq_le_of_far_covariance` instantiates:

- finite-component finiteness with `actualOddFiniteField D E hradius`;
- the scalar response with
  `fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)`.

Its near coefficient is the same explicit second-moment definition, not a new
max or existential constant. It has no `A`, `hA`, or `hnear` input. It retains
only the genuine far statistical input `hfar` and `0 ≤ B`, plus the required
native/scale inputs `E`, `hradius`, `0 < N`, `0 < ν`, `P`, and all accepted
cell parameters. The centering function `m` remains arbitrary: no hypothesis
identifies `m q` with a mean.

Still unproved are any useful estimate of `A`, any actual far covariance
bound `B`, covariance decay or asymptotic mixing, and any choice of `d`
producing a rate. Locality alone is not used as probabilistic independence.

## Verification

Run noninteractively from this member directory with a fresh lowercase label:

```bash
./reproduce.sh member-clean-v1
```

That exact run passed. Its summary is
`reproductions/member-clean-v1/logs/summary.txt`; the complete dynamic audit is
`reproductions/member-clean-v1/logs/O3ActualCellSecondMomentNearAudit.log`.
The script:

1. pins accepted HEAD `7b3e103cc1181231f215a4adb8facde306d8dee1`, Lean
   `4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and the
   manuscript SHA-256;
2. checks all 3,097 pinned accepted Lean-source/configuration inputs and all
   2,075 accepted partial-cache files, plus accepted full/protected statuses,
   before and after;
3. checks the three new source hashes before and after and performs a
   comment/string-stripped forbidden-token and forbidden-option scan;
4. makes a fresh private regular-file copy of the accepted cache, with no
   symlinks, and copies only the three new sources into a separate fresh
   source root;
5. performs three separate direct-Lean `-DwarningAsError=true` builds under
   the shared empty `compile.lock`, producing fresh regular source, literal
   client, and audit OLEans;
6. requires two module inventories (`4` source declarations and `1` client
   declaration, with zero generated/private declarations), five dynamic full-
   explicit signatures, five individual `collectAxioms` reports, and five
   explicit public `#print axioms` reports;
7. rechecks every protected input/status and private source hash after the
   builds, retains the three fresh OLEans and their hashes, and deletes only
   its own temporary overlay.

All five declarations use only `propext`, `Classical.choice`, and
`Quot.sound`. The stripped scans reject `sorry`, `admit`, custom `axiom`,
`native_decide`, `unsafe`, `opaque`, `constant`, `proof_wanted`, linter
suppression, and disabling `warningAsError`. The lock remained empty.

Fresh OLean SHA-256 values from the passing run:

```text
c11b938352108a789f2d5138e81ed54a8f212c8e0cd1925181f7c40800df39be  O3ActualCellSecondMomentNear.olean
95ba92a37685763e445f3390c9a228a5b8bcb348beefde099949a4744a2d0a3b  O3ActualCellSecondMomentNearClient.olean
5567399d3672352f56c62feb94998a981327ff2a7cfaf7540b4c8e0bb5b3d094  O3ActualCellSecondMomentNearAudit.olean
```

This is a targeted private replay only. No competing whole-tree build, full
registry, canonical installation, or completed O1/O2/O3 gate is claimed. The
coordinator must fetch/review and run the integration gates.

## Imports, freshness, and provenance

The source imports the accepted `O3ActualCellMixingAverage` and imports
`TiledCorrectorQbrsumResidualOccupation` solely for its general integral
Cauchy--Schwarz theorem. The client imports the new source and the accepted
`ActualFullPlaneComponentStatistics`.

No code or theorem was downloaded from an external source. Reused repository
sources are at commit `7b3e103cc1181231f215a4adb8facde306d8dee1`, paths
`SquareIce/Analysis/O3ActualCellMixingAverage.lean`,
`SquareIce/Probability/TiledCorrectorQbrsumResidualOccupation.lean`, and
`SquareIce/Components/ActualFullPlaneComponentStatistics.lean`, under the
repository `LICENSE` (Apache License 2.0). Mathlib is the pinned existing
dependency at the revision above, also under its existing Apache-2.0 license.

This member has no `github_fetch` tool. A coordinator refresh was requested on
the board and is required again before integration. The launch-supplied remote
record is GitHub `main` `40e4e3e0a4864861c85c0e4225175f1f7300ded0`,
`up_to_date`; local accepted HEAD/status is not used as remote evidence.
