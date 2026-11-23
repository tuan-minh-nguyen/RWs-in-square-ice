# Wave 24: geometric closure, supported CBC, and an interpolation bridge

## Status

The complete checkpoint is **244 modules / 108 audits**: 209 `SquareIce`
source modules plus the umbrella, together with the 34 vendored Carleson
modules. `BUILD_244.log` ends with `Built 244 local SquareIce/Carleson
modules.` The corrected verifier completed all 108 audits and scanned all 244
files; only `propext`, `Classical.choice`, and `Quot.sound` occur in the audited
declarations. This file records independently reviewed components, not a
purported complete `SmallMassMassiveResponseLogBounds` or `thm:main`.

## Defect-free geometric gluing

`InfiniteVolume/DefectFreeGeometricGluing.lean` closes the seam in
`FluxGluingResidual`. Modular predecessor/successor and tile-anchor calculations
prove that full-lattice face means are precisely the `Rect.faceA`/`Rect.faceB`
of the owning cell, using common boundary gradient data at seams. Therefore
`tiledLocalStreamData_eq_fullStreamData` and
`fullStreamResidualDefect_eq_zero` hold, with both exact physical residual
normalizations. This is not yet an L² energy, omitted-tail, or stationary
response estimate.

## Actual marked-component transport and finite-range barrier

`Components/ComponentTranslation.lean` proves even-translation covariance of
actual open steps, complement components, finite-support potentials, anchors,
dual/plane fills, radius and normalizedHeight signed summands. Explicit anchor
connectivity is proved rather than identifying different canonical anchors.
The indexing is by shifted seeds, not the fixed marked family.

`Components/ActualBandRealization.lean` proves an exact counter-barrier: a
covariant map with finite range in the whole function space `Lattice → ℝ` must
be periodic in each direction. On a finite marked family, the actual same-scale
band has finite support, so if it satisfies the current
`SameScaleFiniteRangeRealization` interface, it must vanish identically.
Conversely, zero bands have the trivial zero realization, and `2 * scale < 1`
gives one such regime. The useful conclusion is that the earlier interface is
unsuitable for a nontrivial finite marked band; it is **not** that the paper's
band is zero. A weaker/countable-range interface or an explicit periodicity
argument is needed.

## Local common-neighbour criterion

`TorusLimit/AdaptedProfileLocalCaseCompletion.lean` adds the south-east coupling.
It establishes exactly when two common-neighbour raw heat-bath laws admit an
ordered coupling: the tail inequality `q ≤ p`, or the cross-gap `m + 2 ≤ r`.
The reverse impossibility when `p < q` and the upper source cannot map to the
lower target is also proved from exact margins. Forbidden candidates and all
support patterns with a gap are thereby covered. This closes one crucial local
geometric case, not all-neighbour-types/global CBC.

## Adapted support and connectivity

`TorusLimit/AdaptedProfileConnectivity.lean` connects every two adapted profiles
by constructing paths with explicit unit-height updates. At a maximal
differing site all neighbours equal one less, so lowering by two preserves
height, nonnegativity, parity, intervals, and decreases a finite integer excess
measure. With `AbsoluteProfileHeatBathConvergence`, any cofinal schedule is
irreducible on that actual adapted support.

`TorusLimit/SupportedCrossDHeatBath.lean` and
`SupportedCrossDOrderedComparison.lean` handle raw weights that vanish outside
support: normalization on the nonempty support subtype, exact raw/normalized
fibres, support conservation, positive periodic blocks and point-mass
convergence. Ordered support propagates through precise two-sided margins, with
an explicit cross-law induction for normalized increasing expectations.

`AdaptedRawSupportedConvergence.lean` instantiates these supported laws with
actual `adaptedRawWeight`. It gives normalised increasing comparisons **when
every supported ordered pair has the required local coupling**, a positive
periodic schedule or cofinal connectivity is supplied, and both supports are
nonempty. That all-pairs coupling is not asserted, so this is not global CBC by
connectivity alone.

## First-family interpolation bridge

`Analysis/FirstFamilyLpBridge.lean` is a coordinator-rescued partial artifact.
It identifies raw `b₁A₂` kernel convolution as the existing Fourier operator
on all of `ℓ²`, proves a mass-independent strong `(2,2)` bound of constant `2`,
and supplies subadditivity plus Marcinkiewicz interpolation. For every
`1 < p < 2`, it proves the explicit strong type of that literal convolution
**conditionally on an actual weak `(1,1)` input**. The latter remains the gate
for uniform first-family `eq:mul1`; the separate reciprocal weak `(1,1)`
artifact is not assumed to instantiate it.

## Reproducible external dependency

The reciprocal repair uses exactly 34 audited Carleson modules at commit
`7ffacc834e6cbd6bd75bd78b890a275eae7a2d29`, with their verbatim Apache-2.0
license and only the necessary `pfunSupSet` compatibility rename. The closure
is vendored in `Carleson/` and built from source by the main build script; its
source and hash inventory is `carleson-files.txt` and
`carleson-sources.sha256`. It is not a silent untracked `.olean` import.

The follow-on cell-energy/response assembly, actual nonzero band construction,
all-pairs/global CBC, first-family weak endpoint and small-mass response remain
open. The source verifier now strips nested comments, line comments and strings
while preserving line numbers, without rewriting the vendored sources. One
unqualified import in `SupportedCrossDOrderedComparisonAudit.lean` was corrected
to the compiled root module `SquareIce.TorusLimit.AdaptedRawSupportedConvergence`;
this was audit integration plumbing, not a proof repair. The final audit logs
are `verification/run-244.log` and `verification/run.log`.
