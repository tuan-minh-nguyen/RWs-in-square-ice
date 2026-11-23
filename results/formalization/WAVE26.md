# Wave 26: exhaustive local fibres, actual-band measurability, and uniform cutoffs

## Verified checkpoint

The completed checkpoint is **265 modules / 122 audits**: 230 `SquareIce`
source modules plus the umbrella, and 34 vendored Carleson modules. The eleven
new source modules and six new audits come from six independently reviewed and
accepted directions of `smwqyc4fk`. `BUILD_265.log` and
`verification/run-265.log` record the complete build and axiom verification.
Only `propext`, `Classical.choice`, and `Quot.sound` occur in the audited
declarations. These are bounded fragments; `thm:main` remains unproved.

## Exhaustive sampled local geometry and residual coupling

`TorusLimit/SupportedLocalFibreNormalForm.lean` classifies an arbitrary profile
at a centre with a neighbour into the existing insertion/common-neighbour
normal forms or three singleton geometries: unequal neighbours, common zero
neighbours, and the pinned origin. It constructs the actual other candidate by
a one-site +2 lift or the existing lowering, preserving the sample's exterior.
Each branch has an exact literal `adaptedRawWeight` kernel at the original
sample. Deterministic fibres are proved disjoint from the two-point normal forms.

`TorusLimit/AdaptedRawSupportedResidualAssembly.lean` gives exact ordered
coupling criteria for residual/residual, residual/two-point and two-point/residual
pairs. Only positive-mass candidates impose order comparisons; zero-mass
candidates need none. It retains the exact insertion `adaptedRawLowerRatio` and
common `optionalLowerMass`, proves common-zero/insertion is characterized by
zero lower ratio, and rules out zero-normalization couplings. The first version
had duplicate m3 declarations and was rejected; the integrated revision directly
reuses m3's candidate/support/kernel API and passed a separate joint-import
regression. Literal positive-mass comparisons and assembly of arbitrary ordered
pairs into global CBC are not claimed.

## Shifted actual bands and genuine measurability

`Components/ShiftedActualBand.lean` constructs the even-translated version of an
actual band from one family alone. For arbitrary environments it uses finiteness
at a translated preimage, the translation geometry and invertibility of the
translation action. It proves exact active-finset and signed-value covariance
and composition of seed displacements. This corrects the older assertion that
an independently supplied second family was necessary for global shifted
finiteness. It is not fixed unshifted-family invariance or odd covariance.

`Components/ActualComponentLocality.lean` proves finite normalized-height-cylinder
persistence for the actual component, adjacent component form, canonical exterior
anchor, component potential, fills, radius and spin. The full potential primitive
uses only adjacent component-form entries.

`Components/ActualBandMeasurability.lean` upgrades this to genuine measurability of
`ActualBandData.value` at every face for an arbitrary marker type. All active
markers lie in a fixed finite preimage seed box, so the literal band is a fixed
finite sum of measurable cylinder-based terms. The bounded-realization builder
now requires only its genuinely separate covariance input. Neither that covariance
nor a stationary/Gibbs probability law is asserted by measurability.

## High-cutoff multiplier regularity

The five analysis modules rescue and extend the abandoned high-frequency attempt.
`SecondOrderPeriodicKernel` and `SecondOrderL1` establish a second-order Fourier
kernel summability engine. `B1A2HighFrequency` constructs the literal smooth
periodic cutoff product and its exact second derivative tower.
`B1A2HighBounds` repairs the radial estimate using the upper sine inequality and
makes the positive-mass hypotheses explicit. `B1A2HighSummability` derives a
fixed compactness bound for the periodic cutoff derivatives, then proves global
mass-uniform second-derivative bounds and quantitative absolute summability of
the actual high-cutoff Fourier kernel with one fixed `b1A2HighL1Bound`. This is
not a low-frequency or weak-`(1,1)` result.

## Area-uniform physical residual moments

`InfiniteVolume/TiledResidualAreaUniform.lean` applies convexity at seams, exact
finite offset/incidence reindexing, and fixed-offset stationarity before
estimating a coordinate by cell energy. The selected, predecessor, and top/right
boundary copies are all retained. The resulting residual moment estimates have
no `area(U)` factor. Under the original `celiso` premise each axis is bounded by
`s*d/2`, and their sum by `s*d`. No omitted-stream estimate, actual
`H^-1` response, `celall` asymptotic or small-mass result is inferred.

## Following conditional reductions

The low-frequency decomposition and scaled residual/response-gate handoffs were
subsequently reviewed and accepted within bounded scopes; they are integrated
and globally verified in [WAVE27.md](WAVE27.md). They leave the three
Riesz-model weak estimates, the tight-high and two error strong estimates, and
the concrete projection/corrector equation explicit rather than hidden. That
checkpoint does not prove the endpoint or `thm:main`.
