# Wave 28: finite adapted CBC and the first low-frequency endpoints

## Verified checkpoint

The completed checkpoint is **282 modules / 132 audits**: 247 `SquareIce`
source modules plus the umbrella, and 34 vendored Carleson modules. All source
files compile together under the umbrella; all 132 audits passed with only
`propext`, `Classical.choice`, and `Quot.sound`. See `BUILD_282.log` and
`verification/run-282.log`. The main theorem remains unproved.

## Finite all-pairs adapted CBC

`TorusLimit/AdaptedRawSupportedAllPairs.lean` constructs the ordered local raw
fibre coupling for every ordered adapted-supported pair, starting from the
actual arbitrary-profile classifier rather than an imposed normal form.
Checkerboard parity and sample order force target height at least three in
insertion/common, and equal heights or a gap of at least two in common/common.
This eliminates the old optional-support bad cases. All pinned-origin,
common-zero and unequal-neighbour singleton combinations are either constructed
or excluded by real ordered geometry. A supplied normalized profile also
provides the required torus neighbour, without another modulus hypothesis.

Thus `supportedAdaptedLocalCBC_of_nonnegativeOrder` has only the literal nested
boundary order, with no residual coupling premise. Normalized raw/profile and
adapted zero-winding increasing-observable comparison follow under the stated
nonempty-type and ordered-sample premises. This is a finite adapted CBC result,
not an infinite-volume Gibbs identification or a small-mass response.

## Tight high and phase-error strong estimates

`Analysis/B1A2TightHighStrong.lean` gives a mass-uniform second derivative
bound and quantitative Fourier-kernel `ell^1` estimate for the exact tight high
symbol. A counting-measure Young theorem turns that into strong `(1,1)`, so the
original high `hH` input is discharged. The remaining reduction explicitly
leaves the other five inputs.

`Analysis/B1A2LowPhaseStrongOneOne.lean` proves the exact phase-error
trigonometric and local-Riesz derivative formulas. Phase vanishing controls its
 inverse denominator powers in the low core, the transition has a fixed lower
radius, and it vanishes beyond the cutoff. Periodicity yields global
mass-uniform second derivative bounds and an exact summability/strong `(1,1)`
bound, discharging `hP`. The quantitative Young theorem has a name distinct
from the tight-high Young theorem; a joint-import regression checks coexistence
of both endpoint modules.

These results do not establish the three model weak estimates, the denominator
second derivatives, a global first-family endpoint or `thm:main`.

## Marked-band lifts and a concrete marginal bridge

`Components/MarkedActualBand.lean` supplies pointwise finite-range maps,
`StreamBoundedFace`, ordinary `Lp` and explicitly phase-zero `Lp` lifts of the
literal band, without fixed-family covariance. It proves even shifted-seed
pointwise and phase-space `Lp` covariance, norm identities and the usual flux
and corrector bounds from the existing generic results. Odd phase-switched
covariance, an almost-sure Gibbs realization and response assembly remain open.

`InfiniteVolume/TiledResidualArrowBridgeConstruction.lean` realizes the
formerly abstract bridge by the adjoint of the existing arrow-only isometric
embedding. It proves contraction and left-inverse identities, translation
commutation and the exact normalized offset-fibre-integral representative,
then instantiates its trial and both residual fields on the actual tiled data.
It has no projection/trial/residual compatibility premises. The remaining
response input is the genuine scaled corrector equation; it is not asserted by
this construction.

## Denominator partial estimate and rescued CZ infrastructure

`Analysis/B1A2DenominatorL1.lean` proves the exact cancelled numerator, support
ratios and a global mass-independent `9/2` norm bound for the complete literal
denominator remainder. It also has an unconditional quantitative Young theorem
and a second-order reduction. `hD` remains **open**: the fields
`B1A2LowDenominatorSecondOrderData.bound_xx`, `.bound_yy`, and `.bound_xy` are
still required. The abandoned invalid homogeneous application is not imported
or integrated. Its independently compiled support lemmas were not used by this
module and are excluded.

The abandoned Riesz-model attempt left no accepted endpoint solution, but its
three compilable sources were independently rescued with bounded scope.
`Analysis/LowModelCZReduction.lean` proves the off-diagonal/diagonal,
bounded-to-full weak extension and CZ/diagonal reduction. `LowModelL2.lean`
identifies bounded-symbol multiplication with raw convolution on all of `ell^2`.
`LowModelEndpoints.lean` gives mass-independent symbol and exact strong `(2,2)`
constants for all three models, and proves their weak `(1,1)` theorems **only
under the actual two-sided CZ kernel class**. Those kernel classes are still the
missing analytic inputs; they are not promoted to weak endpoint results.

Three auto-generated local measure instance names from this abandoned artifact
were made explicitly distinct during integration. This only avoids environment
collisions; it does not change the measure or a mathematical premise.

## Next work and the incomplete corrector artifact

The next run is targeting the three genuine model CZ classes, denominator
second derivatives, scaled corrector equation, odd-phase covariance,
almost-sure Gibbs realization and `celiso`. The abandoned corrector source
contains an active `sorry` and is not integrated. Full `thm:main`, small-mass
bounds and a genuine stationary Gibbs response remain open.
