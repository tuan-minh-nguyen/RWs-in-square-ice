# Wave 27: low-frequency reduction and scaled response gate

## Verified checkpoint

The completed checkpoint is **273 modules / 124 audits**: 238 `SquareIce`
source modules plus the umbrella, and 34 vendored Carleson modules. The eight
new source modules and two audits are independently reviewed accepted results
from `smwqyc4fk`. `BUILD_273.log` ends with `Built 273 local
SquareIce/Carleson modules.`, and `verification/run-273.log` verifies all 124
audits and scans all 273 sources. Only `propext`, `Classical.choice`, and
`Quot.sound` occur in the audited declarations. The main theorem is not proved.

## Exact low-frequency decomposition

`Analysis/B1A2LowFrequency.lean` constructs a tight cutoff, its high
complement, and local Riesz model `u^2 / (mu + u^2 + v^2)` with cutoff factors
`2`, `2 I u`, and `I v`. The exact phase/denominator remainder formulas are
proved, including the quartic numerator mechanisms. No high or low cutoff is
identified by assertion with another cutoff.

`Analysis/B1A2LowReduction.lean` proves exact six-piece symbol and literal
kernel decompositions and fixed-positive-mass smoothness/summability of all
pieces. Three singular models can alternatively be bundled with one smooth
summable remainder. These fixed-mass facts are not confused with mass-uniform
`ell^1` bounds. `B1A2LowKernel.lean` proves actual Fourier-kernel/convolution
linearity and a weak-type sum rule with strict summability prerequisites.

`hasWeakType_one_one_massiveB1A2_of_low_inputs` exposes exactly six remaining
analytic inputs: tight high strong `(1,1)`, three Riesz-model weak `(1,1)`
estimates, and phase-error and denominator-error strong `(1,1)` estimates. It
is a reduction, not the missing endpoint.

## Scaled residual, current and response

`InfiniteVolume/ScaledStreamResidual.lean` proves the factor-two dictionary
between the scaled stream residual and the actual scaled-generator residual,
with `2 lambda` visible in all stream/Hodge normalizations. It establishes the
associated dual, face-weak and commutator estimates.

`InfiniteVolume/TiledOffsetFaceMap.lean` supplies covariant joint-field `L^2`
representatives, joint translation/difference/face maps and exact offset-energy
normalizations. `ForwardCurrentHodge.lean` packs two forward residual components
into the oriented face map, with exact norm factor two and the correct inverse
`faceScale` coefficients. This avoids confusing forward currents with arbitrary
four-component face currents.

`InfiniteVolume/TiledResidualIntegration.lean` identifies the required
norm-one translation-equivariant arrow-only projection and literal physical
trial/residual equations, but does not assume their existence as a theorem.
`InfiniteVolume/ScaledResponseGate.lean` proves the fixed-mass response gate
from the explicit scaled corrector equation, cell error and upper-energy
inputs, with the strong omitted-stream commutator term retained separately.
At rate one the scaled response agrees definitionally with the existing
`massiveResponse`. There is no small-mass or full response conclusion here.

## Following work

The subsequent run has accepted a tight-high strong estimate, marked-band
`Lp` lifts/even covariance, a concrete environment-marginal projection, and
finite all-pairs adapted CBC. Their integration is recorded in the next wave.
Riesz-model endpoints, phase/denominator remainders, the actual scaled
corrector equation, stationary Gibbs realization, small-mass assembly and
`thm:main` remain open.
