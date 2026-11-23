# Wave 23: matrix coefficients, convergence, offset energy, and local CBC

## Verified checkpoints

Two full integration pipelines completed:

- `BUILD_194.log`: 194 modules and 97 audits.
- `BUILD_200.log`: 200 modules and 100 audits.

`verification/run.log` ends:

```text
Verified 100 audits and scanned 200 Lean source files.
Only propext, Classical.choice and Quot.sound occur in audited declarations.
```

The main theorem and unconditional small-mass logarithmic response bounds are
not proved.

## Matrix-gradient coefficients

`InfiniteVolume/MassiveStreamGradientCoefficients.lean` extends the four-face
phase gradient to every phase-augmented `Lp`, identifies it at p=2, and gives
the actual matrix-valued reflected first-family coefficients of Du_i. Absolute
summability is proved for genuinely real second-difference kernels. Convergent
PiLp convolution series and explicit 64/μ bounds are included, along with the
exact 2λ normalization to 32/λ. These are not mass-uniform `eq:mul1` or
`eq:mul3` results.

## Heat-bath convergence

`TorusLimit/AbsoluteProfileHeatBathConvergence.lean` proves
positivity=reachability, self-loop extension, static-connectedness plus a
cofinal schedule implies irreducibility, a positive periodic block, Doeblin
convergence from point masses, and scalar expectation convergence with an
explicit ℓ¹ contraction. It closes both `Tendsto` premises in the prior ordered
induction, but retains the actual ordered local coupling and graph hypotheses.
`AdaptedProfileHeatBathConvergence.lean` specializes this to literal adapted
laws and actual adaptedZeroWindingMeasure integrals, not to cross-D ambient
zero-weight laws.

## Actual bands and geometric cells

`Components/ActualComponentBandBridge.lean` identifies the actual same-scale
signed sum of DualFill component potentials and oddSpin signs with Cutoff's
signedField, proves the finite marked cardinality formula, and transports the
literal field to StreamBoundedFace/phase-Lp and the analytic stream/cell
structures. A conditional one-step increment bound uses an explicitly supplied
EdgeReconstructionInput. `SameScaleFiniteRangeRealization` records the still
unproved global realization: finite range of the entire field and translation
covariance of actual component labels/potentials/signs. It is not a constructed
actual global band.

`InfiniteVolume/FluxGluingResidual.lean` supplies the local residual,
Dirichlet boundary-datum equality, literal streamOperator edge coordinates,
seam formulas, physical tiled residual algebra and glued stream forms. The
residual defect is retained explicitly; the crossing-seam identity
`fullStreamResidualDefect=0` is still missing. The file is not divergence-free
global gluing, a stationary expectation divergence, or an energy estimate.

`InfiniteVolume/OffsetEnergy.lean` proves the exact offset/area normalization,
actual vertex/edge restrictions, uniform-offset-to-stationary conversions,
both zero gradient means, the full-field orthogonality identity
`|p|²+E|∇u|²`, and the stationary `U.m²` Poincaré transport. These are actual
statements for arbitrary supplied FiniteRangeFaceField, not the random cell
asymptotic or band construction.

## Local CBC

The four adapted local modules prove exact optional raw heat-bath kernels,
changing-component insertion ratios, neighbour-one ordered couplings,
guarded common-neighbour couplings, deterministic/common-zero and mixed
singleton/two-point couplings, and same-D transport to a normalized ordered
update. Product kernels handle unordered pairs, while ordered pairs require a
genuine local coupling. The canonical `AdaptedProfileSameOutside` from the
convergence module is reused to avoid a duplicate-definition collision.

Remaining are strict mixed-vertex support checks in full generality, an
all-pairs ordered local classifier, cross-D zero-off-support convergence, and
the actual global CBC theorem. A candidate endpoint trace for [4,10] is
recorded but is not a full torus counterexample. The uniform first-family
weak-(1,1) theorem is not complete: the existing source has an explicit
coercion error and inherits sorryAx, so it was not integrated.

## Continuing work

`smwqvw9p0` is the corrected eight-direction follow-up on the exact gluing
defect, local/global CBC, first-family interpolation, and actual band
construction. Those are active tasks, not part of the above verification.
