# Wave 22: stream estimates, discrete coefficients, and adapted correlations

## Latest complete verification

The full project builder and global verifier passed two successive integration
batches:

- `BUILD_189.log`: **189 modules** and **87+5 = 92 audits**.
- `BUILD_190.log`: **190 modules** and **93 audits**.

The current `verification/run.log` says that all 93 audits use only `propext`,
`Classical.choice`, and `Quot.sound` across 190 Lean source files (189 source
modules plus the umbrella). No `sorry`, `admit`, or custom axiom is present in
the integrated sources.

`thm:main`, especially the unconditional small-mass response inequalities, is
not proved.

## Coefficient families and actual correctors

`Analysis/MassiveFirstFamilyCoefficientRepresentations.lean` completes the
literal first-family coefficient identities for b₁A₁, b₁A₂ and b₂A₂. Along
with the separate b₂A₁ result, these are exact two-translate second-difference
representations of the real massive walk kernel, combining to `64 / μ` kernel
and phase-augmented convolution bounds. They do not give a mass-uniform
`eq:mul1`.

`InfiniteVolume/StreamResolventMultiplier.lean` constructs the genuine Green
convolution on actual phase-augmented `Lp`, proves the certificate
`(μ + phaseDirichlet) * G = δ₀`, and identifies the actual adjoint forcings with
reflected A₁ and A₂ kernels. The resulting `streamCorrectorOne/Two` solve the
literal massive equations. Reflection evenness and the verified uniform
second-family bounds provide

```text
‖u_i‖p ≤ 8 sqrt π * (sqrt μ)⁻¹ * ‖ψ‖p
```

for every `1 ≤ p`, with explicit `1 < p < ∞` and BoundedCylinder
specializations. The literal four-component face map satisfies
`D†D = phaseDirichlet`. This is the scalar-corrector `eq:mul2` bridge, not yet
its matrix-gradient `eq:mul1`, translation-difference `eq:mul3`, actual
component-radius-band realization, or small-mass response.

## The two stream estimates

`InfiniteVolume/StationaryStreamEstimates.lean` gives the literal diagonal
stream Bψ, skew-adjointness, gauge invariance, the two weak Holder/plaquette
bounds, and both dual massive-norm estimates with constants 16 and 16√2.
The inverse of the symmetric operator `mI+D†D` is constructed honestly, and
its positive functional-calculus square root gives the literal inverse-root
forms.

This is a coordinator-rescued complete module from an unfinished direction;
its independent artifact-overlay axiom audit is clean. See
[TWO_STREAM_ESTIMATES.md](TWO_STREAM_ESTIMATES.md).

## Finite-range cell objects

`InfiniteVolume/StationaryCellTrial.lean` and `StationaryCellFlux.lean`
construct the finite-range independent-offset tiled potential and physical
minimizing flux. The potential has exact local restriction and zero-grid-
boundary values; the flux has coefficients 1 and 1/2 at interior and seam
edges, and both have exact joint translation covariance. The physical per-cell
flux mean is proved. The failed prior elaboration errors were repaired in an
accepted narrow salvage. See [STATIONARY_CELL_TRIAL.md](STATIONARY_CELL_TRIAL.md).

These objects do not yet carry divergence-free residual identities, offset
energy conversion, omitted-stream bounds, or the actual `celres` approximation.

## Adapted profiles

- `TorusLimit/AdaptedAbsoluteProfileFKG.lean` and `FiniteMonotoneFKG.lean`
  prove fixed-D Holley, weighted and normalized FKG, and actual adapted
  environment FKG for every real increasing observable. The compatible
  profiles form a distributive sublattice preserving all interval endpoints.
  A finite shift removes the nonnegative-observable restriction.
- `TorusLimit/AdaptedProfileCrossFibers.lean` supplies raw cross-D weights,
  optional heat-bath kernels, and ordered couplings in common-neighbour and
  unequal-neighbour branches. The equal-neighbour ordered-endpoint case
  obtains the optional-support implications from DCHLRR's interval order.

These are not general CBC. General local-case completion, update convergence
and an actual cross-adapted stationary comparison remain unfinished. Fixed-D
FKG is not infinite-volume mixing or the DCHLRR variance estimate.

## Continuing work

`smwqtrox2` is working on geometric gluing, offset averaging, component-band
realization, matrix-gradient coefficients, uniform first-family estimates,
local CBC completion and update convergence. No result from that run is
included in the above verification count until separately reviewed and
integrated.
