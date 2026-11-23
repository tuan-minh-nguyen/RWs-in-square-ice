# The two stream estimates: coordinator rescue verification

Source: `SquareIce/InfiniteVolume/StationaryStreamEstimates.lean` in the integrated 190-module checkpoint. This file originated in the unfinished
`smwqrqb3i/m8` direction. Although that direction ended without a submission,
the coordinator independently rebuilt the complete source and ran a separate
artifact-overlay axiom audit. This is a direct rescued result, not an accepted
member verdict for that direction.

## Proved content

For every `D : StationaryModel`, `StreamBoundedFace D` is a real bounded
measurable face observable. No independence assumption is used. The literal
`streamOperator` is

```text
D_-^*(ψ D_+) - D_+^*(ψ D_-)
```

for the manuscript's diagonal differences. The file proves:

- exact weak plaquette pairing, skew-adjointness, multiplication by a real
  bounded face observable being self-adjoint, and gauge invariance under a
  real constant shift;
- the literal increment expansion from `D_-^*D_+=D_+^*D_-`;
- the first weak estimate with explicit constant 16, including the centered
  version for every real `c`;
- the second weak estimate with constant `16 sqrt 2`, using the additive
  nearest-neighbour gradient norm and the exact diagonal increment bound;
- the genuine bounded inverse and positive quadratic dual form of the
  symmetric massive operator `mI+D†D`, including its factor-two relation to
  `DissipativeSkewPair.H (m/2)`;
- `flx1`, `flx1_centered`, and `flx2` in that dual norm, with constants
  `16` and `16 sqrt 2` respectively;
- a positive selfadjoint inverse via `hEquiv`, and its actual continuous
  functional-calculus square root, followed by all three estimates as norms
  after applying that inverse square root.

The inverse-square-root construction uses positivity of the **symmetric**
part only, not positivity of the full nonselfadjoint generator. This corrects a
natural normalization hazard in any attempted shortcut through the full skew
operator.

## Remaining scope

The `u` hypothesis is an actual `L⁴` vector; the canonical `fourToTwo`
embedding is proved using the probability finite-measure monotonicity of `Lp`,
so no redundant `Du ∈ L⁴` membership is needed. `streamGradientNorm` is the
sum of the four actual stationary face-gradient component norms and
`streamDFaceNorm` is the sum of the four nearest-neighbour face increments.

No small-mass response, stationary-cell estimate, actual component-radius-band
construction, main multiplier theorem, DCHLRR/DKKLM result, or `thm:main` is
claimed. A given finite-radius band can be supplied through its bounded
measurable realization; this file does not construct that realization.
