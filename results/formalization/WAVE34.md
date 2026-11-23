# Wave 34: actual band reflection, cutoff summands and finite essential fibers

Source: `attachments/autoformalise-the-lean-code-rnuv/main.tex`.
The preceding globally verified checkpoint is [Wave 33](WAVE33.md), with
**355 source files and 185 audits**, evidenced by `BUILD_355.log` and
`verification/run-355.log`. The separate-import counts are deliberately 8 new
audits for Wave 33's 8 source modules, not 9.

The `smwrexkt6` campaign ended with six accepted bounded directions; the
omitted-stream/response and large-scale rooted-probability directions ended
without submissions. Its solved board is **not** a proof of `thm:main`, the
small-mass response, `celall` or `qip`.

Seven modules are now integrated. Each passed a focused root build and a
fresh separate-import audit, covering **97 declarations**, all with only
`propext`, `Classical.choice` and `Quot.sound`. The resulting **362-source,
192-audit** tree passed focused umbrella/integrated-audit checks. Its global
rebuild is retained separately as `BUILD_362.log` and
`verification/run-362.log`; until the pipeline completes, Wave 33 remains the
last completed global checkpoint.

## Spatial analysis

`Analysis/B1A2LowModelZeroCutoffFirst.lean` proves the first literal cutoff
correction for the pure outer third residual. The physical-dyadic `L¹` bound
is `11520√3 π³(2π)²C2^j`; the normalized numerical bound is
`1440√3(2π)²C2^j/R³`. The constant `C` is obtained from a compact supremum of
the scalar smooth-transition derivative and its local constancy outside the
transition. The estimate uses `|rho_x| ≤ 2π√rho`, the actual annulus and the
weighted second local-Riesz estimate. Two higher-cutoff-derivative terms are
still separate, not silently estimated.

`Analysis/B1A2LowModelZeroSpatialDifference.lean` proves the corresponding
uncut-Riesz phase/Fourier difference estimate without non-straddling. Its
normalized bound is `53248π⁴d/R³ + 79872π³2^jd/R⁴`, including the change in
the reciprocal denominator. The directly summed block bound retains
`N d/R³ + (2^N−1)d/R⁴`. This is not a no-log CZ regularity result, nor does it
bound the full cutoff channel. The factor N in this upper bound is not claimed
to be a lower-bound obstruction.

## Actual square-ice reflection

`Components/ActualBandReflection.lean` constructs the oriented reflection
`(x,y) ↦ (-x,y)` without negating height. It transports normalized heights,
selected spins, actual complement components and their finiteness, component
primitives and one-forms, exterior zero-connected paths, dual fills, plane
fills, radii and the signed `ActualBandData` value. The uniform torus,
zero-winding finite law and each supplied torus weak cluster are proved
reflection-invariant, with corresponding band expectation identities.

This is genuine actual-band covariance. It does not construct the band data,
prove finite-range grid/offset identifications, transport the variational
coarse response, or close conditional checkerboard-phase scalarity/`celiso`.
Those remain the next cell-level inputs.

## Crossings and local weak limits

`Components/N2CrossingFiniteEnergy.lean` classifies all six normalized heights
on the literal 2-torus. Exactly four have zero center; every selected-spin
cylinder is therefore either vacuous or determined by that condition. It
proves `HasPlusBranching` with `k=2`, transports it through the exact
zero-winding height/environment equivalence, and instantiates the previously
verified first-pair alternating-crossing bound on the actual uniform law.
This is only modulus two, not general-N surgery or a uniform arm tail.

`TorusLimit/NearestHeightCylinder.lean` proves exact probability 1/2 of either
sign at two nearest-neighbour normalized-height probes, using arrow reversal
and disjoint union. It applies to finite torus, balanced, zero-winding and their
weak-cluster reversal-invariant laws. No joint or higher-distance cylinder
convergence is thereby proved.

## Adaptive essential loops

`Probability/RaySpinkaAdaptiveEssential.lean` recursively selects a largest
exact two-unit child from a supplied finite discovered family of certified
circuit geometries. It proves strong nesting, every-step exact |ΔH|=2,
reflection covariance of domain/height lists and non-strict dyadic exponent
monotonicity on successful two-step prefixes.

`Probability/RaySpinkaActualReflection.lean` proves that exact-level reflection
across a certified essential circuit preserves the square-ice unit-step height,
constructs the corresponding actual environment with `arrowOfHeight`, and
proves the naturalized reflection/involution and adaptive-history covariance.
No finite catalogue exhaustiveness, finite-fiber measure preservation, stopped
conditional process, positive two-step success or strict scale decrement is
claimed by this batch.

The follow-up campaign `smwrfjwso` is addressing precisely the remaining
higher-cutoff and spatial residuals, cell physics/finite-range reflection,
general-N finite energy, exhaustive/stopped essential-loop geometry and one
concrete omitted-stream input. Any results from that later campaign are not
silently included in the 362-source checkpoint. Proof standards and current
public-source obligations are unchanged from [WAVE33](WAVE33.md).
