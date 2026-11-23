# Wave 38: full raw first-family exponents and a genuine AE band

Baseline: [WAVE37](WAVE37.md), with 400 sources and 224 audits. This wave adds
**14 source modules and 9 audit packages**, resulting in **414 sources and
233 unique audit files**. It covers five accepted directions of `smwrkz6ad`
and three coordinator-reviewed rescues from its abandoned directions. Board
`solved` status is administrative and does not prove the paper.

The retained complete report is `BUILD_414.log`, with **414 built sources**,
and `verification/run-414.log`, with **233 audits and 414 scanned sources**.
Only `propext`, `Classical.choice`, and `Quot.sound` occur in the audited
declarations. No custom axiom, sorry placeholder, native_decide, unsafe escape
or cap/finite-to-infinity substitution was accepted. One AE audit originally
printed `choice` because of a redundant `open Classical`; removing that open
made the canonical names explicit and the complete audit pipeline pass.

## Five accepted directions

* `Analysis/PrimalStrongLp.lean`: the actual raw first-family convolution is
  strong `(p,p)` for every `1<p<2`, with the exact Marcinkiewicz parameter
  and constant. The positive finite NNReal witness preserves the entire nested
  weak endpoint—not merely one low-model contribution. Concrete downstream
  use at `p=3/2` is checked.
* `Analysis/FirstFamilyAdjointWeakOneOne.lean`: signed reflection and exact
  conjugation/reindexing transport the literal weak-(1,1) estimate to
  `massiveAdjointB1A2Kernel` with exactly the same finite constant. Distribution
  equality is proved at the actual superlevel-set measures, not via toReal.
* `Components/AEPhaseCellReversal.lean`: height reversal preserves finite and
  infinite component cases, `componentPotentialOrZero`, active sets and radii,
  while negating the AE band and both phase values. Weighted phase-cell qp and
  pq averages cancel under genuine reversal-invariant measures, including
  finite-volume instances. This is a supplied-data cancellation, not yet a
  nondegentate-celiso proof or a diagonal scalarity theorem.
* `Components/FourTorusPrunedCertificate.lean`: at target (2,0) and an empty
  conditioning cylinder, exact legal counts are `legalPlus=228`,
  `legalMinus=228`, and `legalCylinder=456`. Origin pruning is proved equivalent
  to the whole ensemble, and the legal tree has 288 odd rows. Established legal
  flip involution supplies the minus count. Frozen counts `466/68` are not
  asserted; a general FKG/branching conclusion does not follow.
* `Probability/RaySpinkaTwoStep.lean`: actual signed cone heights on the
  lattice have an exact domain-complete genuine two-step history
  `[diamond 2,{0}]` with levels `2*s,4*s`, strict nesting, and fair history
  factorizations at the two essential transitions. The increment signs
  coincide in each configuration and are not independent. Both enclosed
  dyadic exponents are zero: strict dyadic scale loss is explicitly not proved.
  A general Gibbs realization and probabilistic exploration remain open.

## Coordinator rescues (not retroactive member acceptances)

### High exponent duality

The abandoned dual proof was compiled and repaired with the genuine pinned
API: `tsub_add_cancel_of_le` replaces an unknown identifier, and explicit
`ENNReal.one_lt_two` replaces the generic theorem whose instance is unavailable.
The unchanged mathematical statements now compile. Exact finite-dual-weight
arguments and finite output exhaustion prove the raw strong bound for every
finite `p>2`, with the exact `C_realInterpolation` at `conjExponent p`.
Details and minimal diffs: `STRONG_LP_DUAL_RESCUE.md` and `.diff`.

### Full finite scalar range and source-face energy

`Analysis/FirstFamilyFullRangeLp.lean` assembles the accepted primal and
adjoint endpoint results, the duality rescue and previously proved strong L2,
giving for every finite `1<p<∞` a finite NNReal constant and an actual strong
`(p,p)` estimate for the **literal raw first-family convolution**. The low- and
high-range constants remain explicit as `C_realInterpolation`, never a uniform
assertion for all p or a transfer to a stationary group action.

`InfiniteVolume/MassiveSourceFaceL2.lean` proves the genuine energy-resolvent
identity and mass-uniform norm bound
`‖phaseFaceMap D (streamCorrector{i} D 2 μ ψ)‖ ≤
 (4*faceScale⁻¹)*‖ψ‖` on the actual checkerboard-phase-augmented Hilbert
space of every supplied `StationaryModel`, with componentwise and bounded
cylinder variants. This is not the missing rooted phase transference and is not
full `eq:mul1`.

### Genuine finite-orbit AE band

`Components/SingletonComponent.lean`, `OddOpenStepCorners.lean` and
`ActualFiniteOrbitBand.lean` construct a stationary translation orbit of an
actual normalized four-torus height, with a literal `Unit`-indexed
`AEActualBandData` at `scale=1/2`. Every marked component is finite: four
translates have a four-point closed component and twelve have a singleton.
Radius and potential identities retain exactly the twelve active singleton
cases, giving the actual second moment

  `∫ ω, (actualBand.value seed ω)^2 ∂orbitMeasure = 3/4`.

This is not an independent fair-bit model, an empty index, or a DKKLM/Gibbs
realization. Translation invariance uses an explicit forward/inverse additive
equiv; the measurable-power API and ordinary decidability instance make the
count kernel-checkable. Exact edits are in `FINITE_ORBIT_RESCUE.diff`.

## Verification totals and remaining blockers

The nine new audit packages contain 171 axiom reports, including all raw-range,
energy, exact legal count, genuine finite band, AE cancellation and two-step
results. Focused integration builds and these audits passed before the complete
pipeline; `IntegratedAudit.lean` additionally checks the full finite-range
scalar result and exact finite-orbit moment.

Now genuinely open and required for full formalization:

1. Coifman–Weiss/action transference from discrete raw convolution to the
   actual stationary measure-preserving action with faithful constants;
2. the other B2A2/B1A1/B2A1 kernels and vector/matrix `eq:mul1`, plus
   `mul2`, `mul3` and the `μ^(-1/2)` response;
3. original-cell diagonal scalarity from `celiso`, their exact source-cutoff
   laws and full matrix/duality bounds—not merely a favourable finite example;
4. large-scale component/count tails and nonconstant adaptive exploration
   laws with real scale loss, finite-energy comparison and `celshort`/`celwide`;
5. `celall`, the main diffusivity `thm:main`, and quenched invariance `qip`.

No raw scalar endpoint, toy-orbit second moment, one-dimensional phase
cancellation or finite adaptive witness should be mistaken for completion of
these remaining statistical-physics steps.
