# Wave 42: covariance, cell transport, component geometry and raw scalar finite-p

Baseline: WAVE41, 459 sources and 264 passing audits.  This wave integrates the
independently accepted bounded submissions of `smwrsdzn3`: nine sources and
nine audit files.  Its verified result is **468 sources and 273
audits**.  `BUILD_468.log` reports `Built 468 local SquareIce/Carleson/JordanPick modules.`
and `verification/run-468.log` reports `Verified 273 audits and scanned 482 local Lean source files.`
The latter scan includes subsequently staged sources beyond this wave's nine;
it is not a claim that this wave introduced fourteen sources.  No result here proves `thm:main`,
`celall`, `celiso` or `qip`.

## Analytic components

* `MixedSymbolDirectionalObstruction` computes the literal massless anti-diagonal
  B2A2 and B1A1 limits and opposite diagonal signs.  These show that a
  continuous positive-sectorial massless low model fails at the origin for the
  actual raw symbol.  They do not obstruct general CZ estimates or prove any
  mass-uniform finite-p norm.
* `SecondFamilyRawLp` constructs continuous raw counting-measure Lp operators
  for the literal full-lattice Fourier kernels of `sqrt(mu) A_i/(mu+Lambda)`
  and the unscaled `A_i/(mu+Lambda)`.  The scaled operator norms are at most
  `8 sqrt(pi)` and the unscaled ones at most `(8 sqrt(pi))/sqrt(mu)`, uniformly
  over every `1 <= p`, including an explicit strong (4,4) statement.  Exact
  kernel and operator scalar normalizations are proved.  Counting-measure ae
  representatives yield pointwise untruncated `kernelConvolution` identities.
  The input is the verified heat-kernel l1 budget plus raw Young convolution.
  This is not yet an estimate for the actual stationary phase corrector or a
  whole four-face gradient; direction A of `smwruv7zj` addresses that gap.

## Probability and geometry components

* `FullPlaneCovarianceMoments` formalizes literal quenched/annealed uncentred
  second-moment matrices for the outgoing-edge walk with independent rate-two
  Poisson clock.  It proves untruncated clock expansions with summable
  dominants, matrix symmetry, diagonal nonnegative bounds, trace identities
  and diagonal-sum polarization.  If both normalized axis moments tend to one
  and the e0+e1 moment tends to two, all four normalized entries converge to
  I2.  The three directional asymptotics at the paper's a_T are not supplied.
* `ZeroWindingConditionalCovariance` transports actual conditional measures
  and centered normalized-height-gradient covariance under literal zero-winding
  transposition, both finite and at supplied full-plane cluster points.  It is
  not DLR/Gibbs realization or off-diagonal cancellation.
* `RootedComponentVolumeRate` proves that for cardinality at most N of the
  actual rooted complement component, the entire dual-fill radius is at most
  `1 + 2*seedCoordinateBound + 4*N`.  It uses simple paths inside the component
  and separately controls the entire fill, including holes.  A Markov bound
  M/(N+1) follows on the finite component event at the explicit linear radius
  sequence.  The common expected-volume M, an arm rate and ae finiteness stay
  explicit inputs; infinite components are not discarded.
* `BoundedCorrectorFourthJump` constructs a measurable radial stop and shows
  that a corrector with norm band B has pathwise jump energy at most 16B^4N
  and quenched mean at most 32B^4 timeCut(t).  The corrected fourth-jump sum
  has majorant `16sT/a^4 + 256sB^4T/a^4`, with decay and summability criteria
  for scale-dependent banded families.  No radially stopped field is asserted
  to be the paper's cell corrector or preserve its cell equation/bracket.
* `AEPhaseCellTranspose` and `ZeroWindingAEPhaseCellTranspose` transpose genuine
  AE marked actual-band data, preserving scale and changing the marked seed
  explicitly.  htransData (finite-component constructor) and htransLaw
  (integral invariance) are separate.  Active fibres, zero-on-infinite
  potentials, signed values and phase reanchoring using zero anchor phase
  increment transport exactly; all weighted-cell entries and bounded
  continuous scalar tests have exact integrated identities on the conditional
  zero-winding finite laws and supplied full-plane weak clusters.  Equality
  with the original marked response is only equivalent to the original
  response's axis covariance: neither side is claimed.  No same-seed scalarity,
  Gibbs/DLR uniqueness or completed celiso follows.
* `RaySpinkaOutermostTieScale` verifies true cardinality-maximal selection and
  proves that nesting forces tied maxima to share domains/decrements.  Its
  explicit two 25-point children have decrements one and two without nesting;
  the examples use `nonnestingHeight`, not a physical square-ice height.  Thus
  cardinality ties alone do not determine scale loss, but this is not a
  physical second-step counterexample or a positive outermost recursion.

## Validation bookkeeping

The accepted new sources are copied from their member directories.  New
`SquareIce/Probability/BoundedCorrectorFourthJump` imports the already root-
verified `FullPlaneFourthJumpMoments`; both transposition sources and the
conditional covariance source use the same byte-identical root
`ZeroWindingDihedralInvariance` prerequisite.  Only the imports of copied
member-top-level modules were qualified to their root module names; source
statements were not weakened.  `SquareIce.lean` imports all nine new sources.
The nine distinct new audit files are `MixedSymbolDirectionalObstruction`,
`RaySpinkaOutermostTieScale`, `FullPlaneCovarianceMoments`,
`ZeroWindingConditionalCovariance`, `RootedComponentVolumeRate`,
`BoundedCorrectorFourthJump`, `AEPhaseCellTranspose`,
`ZeroWindingAEPhaseCellTranspose`, and `SecondFamilyRawLp` audits, each in
`tests/square_ice/`.

All three pending reviews were independently reproduced under Lean 4.33.1:
m6 fresh prerequisite/main builds with 18 principal axiom reports; m7 fresh
overlay/two modules with 21+7 reports; and m8 fresh main build/separate import
with 29 reports.  Every report used only propext, Classical.choice, Quot.sound.
No prohibited source constructs were admitted.  The other five reports had
already been accepted with fresh independent audits in the preceding work;
no duplicate verdicts on replayed notifications were issued.

## Still open

Genuine finite-p phase scalar eq:mul2; mass-independent B1A1/B2A2 endpoints;
DKKLM/Gibbs realization, arm rate and uniform expected rooted volume;
outermost eligible-child recursion; actual cell corrector and its fourth-jump
and bracket estimates; three directional covariance asymptotics; normalized
Brownian path-space assembly; spectral-law and small-mass two-sided response;
and complete thm:main and qip.  A solved direction or component is not a proof
of these paper-level results.
