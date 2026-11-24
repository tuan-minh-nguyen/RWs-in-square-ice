# Wave 61: continuous increments, physical occupation and model inputs

The complete **625-module / 423-audit** checkpoint integrates all eight
independently reviewed directions of `smwtvvwap`. Sectional or full-board
`solved` status is not completion of `qip` or `thm:main`. The eight new
independent audits cover **239 declarations**.

The root build freshly elaborated all eight new source modules and the complete
aggregate, using the previously verified cache for every other module. Every
registered audit and the full source placeholder scan passed without warnings
or errors. Audited declarations use only propext, Classical.choice and
Quot.sound. This was not a from-empty-cache rebuild of all 625 modules.

## Continuous corrected trajectory and physical occupation

`Probability/ContinuousCorrectedNaturalTwoTime.lean` transfers completed-
arrival optional sampling to natural-path test sets through almost-everywhere
representatives in the first-arrival past. It therefore proves, for `s <= t`,
exactly
`E[X_t - X_s | N_s] = E[R_t | N_s] - E[R_s | N_s]`.
The four separate conditional expectations in the underlying split are not
silently identified; there is no false global natural/pre-stopping sigma-algebra
inclusion on bad clocks. The residual difference is not proved zero, so this is
not yet the continuous natural-filtration martingale theorem.

`Probability/PhysicalOccupationBracket.lean` identifies both initial and
successor completed Dynkin innovation energies with actual outgoing corrected-
jump energies. The rate-two holding variance restores the square of the
half-drift exactly. It defines the physical density as twice that outgoing jump
energy and proves genuine interval/Lebesgue occupation formulas. The centered-
holding defect is a completed-filtration martingale with a uniform conditional
absolute bound; summable first-arrival tails make its stopped value integrable
with zero expectation. The integrated second-moment relation consequently
contains the next-arrival physical occupation **and the original unfinished
self/cross residue**, with exact complex scaling. Neither a deterministic-time
normalized physical bracket nor a continuous two-time bracket is asserted.

## Brownian laws, cell statistics and actual component geometry

* `Probability/QuenchedJ1GlobalLaw.lean` uses one dense-time/path-continuity
  measurable modification of the whole two-axis Brownian trajectory. It proves
  joint finite-dimensional laws from full mean/covariance, projectivity,
  uniqueness, exact cylinders and coordinate Gaussian laws. The result is a
  product-cylinder law, not a J1 Borel-law identification, tightness theorem or
  deduction of weak convergence from finite-dimensional convergence alone.
* `Probability/TiledCorrectorQjumpFixedFieldStatistics.lean` preserves the
  literal half endpoint weights in the L4 estimate, uses a constant competitor
  at `nu = 1`, and proves `50*r^2*s^8` on actual square cells. Its fixed-field
  dyadic qjump bound totals `800*m*Cscale` times the scalar scale series. The
  face field and datum remain fixed at `(e_i,s*e_i)`. Changing cutoffs, the real
  `sbar_r`, Moser iteration and DKKLM/DCHLRR inputs remain open.
* `Components/FullPlaneActualSignStationarity.lean` uses the non-vacuous
  `AEActualBandData` interface. Finite-component proofs come from actual good
  events, not the refuted all-environment `ActualBandData`; infinite components
  receive an explicit zero contribution. Finite cylinder good events hold a.e.,
  cutoff centering/energy/variance and even-translation gauge stationarity are
  proved. DKKLM geometry/laws, cutoff exhaustion, radial tails and DCHLRR
  variance bounds are not supplied.

## Finite probability and reversible response

* `TorusLimit/BoundaryInsertionOuterMomentFourTorus.lean` gives a strict
  original old-law calculation only at `outerU=(3,2)`, `outerV=(1,0)` on
  `Vertex 4`. Structural duplicate-free enumeration proves old numerator/
  normalization `1360/990`, new numerator/normalization `76/347`, and an
  actual cardinality decrease. It is one valid example, not a universal
  original old-law inequality.
* `TorusLimit/WiredPivotalOptimalResidual.lean` minimizes over the actual finite
  family of old/new-key-independent candidate packings. It proves candidate-
  weight residual subtraction and the adaptive inverse recurrence, including
  `2*selectedProbability <= previousProbability`. Candidate existence,
  coverage, scale-uniform fractions and arm decay remain separate inputs.
* `Analysis/ReversibleSourceVanishing.lean` proves definiteness of inverse
  symmetric energy and source-only zero tests at the reversible minimizer. The
  estimate `lambda*dualSkewEnergy <= ||Ay||^2` yields the exact cubic-mass
  response windows in the stated normalization. It gives no positive lower
  bound for actual physical `D.phi i` and no logarithmic response asymptotic.

## Remaining obligations

The continuous natural-path residue difference still needs a zero/vanishing
argument. The next-arrival occupation must be converted to a deterministic-time
physical normalized bracket with its age/unfinished correction retained.
Discrete-to-continuous four-jump summability, tightness, corrector removal and
FCLT remain open. Fixed-field cell statistics do not handle the changing
cutoff or actual paper `sbar_r`. The physical reversible-source positivity and
small-mass logarithmic response still require proof. DKKLM geometry/sign laws,
radial tails and DCHLRR variance bounds remain external mathematical inputs to
construct formally. The general original old-law order and scale-controlled
pivotal residual fractions are also open. Both faithful targets `qip` and
`thm:main` remain unproved.

## Evidence

[BUILD_625.log](BUILD_625.log) builds all **625** local modules.
[verification/run-625.log](verification/run-625.log) verifies **423** registered
audits and scans **625** local Lean source files. Only propext,
Classical.choice and Quot.sound occur in audited declarations. All 239 new
full `@`-signature/axiom audits were checked independently in the root run.
Integrity records:
[verification/wave61-sources-and-audits.sha256](verification/wave61-sources-and-audits.sha256)
and [verification/run-625-checkpoint.sha256](verification/run-625-checkpoint.sha256).
The immutable public-source references, licences and proof-pattern limits are
recorded in [QIP_PUBLIC_SOURCES.md](QIP_PUBLIC_SOURCES.md).
