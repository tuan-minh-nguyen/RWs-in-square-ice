# Wave 50: fixed-time renewal, trajectory fidelity and completed-arrival compensation

The remaining seven bounded directions of `smwsrq11v` are accepted, freshly
reproduced and integrated.  Together with Wave 49 this adds ten bounded
modulus to the Poisson/square-ice layer.  Nothing here proves the full
independent-increment Poisson-process construction, a continuous-time
martingale or qip, and nothing here discharges `thm:main`.

## Integrated mathematical components

* `Probability/ExponentialRestart.lean` proves fixed-time one-interval
  memorylessness for independent exponential gaps.  On the nonnull event
  `S_k ≤ s < S_(k+1)`, for deterministic `s > 0`, the overshoot
  `S_(k+1)-s` again has `expMeasure r` and is independent of the complete
  earlier gap prefix.  Arbitrary Borel residual events use an exact
  product-section factorization, not just a mean/marginal calculation.
  Every `s,k` straddling event has its Erlang probability and positive mass.
  The whole restarted future and all increment cylinders remain absent.
* `Probability/ErlangArrivalLaws.lean` proves finite product laws of gap
  vectors, exact integer-shape gamma arrival laws, crossing probabilities
  and a finite Erlang survival series.  It does not construct a Poisson count
  process or independent increments.
* `Probability/ExponentialMean.lean` proves all nonnegative integer moments of
  a positive-rate exponential distribution by its density, including
  `E[Exp(2)] = 1/2`, and the required integrability.
* `Probability/SubordinatedFixedTimeMartingale.lean` builds the independent
  fixed-time rate-two Poisson count/skeleton product.  It proves exact count
  fibre disintegration, first-moment integrability and zero conditional mean
  for the genuine corrected **discrete** skeleton **only conditional on the
  exact terminal count**.  Count truncation and its L1 approximation hold.
  This is not a two-time martingale identity or optional sampling.
* `Probability/TiledCorrectorIndependentExpDynkin.lean` proves completed-jump
  raw Innovation centering using actual product-integral factorization.  At
  completed arrivals, zero quenched expectation of the actual continuous
  corrected process follows under an explicit AE holding-realization premise.
  At deterministic real time the random-count sum and unfinished holding
  defect retain their separate integrability premises.  The premise is not
  silently promoted into a finished whole-clock theorem.
* `Probability/RealizedTrajectoryFidelity.lean` preserves the original
  clock-then-skeleton point law: a measurable fixed-time count with the
  rate-two Poisson law pushes forward a product against `skeletonLaw` to the
  root `timeDisplacementLaw`.  Quenched second-moment and annealed
  second-moment identities are proved, including N_t² integrability and the
  two Fubini steps.  Annealing means environment under `D.pi` first and
  skeleton conditionally on that environment, not a new augmented model.
* `Probability/CanonicalRealizedTrajectoryFidelity.lean` specializes these
  comparisons to the actual geometric arrival `ncard` of the canonical
  infinite product of rate-two exponentials, at every nonnegative real time.

## Exact remaining gaps

One-interval memorylessness does not yet extend the independent exponential
prefix+overshoot family to the full post-time future, nor does the exact
fixed-time `ncard` theorem prove independence of the count's increments.
Those, along with an appropriately measurable natural filtration and
subordination lifting, are necessary before asking for a general
continuous-time martingale, the quantified FCLT/Skorokhod result and `qip`.
The current `qip` also needs the underlying cell/corrector, bracket and
radius-input estimates that remain open elsewhere in the programme.

## Verification and provenance

The complete final build and audit are **550 local modules / 348 audits**:
[BUILD_550.log](BUILD_550.log) and
[verification/run-550.log](verification/run-550.log).  All local source scans
pass and all audited declarations use only `propext`, `Classical.choice` and
`Quot.sound`.  A coordinator-generated base-fidelity audit initially retained
canonical-module #checks; that was corrected and freshly compiled before the
full rerun.  Its failure log is retained separately and is not a theorem
checkpoint.  Integrity records are
[verification/wave50-sources-and-audits.sha256](verification/wave50-sources-and-audits.sha256)
and [verification/run-550-checkpoint.sha256](verification/run-550-checkpoint.sha256).
The seven source modules remain byte-identical to their accepted member
exports.  Source review is coordinated here, not outsourced to a board
`solved` marker.
