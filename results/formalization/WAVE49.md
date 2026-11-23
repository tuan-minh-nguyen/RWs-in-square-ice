# Wave 49: realized arrival counts, an independent clock product and exact fixed-time Poisson law

All directions were independently reviewed and freshly reproduced before
acceptance.  At this checkpoint **`smwsrq11v` remains active** for the other
five targets.  Its eventual board solve is not a solution to `thm:main` or
`qip`.

## Integrated results

* `Probability/ExactArrivalCount.lean` constructs a genuine pathwise
  `JumpClock` from strictly positive, nonexploding interarrivals.  It proves
  that the arrival `ncard` equals the root `Nat.find` count after identifying
  the arrival set with a finite initial segment.  This applies at every real
  time on the good fibre, including arrival endpoints and negative times; the
  infinite-set `ncard` convention never enters.  Exact càdlàg and holding-time
  transports follow.
* `Probability/IndependentClockSkeleton.lean` realizes rate-two exponential
  gaps by the actual `Measure.infinitePi` of `expMeasure 2`.  It proves the
  independent product law with the original quenched `skeletonLaw omega start`,
  and separately the product with the annealed `D.pi` tensor
  `skeletonKernel start`.  Environment, skeleton and clock marginals and their
  independence identities preserve both tensor order and the
  quenched/annealed distinction.  It also defines a total càdlàg subordinated
  state path, with a disclosed regular-clock fallback away from the explicit
  good fibre.  No almost-sure goodness or process measurability is asserted.
* `Probability/RateTwoFixedTime.lean` proves Erlang arrival laws, exact gap
  probabilities and the generic fixed-time Poisson count law under
  independent exponential marginal hypotheses.  The canonical infinite
  product supplies these arguments concretely.  Done with an AE-full-mass
  partition over gap events, the `ncard` law is disentangled from the
  infinite-arrival case.  Poisson singleton masses are exactly
  `rateTwoPoissonWeight (t : ℝ)`, in both real and ENNReal conventions.

## What is deliberately not proved

There is no stationary/independent increment theorem, full restarted future,
optional sampling, continuous-time martingale or `qip` here.  Fixed-time
Poisson laws, independent clock/skeleton coordinates and pathwise JumpClock
statements remain different assertions.

## Verification

The final completed checkpoint is **543 local modules / 341 audits** in
[BUILD_543.log](BUILD_543.log) and
[verification/run-543.log](verification/run-543.log).  All source scans pass
and all principal declarations have the required standard axiom allowance.
Integrity records are
[verification/wave49-sources-and-audits.sha256](verification/wave49-sources-and-audits.sha256)
and [verification/run-543-checkpoint.sha256](verification/run-543-checkpoint.sha256).
The three source files are byte-identical to their accepted member versions;
member directories and all other work artifacts are retained.
