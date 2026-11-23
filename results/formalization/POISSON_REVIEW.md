# Poisson trajectory: source review and exact remaining target

## Local scope at the start of `smwsrq11v`

The existing development already proves several distinct statements, which must
not be exchanged for one another:

* `Probability/PoissonClock.lean` computes the fixed-time rate-two Poisson
  weights, its mean and second moment, and a pathwise clock-mixture upper bound.
  It does not build a probability trajectory.
* `Probability/CadlagClock.lean` supplies a pathwise `JumpClock` with count
  `Nat.find` of the first arrival time strictly greater than `t`.  Thus an
  arrival at `t` is included at time `t`.  It proves cadlag subordination and
  exact occupied holding-time integrals without any probability law.
* `Probability/TiledCorrectorSkeletonMartingale.lean` proves a martingale for
  the real bounded corrected outgoing skeleton under its Ionescu--Tulcea law.
  It is not a continuous-time martingale.
* `Probability/TiledCorrectorContinuousDynkin.lean` supplies a pathwise
  continuous Dynkin decomposition for an arbitrary nonexploding clock.
* `Probability/FullPlaneFiniteJoint.lean` establishes the original
  `D.pi`-environment tensor `skeletonKernel start` law.  This is not
  already a product with an independent clock.
* `Probability/FullPlaneContinuousMoments.lean` treats the earlier
  `timeDisplacementLaw` and Poisson mixtures.  It does not meet the remaining
  independent-clock/restart requirement by itself.

The simultaneous target is an actual rate-two exponential-arrival realization,
a proved independent-increments theorem, and a correct independent-product
subordination to this skeleton.  If only bounded components are established,
these restrictions must remain in their statements and the handoff.

## Public Lean background actually inspected

The checkout is `.scratch/public/atlas-lean`, repository
`https://github.com/facebookresearch/atlas-lean`, with

```text
HEAD = 640a566a380c30f7eaa05a9349e635d32ca710bf
```

This is the merged commit of public pull request #872, not a floating branch.
The root `LICENSE` contains the Apache License 2.0 and is recorded here as the
upstream license.  The upstream `lean-toolchain` is
`leanprover/lean4:v4.35.0`; its `lake-manifest.json` pins Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`.  Neither the newer compiler nor
its packages has been imported or installed.  Only the mechanism has been
reviewed for new project-owned proofs on the project's fixed Lean 4.33.1.

### `MathlibExt/Probability/Process/PoissonProcess.lean`

* 951 lines; SHA-256
  `938199ae2ea2041868260072930da0d032b725e68be9505e9b1612bfbd816ff9`.
* `IsPoissonProcess` demands a.e. zero initial value, a.e. monotone paths,
  `HasIndepIncrements`, and `HasLaw` for every natural subtraction increment
  with the corresponding `poissonMeasure`.
* `arrivalTime` is a finite sum of interarrival variables and `count` is an
  `ncard` of arrivals by `t`.  Its zero-on-infinite-arrival-set junk convention
  must be explicitly excluded rather than silently imported.
* `hasLaw_arrivalTime` recursively convolves exponential/Gamma measures using
  an independence-of-finite-sums theorem.
* `gap_probability`, `hasLaw_count`, `ae_count_zero`,
  `ae_arrivalTime_tendsto` and `ae_count_monotone` contain the actual
  survival-density/gap partition, fixed-time Poisson-marginal and
  nonexplosion mechanisms.  The proof of nonexplosion uses a bounded
  truncation and the strong law of large numbers.
* Superposition and thinning have explicit independence hypotheses; they do
  not create an independent arrival process from marginals.

### `WantedExt/Probability/Process/PoissonProcessWanted.lean`

SHA-256 `47962e4e8377abc511c4aaedecf76e834fd9553d48daaacacb26f5d8732b9453`.
This file explicitly marks `isPoissonProcess_count` as a `theorem_wanted`.
It explains that independent increments and stationary increment laws remain
missing and require memorylessness/renewal or a joint interarrival density.
That declaration is **not a proof**, cannot be imported into this project, and
cannot be replaced by an assumption in an accepted construction.

## Verification boundary

This is source inspection, not a claim that this upstream project was rebuilt
under Lean 4.33.1.  New `smwsrq11v` submissions must be freshly compiled with
the project compiler, separately imported for `#print axioms`, checked with a
complete root artifact forest, and independently judged.  Until then this
background record changes no theorem total and does not imply `thm:main` or
`qip`.
