# Finite-torus increment stationarity (m6)

## Result

`CylinderStationarity.lean` proves **unconditionally**

```lean
prove_CylinderPositiveIncrementStationarity (n : ℕ) [NeZero n]
    (start : Vertex n) : CylinderPositiveIncrementStationarity n start
```

for the actual `TorusWalk.finiteJointLaw` and its integer-lift displacement.
Consequently, `actual_cylinderCompatibility`,
`actual_annealedSecondMoment_step`, and
`actual_annealedSecondMoment_block` discharge the old finite-torus stationarity
hypothesis. In particular, for `0 ≤ s ≤ t`,

```lean
N t ≤ 2 * N s + 2 * N (t - s)
```

and the previously stated block estimate holds without an increment premise.

## Proof structure

1. `IncrementStationarity.lean` defines the delayed characteristic of
   `D(a+b) - D(a)`, retaining the final environment observable.  An explicit
   Ionescu–Tulcea `compProd` recursion gives the kernel formula
   `T0^a (Tp^b f)`.  Here `T0` is the zero-tilt skeleton kernel and `Tp` is the
   genuine phase-charged kernel.  Uniform torus expectation is invariant under
   every power of `T0`, by real/imaginary reduction to `baseKernel_sum`.
   `sum_mass_delayedTiltObservable` therefore identifies the annealed delayed
   characteristic with the initial length-`b` characteristic.
2. `DelayedMoments.lean` differentiates this identity twice at zero tilt.  The
   delayed path is an actual unit-step path, so its squared displacement is at
   most `b^2`; this justifies all dominated differentiations.  Finite torus
   sums justify the annealed derivatives.  The result is
   `annealedDelayedSkeletonSecondMoment_stationarity`.
3. `CylinderStationarity.lean` proves the exact clock identity
   `countThrough N k.succ = countThrough N k.castSucc + N k.succ`, expands the
   actual product law, applies skeleton stationarity clock-by-clock, projects
   the independent suffix clock to its Poisson law, and identifies the result
   with `annealedSecondMoment` at exactly `d k.succ`.

No natural full-plane embedding of the torus environment is used.  The moving
state is the actual finite torus environment `x +ᵥ ω`; all displacement
subtractions stay in `ℤ × ℤ`, so no periodic-coordinate identification is
silently made.

## Scope

There is **no remaining assumption** for the finite-volume increment theorem.
The parameters are a positive finite torus size and an arbitrary fixed torus
base point.  This is not a statement about quenched increment stationarity, a
stationary full-plane process, uniqueness of a torus weak cluster point, or the
paper's small-mass/time asymptotics.  The final small-mass Laplace bounds and
all statistical-mechanics inputs remain outside this submission.  Thus this
closes the stationarity input to the existing finite-torus Tauberian module,
not the whole proof of `thm:main`.

## Verification

Run:

```bash
./verify.sh
```

from this directory.  The script uses a private `.build/` overlay, leaving the
coordinator-owned tree untouched.  It compiles the four new integrated
analytic dependencies and the three sources here, then runs `Audit.lean`.
The recorded `Audit.out` reports only `propext`, `Classical.choice`, and
`Quot.sound` for all central declarations and all three downstream consequences.
No `sorry`, `admit`, custom axiom, `native_decide`, or unsafe declaration appears
in the new sources.
