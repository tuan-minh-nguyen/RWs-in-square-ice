# Nonzero-tilt path/Green–Kubo bridge

`SquareIce/Probability/NonzeroTiltTimeHessian.lean` is a rescued, independently
reviewed development originally produced in
`.ultramath/smwqb66lo/m1/NonzeroTiltTimeHessian.lean`. The direction ended
without a formal swarm submission, so the artifact was reviewed and compiled
directly before integration rather than being counted as a prior accepted
swarm result.

## Proved bridge and argument

The module propagates bounded observables by the genuinely phase-weighted
outgoing skeleton, identifies that scalar evolution with the existing
`FiniteGreenKubo.multiTilt` operator, and proves the Poisson-semigroup/Laplace
identities without a global L² contraction assumption. Bounded-observable
power bounds suffice for the single-orbit semigroup and resolvent equations.

It then differentiates the true charged path response. Explicit Poisson
clock/count dominations justify both derivatives under environment integrals
and both derivatives under the positive-mass Laplace integral. At the origin
these derivatives give precisely the actual annealed second-moment Laplace
transform.

Finally, `eventually_isUnit_multiTilt_update` supplies invertibility only on a
neighborhood of zero tilt, enough to identify the local operator
characteristic using the already established resolvent formula. No nonzero-
global-coercivity or global invertibility assertion is used. Translation
invariance of the actual skeleton/time-displacement laws proves the second
moment is independent of the lattice starting point.

The principal declarations are:

- `fullPlaneLaplaceGreenKuboIdentity_proved`: exactly the existing named
  `FullPlaneLaplaceGreenKuboIdentity D start`.
- `fullPlane_scaledLaplace_eq_massiveResponse_trace_actual`: the same Laplace
  trace written with the actual local massive response, now without taking
  the bridge as an additional premise.

## Remaining gap

This closes the path/Green–Kubo bridge only. It does **not** prove
`SmallMassMassiveResponseLogBounds`, the discrete cell-response estimate,
Gibbs/DKKLM identification, DCHLRR height bounds or an unconditional
`MainMomentStatement`/`thm:main`. The assembled theorem still needs the
small-mass response input and the appropriate square-ice stationary law.

## Verification

The exact source was independently compiled before integration. The dedicated
audit checks eight central declarations, including the charged semigroup,
Laplace/operator identification, path-start independence, Hessian formula,
Green–Kubo identity and scaled actual response. All eight reports use only
`propext`, `Classical.choice`, and `Quot.sound`; no placeholder or custom axiom
occurs. The complete-project result is recorded in `BUILD_155.log` and
`verification/run.log` after integration.
