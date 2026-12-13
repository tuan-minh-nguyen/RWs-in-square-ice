# The walk and the quenched invariance principle

We fix an arrow configuration and start the walk at the origin. Each of the
two outgoing edges has rate one. Under the quenched law we keep the arrows
fixed. Under the annealed law we also average over the arrows. For the
[limiting square-ice law](../TorusLimit/README.md) we prove convergence to
standard planar Brownian motion under both laws, with the same deterministic
normalisation. See [Theorem 1.1](../../paper/main.tex#L314) and the
[external assumptions](../../README.md#external-assumptions).

## The walk and the Green–Kubo relation

In [FullPlaneWalk.lean](FullPlaneWalk.lean) we construct the jump chain and
compute the transition probabilities of the environment viewed from the walk.
In [Walk/](Walk/) we study its moments and resolvent. For the finite torus see
[TorusWalk.lean](TorusWalk.lean) and the [finite environment](../Environment/README.md).

For [Theorem 2.2](../../paper/main.tex#L486) we identify the
[Laplace transform](Walk/LaplaceResolvent.lean) with the stationary resolvent.
Differentiating twice along each axis at zero tilt, we obtain the
[Green–Kubo formula](NonzeroTiltTimeHessian.lean#L1524) for the annealed
second moment. In [FullPlaneMassiveCorrector.lean](FullPlaneMassiveCorrector.lean)
we prove the [massive corrector equation](../../paper/main.tex#L548) at all
vertices simultaneously for almost every environment. Assuming invariance
under arrow reversal, we also prove that the corrector has mean zero at the origin.
We check both results in [tests/Manuscript.lean](../../tests/Manuscript.lean#L20).
See also the [stationary model and massive response](../InfiniteVolume/README.md).

## The clock and stopping

We construct the [rate-two exponential clock](Walk/IndependentClockSkeleton.lean)
independently of the jump chain. In [Poisson/](Poisson/) we prove
that the number of jumps by time $t$ has the [Poisson law](Poisson/RateTwoFixedTime.lean)
of mean $2t$ for $t\ge 0$. We compute its first two moments in
[PoissonClock.lean](PoissonClock.lean) and construct the càdlàg paths in
[Trajectories/](Trajectories/). We prove [strong measurability](Trajectories/ClockSubordinatedContinuousDrift.lean)
for paths with continuous drift, including paths with a jump at the right
endpoint. For the [rescaled walk](Trajectories/ArrivalMeasurability.lean)
we set the drift to zero.

At a fixed time we distinguish the completed holding intervals from the
interval containing that time. In [Stopping/](Stopping/) we identify the
[conditional law of the remaining time and the next jump](Stopping/RealTimeStrongMarkov.lean).
In [Martingale/](Martingale/) we prove [optional stopping at the first arrival
strictly after the observation time](Martingale/CompletedArrivalOptionalStopping.lean).
In [Occupation/](Occupation/) we include the elapsed part of the last interval
when integrating the [bracket density](Occupation/PhysicalOccupationBracket.lean).

## The local correctors and the martingale approximation

For [Proposition 3.4](../../paper/main.tex#L1109) we derive the [crossing and
arm bounds](Section3CrossingArmTails.lean) from the [DKKLM inputs](../DKKLM/README.md).
See also [Section3ComponentEstimates.lean](Section3ComponentEstimates.lean) and
the estimates for sums of counts in [Estimates/](Estimates/).

| Manuscript | Proofs |
| --- | --- |
| [Propositions 6.12–6.13](../../paper/main.tex#L3813) | In [Current/](Current/) we study the compensated currents. In [Reversal/](Reversal/) we reverse the path at a fixed time, including the last incomplete holding interval. |
| [The corrected walk](../../paper/main.tex#L4233) | In [Corrector/](Corrector/) we prove the [Dynkin decomposition](Corrector/ContinuousDynkin.lean). In [Bracket/](Bracket/) we compute the [predictable bracket density](Bracket/PredictableBracket.lean) from the squared corrected jumps. |
| [The jump estimate](../../paper/main.tex#L4271) | In [JumpMoments/](JumpMoments/) we estimate moments of the local minimising field. For the final estimates see [Analysis](../Analysis/README.md). |

## Convergence in the Skorokhod $J_1$ topology

In [QuenchedJ1Statement.lean](QuenchedJ1Statement.lean) we formulate path
convergence on each bounded interval and convergence of the annealed covariance.
For [Step 3](../../paper/main.tex#L4276) we [verify the hypotheses](../Analysis/InvariancePrinciple/InvariancePrinciple.lean#L35)
of the [planar martingale functional central limit theorem](Whitt/README.md).
Using the [first exit from a ball](Stopping/RawWalkFirstExit.lean), we
[remove the corrector](../Analysis/InvariancePrinciple/CorrectorRemoval.lean)
as in [Step 4](../../paper/main.tex#L4287). In [CorrectorRemoval.lean](J1/CorrectorRemoval.lean)
we compare the probabilities of a closed set and its closed neighbourhood
to transfer convergence in distribution. In [J1/](J1/) we average over the environment. We then prove [convergence on the half-line](../Analysis/InvariancePrinciple/InfiniteLimit.lean).
For Theorem 1.1 and Corollary 1.2 see [PlanarLocalLimit.lean](../Analysis/PlanarLocalLimit.lean)
and the [checks in tests/Main.lean](../../tests/Main.lean).

The [scalar path theorem](Whitt/Scalar/Path.lean), the [finite-grid stopping
estimates](FiniteGrid/) and [axis interchange for the walk](Walk/Transpose.lean)
are separate results. In [CompensatedProduct.lean](FiniteGrid/CompensatedProduct.lean)
we prove the product identity for two martingales on a finite grid and
specialise it to a single martingale for the square identity. We bound
[stopped increments](FiniteGrid/LenglartStoppedIncrement.lean) on one
interval and on a finite union of intervals.
For Theorem 1.1 we import the
[planar proof](Whitt/Planar/Path.lean) through
[MartingaleFCLT.lean](../Analysis/Martingale/MartingaleFCLT.lean).
