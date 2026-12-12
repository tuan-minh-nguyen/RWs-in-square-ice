# The stationary walk and the massive response

We start with a translation-invariant probability law on square-ice
environments on the plane. For its identification from finite tori,
see [TorusLimit](../TorusLimit/README.md).

## The environment viewed from the particle

In [Basic.lean](Basic.lean) we define the stationary model and the action of
translations on observables. In [LocalOperators.lean](LocalOperators.lean)
we define the generator. We compute its symmetric and skew parts in
[Dissipative.lean](Dissipative.lean).

In [DirichletEnergy.lean](DirichletEnergy.lean) we prove that the resolvent
exists at every positive mass and apply the [Green–Kubo formula](GreenKubo.lean).
We use the same inverse in [ActualMassiveResponse.lean](ActualMassiveResponse.lean)
and in the [Laplace transform of the walk](../Probability/FullPlaneLaplaceResolvent.lean).
For the interchange of the two axes along a path, see
[FullPlaneTranspose.lean](../Probability/FullPlaneTranspose.lean).

## The checkerboard phase and the stream

We adjoin a uniform phase in $\{0,1\}$ in [PhaseAugmented.lean](PhaseAugmented.lean).
Translation by $z=(z_1,z_2)$ adds $z_1+z_2$ modulo two to the phase.
In [PhaseConditioning.lean](PhaseConditioning.lean) we condition on this
phase. Each value has probability $1/2$.

| Manuscript | Where to read the proof |
| --- | --- |
| [Proposition 4.1](../../paper/main.tex#L1692) | In [PhaseFullMassiveResponse.lean](PhaseFullMassiveResponse.lean) we identify the lifted corrector and the factor of two in the response. |
| [Proposition 4.2](../../paper/main.tex#L1716) | We prove the [variational bounds](PhaseMassiveStreamResponse.lean) and [convergence as the radius tends to infinity](PlanarRadiusMassiveStreamLimit.lean) at fixed positive mass. |
| [Lemmas 4.3 and 4.4](../../paper/main.tex#L1752) | We prove the [stream estimates](PhaseStreamEstimates.lean) and transfer [multiplier bounds](GeneralPPhaseTransference.lean) to the stationary model. |

In [Moments](Moments/) we keep the fourth-moment estimates for the omitted
height increments and the comparison with phase zero. These estimates
can be imported separately from the conditioning argument.
