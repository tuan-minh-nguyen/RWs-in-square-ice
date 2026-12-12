# Section 6 and the main results

## Current status

We prove [Theorem 1.1 and Corollary 1.2](../../SquareIce/Analysis/PlanarLocalLimit.lean)
on the unrestricted rectangular torus limit, under the [external assumptions](DEPENDENCIES.md).
We prove Corollary 1.2 independently of the martingale functional central
limit theorem. We record all [main proof checks](../../tests/square_ice/PlanarMainAudit.lean)
separately from the checks for Section 6.

### Section 6

We prove the [long radius comparison](../../SquareIce/Analysis/PlanarLongRadiusComparison.lean).
For every unit datum we prove the [joint estimates of Lemmas 6.4 and 6.5](../../SquareIce/Analysis/PlanarTrialEstimates.lean).
In the iteration for Proposition 6.6 we
[identify the squared coefficient](../../SquareIce/Analysis/PlanarScaleComparison.lean)
up to an error of order $u^{7/4}$, where $u$ is the cell coefficient at
the chosen cutoff. The constants and the lower threshold for the side
are uniform over each compact interval of sufficiently large rates.

For [Proposition 6.9](../../SquareIce/Analysis/PlanarRateLimit.lean)
we take the unrestricted rectangular torus limit, uniqueness of the
colouring law of maximal entropy, the Ray–Spinka colouring limit and
finite exploration estimates, and the DKKLM crossing and conditional arm
bounds as inputs. We derive the conditional sign law and local mixing
for that same limit. Taking the first threshold in DKKLM (342), we prove
the [signed circuit bound](../../SquareIce/Analysis/PlanarUnpinnedCircuit.lean)
on the unpinned spin law. Reanchoring preserves the event that the two
circuits have opposite signs. We prove the [matrix and scalar estimates
at rate one](../../SquareIce/Analysis/PlanarRateComparison.lean) at the
least dyadic cutoff in the manuscript.

In [Lemma 6.10](../../SquareIce/Analysis/GridComplexCellBound.lean)
we prove the bound on compact subsets of the right half-plane uniformly
over all rectangles, real streams and real data.

In [Lemma 6.11](../../SquareIce/Analysis/PlanarCellMaximum.lean)
we prove the maximum estimate for both potentials with constant $2^{12}$.
For the planar cutoff, we verify the bound on adjacent faces almost surely,
simultaneously for every admissible datum on the given square.

In [Proposition 6.12](../../SquareIce/Analysis/PlanarLocalLimit.lean)
we work on the same rectangular limit and at the same least dyadic
cutoff as in Proposition 6.9. We prove the [six estimates](../../SquareIce/Analysis/PlanarLocalEstimates.lean)
uniformly for $|p|\le 2$. In the [fourth moment estimate](../../SquareIce/Analysis/PlanarLocalMoments.lean)
we prove the stronger bound $Cr^2\bar{\mathbf s}_r^4$ and apply
$\bar{\mathbf s}_r\ge 1$. We prove the [two divergence identities](../../SquareIce/Analysis/PlanarLocalExtension.lean)
on the cell and at every lattice vertex. At fixed phase and offset we
determine both base densities at the origin from the arrows in
$Q_{7R_r}$.

We check the [normalization](../../SquareIce/Analysis/PlanarNormalization.lean)
for every $T\ge 2$, including the convention at small times. We prove the
height asymptotic and uniform regular variation on compact subsets of
$(0,\infty)$. In the [joint statement](../../SquareIce/Analysis/PlanarOccupationAndDrift.lean)
we fix the exponent and the least dyadic cutoff of Proposition 6.9
before choosing the parameters in Proposition 6.13 and Lemma 6.14.

For [Proposition 6.13](../../SquareIce/Analysis/PlanarOccupationEstimate.lean)
we average a truncated local function over a full period of the offset
and then over separated translates. We write the difference as a
[divergence](../../SquareIce/Analysis/PlanarOccupationTransport.lean).
Using the fixed-time second moment and monotonicity of the two occupation
integrals between consecutive observation times, we prove the uniform
probability bound. We check [measurability](../../SquareIce/Analysis/PlanarOccupationMeasurable.lean)
and [summability of the six events](../../SquareIce/Analysis/PlanarOccupationSimultaneous.lean).
The same phase is used at all scales. We check [stationarity](../../SquareIce/Analysis/PlanarCommonStationary.lean)
under the joint law of the walk, the arrows, the phase and all offsets.

For [Lemma 6.14](../../SquareIce/Analysis/PlanarDriftEstimate.lean)
we take the omitted forcing before regularization. We subtract the
height at the lower left corner of each cell in the current term.
Using [directional averages](../../SquareIce/Analysis/PlanarDriftAverages.lean)
over $\lceil\sqrt T\rceil$ steps, we prove the
[maximal eighth-moment estimate](../../SquareIce/Analysis/PlanarDriftEighth.lean).
We also verify the [incident-edge, residual and bracket identities](../../SquareIce/Analysis/PlanarCommonBracket.lean)
and the fourth-moment estimates on the common probability space.

We audit [6.1–6.3](../../tests/square_ice/Section613Audit.lean),
[6.4–6.8](../../tests/square_ice/Section648Audit.lean),
[6.9–6.10](../../tests/square_ice/Section6910Audit.lean),
[6.11–6.12](../../tests/square_ice/Section61112Audit.lean) and
[6.13–6.14](../../tests/square_ice/Section61314Audit.lean).

## Main results

### Theorem 1.1

We prove the [second-moment bound for a divergence](../../SquareIce/Analysis/PlanarDivergenceMoment.lean)
on the sequence of grids of Proposition 6.13. For unit directions we
bound the second moment of the [integrated divergence of the two currents](../../SquareIce/Analysis/PlanarDivergenceEstimate.lean)
at time $u$ by $Cu\bar{\mathbf s}_n^{1-\delta}$. We prove
[summability for the omitted scalar forcing](../../SquareIce/Analysis/PlanarOmittedSummability.lean)
uniformly over a bounded rescaled time interval.

We estimate [the bracket densities](../../SquareIce/Analysis/PlanarBracketSummability.lean)
at a finite set of observation times and between consecutive observations.
Using polarization and integration over the initial data, we prove
[quenched summability](../../SquareIce/Analysis/PlanarBracketQuenched.lean)
for the three directions and the off-diagonal entry. We identify
[the jumps](../../SquareIce/Analysis/PlanarJumpFourth.lean) on the original
clock and prove the [fourth-moment series and maximal jump limit](../../SquareIce/Analysis/PlanarJumpSummability.lean).
We check these results in [PlanarMainAudit](../../tests/square_ice/PlanarMainAudit.lean).

We prove the [maximal exponential inequality](../../SquareIce/Analysis/PlanarCurrentCrossing.lean)
for the integrated divergence on a grid and [transfer it to the common law](../../SquareIce/Analysis/PlanarCurrentCommon.lean).
We integrate the exponential over each holding time, stop at the first
crossing, and account for crossings between successive jumps. We
[truncate the sum of the two currents](../../SquareIce/Analysis/PlanarDriftMaximal.lean)
at the level $a_T\bar{\mathbf s}^{-\delta}$. Using the fourth moment of
the residual and the second moment of the other current, we control the
[discarded part](../../SquareIce/Analysis/PlanarCurrentSummability.lean).
We prove the [maximal drift series](../../SquareIce/Analysis/PlanarDriftSummability.lean)
and its [quenched vector version](../../SquareIce/Analysis/PlanarDriftQuenched.lean)
simultaneously for every positive horizon and tolerance.

We prove the [almost sure spatial bound](../../SquareIce/Analysis/PlanarCorrectorSummability.lean)
and [compare the paths up to the first exit](../../SquareIce/Analysis/PlanarCorrectorComparison.lean).
Using the [bound on the compensated maximum](../../SquareIce/Analysis/PlanarCompensatedMaximum.lean),
we prove [uniform approximation in quenched probability](../../SquareIce/Analysis/PlanarUniformApproximation.lean)
on every compact time interval. This argument is independent of the
martingale limit theorem.

We verify [strong measurability](../../SquareIce/Analysis/PlanarCompensatedPath.lean)
of the compensated paths, including the random integrated drift.
For each fixed augmented environment, we take the [history of the clock
and choices](../../SquareIce/Analysis/PlanarRealTimeFiltration.lean) up to each
time. We prove the [martingale and square martingale identities](../../SquareIce/Analysis/PlanarMartingale.lean).
Using polarization, we verify [the compensated products](../../SquareIce/Analysis/PlanarScaledMartingale.lean).
We check [predictability](../../SquareIce/Analysis/PlanarPredictable.lean),
[convergence of the continuous covariations](../../SquareIce/Analysis/PlanarCovariation.lean)
and [convergence of the expected maximal squared jump](../../SquareIce/Analysis/PlanarMartingalePath.lean).
Applying [Whitt, Theorem 2.1(ii)](https://doi.org/10.1214/07-PS122),
we obtain [the dyadic Brownian limit](../../SquareIce/Analysis/PlanarInvariancePrinciple.lean).

Using the uniform approximation, we prove
[the limit for the original walk](../../SquareIce/Analysis/PlanarCorrectorRemoval.lean).
We [extend convergence to arbitrary times](../../SquareIce/Analysis/PlanarDyadicTransfer.lean)
and [integrate out the phase and the offsets](../../SquareIce/Analysis/PlanarQipTransfer.lean).
We then deduce the annealed limit by integration over the arrow law.

We prove both limits on [the half-line](../../SquareIce/Analysis/PlanarInfiniteLimit.lean).
For every path outside a closed set we [separate its restrictions](../../SquareIce/Analysis/PlanarHalfLine.lean)
from the restrictions of the closed set for all sufficiently large integer
horizons. Using the [closed-set inequality](../../SquareIce/Analysis/PlanarProjectiveLimit.lean)
on these intervals, we obtain convergence on $D([0,\infty),\mathbb R^2)$.
The proof allows jumps at integer endpoints.

### Corollary 1.2

For [Corollary 1.2](../../paper/main.tex#L329), we prove the
[second-moment identity](../../SquareIce/Analysis/PlanarCovarianceIsometry.lean)
for the compensated walk. We control the [mean square of the difference](../../SquareIce/Analysis/PlanarCovarianceComparison.lean)
between its projection and the displacement. We keep the cell fixed while the
terminal time varies over $[2^n,2^{n+1}]$. Using the two axes and the unit
diagonal, we prove [entrywise convergence](../../SquareIce/Analysis/PlanarCovariance.lean)
to the identity. The proof is independent of the functional limit theorem.

We prove `rectangular_annealed_second_moments` in
[PlanarLocalLimit](../../SquareIce/Analysis/PlanarLocalLimit.lean).
Taking the trace, we obtain $a_T^{-2}\mathbf E|X_T|^2\to 2$.
Using the bounds on the spatial scale and the
[time and Laplace estimates](../../SquareIce/Probability/QipMainMomentAssembly.lean),
we verify `MainMomentStatement` for the walk started at the origin.

## Remaining external results

For unconditional statements we still need to prove the [external assumptions](DEPENDENCIES.md).
We retain the [technical notes on the cited inputs](https://github.com/tuan-minh-nguyen/RWs-in-square-ice/blob/6dc3fb7b9fc05fbd96b2ef4ade5b1557a2c6d2bf/results/formalization/REMAINING_OBLIGATIONS.md#L92)
with the revision they describe.

## Verification

We describe the pinned dependencies and the complete checks in the
[build instructions](../../README.md#reproducing-the-checks).
