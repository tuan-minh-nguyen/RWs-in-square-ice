# Remaining formalisation obligations

## Current status

We work with the cited estimates as explicit hypotheses. We record their
application to the rectangular torus limit in the
[verification table](../../README.md#verification-status).
We prove [Corollary 1.2 and the full moment statement](../../SquareIce/Analysis/PlanarLocalLimit.lean)
from the same cited inputs as Section 6. Theorem 1.1 remains open.
We verify the drift, bracket and jump estimates of Steps 1 and 2, their
quenched versions, and the uniform approximation in Step 4. We prove
[Steps 4 and 5](../../SquareIce/Analysis/PlanarCorrectorRemoval.lean) conditional on
the compensated path limit in Step 3. We still have to verify the
martingale hypotheses of Whitt's Theorem 2.1(ii) for these paths.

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
finite exploration estimates, and the DKKLM crossing, arm and signed
circuit estimates as inputs. We derive the conditional sign law and
local mixing for that same limit. We apply the [signed circuit bound](../../SquareIce/Analysis/PlanarUnpinnedCircuit.lean)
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
Starting from the dyadic Brownian limit for these paths, we prove
[the limit for the original walk](../../SquareIce/Analysis/PlanarCorrectorRemoval.lean).
We [extend convergence to arbitrary times](../../SquareIce/Analysis/PlanarDyadicTransfer.lean)
and [integrate out the phase and the offsets](../../SquareIce/Analysis/PlanarQipTransfer.lean).
We then deduce the annealed limit by integration over the arrow law.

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

## Remaining work

1. Prove the martingale and product martingale identities for the same
   real-time filtration. Check square integrability and predictability.
2. Apply [Whitt, Theorem 2.1(ii)](../../paper/main.tex#L4282) to the two
   compensated components, with the actual integrated covariations.
3. For an independent formalisation of external results we retain the
   [source list](https://github.com/tuan-minh-nguyen/RWs-in-square-ice/blob/6dc3fb7b9fc05fbd96b2ef4ade5b1557a2c6d2bf/results/formalization/REMAINING_OBLIGATIONS.md#L1961) and the
   [technical notes on the cited inputs](https://github.com/tuan-minh-nguyen/RWs-in-square-ice/blob/6dc3fb7b9fc05fbd96b2ef4ade5b1557a2c6d2bf/results/formalization/REMAINING_OBLIGATIONS.md#L92).
   The [earlier proof routes](https://github.com/tuan-minh-nguyen/RWs-in-square-ice/blob/6dc3fb7b9fc05fbd96b2ef4ade5b1557a2c6d2bf/results/formalization/REMAINING_OBLIGATIONS.md#L818)
   include results on the finite cells, the component laws and alternative
   approaches to the main theorems. We keep the old work lists with
   that revision.

## Verification

1. Rewrite bare imports to canonical `SquareIce.*` names. Remove any root
  umbrella import from a source/client before adding that client to the root
  umbrella: otherwise root self-import obscures the dependency graph. Keep
  such imports only in private aggregate replay files.
2. Avoid overwriting a module or duplicating named instances. Use private
  helpers where practical. Add one independent audit in `tests/square_ice/`,
  register it once in `scripts/verify_square_ice_additions.py`, and retain
  original `SOLUTION.md`, reproduction source and manifest hashes.
3. Run the complete build and registry:

   ```bash
   export TMPDIR="$PWD/.scratch/tmp"
   python3 scripts/build_square_ice.py --incremental
   python3 scripts/verify_square_ice_additions.py --jobs 2
   ```

   Read actual exit codes and diagnostics; empty output alone is not success.
   Keep failed logs and identify fixes. An intermediate passing count must not
   be reported after a later integration failed.
4. Use only Lean 4.33.1 and pinned Mathlib
   `0df444a360eaa60ab8c11dca51a86af692955474`. Do not upgrade or use foreign
   OLEans. Every cached build is labelled cache-assisted, never from-empty.
5. For ported public source, record repository, immutable 40-character commit,
  exact source path, license and source/toolchain compatibility. Read the proof body and
  retain its hypotheses. For mathematical sources, inspect the original
  statement in the manuscript rather than introducing its label as an axiom.
