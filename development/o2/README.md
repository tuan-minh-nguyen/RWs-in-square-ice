# Pending O2 formalisation (single-branch development)

These development sources are not part of the certified SquareIce import tree.
All active O2 development is on main, separately from concurrent O1 and O3.
Pinned dependencies and the shared audit suite remain unchanged.

Run `lake env python3 development/o2/verify.py` after verifying the pinned
Mathlib artifacts. By default the verifier rebuilds the dependency closure.
CI can reuse unchanged canonical dependencies with matching transitive source,
toolchain/configuration and artifact hashes. Every O2 development module is
freshly compiled with warnings fatal. Independent errors are collected,
failed dependencies block their consumers, and any failure prevents a
successful verification result. The declaration-level axiom audit and the
literal manuscript audit are mandatory. Use `--plan` or `--mathlib-imports`
to inspect the dependency closure.

## Latest completed CI result

[Run 46574587457](https://github.com/tuan-minh-nguyen/RWs-in-square-ice/actions/runs/46574587457)
verified revision `601a070d3859f068db8f0d4cbf454990ef82d9b4`.
It failed overall, but 19 modules independently passed elaboration and the
declaration-level axiom audit:

- O2AveragingDifference, O2AveragingWeights, O2CoherentBandMoments,
  O2CorrectorExponentCompatibility, O2CutoffSpectralDensity
- O2DyadicSummation, O2FiniteSpectralDensity, O2ForwardProjection,
  O2FrequencyLattice, O2HodgeProjection
- O2LowFrequency, O2LowFrequencyAssembly, O2ManuscriptMultiplier,
  O2PhysicalFaceLp, O2ProjectionFatou
- O2RegularizedCutoff, O2SpectralExistence, O2StationaryComparison,
  O2StrongProjection

The partial axiom audit and literal manuscript multiplier client both passed.
The six direct failures were O2CellProjectionLp, O2RegularizedHigherMoments,
O2ExplicitAveraging, O2SpectralResolvent, O2MaximalMoment and
O2LogarithmicSplit. Their reported errors have been addressed in the
current development sources, including the two repairs already present
before this diagnostic review. These repairs have not yet been confirmed
by a new CI result. The remaining modules were blocked or not included in
that revision. Do not interpret the partial audit as certification of O2.

## Submitted mathematical batch (not yet verified)

The physical-face estimates, projection convergence, cutoff moments,
regularization, symmetry, comparison, spectral density, spectral trace,
and the infinite two-direction low-frequency sum are implemented in the
O2 development modules. The infinite sum retains the manuscript's
dyadic index, actual square weights and resolvent mass 2/T.

O2ActualSpectralExistence now submits the inverse angular coordinate
map, the actual character identification, the pushed-forward density
and exact angular transverse trace integral on the same spectral measure.
The normalization uses (2pi)^(-2) and the zero-frequency singleton has
zero mass. These additions require elaboration and manuscript comparison.

The stochastic route uses O2DiscreteEighthMoment, O2DyadicPathMaximum
and O2ActualCurrentMoments. It starts with the actual completed-arrival
martingale and proves fourth-power growth of its eighth moments by
conditional expectation cancellation and dyadic subdivision. The actual
stationary skeleton moment and independent rate-two clock law are used
to control the number of arrivals and the unfinished holding intervals.
The fair phase is the sum modulo two of the uniform 2-by-2 cell residues,
with its measure-preserving translation-equivariant identification.

For adjoint reversal, the submitted finite path maximum includes the
values immediately before and after every jump, as well as the final
unfinished interval. The finite arrival/departure reversal identities,
midpoint estimate, countwise transport, zero-count case, and integration
under the adjoint law retain the original path measure. The bounded
current cap is removed by pathwise eventual equality of clipped fields
on the finite visited set and Fatou's lemma. The submitted maximal
divergence occupation theorem combines the two compensated residuals
using the exact forward-backward identity, with a stationary eighth
moment bound of order T^4 for T >= 1.

These additions are not certified. In particular, the earlier CI result
does not cover the newest stochastic or angular code. No mathematical
or verification assumption has been weakened.

## Remaining work

- Obtain fresh pinned CI diagnostics and repair all remaining elaboration
  errors; pass the complete declaration-level audit and manuscript clients.
- Connect the divergence estimate and the ordinary time-occupation
  eighth moment to the actual real phase corrector, its two translated
  differences and the low-frequency resolvent equation.
- Prove the final scale/logarithm comparison and literal qlow8 client;
  check all other manuscript consumers against the current paper.
- Only after successful verification, integrate the audited modules
  into the canonical import tree and update the obligations register.

See [CONTINUOUS_TIME_AND_ANGLE.md](CONTINUOUS_TIME_AND_ANGLE.md) for the
continuous-time and angular proof plan. O2 remains open.
