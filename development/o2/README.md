# Pending O2 formalisation (single-branch development)

These development sources are not part of the certified SquareIce import tree.
All active O2 development is on main, separately from the concurrent O1 and O3
sources. Pinned dependencies and the existing shared audit suite are unchanged.

Run `lake env python3 development/o2/verify.py` after verifying the pinned
Mathlib artifacts. By default the verifier rebuilds the complete dependency
closure. CI uses the optional `--canonical-cache .lake/o2-canonical-cache`:
only unchanged canonical dependencies with matching transitive source,
toolchain/configuration and artifact hashes can be reused. Every pending O2
module is freshly compiled with warnings fatal. Independent errors are
collected, failed dependencies block their consumers, and any failure prevents
a successful verification result. The complete declaration-level axiom audit
and manuscript audit are mandatory. Use `--plan` or `--mathlib-imports` to
inspect the dependency closure.

## Batch status

Completed run 46573842837 elaborated seventeen O2 development modules:
O2AveragingDifference, O2AveragingWeights, O2CoherentBandMoments,
O2CorrectorExponentCompatibility, O2DyadicSummation, O2FiniteSpectralDensity,
O2ForwardProjection, O2HodgeProjection, O2LowFrequency,
O2LowFrequencyAssembly, O2ManuscriptMultiplier, O2PhysicalFaceLp,
O2ProjectionFatou, O2RegularizedCutoff, O2SpectralExistence,
O2StationaryComparison, and O2StrongProjection.

The reported direct failures have been addressed in subsequent commits.
In particular, the grouped higher-moment module had only the final
phase-translation integral rewrite remaining in that run; its replacement
uses the audited integral_comp' proof pattern. The corrected code is not
yet verified.

The new O2LogarithmicSplit and O2ActualBandLowFrequency modules retain
the manuscript's dyadic index j+1, realize the same field at exponent 8,
instantiate the actual square weights at floor(2^j/(1+j)^a), and submit
the uniform physical-source bounds and logarithmic splitting estimate.
The nonperiodic spectral-resolvent proof is now independent of the
cutoff-specific covariance proof through O2FrequencyLattice.

The verifier now independently checks every elaborated O2 declaration
with the identical allowed-axiom test from the full gate, and runs the
manuscript multiplier client whenever its dependencies elaborate.
A partial audit never turns an incomplete build into success. The full
gate, coverage equality, and literal multiplier client remain mandatory.
The revised verifier has not yet completed a CI run.

Outstanding: all remaining elaboration and axiom checks; actual
cutoff moment, symmetry, comparison and spectral trace consumers;
dyadic forcing bounds and their complete low-frequency series assembly;
conversion to the manuscript's angular normalization; and the stochastic
part of qlow8. The latter still requires the actual compensated-current
maximal moment estimate, not merely the normalized-time Jensen and
stopped eighth-moment absorption inequalities. Existing verified
completed-jump and fixed-time residual proofs may be reused but do not
by themselves prove the pathwise maximal eighth moment. Native component
moments use the repaired coherent E3 interface.

A new stochastic proof route for qlow8 is submitted in
O2DiscreteEighthMoment, O2DyadicPathMaximum and O2ActualCurrentMoments.
The first proves fourth-power growth of terminal eighth moments for
discrete martingales with uniformly bounded increment eighth moments,
using the genuine conditional expectation cancellation. The second
transfers eighth moments of increments to integer-time path maxima
by dyadic subdivision, without a logarithmic loss. The third uses the
already audited actual completed-arrival current martingale and submits
L8 integrability and the pointwise local innovation bound
(6+390625*gap^8)*(sum of absolute incident currents)^8.
The target annealed current estimate still requires stationary
integration of the local bound, control of the random terminal
arrival and the unfinished holding interval, transfer under the actual
adjoint reversal, the unit-time occupation bound and the identification
of the fair phase law. The deterministic-count quenched client retains
a uniform innovation-moment premise, not an assertion of the final
annealed bound. These three modules have not yet passed Lean elaboration.

The active run 46574587457 has passed the pinned import check and is
still compiling; the latest confirmed elaboration count remains 17.
The newest submitted source includes all these additions. No full
certification or closure of O2 is asserted.


## Additional submitted batch (not yet verified)

The actual two-direction low-frequency band bounds and complete infinite
source-series bound (including the case J < N) are submitted in
O2ActualBandLowFrequency. The bound uses the literal mass 2/T and retains
the logarithmic dependence on the starting dyadic index.

O2ActualSpectralExistence now has a client using the same finite covariance
spectral measure for the projection trace. It retains the normalized Haar
density and transfers any Haar-null singleton to a null singleton for that
measure. The explicit angular pushforward, zero-frequency identification
and final manuscript client still require verification/completion.

O2ActualCurrentMoments now submits the real stationary skeleton moment,
exact rate-two eighth gap weight, joint-law integrability and the annealed
innovation bound. It also submits actual quenched Taylor cancellation,
annealed fourth-power growth for every deterministic completed-arrival
block, and the dyadic maximal majorant. The pathwise real-time estimates
retain the unfinished interval on both the small-count and large-count
events. These are on the existing environment/offset law; they do not
identify the fair checkerboard phase or establish adjoint path reversal.
The precise remaining work is the random-count and gap-weight integration,
Poisson exponential-moment estimate, common fair-phase current and reversal,
clipping and the final physical qtnorm/qlow8 consumer. See
[CONTINUOUS_TIME_AND_ANGLE.md](CONTINUOUS_TIME_AND_ANGLE.md).

These additions use the existing O2 gate registrations. They have not yet
been elaborated or audited; the active older run does not certify the new
commits. Do not integrate them into the canonical import tree until the
full pinned verification and literal clients pass.


## Continuous-time and angular batch (submitted, not certified)

The latest O2ActualCurrentMoments additions implement the fair phase as
the sum modulo two of the two uniform residues on a 2-by-2 cell. The
pushforward and translation equivariance retain the original
phase-augmented observable; no new current distribution is assumed.

The forward maximal estimate for bounded measurable currents is now
submitted on the actual environment/offset/clock/choice law. Its proof
uses the stationary eighth moment of the sum of absolute incident
currents. For T >= 1, choose a dyadic count 2^n between 8T and 16T.
The completed-arrival dyadic bound and the deterministic holding sum
control the small-count event. For the large-count event, the exact
Poisson weight at T equals exp(2T) times 2^(-k) times the weight at 2T;
the resulting degree-nine weighted polynomial has uniformly bounded
expectation. Tonelli and the actual independent clock law factor the
clock weights from the stationary spatial moments. These three bounds
are combined into a single measurable forward maximal majorant, with
eighth moment bounded by C T^4 times the stationary current moment.
The bounded-current cap is used for integrability only.

The eighth-power terminal adjoint transport on each positive-count
stratum and the deterministic reversed-difference inequality have
also been submitted. These do not yet prove the reversed path maximal
estimate. The latter requires the finite-prefix maximum including
both endpoints of each holding interval, its measurable reversal,
the zero-count contribution, and its adjoint-law integration.
Clipping for arbitrary L8 currents and the literal phase-corrector
occupation and qtnorm/qlow8 clients remain open.

O2SpectralTraceLimit now submits the exact zero-frequency identity
and integrated transverse-symbol bounds. O2ActualSpectralExistence
submits the representative map from the unit torus to (0,1]^2,
its angular rescaling to (0,2pi]^2 with normalized Lebesgue factor
(2pi)^(-2), and absence of atoms for the actual spectral density.
The literal angular Fourier/trace client still needs to be checked
and connected to the manuscript formulation.

All these additions are pending Lean elaboration and the full
declaration-level and manuscript audits. The older CI run cannot
certify these new revisions. No status in the canonical obligations
register is upgraded on the basis of submitted source alone.

After independent verification succeeds, integrate the checked modules into
the canonical paths and register the full audit. Do not mark O2 closed before
all the actual manuscript consumers and their dependencies are checked.
