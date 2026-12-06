# Remaining external QIP inputs and their proof status

> The current full-QIP work order is [QIP_STRATEGY.md](QIP_STRATEGY.md).
> The 1,076/744 checkpoint below is a historical snapshot, not the current
> build count. Current and pending bounded O1 integrations are tracked in
> [O1_EXECUTION.md](O1_EXECUTION.md); older wave clauses are retained without
> being promoted into completed external inputs.

This list covers external mathematical results actually invoked in the square
ice argument, not bibliographic citations used only for background. The
status refers to **the cited result or the needed substantial fragment**, not
to whether vaguely related notation exists elsewhere in the project.

**Full proved** means that the complete corresponding native Lean assertion is
proved with its explicit hypotheses and only the standard logical axioms; it
does not claim formalisation of an entire external paper. **Partial proved**
means that some checked useful specialization, reduction or actual-model
fragment exists. It does not license omission of the missing clauses or the
stronger external theorem. **Not proved at all** means that no consequential
portion of the cited result has been established locally; surrounding APIs do
not change that status.

The current verified native-O1 scope has 1,076 modules and 744 registered
audits. Status below still refers to the exact external clause and its intended
application, not to whether a useful conditional transport or bounded fragment
has been integrated. The complete current gate is `BUILD_1076.log` plus
`verification/run-1076.log`.

## DKKLM — full-plane law, geometry, signs and arms

| cited input | local status | what is actually established, and what is not |
|---|---|---|
| Theorem 2.2 and discussion after (6): full-plane square-ice Gibbs law, including symmetries | **Partial proved** | `exists_balanced_cluster`/`exists_torus_cluster` give actual finite-torus weak-cluster measures; translation and reversal pass to them. `BalancedPlaneE1` transports a supplied balanced diagonal limit and its isometry/reversal hypotheses into one stationary model with one-/two-arrow covariance laws and a height lift. Neither the cited diagonal convergence nor the intended Gibbs/DLR identification is thereby proved. |
| Definitions 14.4–14.5 and Theorem 17.1(i): bounded complementary components almost surely | **Partial proved** | Literal `FiniteComponentAt`, zero-on-infinite potentials, and the simultaneous marked countable intersection `AllFiniteAt` exist. There is a proved implication `radius-tail ⇒ a.e. finiteness` and moment gates from that tail. The actual component-finiteness/tail statement at the cited model is not discharged by these definitions and implications. |
| Theorem 17.1(ii), Lemma 14.7 and Lemma 18.7(iii): conditional independent symmetric signs and identification of the pinned arrow marginal | **Partial proved** | Exact real sign marginals and finite wired/profile fibres with free-component fair-sign calculations exist; there is also a generic projective fair-sign law. None is yet the actual full-plane DKKLM conditional sign law, including the pinning and selected-field conditioning. |
| Definition 20.1 and Lemma 20.4(iv): nested external boundaries and alternating selected signs | **Partial proved** | `NestedTent`/`CircuitGeometry` and finite component/reconstruction geometry are available. The required full-plane nesting/selected-sign alternation statement has not been proved. |
| Lemma 19.1 and Theorem 19.7: rectangle-crossing and quadratic alternating-arm tails, and the derived per-seed radius tail | **Partial proved** | Pivotal/wired-arm and radius/moment machinery and finite specializations exist, and `ActualCylinderRadiusMoments` proves consequences conditional on the tail. `ActualCrossingArmIncrementTail` converts the explicit crossing law and `ActualRadiusCircuitInterface` into genuine fourth estimates, protective-failure bounds and shell second-moment summability whenever $\beta>10$. Those do not prove the published crossing/arm exponent, its polynomial tail at the intended model, or discharge the geometric interfaces. |
| Corollary 16.6 and Theorem 17.1(vi): selected-spin circuits with uniformly positive probability | **Partial proved** | Finite wired/rooted/circuit constructions and residual/arm estimates exist. `ActualPositiveCircuitRadius` and `ActualProtectiveCircuitOrientation` prove literal positive/two-orientation cylinder measurability, inner-circuit radius control and their $1-p$ failure/radius consequences under the explicit `ActualUniformPositiveCircuitInput`. The positive finite-circuit probability on the intended full-plane law, phase-conditional protective exponent and local reconstruction remain missing; reversal does not interchange circuit signs. |

No irrelevant global DKKLM GFF theorem outside the required square-ice
specialization is asserted as an extra external dependency.

## DCHLRR — logarithmic height variance

| cited input | local status | what is actually established, and what is not |
|---|---|---|
| Theorem 1.1: two-sided logarithmic variance bounds for the square-ice height function, transferred through the torus limit | **Partial proved** | `log_height_variance_of_cluster` / `log_height_variance_of_finiteArrowCylinder_tendsto` prove cluster-limit bounds conditional on the corresponding finite-volume uniform two-sided logarithmic estimates and cylinder convergence. The required torus-uniform DCHLRR bounds are not proved. |

## Ray–Spinka — proper-colouring law and separated-region mixing

| cited input | local status | what is actually established, and what is not |
|---|---|---|
| Section 3.1: full-plane deterministic height/proper-3-colouring correspondence | **Full proved** | `HeightColoring.lean` establishes `existsUnique_height_of_properColoring`, its zero-base version, `height_isProperColoring`, and the native environment bridge. This uses no external probabilistic input. The general simply connected finite-domain assertion and finite uniform-law pushforward are separate and are not certified by this full-plane theorem alone. |
| Proposition 2.2 / Theorem 3.1: identify the infinite-volume proper-3-colouring law | **Partial proved** | The full-plane deterministic correspondence does not identify the relevant random full-plane colouring law as the Ray–Spinka measure; that identification is still missing. |
| Section 4.2, equations (4.7)–(4.8): separated-region coupling, with its enrichment/exploration argument | **Partial proved** | `Probability/RaySpinkaAdaptiveExteriorIndependence.lean` proves the initial finite adaptive reveal/resample product law and exact cross-expectation factorization, including literal square-lattice models and compatibility-based predecessors. Nested-loop compatibility instantiation, exponential decrement (4.7), two-step estimate (4.8), common-interior successful coupling and the actual infinite-volume power-law remain unproved. |

The deterministic lattice colouring dictionary is therefore **not** to be
retained as an external hypothesis; only the probabilistic law and mixing are
not yet discharged. `TorusLimit/FlatStarRemoteIndependence.lean` separately
proves exact sign/remote-height-cylinder factorization on its two-flat-star
sector. That is an expected-law local sector result, not the cited exploration
or separated-region coupling, and does not change the coupling status above.

## Other analytic inputs actually used in the square ice argument

| cited input | local status | what is actually established, and what is not |
|---|---|---|
| Amri–Kerfaf Theorem 2.8: discrete Mikhlin multiplier theorem | **Not proved at all** | The repository has square-ice-specific symbol/derivative and some exact multiplier estimates, but not the general discrete singular Mikhlin theorem in the correct generality. |
| Calderón–Coifman–Weiss transference, for the required augmented measure-preserving action | **Partial proved** | `InfiniteVolume/PhaseNormClosureTransference.lean` proves exact summable-kernel raw-norm transfer and norm-closure extension using differences of summable kernels and completeness. Non-summable raw norm approximants exist, but every `S+T_K` for summable `K` has exact distance $\pi$ from the summable raw image, so the old wrapper cannot target it. The scaled cutoff-one defect has a represented phase operator and converges in phase norm; no phase operator for the singular sheet or full `A_N`, no general CCW specialization and no universal raw/phase compatibility are proved. |
| Moser iteration on the finite cell graph, together with both adjoint cell equations | **Partial proved** | Cell-minimizer adjoint/duality and source-absorption identities exist. Waves 72/73 add the literal joined-conductance cutoff identity, a local degree-controlled cutoff bound and a concrete lower-exponent graph-energy/moment inequality. The full local iteration and corresponding uniform cutoff estimate have not been proved. |
| Ransford two-constants estimate (log-subharmonic maximum principle on a disk/slit) | **Partial proved** | `Analysis/JoukowskiTwoConstants.lean` proves a vector-valued Hadamard--Joukowski estimate on an ellipse/focal slit and vanishing slit-error limits. Wave 68 identifies the real positive-rate coarse/minimizer matrix and proves normalized expected Morera/Fubini continuation. Wave 69 applies these at one explicit radius-three coefficient-one geometry and proves the normalized-entry return, including a native real coarse-matrix slit version. Wave 72 proves native sampled-cell rectangle Fubini and differentiability from joint continuity and compact-local envelopes. The cell/statistical scale and literal outer/slit errors remain premises. This is not a general Ransford theorem, scale-uniform normalized `C_r(z)`, statistical real-slit estimate or original-unit physical rate-one response. |
The remaining cell statistics are paper-specific obligations rather than an
extra imported theorem. Cell/gauge formulas already proved internally are used
directly.

## Stationary/path/martingale results

| cited input | local status | what is actually established, and what is not |
|---|---|---|
| Wu: stationary forward/backward additive-functional decomposition, in the required jump-current form | **Partial proved** | There are genuine forward natural-filtration and stratified/current-occupation martingale statements. The full reversible forward/backward pair with two-time brackets and residual-current control is not yet proved. |
| Freedman: bounded-jump martingale tail inequality, with the truncation argument actually used | **Partial proved** | `Probability/BoundedFreedmanExponential.lean` proves the discrete fixed-terminal two-sided theorem with predictable bracket truncation. `Probability/BoundedFreedmanRunningMaximum.lean` upgrades it to every finite prefix `0,…,n`, with the same exponent and no `n+1` factor, via optional sampling and exponential Doob. It still does not supply physical bounded jumps/brackets or the continuous-time/two-direction truncated-current estimate. |
| Whitt Theorem 2.1(ii): martingale functional central limit theorem | **Partial proved** | `Probability/WhittCorrectedContinuousJump.lean` proves real-time jumps from fourth moments, and Wave 68 adds coordinatewise bounds plus an explicit square-integrable application with integrable predictable covariation and both maximal-jump contracts to whole bounded-horizon J1. It discharges the process-jump input and packages the exact conditional interface only. Normalized natural predictable brackets, their convergence, tightness and the full FCLT remain open. |

## Explicitly not left as an external hypothesis

* Conditional Khintchine on a finite independent fair-sign family: the exact
  even-moment finite-signed-band inequality is already proved in
  `Probability/Rademacher.lean` for every natural moment order. E3 is still
  needed to supply the literal square-ice conditional sign law, but Khintchine
  itself need not be repostulated.
* Deterministic height/proper-3-colouring correspondence: done, including
  existence/uniqueness at a fixed residue (`HeightColoring.lean`).
* Earlier cell/gauge/perturbation identities from ABK whose literal formulas
  are already proved in the cell modules. Missing cell statistics are not
  being hidden as an external result though.
* Tonelli, standard Jensen, weak Doob, resolvent contraction and ordinary
  measure-theoretic facts: either available in the pinned Lean libraries or
  already proved locally. They need not be assumed as new external results.
* `qip` itself, `MainMomentStatement`, scaled/unit physical response, normalized
  brackets, corrector removal and tightness. These are the principal targets or
  their paper-specific missing arguments, **not** external statements to
  import as assumptions just because a conditional reduction accepts them.

## Rule for the conditional target

The conditional campaign should assume only the sourced statements above while
they remain incomplete, recording every clause separately. Results already
proved natively must be used directly rather than repeated as premises. Each
new external declaration still needs its original source checked for exact
hypotheses, and `qip` itself must not be restated as one of them.

The accepted m7 four-torus nonempty-initial-boundary counterexample is not yet
integrated into this root; it narrows an internal insertion proof strategy and
does not add another external theorem to this list. Neither the conditional
assembly nor an unconditional principal QIP proof is currently claimed.

## Native Wave 69 boundaries

The new completed-arrival covariation is a genuine Doob predictable-part
construction, but the Whitt row still requires the continuous natural-time
bracket, normalized convergence and tightness. The sharp reciprocal-kernel
approximation proves dense strong `L²` convergence on finite-support inputs; it
does not produce the two-dimensional raw-norm approximants needed to change the
CCW/Mikhlin statuses. Nested deterministic height splices do not change the
Ray–Spinka probabilistic coupling status. Finite DLR fibre support and positive
`3 × 3` cylinders do not change the full-plane DKKLM/DLR status. Pointwise
changing-cell quartic bounds and finite-mass response propagation similarly
leave their integrated statistical and small-mass gates open.

## Native Wave 70 boundaries

The real-time grid covariation is not an uncountably indexed Whitt bracket, and
its sampled-predictability premise for a full candidate remains visible. The
finite-grid constant-corrector limit does not change the tightness status;
adaptive common-pattern coupling does not supply separated-region success or
mixing. The zero-winding six-torus band witness does not change full-plane DLR
status. The reciprocal-sheet result has no raw/phase norm-limit identification,
and reversible curvature does not change the physical small-mass gate. Joint
integrated cell energy remains a fixed-band/fixed-cell result rather than the
desired scale-moment series or DKKLM instantiation.

## Native Wave 71 boundaries

The full-response defect telescope does not establish a positive floor or
logarithmic growth, and the global reciprocal sheet has no raw/phase norm-limit
identification. Compact cell-law envelopes leave rectangle Fubini and native
slit smallness open. The weighted dyadic scale sum is explicitly not the paper's
unweighted normalized series. Remote signs and loop success retain their
unsigned positivity and certificate inputs; neither supplies full-plane DLR or
all-region mixing. Deterministic compensators and spatially invariant
correctors do not construct the actual random bracket or oscillating-corrector
Aldous estimate.

## Native Wave 72 boundaries

The new defect bound does not control it uniformly as mass decreases, and the
uniform global sheet approximation is restricted to common bounded row energy.
The explicit finite diamond does not change the Ray--Spinka random first-
marginal/mixing status, nor the conditional remote sign law the full-plane DLR
status. The joined-cell Caccioppoli theorem leaves full Moser iteration and
statistical moments open. The native sampled-cell rectangle Fubini result
eliminates that prior analytic hypothesis but not the native slit or scale
estimates. Bounded-corrector grid estimates retain common finite cardinality,
and the separable initial-measurable compensator theorem constructs neither
the actual arbitrary random continuous-time bracket nor its convergence.
Accordingly the corresponding external rows retain their incomplete status.

## Native Wave 73 boundaries

The exact first-bridge clock budget is not shown to vanish or remove cardinality
without actual future/path independence. Geometric adjacent-regret weights are
not paper normalization. The actual Fubini-free coefficient-one return still
has the pointwise focal-slit hypothesis. Defect bounds retain a finite
comparable-defect premise when used. Finite coordinate computations leave the
original full output and mixing open. The joined-graph cutoff step is not full
Moser iteration. The actual-grid convergence uses a finite envelope for a
fixed discrete sampling family, and constructs neither a continuous natural
bracket nor Whitt/J₁ tightness. The sharp-cutoff counterexample does not
establish positive raw/phase transference or change that external status. The
corresponding external and native rows therefore remain open.

## Native Wave 74 boundaries

The exact first-bridge clock-budget identity eliminates grid cardinality for
clock energy, but leaves walker/drift terms and mesh/path tightness open. The
joined-cell eight-mass bound is only an incidence bound, not full Moser
iteration. Coarse mass perturbation controls change between positive masses,
not proximity to identity at the focal slit. Sheet/raw compatibility and raw
approximation on bounded-row inputs do not imply operator-norm convergence or
general augmented-action CCW. Single-seed-to-simultaneous finiteness still
requires the actual odd-seed DKKLM radius-tail hypothesis. The interpolant has
predictability and path regularity, not continuous bracket normalization or
compensated-product convergence. Weak-cluster positivity and the original
adaptive-splice interior law remain unsolved, so E1/DKKLM/support, separated-
region coupling, cell statistics, Whitt assembly and both literal targets
remain open.

## Native Wave 75 boundaries

Wave 75 strengthens several local walker/Doob interfaces and proves the J1
mixture convergence for strongly measurable path families. It does not close
focal-slit errors, weak-cluster infinite support, actual normalized FCLT
bracket or physical logarithmic response. The original full output distribution
remains open, and the actual DKKLM family exponent is still the needed
statistical premise.

## Native Wave 76 boundaries

Finite canonical counts now have exact disjoint-Ioc joint product laws, and the
normalized real grid has both scalar and mixed square/product compensation.
The two-successor walker cross-moment is now proved on a positive fixed stratum
from the completed-history centring and set-integral conditioning. These are
not new global independent increments, a spatial restart, continuous natural
bracket or Aldous/J1 tightness result.

Coordinate eval measurability and finite-coordinate annealed expectation
mixtures avoid the old `hpath` premise, and degenerate zero-horizon/time J1 paths
are strongly measurable. Positive-U/T J1 strong measurability is still unproved;
it is not implied by ordinary coordinate/product measurability or the Brownian
construction. The original adaptive PMF computes only the four-pair good filter
and its fair centre. Finite-cell Lipschitz transport near mass one is not the
focal-slit error or physical coefficient response. Weighted finite-family radius
moments still use exactly the single stationary DKKLM tail premise. None of
these supplies the remaining cell statistics, physical logarithmic response,
full conditional signs/DLR, separated-region mixing, full output law or literal
main targets.

## Native Wave 77 boundaries

Finite-grid covariation has a new conditional/cumulative Cauchy--Schwarz
inequality, not a continuous-bracket replacement. A real corrected observation
now has an exact terminal-L²-to-full-horizon maximal-L² bound with constant four.
This is genuinely every shifted real time, but it is not a normalized terminal
moment, tightness modulus or maximal-jump FCLT input by itself. Annealed joint
start/terminal convergence follows from retained AE-quenched J1 via endpoint
continuity. It does not prove whole-path annealing or arbitrary interior FDD.

Finite uniform-entourage large-left-jump sets are proved on actual paths, but
sample-measurable jump times, left limits, J1 approximants and strong
measurability remain open. Genuinely infinite weighted component moments have
been added under the same single-seed tail plus nonnegative summable weights;
the tail and statistics are not discharged. The finite-cell successor recurrence
retains its source hypotheses and is not Moser or focal-slit response. Adaptive
centre/east laws are conditioned on the four-pair good event only. Realized
finite disjoint-Ioc laws extend to the quenched product, not to spatial restart.
Full output/mixing, physical response, tightness and literal targets remain open.

## Native Wave 78 boundaries

Measurable finite-grid paths and an exact corrected arrival/discontinuity
dictionary remove specific measurability subproblems but do not prove the
mesh-to-J1 limit or general positive-time `hpath`. The scalar in-measure/L2
right-continuity and deterministic-cutoff L2-sup controls are not a joint-
natural filtration modification, normalized bracket, pathwise-uniform or
tightness result. The finite-cell two-step recurrence and unit-mass coarse
derivative do not supply full Moser iteration, slit smallness, scale statistics
or the small-mass response law. Terminal clipped-product convergence is not
unbounded covariance convergence; the latter retains explicit product UI or
fourth-moment hypotheses. The full interior output law stays on its normalized
four-pair event and is not separated-region coupling or Ray–Spinka global
mixing. Consequently every external and native row above retains its
incomplete status; no new premise has been silently discharged or imported.

## Native Wave 79 boundaries

Vector-valued right-L2 continuity is not right-continuity of the joint natural
filtration. Arbitrary-positive-mass variational differentiation is not physical
small-mass asymptotics. Joined-cell Poincare and cutoff localization do not
complete Moser iteration. The exact terminal fourth moment does not control the
slowly growing paper scale uniformly and does not infer UI. The original
unconditioned PMF is only for the prescribed sampled-height diamond wrapper;
the regular fallback is not off-event success in nested actual exploration.
The one-knot J1 theorem leaves multi-knot and shrinking-jump obstacles untouched.
The concrete smoothed band does not change the general discrete Mikhlin/CCW
status. Actual-clock hpath and both literal principal targets remain open.

## Native Wave 80 boundaries

The general finite-knot J1 approximation theorem applies to arbitrary pseudoEMetric
value spaces but uses selected knots/values (possibly left limits), not a
measurable square-ice selection or the existing scaled grid. The literal finite-
arrival dictionary also omits global count/fibre selection and limiting collisions;
positive-time hpath remains missing. Corrected covariance mesh bounds do not prove
random predictable bracket convergence. Fourth-time corrected coordinates' finite
moments do not become terminal product UI. Cell moment steps and a concrete Young
operator do not prove full Moser or discrete Mikhlin. The exact finite donor joint
PMF dependence result is not nested/separated-region coupling or global mixing.
Both literal principal targets remain unproved.

## Native Wave 81 boundaries

The original `ScaledSquareIceArrivalMeasurability` gives strong J1 measurability
of the literal path, so the annealing route no longer adds a desired `hpath`
premise. This is not the quenched convergence, FCLT or predicted `qip` itself.
The new continuous-bracket jump result applies only after supplying the
continuous bracket; it does not construct or normalize it.

Hermitian forms supply random finite-grid positivity; stopped small-lag estimates
remove grid-cardinality loss; and cell derivative/moment fragments sharpen those
finite domains. They do not replace normalized predictable brackets, a general
stopped supremum, actual changing-cell Moser statistics or focal-slit response.
The finite original full-height marginal goes beyond interior laws but leaves
Ray--Spinka nested coupling and global mixing open. The all-input raw `L²`
convolution does not change the singular Mikhlin/CCW status. These conditional
closures do not discharge any cited external theorem clause.
Both principal targets and the proposed cited-input conditional QIP remain
unproved. Detailed obligations and their applicable domains are in
`REMAINING_OBLIGATIONS.md`.

## Wave 90 DCHLRR normalization boundary

The new module proves a conditional positive-logarithm bridge from the actual
zero-winding torus average to a supplied zero-winding weak cluster. The analytic
input on distances at least two is still externally supplied, not proved. Exact
unit/zero-distance computations and a new regularized-logarithm constant permit
the manuscript's `logL1Distance` normalization.

The literal unshifted upper logarithm at unit distance would give zero while
the exact average is one; this is preserved as a source-fidelity obligation,
not suppressed and not rejected as an unconditional disproof of the cited
asymptotic. DKKLM, balanced/Gibbs convergence and the remaining full-plane
identification are not supplied by this conversion.

## Wave 91 centred-input and marginal boundary

The new reversal calculation makes the actual torus first average zero and
identifies explicitly centred and raw second moments. It therefore sharpens the
native interface consuming the externally supplied positive-log DCHLRR input;
it does **not** prove E2, validate its bounded-distance convention, identify E1,
or replace balanced/AE/full-plane conditional sign obligations. A concrete
fixed-east fibre has centred second moment 8/9 rather than the global 4/3,
so the new equality must not be applied at arbitrary conditional fibres.

The exact adaptive two-stage retained-pair/third-coordinate marginals and
charged-fibre conditional tower are finite PMF facts. They do not supply the
nested two-region coupling, limiting power law or original-cell statistics of
E6. Likewise, the new positive-limit mass-partition result is not the native
small-mass logarithmic gate, which is not an external citation. No external
clause has been discharged merely by these additions.

## Wave 92 common-event and external-input boundary

The projected-residue criterion is a native conditional reduction, not a cited
external theorem or a proof of its premises. Common-event right-continuity,
null-set visibility in the relevant natural sigma-algebras, and occupation
regularity must still be established on one compatible actual square-ice
model. Diagonal singleton spikes show the uncountable-time AE intersection
cannot be invented from fixed-time representatives. None of DKKLM/Gibbs,
conditional signs, radius laws or Ray–Spinka mixing is thereby supplied.

The finite adaptive second-stage marginal law and exact dependence counterexample
also leave separated-region Ray–Spinka coupling undischarged. Conditional
fourth-moment or residue-envelope summability is not an external hypothesis that
this wave proves for square ice, and no small-mass response gate follows from
the new fixed-mass residual budget alone. No external clause has changed from
open to proved by these integrations.

## Wave 93 density, signs and clock boundaries

The exact balanced charged/complementary-winding moment split gives a
regularized-log lower comparison when a nonzero eventual balanced-event
density floor is supplied separately. It does not prove convergence of that
density at an actual balanced cluster or identify that cluster with the
DKKLM law. The new two-torus density $3/5$ and charged second moment $4/5$
are a finite normalization check, not a torus-limit proof. The complement is
still essential for any upper comparison.

The singleton actual-band formula computes a genuine height-edge observation
and a $7/12$ versus $5/12$ charged sign split on the existing finite orbit.
That orbit has nonzero unconditional signed mean $1/8$ and is not reversal
preserving. Consequently it supplies no DKKLM/Gibbs conditional-sign
independence or fair-sign symmetry, and cannot be substituted for the
intended full-plane law. Simultaneous finiteness/radius and conditional
geometric statistics retain their existing incomplete statuses.

Whole-past/future independence is proved only for the canonical rate-two
clock at a deterministic split. No corresponding spatial/skeleton law was
introduced. No cited external theorem clause changes to proved by the
Wave 93 integrations, and conditional QIP remains open.

## Wave 94 external-input boundary

Sequential weak-measure compactness supplies a shared balanced,
both-zero-winding and density subsequence, with charged and full complementary
integral limits and genuinely centred height-moment corollaries. It does not
show positivity of the limiting density or convergence of the full sequence,
so it cannot replace DKKLM/Gibbs identification or the required density floor.
A respective upper moment estimate still needs the complete complementary
winding term rather than only the charged sector.

The fixed-orbit singleton sign client and the new finite/orbit/coarse responses
remain model-specific evidence, not the intended full-plane law. A nonconstant
local arrow counterexample to strict-prefix reconstruction shows which
prefix information is genuinely missing; it is *not* a universal obstruction
to joint or AE variants. Clock/raw future disintegration, signed kernel
residue cancellation, unit-exit probabilities and sextic radius tails are
native mechanisms and do not justify any global DKKLM, DCHLRR, Whitt or
Ray–Spinka input as proved. No extra hypothesis or generic Gaussian/Wick model
is introduced by these modules. Literal `qip`, conditional QIP and the
moment-corollary remain unproved.

## Wave 95 external-input boundary

The conditional covariance-to-main-moment assembly consumes only the covariance
clause of `qip` plus explicit two-sided squared-scale logarithmic bounds. It
proves neither the external DCHLRR estimate, its normalization/physical-scale
identification, product uniform integrability nor `qip`. Actual positive-mass
cell moments retain their amplitude/radius/growth and small-mass restrictions;
finite-prefix exit calculations do not supply a growing-ball law or tightness.
The one-axis AE reconstruction obstruction says nothing about arbitrary joint
observations or null completion.

Finite striped complementary-winding positivity does not establish a
volume-uniform density floor or a limiting law. The late weighted reflection
and positive-count mixed conditional compensation do not supply adjoint Moser
iteration, a complete joint-natural martingale or the Whitt bracket inputs.
Accordingly no DKKLM, DCHLRR, Ray–Spinka, Mikhlin/CCW, Ransford, Moser, Wu,
Freedman or Whitt status changes to full proved. Both principal targets and the
proposed cited-input conditional QIP remain unproved.

## Wave 96 external-input boundary

`PaperTransverseScaleBridge` now identifies the literal `paperSpatialScale` at
`transverseEnergyAmplitude V = sqrt V` with the manuscript normalization and
obtains the two-sided squared-scale bounds from eventual logarithmic estimates
on $V$. Its DCHLRR application still consumes the explicit
`PositiveLogTorusDCHLRRInput` and the separate $|V-H|\le K_0$ (`qhcomp`)
comparison. Neither the torus-uniform DCHLRR input nor `qhcomp`, model
identification or a small-mass physical response is proved.

The positive-mass actual cutoff statistic is bounded-covariant, not the older
finite-range consumer; it does not close that consumer's radius/growth/scale or
small-$\nu$ requirements. Zero-arrival mixed Hermitian stratified identities
are now proved, but all-count pre-stopping projection, joint-natural
predictable covariation and its normalized limit remain open. Joint initial
visibility covers only the first prefix and its restricted quenched law, not
arbitrary-$k$ reconstruction or null completion.

Raw/phase compatibility is proved only on a controlled translation-fixed
four-step class, with a six-periodic norm counterexample at cutoff three. This
does not supply general singular approximation, augmented Mikhlin/CCW or
transference. The optional-seam reflected energy bound has nine bond fibres
and factor 18; it does not complete adjoint Moser iteration or changing-cell
statistics.

The terminal covariance reduction requires uniform bounds on actual terminal
product squared moments. The old raw Poisson-count majorant is proved to
diverge at logarithmic normalization, so it does not discharge physical UI,
tightness, corrector removal or the Whitt/FCLT inputs. Finally, the old striped
winding ratio itself tends to zero by comparison with $2^{m^2}$ native
both-zero-winding configurations. No limit or floor follows for the full
complement or its integrals, and no DKKLM/DCHLRR/Ray–Spinka status changes to
full proved. Literal `qip`, conditional QIP and `MainMomentStatement` remain
unproved.

## Wave 97 external-input boundary

The arbitrary finite actual flat-singleton sign laws extend the local DKKLM
fragments to all finite index families and finite height-local remote
conditioning, using genuine periodized component reversals. They are not the
full selected-spin law on arbitrary/nested components, full exterior
conditioning, DKKLM/Gibbs identification, radius law or sector positivity.

`CorrectedNaturalMixedPreStopping` establishes all-count conditional
cancellation and a fixed-time joint-natural projection martingale, but not the
reversible Wu pair, common/predictable covariation or Whitt/FCLT inputs. The
normalized conditional-occupation grid remains a late fixed-grid artifact with
reconstruction/null-visibility hypotheses. Uniform terminal trace bounds,
common normalized brackets and tightness remain unproved.

The finite-range/bounded-covariant bridge is scalar and exact only with a
source bound; a genuine vertical-fold client proves that a physical east-arrow
field is not finite-range. No changing-process qjump bridge or small-ν/Moser
statistic follows. The zero-mode-aware finite spectral sandwich replaces the
leading term by `4(M-Z)`, with explicit corrected-mass and gradient premises
for `qhcomp`; it does not construct the physical full-plane spectrum or prove
geometric `qhcomp` or small-mass response.

Finally, every absolutely summable two-index raw kernel is at distance at least
π from the genuine raw singular sheet in raw L² operator norm, whose norm is
exactly π. This closes that summable approximation route without proving any
non-summable, phase-side, augmented CCW or general discrete Mikhlin statement.
No DKKLM, DCHLRR, Ray–Spinka, Mikhlin/CCW, Ransford, Moser, Wu, Freedman or
Whitt status changes to full proved. Literal `qip`, conditional QIP and
`MainMomentStatement` remain unproved.

## Wave 98 external-input boundary

`QuenchedJ1TerminalL2Covariance` proves a direct second-moment/polarization
reduction to literal normalized identity covariance, including every residual
cross term and the exact normalized corrector/drift residual. It discharges no
corrected moment limit, residual-smallness rate, terminal trace or quenched/J1
limit. `AugmentedCutoffSpectral` proves finite Fourier projections and Parseval
on the actual periodic augmented action, with a genuine zero atom and corrected
spectral sandwich. This is not the cumulative nonperiodic cutoff spectrum,
original-height comparison or small-mass response.

The marked flat-singleton geometry has radius one and empty strict marked tail,
including exact finite/cluster sign laws and finite positivity. It does not
supply general-component/radius statistics or volume-uniform positivity. The
late stopped mixed covariation gives real-indexed completed-arrival and holding
martingales, not a common normalized natural covariation. The bounded-covariant
full-field budget and normalized dyadic summability are exact, but all source,
mass, scale and tail hypotheses remain explicit; they do not close small-ν
statistics or tightness.

A genuinely non-summable affine approximation sequence converges in raw
operator norm while staying outside the summable raw-convolution image. Every
`S+T_K` for summable `K` has exact distance $\pi$ from that image. The old
summable-Wiener closure therefore cannot target these operators, but a phase
representation of `S` or full `A_N` is still absent. No universal impossibility
for other phase-side or augmented CCW routes follows.

The next verified boundary after this historical Wave 98 discussion is
[WAVE99.md](WAVE99.md). Its cumulative nonperiodic field retains a cross-mode
covariance exactly, its non-singleton four-point component sector is conditional
and model-specific, its corrector-marked observation is explicitly enriched,
and its moment/covariation/small-mass estimates retain the stated physical
statistical assumptions. None of those fragments changes any external clause
to full proved. Literal `qip`, conditional QIP and `MainMomentStatement`
remain unproved.

The current native O1 follow-up (`BUILD_1076.log` and
`verification/run-1076.log`) supplies finite spectral additivity, grouped
class/source-energy and normalized second-moment identities, an actual
Parseval/height-generation layer, and bounded circuit/radius consequences.
These are supplied with the same explicit physical-component E3 and
radius/crossing premises, plus a named base-mass, gradient and periodic
resolution where needed. The full `qadd` energy bound, final `qhcomp`, actual
pinned full-plane sign law, and protective conditional-phase probability
theorem remain outside that accepted scope; all statuses above therefore stay
unchanged.
