# Conditional QIP campaign target

> The current full-QIP work order is [QIP_STRATEGY.md](QIP_STRATEGY.md).
> This file remains the historical record of the scoped conditional programme;
> its conditional goal is a milestone, not the current endpoint or a completion
> claim. Historical wave statuses below are retained as evidence, not rewritten
> as current results.

## Decision and trust boundary

The current goal is to formalise **the literal square-ice `qip` conditional on
external results cited by the paper**. Later work may discharge those external
inputs themselves. The unconditional version remains open and is not replaced
by this conditional programme.

This is a declaration of the campaign target, not a claim that the conditional
theorem has already been formalised.

The existing faithful definition in
`SquareIce/Probability/QuenchedJ1Statement.lean` remains unchanged: it requires
the genuine bounded-horizon `J₁` quenched limit to standard planar Brownian
motion, its annealed counterpart, and the normalized identity covariance with
the paper's `bar{s}_{sqrt T}` scale. No finite-dimensional convergence,
covariance-only version, or conditional proposition with a weakened conclusion
will be substituted for `qip` itself.

The intended final form of each principal theorem is

```lean
theorem principal_conditional_qip
    (D : StationaryModel) (sbar : ℝ → ℝ)
    (external : CitedExternalInputs D sbar) :
    qip D sbar
```

with the external input structure split into meaningful named contracts rather
than one opaque proposition. Every field has to correspond to a correctly
specialized result cited in the paper. The corresponding moment target will be
assembled separately as
`CitedExternalInputs ... → MainMomentStatement (fullPlaneAnnealedSecondMoment ...)`,
if established through the actual Green--Kubo/response/Tauberian bridge; it is
not yet an automatic corollary of the QIP.

The external structure is still to be defined. No such principal conditional
theorem exists yet, and this document does not assert its truth. Existing
parameterized conditional reductions do not complete this target. NguyenQ is
**not** a conditional external dependency: its mechanisms relevant to the QIP
are internal adaptation obligations. The supplied manuscript and the native
statements rooted at `attachments/autoformalise-the-lean-code-rnuv/main-2.tex`
are used to check those arguments, never to turn them into substitute
hypotheses when they remain unfinished. The conditional external-input list is
limited to the other exact sourced results transcribed below.

## External inputs to transcribe and consume

The paper's own statements and their cited provenance are authoritative inputs
to the transcription process. The corresponding *original sources* must also
be read before claiming transcription fidelity. Used snippets alone are not
sufficient to introduce an assumption. These are ordinary named theorem
hypotheses, not new Lean axioms and not external compiled artifacts.

| Input | Source requirement | Native interface it feeds |
|---|---|---|
| E1: full-plane Gibbs state | DKKLM Theorem 2.2 and discussion after (6), restricted to square ice: the actual balanced-torus weak limit, its arrow marginal, translation, lattice-isometry and reversal symmetries | `StationaryModel` identification and all the actual marked AE events; do not replace it with an arbitrary stationary measure |
| E2: logarithmic height variance | DCHLRR Theorem 1.1, applied uniformly on tori and transferred through E1 to local full-plane moments with the literal sign and normalization | `bar{s}_r`/height-energy moments and subsequent cutoff comparisons; the transfer argument is native work |
| E3: conditional component signs | DKKLM Definitions 14.4-14.5, Theorem 17.1(i)-(ii), Lemma 14.7, Lemma 18.7(iii): bounded components and conditional independent symmetric signs given the selected field, including pinning | literal `normalizedHeight` components, the conditional finite-sign products used by Khintchine, and countable intersections of AE events |
| E4: nested boundaries and selected signs | DKKLM Definition 20.1 and Lemma 20.4(iv), with Theorem 17.1 convergence: external boundaries, nesting and alternating selected signs | selected-circuit/nesting and exact reconstruction arguments, not a free arbitrary-sign model |
| E5: rectangle/arm/radius tails | DKKLM Lemma 19.1, Theorem 19.7 and Corollary 16.6/Theorem 17.1(vi): crossing, arm, radius and circuit probability estimates with correct exponents and normalization | `componentRadiusTop`/`saturatedOfDKKLMRadiusTail`, arm residuals and positive-circuit lower bounds; the paper's native radius conversion has to be preserved |
| E6: colouring/mixing dictionary | Ray--Spinka Section 3.1, Proposition 2.2, Theorem 3.1 and Section 4.2 (4.7)-(4.8): proper-colouring correspondences and separated-region coupling | height/colour identification and bounded/conditional local mixing used in cells; not a substitute for a cell-response estimate |
| E7: multiplier transference | Amri--Kerfaf Theorem 2.8 and Calderon--Coifman--Weiss transference for the literal augmented measure-preserving action | Mikhlin/transference wrappers for `mul1`/`mul2`, after native symbol/non-degeneracy/derivative checks; not an unsupported generic multiplier applied to a wrong action |
| E8: analytical/probabilistic inequalities | Conditional Khintchine, Moser iteration, Wu's stationary forward/backward decomposition, Freedman's tail inequality and Whitt's martingale FCLT (Theorem 2.1(ii)) | band moments, finite-cell iteration, occupation and bracket estimates, and the final martingale limit after its own premises have been verified |

The DKKLM global GFF theorem for the other parameter range is not to be dragged
in as an irrelevant blanket axiom. Nor may standard theorems be assumed in a
stronger version than cited. In particular Whitt's FCLT requires bracket and
jump conditions; Freedman needs bounded-jump/truncation control; Moser needs
literal finite-graph cell equations and all their geometric hypotheses. Each
such check remains native formalisation work.

### External-input packaging rule

A cited-input field may be a proposition directly matching a specialized
cited theorem or a small proposition whose proof is already formalised from
that theorem. It must not be an unproved core consequence desired from the
paper's argument. A convenient `FiniteRangeFaceField`, a supplied `D` renamed
as the Gibbs law, or a general stationary model with no actual conditional
component sign law is insufficient.

Externally sourced data must be simultaneous on one compatible full-plane
model, with their countable AE handling and signs explicit. The false
all-environment `ActualBandData` carrier remains excluded. Hypothesis bundles
must track the exact normalization of `sbar` as the paper's actual cutoff height
energy/variance, not an arbitrary free function.

## Paper-specific obligations that remain

External results alone do not solve the QIP. The following remain to be proved
from them in the Lean development:

1. exact checkerboard/saturated cutoff construction, its local height identity
   and its relation to the literal physical stream;
2. radius counts, local reconstruction and covariance insertion comparisons
   with correct original versus insertion-tilted normalizations;
3. square-ice symbol/cell identities, coarse-graining comparisons, Moser and
   fourth-moment/area estimates in the actual changing-cell family;
4. the full-plane physical source and one-/two-sided small-mass logarithmic
   response, including the conditions consumed by
   `mainMomentStatement_fullPlane_of_scaledSmallMassResponse_actual`;
5. normalized joint bracket convergence with the same-block mixed terms and
   terminal residue explicitly controlled;
6. maximal-path/J1 tightness and spatial corrector removal under the change of
   physical scale, followed by covariance identification and annealing;
7. the final theorem whose conclusion is exactly the existing `qip`.

The already proved conditional reductions are useful bridges here, not the
external hypotheses themselves. In particular
`SmallMassScaledMassiveResponseLogBounds`, `SmallMassMassiveResponseLogBounds`
and `MainMomentStatement` are paper-specific response obligations, **not**
external theorems we cite. Likewise desired qbrack/qerr/qjump sums,
corrector-supremum limits, same-block bracket identification and tightness must
not be renamed `ExternalInputs` merely to make the final theorem conditional.

The nonempty-boundary four-torus counterexample accepted in this wave restricts
a proposed insertion argument. It does not refute the published paper: any
conditional proof must preserve the paper's actual boundary/tilt assumptions and
must not add a universal original old-law order over arbitrary initial
boundaries.

## Working plan

The native-work waves supply bounded components for integration only after
their individual scoped reviews and reproducers have passed. The next
conditional-assembly directions are to consume precisely the external clauses
above instead of trying to re-prove all DKKLM/DCHLRR mathematics:

- actual stationary Gibbs/dyadic field and its local height identity;
- conditional-sign/count/radius moment laws and their measurable AE events;
- external couplings plus original cell/CBC comparison;
- square-ice symbol/operator/cell and fourth-moment estimates;
- the physical small-mass response chain;
- natural joint bracket and current/residue control;
- maximal/J1 tightness and removal of truncated correctors;
- final `CitedExternalInputs → qip` assembly and the corresponding main-moment
  bridge.

Every new external assumption must carry a source citation, exact theorem and
statement scope, its original-source verification, where it is consumed and
which native lemmas discharge the bridge. Acceptance of the final conditional
theorem requires that its conclusion refers to `qip` unchanged, its assumptions
are all tagged to those cited external inputs, every other premise has actually
been discharged by native proofs, and the axiom audit reports only `propext`,
`Classical.choice` and `Quot.sound` (no custom axioms or proof placeholders).
Compiled public statements can be used as named hypotheses; compiled
unconditional claims cannot be claimed without discharging the corresponding
original assumptions in Lean.

## Status now

This documents a **scoped campaign goal**, not completion. Current verified
native scope and exact remaining hypotheses are in [WAVE99.md](WAVE99.md) and
[REMAINING_OBLIGATIONS.md](REMAINING_OBLIGATIONS.md); older wave sections below
are historical. No weakening of `qip` or unconditional completion claim has
been made. The expected deliverable is a checked conditional assembly followed
by replacing sourced premises with native proofs.


## Narrowed dependency partition after the source availability update

Near-proved external inputs are now admissible as accurately transcribed named
hypotheses, with their original theorem applicability checked. They need not be
reproved merely for completion if that would be disproportionate. **This does
not turn them into completed native proofs.** The external-input structure
must retain the field that makes their conditional assumptions visible.

NguyenQ is excluded from this conditional dependency scheme. All its adapted
arguments are native formalisation obligations, even though the complete draft
is available for reference. It is not a global QIP result for square ice.

### Pending external candidates

Six external items remain pending proof formalisation, and can remain
externally sourced assumptions under the scoped goal if chosen:

1. Ray--Spinka separated-region coupling in Section 4.2, equations
   (4.7)--(4.8), with its exploration/independence and limiting conditions;
2. Amri--Kerfaf's discrete Mikhlin theorem with its actual scope;
3. Calderón--Coifman--Weiss transference for the exact augmented action;
4. Ransford's two constants/subharmonic maximum-principle input on the
   disk/slit used to return from the symmetric coefficient;
5. the exact bounded-jump Freedman tail theorem used by the truncated current
   estimate;
6. Whitt's martingale FCLT in the form in Theorem 2.1(ii).

The list records completion and applicability of the actual cited inputs, not
absence of every related native mechanism. The new reviewed Wave 66 fragments
prove the discrete fixed-terminal Freedman theorem and a Joukowski--Hadamard
elliptical two-constants estimate. They do not supply the continuous-time
current estimate or all square-ice holomorphic application premises. The new
regular-symbol `L²` multiplier and sector-restricted flat-star sign result are
also narrower than the general Mikhlin theorem and separated-region coupling.
Corrector removal via the literal `J₁` metric is proved conditionally, but
Whitt's bracket/jump/tightness theorem and its square-ice application remain
open.

Wave 67 adds finite-prefix running-max Freedman, norm-closure of augmented
transference, actual finite-cell holomorphic continuation, a normalized
terminal diagonal expectation interface, and the process-jump half of Whitt's
input. These narrow or eliminate concrete interfaces. They do not replace the
full CCW/Mikhlin approximation, normalized natural predictable bracket,
tightness, or complete martingale FCLT.

Wave 68 adds genuine finite-cylinder omitted-radius convergence, adaptive
exterior independence and real-cell identification. It also transfers fourth-
moment jump bounds to individual coordinates, produces a bounded Aldous
modulus, and states a fully explicit conditional Whitt application. It does
not advance the nested coupling to global power law, establish Gibbs open
support, prove DLR `IsOpenPosMeasure`, or deliver normalized natural brackets
and QIP. The finite Aldous modulus is not itself a tightness theorem or its
source stopping hypothesis.

Wave 69 constructs predictable covariations at completed arrivals and exact raw
nonterminal-lag identities on the actual continuous path, but not the continuous
natural normalized bracket or Aldous vanishing condition. It proves deterministic
nested loop splices, not probabilistic separated-region mixing; finite DLR and
`3 × 3` open support, not full-plane open support; pointwise changing-cell
quartic bounds, not integrated scale statistics; dense sharp-kernel `L²`
approximation, not the raw transference input; and finite-mass original response,
not the small-mass logarithmic gate. Its concrete normalized coefficient-one
return retains all outer/slit statistical hypotheses.

Wave 70 constructs covariation on actual continuous natural-time grids and
proves joint changing-cell integrated fourth moments. It does not yet obtain a
single all-real-time predictable bracket or scale-series statistics. The new
small-lag limit is restricted to constant correctors; probabilistic common-
pattern coupling leaves the first post-splice height marginal and success
probability open; zero-winding band support remains finite-volume; and the
curvature and reciprocal-sheet results retain their reversible and finite-
support/raw-limit boundaries.

Wave 71 connects reversible curvature to full nonreversible response with both
minimizer defects retained. It also constructs global reciprocal row operators
with restricted summable-energy strong convergence, actual compact cell-law
envelopes and weighted dyadic scale sums. None establishes defect-controlled
logarithmic response, raw/phase Cauchy convergence, unweighted paper moments,
slit/Fubini statistics or scale-smallness. The remote sign law, loop-success
bound and deterministic compensator restriction retain their cluster,
certificate and deterministic-candidate premises.

Wave 72 bounds the full-response minimizer defect, gives uniform bounded-energy
sheet approximation, constructs one explicit finite successful loop, and proves
a discrete joined-cell Caccioppoli identity. Sampled-cell rectangle Fubini now
removes its former premise, a remote common-fibre conditional quarter law is
proved, and random initial-history separable compensators restrict to real-time
grids. The bounded-corrector small-lag estimate retains a common grid-cardinality
bound. None closes the remaining physical logarithmic response, raw/phase
transference, native slit/scale statistics, first post-splice marginal,
full-plane DLR, arbitrary random bracket or mesh-uniform tightness gap.

Wave 73 adds exact hitting-fibre corrector budgets, weighted adjacent-scale
regret, Fubini-free actual sampled-cell coefficient-one return, defect/energy
caps, finite post-splice coordinate laws and a local graph cutoff step. The
actual normalized grid's finite conditional-variation envelope yields almost-
everywhere convergence for a real CLM observation, but no continuous bracket,
mesh/FCLT or physical covariance limit. The abandoned raw/phase direction was
not promoted: its completed witness proves sharp reciprocal cutoffs are not
operator-norm Cauchy, excluding one approximation strategy rather than
supplying positive raw convergence. None closes the remaining physical
logarithmic response, slit/scale statistics, original full post-splice law,
actual future independence, mesh-uniform tightness or final QIP.

Wave 74 evaluates the first-bridge clock budget exactly, conditional on the
actual corrected spatial past, eliminating grid cardinality. The graph degree
bound is now ≤8 times joined mass, and mass transport is explicit for actual
finite-cell coarse matrices. Sheet/raw has a two-sided isometry and genuine
strong raw-`L²` convergence on summable bounded-row inputs. A stationary single
odd-seed radius tail yields simultaneous AE finiteness for all odd seeds. A
bounded interpolation from grid conditional variation is strongly predictable,
cadlag and locally finite variation. Neither gives a spatial future
independence theorem, continuous bracket normalization, slit estimate or tight
path limit. Native focal-slit, original output law, positive weak-cluster
support and both main targets remain open.

Wave 75 establishes compensated-square as a genuine martingale, an exact
walker/corrector conditional second moment, the original splice's conditional-good
centre law, uncapped literal radius q-moments, finite flat-pair positivity, and
quenched-to-annealed bounded-horizon J1 after a strong-measurability premise.
These provide concrete inputs for the corrected-path chain without
constructing normalized bracket convergence or spatial independence alone. Weak-
cluster positivity was obtained only in finite volume; joint Poisson independent
increments and focal-slit smallness have no accepted proof in this wave.

Wave 76 adds exact finite disjoint natural-count product laws, scalar and mixed
finite-grid Doob compensation, and a two-successor conditional walker cross-moment.
The original adaptive good event has a genuine filtered PMF with fair `{2,-2}`
centre; this is not its off-event or full output law. Finite-cell transport near
mass one gives explicit matrix-entry errors, not focal-slit smallness or coefficient-
one response. Stationary per-seed radius moments extend to nonnegative weighted
finite families, under the same single DKKLM tail premise. All of these remain finite
or conditional mechanisms.

Scaled-path coordinates are now measurable, and finite-coordinate bounded-test
expectations have an exact annealed mixture without `hpath`. Degenerate `U=0` or
`T=0` J1 strong measurability is proved. Positive-U/T J1 strong measurability is
still a separate open obligation: the global `hpath` premise is not discharged,
nor are normalized continuous brackets, tightness or final FCLT/QIP supplied.

Wave 77 adds a true every-time maximal L² estimate, conditional and cumulative
grid Cauchy--Schwarz, annealed joint endpoints, infinite summable weighted radius
moments, a defect-retaining cell successor recurrence, and exact realized disjoint
family laws on the quenched product. The coupled adaptive centre/east output is a
coordinator-reviewed late fragment, not another independent marginal. Finite
large-left-jump sets are a native pathwise ingredient derived from the inspected
Remy mechanism; they do not prove measurable jump parameters or general `hpath`.

The TauCeti L² mechanism was re-elaborated for the literal shifted joint natural
filtration with terminal L² and actual right-continuity. It gives a maximal moment,
not normalized covariance, J1 tightness or FCLT. The original adaptive vector's
finite PMF is still only the four-pair good event. Positive-U/T J1 strong
measurability, physical response, global output/mixing and both main targets
remain outstanding.

## Wave 78 boundary update

Finite-grid step paths are genuinely strongly measurable for the project's J1
Borel structure, and actual corrected arrivals/discontinuities have an explicit
finite-window dictionary. The general path-valued statement still needs its
mesh-to-J1 approximation; the new conditional theorem leaves that premise
explicit. Corrected real observations have native right-continuity in measure
and L2 and deterministic-cutoff L2-sup convergence, without implying natural-
filtration right-continuity, pathwise-uniform convergence or tightness.

Annealed terminal product distributions and their hard-clipped expectations
now transport correctly, and the standard Brownian covariance is evaluated.
Unbounded square-ice covariance convergence requires the explicit product-UI
or product-square domination hypotheses stated in
`QuenchedJ1AnnealedEndpointMoments.lean`; no fourth-moment bound has been
supplied by the older maximal-L2 theorem. A genuine finite-cell unit-mass
derivative, the full four-pair interior vector PMF and a defect-retaining
two-step energy recurrence remain bounded mechanisms, not focal-slit,
global-mixing or physical-response completion. `qip`, conditional QIP and
`MainMomentStatement` remain unproved.

Prioritize small, genuinely checked mechanisms where they strengthen this
conditional target. The bounded increment Freedman mechanism and the
holomorphic/two-constants mechanism are natural small candidates. A large
generic theorem not yet needed in full generality should not be imported as
an opaque placeholder, nor restated under a new name implying completion.

In particular, the actual physical response, cell statistics, natural bracket,
correctors and tightness remain native work. They are not additional external
results merely because the project is now conditional on citations. Near-proved
local evidence may inform them but does not discharge their hypotheses.

## Wave 79 boundary update

Finite-dimensional corrected vectors now have genuine right-L2 continuity, but
no associated natural-filtration right-continuity or modified martingale is
asserted. Terminal product-square moments are controlled exactly by the clock,
but the resulting raw term grows like 16U⁴T²/sbar², so terminal UI cannot be
claimed. The coarse quadratic has a potential-minus-inverse-square-residual
derivative at every positive mass; no zero-mass or coefficient-one physical
response result follows.

The local original-diamond wrapper has a universal sampled common-zero loop and
uniform donor output PMF, not a nested Ray--Spinka coupling proof. The finite-
arrival hpath attempt was not submitted, leaving general positive-time path
measurability open despite the new one-knot estimate. A joined weighted Poincare
inequality and a concrete quadratic-decay Fourier band are checked mechanisms,
not uniform Moser iteration or general multiplier transference. `qip`,
conditional QIP and `MainMomentStatement` remain unproved.

## Wave 80 boundary update

General finite-knot càdlàg paths in J1 now exist for arbitrary finite horizons,
but their choice does not discharge the strongly measurable approximation premise
used for quenched-to-annealed mixing. The literal scaled square-ice path has an
exact multi-arrival representation only on supplied finite-arrival conditions;
global measurable count fibres, endpoint collision handling and infinite-jump
limits are still open.

Coarse bilinear and matrix derivatives add an exact polarized formula, not a
physical diffusivity calculation. Hermitian mesh variation remains expected
covariance information, not a random bracket. Terminal moment estimates remain
explicitly time/scale-dependent. The shifted-power Poincaré defect, band
convolution and original centre/east independence counterexample are finite
mechanisms only, not global Moser, CCW or Ray--Spinka coupling. Literal `qip`,
conditional QIP and `MainMomentStatement` remain unproved.

## Wave 81 boundary update

The actual scaled square-ice path now has unconditional strong `J₁`
measurability, including terminal arrivals, arbitrary start and arbitrary real
spatial scale. The old positive-time `hpath` input is therefore discharged,
but no quenched limit (`hquenched`) follows. This supports annealing while
leaving normalized brackets, tightness and product UI separate.

Random finite-grid Hermitian positivity supplies quadratic-form identities and
nonnegativity, without an all-real-time predictable bracket or mesh limit.
The continuous-bracket characterization discharges bracket jumps only after a
real continuous `B` is supplied. Joined-cell and stopped-moment improvements are
finite mechanisms: no mixed lower-power normalization, full Moser iteration,
general stopping-time supremum or growing-ball corrector maximum follows.

Fixed-cell reciprocal derivatives are not a small-mass physical response
window. The exact full finite-diamond output is not nested Ray--Spinka mixing;
the all-input raw `L²` singular convolution is not phase/CCW transfer. Literal
`qip`, conditional QIP and `MainMomentStatement` remain unproved. The precise
obligations and permitted external-input domains are itemized in
`REMAINING_OBLIGATIONS.md`.

## Wave 82 boundary update

The discrete Lenglart theorem retains ordered *bounded ℕ stopping times* and
the bracket-exceedance event; its process and normalized-grid forms are not
continuous-time Aldous or a bracket-normalization theorem. The stopped fourth
moment and square-UI results use a single terminal rate-two Poisson majorant
and the explicit bounded countable-valued natural-stopping subtype. This is
not general class DL, arbitrary real optional stopping or acceleration-uniform
UI/path tightness.

The literal raw first exit has threshold attainment, strict prior insideness,
unit overshoot and a measurable realized-count event. No a.s. hitting or
Brownian escape comparison is supplied. The original-diamond full stitched
height is now literally the second sampled height and the corresponding PMF
is unchanged, but the joint product law/global coupling still does not follow.
The finite six-vertex dictionary connects unit vertical half-filling to
horizontal zero winding exactly on even nonzero tori; balancedness remains a
separate transpose identity, not the complete Gibbs-limit input.

The one-dimensional reciprocal endpoint is now a literal all-input counting-
measure weak-(1,1) result. The smooth regular Fejér sequence has exact
coefficients and second derivative and tends to the native kernel in ℓ¹,
but does not apply to the sawtooth or TwoIndex/action closure. Consequently
the physical small-mass response and normalized bracket remain the two major
native gates, with changing-cell statistics and full tightness still open.
The exact root checkpoint is `BUILD_793.log` plus `verification/run-793.log`.

## Wave 83 boundary update

Bounded arbitrary corrected-natural stopping times now have dyadic ceilings
in the exact countable-valued family at common horizon T+1, decreasing to the
original time. The construction preserves only stopping and time values: a
stopped-path limit, arbitrary-stopping class-DL or tightness conclusion still
needs its separate proof. A finite deterministic family of path times has a
fourth-moment maximum bound with no cardinality factor, but uncountable time
supremum and normalized Aldous control are not inferred.

Actual-grid Hermitian covariation now has conjugate symmetry, AE real/nonnegative
diagonals and an off-diagonal normSq bound by twice the diagonal product, scale-
zero included by ordinary inverse-square conventions. This is not an identity
bracket/convergence theorem. Raw exits are exact at canonical arrivals under
supplied finite hitting but are not natural-filtration optional times.

The smooth first-axis embedding has exact l¹ mass and genuine raw/phase
operator-norm Fejér limit on a supplied stationary model. It applies neither
to a nonsummable/discontinuous principal symbol nor to full TwoIndex products.
Weak-L¹ is explicitly distinguished from strong-L¹ by a delta-mass harmonic-tail
counterexample. The finite horizontal-zero-winding law is normalized exactly
by source Z6Vn weights, with no Gibbs/sign-limit asserted.

The combined verified checkpoint is now **801 modules / 596 audits / 730
aggregate imports / 993 artifacts**, with 78 new principal audited declarations
in this wave. See [WAVE83.md](WAVE83.md), `BUILD_801.log` and
`verification/run-801.log`. All principal goals remain open at their literal
physical hypotheses.


## Wave 84 boundary update

Every pointwise bounded natural stopping time now has stopped-value
measurability, fourth-moment T-budgets and fixed-horizon fourth/square UI.
Dyadic ceilings converge pathwise under actual càdlàg paths; T+1 is only the
ceiling majorant. The full horizon maximum is now the literal iSup over every
time t≤T, established by right rather than left continuity, and has exactly the
same fourth budget without cardinal factor. These do not give all-time Aldous,
scale-uniform UI or tightness.

Bounded one-/two-time conditional-expectation optional sampling is now derived
from a new countable-fibre strong-progressivity proof of the actual corrected
process, on its uncompleted natural filtration. The abandoned member report is
not counted as accepted; the coordinator separately reproduced that late
artifact and preserved its proof boundary. This does not prove the required
product-compensating covariation or strong predictability of the occupied
bracket. Its continuity, monotonicity, exact bounded variation and zero
strict-left jump are steps only.

Response has summable mass-squared trace increments, not monotonicity or a log
rate. Cells retain a genuine doubled left-boundary residual (coefficient 128),
with no physical minimizing pair or summable error supplied. The annealed
fourth-jump Basel tail is conditional on the actual (still unsupplied) sharp
cell-moment, radius and scale comparisons. Raw exits stop in the two discrete
skeleton filtrations, not in real time. The verified reference is **810 modules,
604 audits, 739 imports** in `BUILD_810.log` and `verification/run-810.log`.

## Wave 89 boundary update

The joint-natural square now has a genuine martingale after compensating by
occupation and the full projected current/unfinished correction. This closes a
bounded compensation gap but does not establish defect-negligibility, a
predictable normalized bracket or normalized limit. Prefix reconstruction and
the final Whitt/FCLT/tightness assembly remain open.

Positive nonincreasing partitions have mixed-endpoint weighted response budgets,
actual signed-series limits and decaying shifted tails. Those do not prove
unweighted response convergence, mass-zero asymptotics or the physical small-mass
response. Bounded positive horizons have new varying-sequence and uniform jump
control, but no Aldous/tightness/corrector-removal conclusion follows.

Finite conditional covariance, pair oscillation, weighted Boolean folding and
adaptive-summary fibre disintegration are exact mechanisms. They do not supply
the required Gibbs/sign model, separated-region mixing, changing-cell Moser
statistics or full Sobolev transport. The two mechanisms G/H remain late,
separately reviewed artifacts rather than accepted directions. Literal `qip`,
conditional QIP and `MainMomentStatement` remain open.

## Wave 90 boundary update

The new positive-logarithm torus-to-cluster conversion carries a sourced
positive-logarithm DCHLRR hypothesis into the manuscript's `logL1Distance`
normalization with an explicit positive constant. It is not a proof of analytic
finite-torus height variance or of the balanced/Gibbs weak limit. The exact unit
average is one, so the literal unshifted upper log bound at that pair is zero;
this is a normalization warning and bounded-distance compatibility obligation,
not promotion to a completed E2 gap or rejection of a published asymptotic.

The complete compensated square now has genuine optional sampling and a bounded-
horizon L1 UI family for **countable-range** stopping times only. Normalized
predictable covariation and all-real-time stopping/regularity are not supplied.
Expected bounded jump suprema have added endpoint-dominated quenched/annealed
estimates, but still no Aldous/tightness/continuous-time FCLT step.

Adaptive two-stage conditioning now retains a genuine second-resampling kernel,
normalized triple-point probabilities and fibre-deficit zero cases. It has yet to
produce independent spatial increments, equality of first/second marginals or a
successful nested Ray–Spinka power-law mix. Weighted dual fold/source responses
have finer finite estimates but do not complete coefficient-128 recurrence,
external Sobolev transport or Moser iteration. Conditional QIP, `qip` and
`MainMomentStatement` remain open.

## Wave 91 boundary update

Explicitly centred zero-winding torus and full-plane second moments now equal
raw second moments by reversal, and the positive-log DCHLRR premise transports
to supplied weak clusters in that centred form. The analytic input remains a
named hypothesis; balancedness is not zero winding and no DKKLM/Gibbs cluster
has been selected. The nonzero two-torus/conditional calculations preserve the
bounded-distance and conditional-fibre distinctions.

The entire fitted compensated square admits arbitrary-range bounded optional
sampling and fixed-horizon L1 UI **only under** its pointwise occupation and
projected-residue right-continuity premises. The exact `K` right-continuity iff
`P` right-continuity statement isolates, but does not discharge, the outstanding
modification problem. AE occupation continuity has not been strengthened to an
every-path or càdlàg version. Normalized predictable covariation and all-time
UI/tightness remain open.

Positive-mass endpoints now give unweighted response Cauchy limits, but not
mass-zero asymptotics. Finite two-stage marginal laws do not give nested spatial
mixing; fixed-cell scalar optimizations do not give changing-cell statistics;
and cutoff-two/planar interval-supremum refinements do not give singular
transference or tightness. Conditional QIP, literal `qip` and
`MainMomentStatement` remain unproved. Directions B/F are integrated only as
late independently reviewed artifacts, not accepted board solutions.

## Wave 92 boundary update

The fixed-mass actual tiled-axis residual now has a native positive-mass/local/
omitted-residual decomposition and full h⁻¹-budget. It supplies no sequence,
changing-cell gate or logarithmic response. Zero-stream focal-slab arithmetic
identifies sharp necessary error 3/8; this is not nonzero-stream/statistical
response. Boolean-cell absorbing-field and vertical/both-axis variations are
finite algebraic estimates with exact nonzero boundary data left intact.

A strongly adapted, everywhere-right-continuous common-event projected-
residue version can replace the previous every-path projection premise for
arbitrary bounded optional sampling. Under common AE projection right-
continuity plus every-null-set visibility in each joint natural past, an
indicator gives the required process. At every fixed time an integrable AE
representative can still fail to have any common event where all representatives
agree, as the explicit diagonal spike demonstrates. No such actual square-ice
right version or null completion has been constructed, and the normalized
predictable bracket, residue negligibility, tightness and FCLT remain open.

The newly resampled middle law and its independent third marginal now have
exact finite marginals, with a real retained-first/middle dependence example;
this is not nested mixing. The annealed bridge's summability/integrability of
actual residue controls and their envelopes remain supplied statistical
inputs. Conditional QIP, literal `qip` and `MainMomentStatement` remain
unproved. Direction A is integrated as a late independently reviewed and
packaging-repaired artifact, not an eighth accepted board solution.

## Wave 93 boundary update

The native physical occupation is now strongly predictable under explicit
prefix reconstruction and every-null-set visibility on the actual quenched
law. Its normalized Hermitian finite grids retain the conditional occupation
and complete projected current/unfinished correction. The remaining
$|V|^2-O$ martingale property is exactly equivalent to the projected
correction being a martingale. No actual reconstruction/null completion,
continuous-time product bracket, residue negligibility or normalized limit
has been proved, and the diagonal finite-grid formula is not the full planar
Whitt bracket.

The complete canonical rate-two past/future whole-path independence is a
fixed-split clock statement only. Actual whole-skeleton/corrector future
independence remains separate. The exact common-scale residual and full
constant-stream coarse response still depend on changing-cell fields and
statistics which have not been supplied. The one-dimensional Wiener
obstruction proves that no summable approximants converge in operator norm
to the reciprocal sawtooth, not that augmented CCW or transference is solved.
It constrains a rejected approximation route.

Balanced complementary-winding density lower comparisons and closed/open
continuous-path exit topology are independently integrated late artifacts,
not accepted directions. Actual cluster density convergence, finite-hitting/
escape probability and conditional Gibbs/sign data remain open. The charged
two-torus density is $3/5$ and the complement is retained, not silently
identified with one. The finite singleton orbit is moreover not reversal
preserving, so it is not a proxy for the intended full-plane law. Conditional
QIP, literal `qip`, `MainMomentStatement` and `thm:main` remain unproved.

## Wave 94 boundary update

The remaining projected current/unfinished correction now has an exact signed
kernel cancellation. On every real-time count stratum its expected magnitude
matches the remaining-current occupation with the opposite sign, so
`jointNaturalCurrentResidueProjection` is AE zero at all deterministic times,
including separately proved zero initialization. Hence its projections form a
martingale, and under `R,hnull` the literal corrected diagonal square minus
physical occupation is a martingale. This is genuine new native compensation.

It is **not** an assertion that the physical current/unfinished residual is
zero or common-negligible along paths. Nor is it a null-completion or general
prefix-reconstruction theorem: the explicit nonconstant diagonal-arrow
counterexample rules out that generic strict-prefix route. No common all-time
conditional-expectation representative or normalized limit is implied.

The mixed Hermitian dictionary retains all self/cross products and its
completed-holding residual. It does not automatically extend the diagonal
cancellation into a planar covariance limit. Balanced/density refinement is
real but may return `p=0`; there is still no positive floor, full-sequence
convergence or DKKLM/Gibbs identification. Complement winding remains necessary.

Current-field constant-stream primal degeneracy and sextic thresholds leave the
actual changing-field statistic unequivocally open. The new unit-radius exit
probability and exact raw relative-path kernel are accurate special cases, not
larger-radius corrector localization or tightness. Literal `qip`, conditional
QIP and the corollary `thm:main` / `MainMomentStatement` remain unproved.


## Wave 95 boundary update

`QipMainMomentAssembly` now derives the literal full-plane moment statement from
`NormalizedIdentityCovariance` and explicit two-sided logarithmic bounds on
`paperSpatialScale sbar` **squared**. It supplies the reverse deterministic
Tauberian transfer from actual time-moment bounds to the Laplace bounds, using
only native clock/integrability/block estimates. Its `mainMomentStatement_fullPlane_of_qip`
uses only the covariance conjunct of `qip`; no unbounded-product convergence is
inferred from path weak convergence. It proves neither `qip`, that covariance,
nor the physical cutoff variance/scale comparison. The manuscript's
$a_T=\sqrt T \mathcal V(h_{\le\sqrt T})^{1/4}$ and the native
$\sqrt{T\bar s_{\sqrt T}}$ scaling remain distinct obligations, not arbitrary
renamings of `sbar`. This is a valid conditional moment assembly, not a
violation of the previous warning against treating QIP by name as a moment
short-cut: the scale and covariance meanings are all retained explicitly.

Separately, positive-count mixed current/unfinished Hermitian cancellation is
proved on the true conditional law with all self/cross and holding terms
retained. It is a late independently reviewed artifact, not an accepted
all-count or joint-natural martingale result. Its zero-arrival case and
projection remain open. The single-axis AE reconstruction obstruction does not
answer joint visibility or null completion.

A native weighted reflected fold now has nine fibres and factor-four vertex
weights, giving moment factor 36. Its weighted energy/seam theorem was not
established. On every positive even balanced torus, two striped maximal-winding
sectors make the complementary sector explicit and positive, with an exact
cardinality inequality and $p_k<1$. At size two that ratio is exactly 2/5.
Neither result proves nonzero limiting density or supplies the actual physical
cutoff statistics. The volume-uniform/nonlocal comparison remains necessary.
The strongly bounded positive-mass cell estimate is likewise conditional on
its source bound and $\max(1,
u^{-1})\le s$, and does not provide small-$
u$
statistics or a principal response.

`qip`, conditional QIP and unconditional `thm:main` / `MainMomentStatement`
remain open. Subsequent work must discharge actual changing-cell fields and
scales, the zero-arrival and projection cases, genuine joint observation,
reflection seams, normalized terminal UI/covariance, nonlocal density control,
raw/phase norms and final tightness/Whitt assembly rather than weakening the
conditional definition to fit these bounded fragments.

## Wave 96 boundary update

`PaperTransverseScaleBridge` identifies the exact manuscript scale at
`sbar = sqrt V`, so eventual logarithmic estimates on $V$ give the squared-scale
hypotheses of the moment assembly. Its DCHLRR route still requires the explicit
positive-log torus input, a zero-winding cluster, and the separate
$|V-H|\le K_0$ (`qhcomp`) comparison. It does not identify the physical cutoff
field, spectral measure, zero mode, Gibbs law or small-mass response, and does
not make `QipMainMomentAssembly` unconditional.

The zero-arrival mixed conditional identities are now proved on the literal
initial stratum, complementing the positive-count stratified mechanism. They
retain self/cross and completed-holding terms; all-count pre-stopping and
joint-natural projection remain open. Joint visibility currently reconstructs
only the first prefix and its restricted quenched law. The raw Poisson-count
terminal majorant diverges at logarithmic scaling; a conditional covariance
reduction instead requires uniform squared moments of the actual terminal
products. That physical UI estimate remains missing.

The bounded-covariant changing-cell moment is not yet the older finite-range
statistic. The reflected seam estimate has factor 18 but is not full Moser
iteration. Controlled four-step raw/phase compatibility coexists with an
explicit six-periodic norm counterexample, so no untruncated CCW/Mikhlin claim
follows. Finally, independent checkerboard-face flips give $2^{m^2}$
both-zero-winding configurations, forcing the **old striped ratio** to zero.
This removes a proposed density-floor argument; it says nothing about the full
complementary-winding limit, its integral or any cluster parameter.

Literal `qip`, conditional QIP, unconditional `MainMomentStatement` and
`thm:main` remain open. Next work must target arbitrary-$k$ joint visibility,
all-count mixed projection, a faithful changing-cell consumer, a same-model
Gibbs/sign/radius package, physical `qhcomp`/spectral response, singular
approximation, normalized brackets, tightness and terminal UI.

## Wave 97 boundary update

The diagonal terminal trace reduction gives all entrywise UI/covariance bounds
from one scalar trace budget, but the physical budget and quenched J1 limit
remain unproved. Changing-cell work now has an exact finite-range/source-
bounded moment bridge and scalar sextic-ratio summability with factor 100,
yet the vertical-fold client proves that the physical east stream is not
finite-range. The changing-process jump envelope is therefore still missing.

All-count pre-stopping mixed conditional cancellation and the fixed-time
joint-natural projection martingale are proved. This advances the covariation
interface without constructing a common predictable process or normalizing and
taking its limit. The deterministic diagonal arbitrary-prefix visibility result
is an independently reviewed late artifact, not a general nonzero-corrector
reconstruction theorem.

The actual flat-singleton sign family has exact joint fair-sign fibres and
finite remote-height factorization on every supplied zero-winding cluster.
Full selected-spin/component laws and cluster positivity remain open. The zero-
mode spectral comparison correctly subtracts zero-gradient mass only under
corrected-mass and gradient premises. Full-plane spectral construction, the
geometric qhcomp and small-mass response are not supplied. The new summable
raw-Wiener obstruction closes raw L² operator-norm approximation but solves no
non-summable/phase-side Mikhlin/CCW problem.

Literal `qip`, conditional QIP, `thm:main` and `MainMomentStatement` remain
unproved. The next conditional work must prove the actual terminal trace,
changing-process envelope, general physical reconstruction/null completion,
global component/sign laws and sector positivity, physical spectrum/response,
alternative singular approximation, common normalized covariation and
tightness, without turning these bounded reductions into new hidden premises.

## Wave 98 boundary update

The new covariance theorem needs corrected axis second moments, corrected
`e₁+e₂` second moment and residual L² bounds, not terminal fourth trace. It
does not construct those statistical limits or path convergences. Periodized
augmented Fourier modes are proved on the literal action and give zero-aware
spectral energy bounds. No cumulative cutoff spectrum or original-height
corrected-mass comparison/small-mass response follows.

The bounded-covariant full-field fourth-jump theorem and dyadic series are real
changing-process advances, not merely scalar cell statistics, but retain all
source/radius/tail premises. Stopped mixed covariation now includes first-
arrival martingales, while the common natural covariation remains unproved.

The exact flat-marked radius-one theorem is geometric, not a general DKKLM tail
or positivity statement. The explicit three-periodic first-prefix collision
shows that even a joint two-axis AE reconstruction can retain equal corrected
pasts but different strict prefixes under a positive-mass cylinder. It rules
out only that deterministic nonzero-corrector reconstruction model, not all
general enlarged/null-completed interfaces or the proved zero-corrector theorem.

Alternative non-summable norm approximation is established outside the summable
Wiener image, but its operators do not fit the old closure wrapper. Literal
`qip`, conditional QIP, `thm:main` and `MainMomentStatement` remain open. The
next essential work is physical cumulative spectrum/response, general
reconstruction/null completion, global component/sign laws, common normalized
covariation, phase-compatible transfer and tightness.
