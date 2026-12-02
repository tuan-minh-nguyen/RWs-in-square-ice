**Publication status:** the consolidated **1,743-source / 1,111-audit** gate is
complete. It adds the level-raised finite-height minimum, low-height and
polar-support obstructions, DCKMO finite combinatorics, first-contact splices,
and adaptive exterior geometry. See
[SMX2ZTI86_INTEGRATION.md](SMX2ZTI86_INTEGRATION.md) for the exact bounded results
and completed build/serial-audit evidence, and
[REMAINING_OBLIGATIONS.md](REMAINING_OBLIGATIONS.md) for the open obligations.
DKKLM (331), the canonical highest crossing, the uniform positive fibre count,
the adaptive decrement, `qip` and `thm:main` remain open. Earlier module/audit
checkpoints are retained below as historical provenance.
The earlier eight-module/259-declaration bridge integration is
recorded in [ORDERED_PROBABILITY_INTEGRATION.md](ORDERED_PROBABILITY_INTEGRATION.md),
including the checked fixed-angle obstruction to the proposed arm-dyadic
reduction. It includes the exact fixed-time backward residual/bracket comparison
and its two hcur corollaries. They are proved from actual adjoint finite histories,
not by assuming the backward comparison or a target-law reversal invariance.
It also includes the exact ordered rectangle event, its zero-winding torus
embedding, common-law clopen convergence and bounded-width packing estimate;
see [HANDOFF_ORDERED_CROSSINGS.md](HANDOFF_ORDERED_CROSSINGS.md). The uniform
successive-pair decrement and complete quadratic/rectangle crossing laws remain
open on common `D`.
The restricted bounded-component flip, aperiodicity and the established bounded
third-wave packages remain available. `qip`, `MainMomentStatement`, `thm:main`,
the coherent intended realization, physical response, full qcur, changing-cell
statistics and projected bracket limits remain open. The exact scope and machine
records are in [GATE_A_BACKWARD_COMPARISON.md](GATE_A_BACKWARD_COMPARISON.md);
earlier bounded packages are in [SMX0URJY2_INTEGRATION.md](SMX0URJY2_INTEGRATION.md)
and [RAW_NATIVE_FLIP_INTEGRATION.md](RAW_NATIVE_FLIP_INTEGRATION.md).
The immediate four pivotal gates and their completion contracts are in
[HANDOFF_PIVOTAL_GATES.md](HANDOFF_PIVOTAL_GATES.md).
The broader next obligations are in [HANDOFF_NEXT_PIVOTAL.md](HANDOFF_NEXT_PIVOTAL.md).
Latest supplied source: `paper/main.tex`, byte-identical to attachment
`main-6.tex`, with compiled `paper/main.pdf`. Older `main-5.tex`, `main-4.tex`
and `main.tex` versions are retained for comparison. Sections 4 and 6 have
substantive changes; see [PAPER_SOURCE_MAIN6.md](PAPER_SOURCE_MAIN6.md) for the
source-fidelity delta. Every later LaTeX update must synchronize both tracked
files to GitHub, as specified in `paper/README.md`.
Targets: the exact `thm:main` moment statement (both Laplace and time bounds)
and its stronger parent, the quenched invariance principle `qip`. Both remain
unproved.

## Trust boundary

The exact statement schema `SquareIce.MainMomentStatement` is present, but the
main theorem is **not proved**. No declaration or claim in this directory should
be interpreted as a completed formalization merely because Lean compiles it.
Every remaining statistical-mechanics and analytic input is listed in
[DEPENDENCIES.md](DEPENDENCIES.md). The current full-QIP priority and route are
in [QIP_STRATEGY.md](QIP_STRATEGY.md); older conditional-target notes are
retained as scoped historical records.

Accepted and integrated bounded components:

- `SquareIce/Height.lean`: exact full-plane ice environments, six local states,
  discrete curl/primitive calculus, existence and uniqueness of normalized
  heights, the environment–height equivalence, translation, reversal and parity.
- `SquareIce/HeightColoring.lean`: explicit lift between heights and proper
  3-colorings on the whole lattice, with existence and uniqueness at every
  anchored residue. Its edge representation is explicitly bridged to the ice
  environment's `Adjacent`/`OneLipschitz` API. No GFF statement is used.
- `SquareIce/MainMomentStatement.lean`: faithful theorem quantifiers and a proof
  combining independently obtained time/Laplace constants.
- `SquareIce/Probability/PoissonClock.lean`: proved rate-two Poisson moments and
  a deterministic nearest-neighbour-path clock-mixture second-moment bound.
- `SquareIce/Probability/Rademacher.lean`: exact finite Boolean sign moments,
  arbitrary-observable factorization of disjoint bands, and sharp even
  Khintchine bounds proved by explicit finite induction. Actual DKKLM component
  geometry and infinite-volume conditioning remain open; see [RADEMACHER.md](RADEMACHER.md).
- `SquareIce/Components/Representation.lean`: conditional deterministic spin and
  component one-forms/potentials, finite-support uniqueness and exact edge
  reconstruction; actual DKKLM external-circuit component geometry remains an
  input; see [COMPONENT_REPRESENTATION.md](COMPONENT_REPRESENTATION.md).
- `SquareIce/Components/AgreementComponents.lean`, `Flip.lean`,
  `EnvironmentFlip.lean`: actual agreement components, bounded primitive parity,
  normalized component/arrow flips and FlipRealization construction.
- `SquareIce/Components/SignLaw.lean`, `ZeroEvenModel.lean`: finite flip-closed
  conditional sign ensembles and the derived uniform 2^(-n) law, plus a nontrivial
  two-state validation. Almost-sure boundedness, actual spin measures/fibers and
  torus/cylinder/full-plane winding-aware transport remain open; see
  [E3_COMPONENT_SIGNS.md](E3_COMPONENT_SIGNS.md) and [E3_GAPS.md](E3_GAPS.md).
- `SquareIce/Components/Cutoff.lean`: component nesting, radius ordering,
  edge masking and frozen/finite-geometry covariance range.
- `SquareIce/Components/Tails.lean`, `TailMoments.lean`, `Moments.lean`:
  conditional radius/count tails, explicit layer-cake integration and all Nat
  moments. Actual E5, trapping, finite-box count and measurability remain named
  inputs; see [COMPONENT_TAILS.md](COMPONENT_TAILS.md).
- `SquareIce/Components/BandMoments.lean`: constructive dyadic covers and
  finite geometric-mixture moment assembly, with `hdyadic` left explicit.
- `SquareIce/Components/Transverse.lean`: exact complex transverse symbol and
  finite spectral-sum bounds, without claiming a translation spectral measure.
- `SquareIce/Analysis/CellVariational.lean`: abstract residual/dual quadratic,
  shear, weighted-gluing and infimum-comparison identities. Its discrete grid,
  boundary traces, operator bounds and homogenization inputs remain open.
- `SquareIce/Analysis/CellPerturbation.lean`: finite-dimensional projected
  solenoidal competitors, exact residual bound, both `celosc2` factors, the
  explicit constant-height shear, and genuine `4 × 4` Loewner ordering. The
  rectangular-grid facts and operator norm remain explicit interfaces; see
  [CELL_PERTURBATION.md](CELL_PERTURBATION.md).
- `SquareIce/Analysis/FiniteResolvent.lean`: actual second derivatives of
  resolvents and a common multi-coordinate resolvent characteristic, proving
  the exact Markov-algebra Green–Kubo formula. Square-ice instantiation and
  identification/differentiation under the probabilistic time integral remain
  open; see [FINITE_GREEN_KUBO.md](FINITE_GREEN_KUBO.md).
- `SquareIce/Analysis/GreenKuboBridge.lean`: proved that the contraction-generator
  Laplace resolvent at positive real mass supplies the above unit premise.
- `SquareIce/Analysis/CellGrid.lean`: actual nondegenerate finite rectangles,
  normalized boundary-weight inner products, `pot`/`potZero` and the Riesz
  stream operator, constant-stream action, Jacobian boundary solenoidality and
  the `2δ` operator-norm estimate; see [CELL_GRID.md](CELL_GRID.md).
- `SquareIce/Analysis/CellGridPerturbation.lean`: compiled instantiation of all
  grid premises for `CellPerturbation`, proving the full `celosc2` form bounds
  with the explicit factor `(1+2δ/ν)^2` and additivity of the stream operator
  in its height.
- `SquareIce/Analysis/CellGluing.lean`: exact finite-edge gluing,
  shared-edge variance, zero-boundary potential/flux admissibility,
  residual averaging from plaquette forms and the global-minimum gluing gap.
  Rectangular partition/face pairing and matrix identification remain explicit
  interfaces; see [CELL_GLUING.md](CELL_GLUING.md).
- `SquareIce/Analysis/FiniteCellDuality.lean`: explicit projected primal and
  free minimizers, the exact skew block inverse and free-variation orthogonal
  decomposition, coarse matrix, `celfree` and the full adjoint-harmonic `celj`.
- `SquareIce/Analysis/CellDualityGrid.lean`: complete rectangular-grid
  specialization of those primal, free, matrix-order and `celj` results.
  The older perturbation namespace is now `FiniteCell.Perturbation` to avoid an
  incompatible `streamEnergy` name clash; all proofs are retained.
- `SquareIce/Analysis/WeightedRect.lean`: independent weighted-space companion
  proving endpoint weights and constant/mean adjointness.
- `SquareIce/Probability/TorusWalk.lean`: actual directional outgoing-choice PMF,
  Ionescu–Tulcea skeleton, independent Poisson clocks and lifted time laws.
- `SquareIce/Probability/TorusTauberian.lean`: the actual annealed second moment,
  continuity, all finite-interval/positive-mass integrability, Poisson-count
  renewal, cylinder marginals and endpoint Cauchy block control. Both final
  Tauberian inequalities retain the explicit positive-increment moment
  stationarity input, which is not yet proved; see [TORUS_TAUBERIAN.md](TORUS_TAUBERIAN.md).
- `SquareIce/Analysis/FinitePoisson.lean`, `FinitePaths.lean`,
  `FiniteMoments.lean`, `FiniteLaplace.lean`: the actual tilted four-jump kernel,
  Poisson semigroup contraction, path renewal and frozen-mass resolvent inverse
  identities in finite volume. No projective càdlàg or main-time claim is made.
- `SquareIce/Analysis/OperatorCompatibility.lean`: proves the genuine Poisson
  orbit is the exponential of the canonical multi-tilt, with zero-tilt,
  composition, preservation and stationarity laws on the same Hilbert space.
- `SquareIce/Environment/TorusGreenKubo.lean`: full finite-torus model instance
  of the resolvent Green–Kubo formula, including proved resolvent invertibility.
- `SquareIce/InfiniteVolume/`: bounded arrow-cylinder operators on the complete
  complex L² space over an explicit stationary full-plane law, plus independent
  auxiliary products and an analytic Green–Kubo identity with `IsUnit` exposed.
- `SquareIce/Analysis/CellAveraging.lean`: fixed-phase covariance expansion,
  genuine Loewner order, two-phase bounds and the exact odd checkerboard
  conditional mean and squared discrepancy. Mixing and moment interpolation
  remain open.
- `SquareIce/Analysis/CellRegularization.lean`: finite normalized-kernel
  equivariance, contraction and exact residual cancellation on good fibers;
  actual kernel/circuit-tail inputs remain open.
- `SquareIce/Analysis/MassiveResponseComparison.lean`: positive Schur response,
  exact variational maximum, inverse-energy mass comparisons, exact ν→1 rates
  and residual approximation, without assuming short/wide/multiplier estimates.
- `SquareIce/Analysis/AlternatingComparison.lean`: squared-step, telescoped and
  short-step affine-contraction recursions for later cell assembly.
- `SquareIce/Analysis/CellShortInterval.lean`: nilpotent shear expansion,
  conditional old/new sign averaging, the exact normalized flux response,
  refined normalization errors and symmetric operator-norm estimates. It is a
  fragment of celshort, not a proof of celshort; remaining circuit/mixing and
  cell-decay inputs are listed in [CELL_SHORT_INTERVAL.md](CELL_SHORT_INTERVAL.md).
- `SquareIce/Analysis/WideInterval.lean`: exact Hodge symbols, massive and
  stationary trial energies, phase pairing, fixed-ratio circuit-to-band
  logarithmic growth and a conditional raw/regularized entanglement lemma.
  It does not supply the actual spectral measure, circuit law or celwide proof;
  see [WIDE_INTERVAL.md](WIDE_INTERVAL.md).
- `SquareIce/Analysis/DissipativeSkewOperator.lean`: reviewed Apache-2.0 port of
  coercive symmetric/skew resolvents, exact resolvent energy and the
  all-competitor variational bound. The concrete square-ice operators are not
  yet instantiated; see [DISSIPATIVE_SKEW.md](DISSIPATIVE_SKEW.md).
- `SquareIce/Analysis/OperatorSemigroup.lean` and `OperatorBounds.lean`: reviewed
  bounded contraction-generator Laplace-resolvent identities, vector/operator
  inverse bounds and the two-mass resolvent identity. Contraction is not yet
  proved for the square-ice process; see [OPERATOR_SEMIGROUP.md](OPERATOR_SEMIGROUP.md).
- `SquareIce/Environment/Finite.lean`: finite translation-invariant ice-generator,
  exact adjoint/symmetric/skew forms, Dirichlet energy and resolvent pairing;
  specialized to the uniform nonempty six-vertex torus. Infinite-volume and
  semigroup extensions remain open; see [FINITE_ENVIRONMENT.md](FINITE_ENVIRONMENT.md).
- `SquareIce/Analysis/Tauberian.lean`: deterministic Laplace-to-time estimates,
  including the exact block decomposition and both eventual bounds. It consumes
  the small-mass estimates, increment/block inequalities, integrability and an a
  priori rough bound as explicit hypotheses, all still to be proved for the walk;
  see [TAUBERIAN.md](TAUBERIAN.md).
- `SquareIce/Stream.lean`: the deterministic periodic-torus height/curl,
  plaquette-Jacobian, weak-generator, normalized face-gradient and Dirichlet
  identities. Finite boundary-domain variants and probability remain open.

These files were independently reviewed and compiled. Standard Lean logical
axioms (`propext`, `Classical.choice`, `Quot.sound`) are expected; no custom
axioms, `sorry`, or `admit` occur in the integrated sources at integration time.

## Current verified scope

The latest **completed global pipeline** checked **1,715 local Lean sources** and
all **1,087 unique registered audits**, after merging the E8 exterior-fibre
commit. All 1,715 local sources were scanned, with only `propext`,
`Classical.choice`, and `Quot.sound` in audited declarations. See
`BUILD_MAIN6_SYNC.log`, `verification/run-MAIN6-sync-summary.log` and
`verification/E8WindowCircuitComparisonAudit.log`. The 1,086 earlier logs are
byte-identical to the captured baseline. The earlier 1,660/1,046 records and
frozen hashes remain historical provenance, not current totals; the Gate A
production scan is `verification/source-1650-scan.txt`. Gate A's 24 production
files alone check 520 declarations (518 permitted groups and two axiom-free).
Its exact boundaries are in [GATE_A_BACKWARD_COMPARISON.md](GATE_A_BACKWARD_COMPARISON.md):
general optional sampling, Doob, full qcur, normalized brackets, tightness/J1, QIP,
coherent realization and small-mass response are not implied. The 37 ordered
crossing audits and the newest 259 bridge declarations do not supply a
volume-uniform decrement, full E8/FKG circuit estimate, complete
`CrossingArmTails`, or `thm:main`. The angular-obstruction file is a finite
counterexample to a formal dyadic reduction, not a refutation of DKKLM.

The main theorem remains **unproved**. Finite and conditional mechanisms should
not be mistaken for its model-level hypotheses, and a complete build does not
establish coherence or small-mass statistics.

The first six follow-up packages added an unconditional diagonal Green lower
window and conditional reversible/physical response reductions; exact bracket
variation, unfinished holding and mixed-square identities; two-sided finite
width-two balanced probability and growth-radius estimates; a finite-volume
conditioning separation; and a native non-stopping-time counterexample. These
close none of the pivotal gates. In particular the physical response estimates
still require covariance and dual-skew inputs, and the observed bracket bridge
is not a corrected-process FCLT. M8's band-rate and m5's projected reversible-zero-mode package are included
on `main` with their completed registry; neither claims
completion of the small-mass response.

The physical next-choice observable now gives one restriction-stable coefficient
family, its actual finite martingales, and an almost-everywhere càdlàg observed
real-time profile under the genuine rate-two clock marginal. This is not the
full corrected walk or its FCLT/tightness.

For the actual absolute bands, all unequal-scale level/new terms remain explicit:
the quadratic mixed budget governs inverse-fourth-log weighted residuals, not
unweighted contraction. A genuine nonperiodic Green covariance identity and
logarithmic coefficient cap now yield finite-range **upper** response windows;
they do not supply the lower response, reversible-minimizer dual-skew estimate,
or scale-uniform logarithm.

Exact marked-transfer evaluations also give balanced cardinality on every
width-two rectangle of arbitrary positive even transverse size, with the
uniform upper bound `rectBalancedProbability(2,2(k+2)) ≤ 1/2`. Clients are
$5/9$, $25/57$ and $161/429$ at sizes $2,4,6$. This does not supply an arbitrary
rectangle limit, a slice floor, mixing or an intended full-plane realization.
See the bounded integration record for the remaining hypotheses.


Four further reviewed packages supply the exact four-state zero-winding
four-torus sign fibre, the all-count physical Hermitian bridge, actual
strong-measurable J1 corrector removal, and local `celmass2` statistics.
Their full gate includes all 128 audited declarations. Finite exterior DLR,
changing-field statistics, joint-natural predictability, the bracket limit,
actual corrected-path convergence, corrector smallness, tightness, full QIP
and `thm:main` remain open.

The next four accepted packages add nine modules and 116 declarations. They
prove joint-natural residual compensation and conditional physical grid
identities, absolute native Hilbert-$L^2$ omitted-tail bounds, ordered
rectangular conditioning from raw convergence and slice floors, and strong J1
measurability of the actual accelerated corrected path. Adaptation and
right-continuity hypotheses, radius/crossing inputs, raw torus convergence,
bracket convergence, changing-cell statistics and the actual path/corrector
limits remain outside their scope.

A further four accepted packages add eight modules and 121 declarations:
the full-plane marked-sign consumer with duplicate-component compatibility,
absolute real-$L^4$ omitted-band tails and three-face amplitudes, the exact
`celmass2N2xi` dictionary under explicit path-gradient identifications, and
literal mixed-occupation continuity/predictability with common-event local BV.
The coherent flip law, radius geometry, scale-specific native budget, changing
cutoff dictionary, off-diagonal adaptation, bracket convergence and QIP remain
open.

The next four accepted packages add eight modules and 125 declarations:
a whole-environment bounded-component involution and one-seed DLR transport,
an exact complex-$L^4$ omitted-face dictionary, a deterministic dyadic `hN2`
budget, and an unphased even-covariant cutoff with its bounded-covariant `N2`
bridge. Flip invariance of the intended law, the full-covariance promotion,
common-scale response, `hU4/hN4/hN2`, normalized brackets and QIP remain open.

Earlier ten accepted packages supplied the orthogonality and same-scale
covariance needed for cumulative additivity, the quotient/multiplicity
dictionary `componentMoment = rootedShellEnergy`, the exact native band $j+2$
to source $S_{j+1}$ relation, logarithmic normalized second moments, actual
crossing-arm shell summability for $\beta>10$, the $L^2$ height-generation and
Parseval identities, corrected-mass comparison, two-orientation circuits, and
finite covariance range. Four subsequent accepted packages add nine modules,
four audits and 87 public declarations, proving exact large-period zero-atom
decay, a masked spectral-gradient bound of two, grouped conditional Khintchine
estimates for higher even native moments, arbitrary-endpoint phase mass
decomposition, and an E3 default-integral obstruction with selected-field
flip geometry. A final O1 package adds four modules, two audits and 30 public
declarations for the uniform phase-tail/compatible-period retained-atom
comparison and the exact dyadic-interval logarithmic transverse upper estimate.

A separate [Ray–Spinka integration](RAY_SPINKA_REVIEW.md) adds 46 reviewed
modules and 18 audits. It includes the source-faithful abstract Proposition
2.2 assembly on the original visible-domain laws, a proved counterexample to
the proposed arbitrary-domain planar curl bridge, conditional stopped-loss
MGF/decrement machinery, and a finite-torus normalized ordered product PMF.
The corrected finite-domain curl theorem and the full anchored finite
height–colour equivalence are now integrated with explicit clients. Two
independent planar proofs were accepted; only the first is duplicated as the
canonical planar implementation. Rectangle clients cover every finite
nonnegative coordinate rectangle. Theorem 3.1, its corollaries, genuine RSW
and full stopped exploration, the intended-law identification, `qip` and
`thm:main` remain open. Conditional reductions and bounded torus results are
not promoted to those theorems. New planar fragments prove the general signed
absolute-fibre law with exact component count $2^{k(\xi)}$, exact one-step
reflection-invariant interior laws, conditional fair essential signs and
fixed-child domain–Markov transport, and symmetric-quad $1/2$ crossing lower
bounds. The newest general planar package proves signed/absolute CBC and FKG
for all real increasing observables, together with genuine ordered product
laws and exact margins on arbitrary finite admissible domains. The fibre
dictionary and these monotonicity/coupling results are complete. Additional
local duality/parity counterexamples, conditional finite sign-cylinder laws,
source-only diagonal envelopes and conditional recurrence arithmetic are now
verified. Adaptive saturation, genuine global blockers, full RSW, initial-law
identification, repeated exploration, Corollaries 4.2–4.3 and Theorem 3.1
remain open.

These remain bounded conditional results. Full $\mathcal V(\psi_{R,L})\le C(1+
\log(L/R))$, general $2p$ band moments, genuine `qhcomp`, the large-period
zero-atom limit, actual pinned-E3, an unconditional protective phase estimate,
and the principal targets remain open. Finite-period zero atoms are retained
explicitly. The strict quiet-cover example and the fact that arrow reversal
preserves `evenSpin` are not converted into a sign-interchange law.
[REMAINING_OBLIGATIONS.md](REMAINING_OBLIGATIONS.md) holds the native work
orders. [WAVE99.md](WAVE99.md) and older wave ledgers retain their original
historical scope.

For the exact native work orders and cited-input boundaries, see
[REMAINING_OBLIGATIONS.md](REMAINING_OBLIGATIONS.md). For mechanism-level
public Lean source reuse, see [PUBLIC_REUSE_PLAYBOOK.md](PUBLIC_REUSE_PLAYBOOK.md)
and its immutable [PUBLIC_REUSE_RECEIPTS.md](PUBLIC_REUSE_RECEIPTS.md). Those
source surveys are inspection guidance; they introduce no additional compiled
proof or theorem hypotheses.

**Strong marked-band caveat.** The accepted `smwrit12l/m2` counterexample
constructs, for every odd seed, an actual full-plane ice environment whose
literal complement component is infinite. Thus
`InfiniteComponentWitness.actualBandData_isEmpty` holds:
no nonempty family satisfies the all-environment `finiteComponent` field. A
nonempty-marked reading of the strong fixed-phase/four-orbit specializations
is therefore vacuous; their conditional proofs still compile. The old
“non-vacuous actual-model instance” wording is withdrawn. `AEActualBandData`
uses a distinct almost-everywhere premise and is not refuted. The literal
low-model analytic endpoints are independent of this interface.
[WAVE37.md](WAVE37.md) records the countermodel, endpoint proofs and exact
scopes of all eight accepted directions.

Recent integrated results include:

- Finite Green–Kubo characteristics and second moments, with the remaining
  infinite-volume path/operator gaps kept separate.
- Exact torus weak-cluster, balanced-conditioning, representative and finite
  FKG layers. DKKLM full-limit identification and DCHLRR logarithmic variance
  remain unproved. `TorusHeightFKG.lean` proves ordinary height FKG for actual
  zero-winding torus measures. `AbsoluteHeightWiredFKG.lean` proves |h| FKG only
  on the globally wired sector.
- `prove_CylinderPositiveIncrementStationarity` and unconditional finite-torus
  step/block inequalities. The old documentation's conditional increment
  interface refers to an earlier stage, not a current missing premise.
- Canonical Bessel summability, order, exact mass, Laurent characteristic and
  semigroup identities. `HeatCenter.lean` proves the center identity.
  `HeatFirstDifference.lean` and `HeatSecondDifference.lean` prove the actual
  classical-walk first/second-difference estimates without residual Bessel
  hypotheses. This does not close Mikhlin, transference, or `lem:mult`.
- The proper-colouring extension-fiber coupling and conditional covariance
  estimate; neither supplies a success-probability lower bound or spatial rate.
  Phase-augmented translation has direct ℓ¹ bounds, exact finite-support L²
  transference, and an actual untruncated massive B1A2 L² estimate with norm
  at most two. Mass-uniform finite-p matrix estimates and the remaining
  Gibbs/statistical inputs remain open.
- Actual signed short-rectangle paths and a deterministic disjoint-crossing
  packing bound. The continuum-circle nesting and DKKLM probabilistic tails
  remain unproved.
- The eight reviewed fifteenth-wave components summarized in
  [WAVE15.md](WAVE15.md): balanced conditioning, `b₁A₂` derivatives, the
  bounded-observable Laplace/resolvent bridge, actual massive response,
  signed-fiber and restricted weighted local laws, reciprocal-kernel L² bounds,
  and continuous-time scalar Tauberian inputs. Their remaining gaps remain
  explicit; the wave's solved board is not completion of the main theorem.

- The six reviewed sixteenth-wave components summarized in
  [WAVE16.md](WAVE16.md): the phase-independent stream dictionary, `b₂A₁`,
  finite-cylinder weak-convergence transfer, centered reciprocal far-field,
  the two-dimensional L² multiplier, and conditional full-plane Tauberian
  assembly. The nonzero-tilt and ordered weighted exterior directions ended
  without submissions. The solved wave board is not proof completion.

- Five upstream-guided components summarized in [WAVE17.md](WAVE17.md): exact
  conditional mixing and small-mass interpolation, faithful discrete cell
  response, phase-sector and ℓ¹-cutoff bridge, positive-mass coefficient
  summability and all-Lp transfer, and reciprocal skew duality.
- The rescued [nonzero-tilt Green–Kubo bridge](NONZERO_TILT_HESSIAN.md), which
  directly proves `FullPlaneLaplaceGreenKuboIdentity` and the scaled actual
  massive-response trace after direct review and integration. This bridge is
  closed; small-mass response and statistical model inputs remain open.

The successive [Wave 20](WAVE20.md), [Wave 21](WAVE21.md),
[Wave 22](WAVE22.md) and [Wave 23](WAVE23.md) ledgers record exact Bessel /
walk-kernel identities, coefficient bounds and the scalar-corrector `eq:mul2`
bridge, finite profile and adapted FKG, ordered local couplings, matrix-gradient
coefficients, heat-bath convergence, and finite-range cell/offset geometry.
[Wave 24](WAVE24.md) records defect-free gluing, supported cross-convergence,
adapted-profile connectivity, the common-neighbour coupling criterion,
finite-range realization obstruction and the conditional first-family bridge.
The reviewed `smwqwhvd5` follow-up ended with seven accepted bounded directions;
their integration is recorded in [WAVE25.md](WAVE25.md), with the next geometric,
measurability, high-cutoff and area-uniform residual components in
[WAVE26.md](WAVE26.md) and the conditional low-frequency and response gates in
[WAVE27.md](WAVE27.md), with finite CBC, the tight-high and phase endpoints,
marked-band covariance and the concrete marginal bridge in
[WAVE28.md](WAVE28.md), the denominator endpoint and further band/cell gates in
[WAVE29.md](WAVE29.md), with symmetry, radius projectivity and the conditional
small-mass bridge in [WAVE30.md](WAVE30.md), with subsequent verified
checkpoints in [WAVE31.md](WAVE31.md) and [WAVE32.md](WAVE32.md).
Infinite-volume CBC and uniform
`eq:mul1`/`eq:mul3`, actual cell-response asymptotics, band-specific assembly
and `thm:main` remain open.


## Build

The current verification gate is documented in
[SMX5OPZ16_FULL_VERIFICATION.md](SMX5OPZ16_FULL_VERIFICATION.md): **1,994
modules** and **1,259 registered audits** passed at source revision `46473b5`,
with permitted axioms only. Its full log, per-audit receipt and bounded
mathematical scope are linked there. The earlier
[CONSOLIDATION_MAIN.md](CONSOLIDATION_MAIN.md) record remains available. Both
gates use exact dependency-aware caches, not cold-cache builds; the manuscript
and main mathematical obligations remain open.

From the repository root:

```bash
python3 scripts/build_square_ice.py
```

The script topologically sorts internal imports, uses the installed Lean 4.33.1
and Mathlib, and writes `.olean` files under `.lake/build/lib/lean`. It does not
change the installed Mathlib checkout.

Earlier historical full pipeline: `Built 1208 local SquareIce/Carleson/JordanPick
modules (using the verified local cache where eligible).`
All **804** registered audit files passed, with **20,255** permitted axiom groups,
**313 axiom-free declarations in the run**, and only `propext`, `Classical.choice`, and
`Quot.sound`. The retained logs are `BUILD_1208_dependency_aware.log` and
`verification/run-1208.log`; exact machine counts are in
`verification/qip-four-support-1208-pass.json`. The root has 1,137 aggregate
imports and 2,055 integrated probes, of which 1,997 names are distinct. The
verifier accepts `--jobs N`; this gate used two jobs. Main probabilistic inputs
remain undischarged. No from-empty-cache rebuild is claimed.

An actual full-plane quenched skeleton and annealed joint law now exist for any
supplied `StationaryModel`; ordinary full-plane tilt/moment identities and
annealed increment stationarity are also proved. These laws may use the actual
weak-cluster stationary measures, but the DKKLM full-limit identification is
not established. `BUILD_160.log`, `BUILD_176.log`, `BUILD_190.log`,
`BUILD_200.log`, `BUILD_244.log`, `BUILD_254.log`, `BUILD_265.log` and
`BUILD_459.log` are historical checkpoints. Another completed historical
checkpoint is `BUILD_1194_dependency_aware.log` with `verification/run-1194.log`; current counts are recorded above.
[WAVE41.md](WAVE41.md) follows the accepted weak endpoint and four later
analytic/geometric extensions from `smwrkz6ad`: all
finite exponents `1<p<∞` for raw first-family convolution, adjoint weak-(1,1),
actual source-face `L²`, a finite two-step essential history, an exact legal
four-torus count, AE mixed-cell cancellation, and an actual nonempty AE band
with second moment `3/4`. Five directions were accepted and three abandoned;
the coordinator additionally repaired and independently validated those three
artifacts. None of this closes the vector multiplier, original-cell scalarity,
statistical tails, `thm:main`, `celiso`, `celall`, or `qip`.


Finite-torus trajectory and semigroup constructions remain separately
parameterized. The statement module deliberately accepts the second-moment
function as its
parameter; this is an interface to be discharged, not a proof that the model
satisfies the bounds.

## Campaign status

The initial `smwpwshfn` board closed as `solved` with seven accepted bounded
modules integrated above; one analytic direction ended without a submission.
That board status is **not** completion of the paper or of its theorem. The
second `smwpx53da` board also closed with four accepted bounded analytic
components: contraction resolvents, dissipative/skew variational bounds, the
multi-tilt Hessian formula, and an independently proved proper-coloring lift
plus an upstream no-Lean-code audit. The component board `smwpxo740` closed
with four accepted finite/conditional modules; its `solved` state does not
construct the actual DKKLM geometry, E5, or any main analytic estimate. Later
specialists remain on finite-cell duality, quenched process instantiation, and
the comparison/effective-coefficient chain. Accepted fragment counts are never
a measure of proof completion; `thm:main` is complete only when its instantiated
model-level declaration is checked and every model and analytic dependency is
also proved, without imported axioms or placeholders.

## Documentation recovery

On 2026-11-21 a copy of the weak-limit submission's README overwrote this file.
The main ledger was restored from the preserved pre-overwrite tool output; the
submitted document is now `TORUS_LIMIT.md`. No Lean source was affected.
