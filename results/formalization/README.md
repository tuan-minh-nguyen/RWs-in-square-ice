# Square-ice formalization

Source paper: `attachments/autoformalise-the-lean-code-rnuv/main.tex`.
Initial target: exact `thm:main` (both the Laplace and time second-moment bounds).
The stronger quenched invariance principle `qip` is a separate later target.

## Trust boundary

The exact statement schema `SquareIce.MainMomentStatement` is present, but the
main theorem is **not proved**. No declaration or claim in this directory should
be interpreted as a completed formalization merely because Lean compiles it.
Every remaining statistical-mechanics and analytic input is listed in
[DEPENDENCIES.md](DEPENDENCIES.md).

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

The latest **completed global pipeline** checked **1018 Lean files** and all
**715 registered audits**, with **2,928 unique integrated probes**,
**14,421 permitted axiom groups** and **49 axiom-free declarations in the run**.
Declarations use only `propext`, `Classical.choice`, and `Quot.sound`. See
[WAVE98.md](WAVE98.md), `BUILD_1018.log` and `verification/run-1018.log` for
the measured gate; this is not a proof of the full paper.

Wave 93 integrates thirteen modules and eight direct audits (169 new public
declarations, each also probed through the aggregate). Six directions were
accepted with bounded verdicts; directions D and E remain independent late
artifacts, not accepted board solutions. The new mechanisms are the complete
common-scale actual tiled residual, actual singleton-band height-edge/sign
computations, whole-path fixed-split canonical-clock independence, literal
physical occupation predictability plus normalized diagonal finite-grid law,
a one-dimensional summable-Wiener norm obstruction and the exact full
constant-stream coarse response. The late artifacts add continuous/raw exit
topology and balanced charged/complementary moment comparisons.

None of these supplies actual changing-cell scale statistics, the physical
small-mass logarithmic response, complete natural product-covariation and
correction negligibility, the intended DKKLM/Gibbs conditional sign law,
corrector escape/tightness or final Whitt/FCLT assembly. The faithful `qip`,
conditional QIP, `MainMomentStatement` and `thm:main` are not established.
The exact statements and scopes are in [WAVE93.md](WAVE93.md), the native work
orders in [REMAINING_OBLIGATIONS.md](REMAINING_OBLIGATIONS.md), and downstream
guidance in [ACCELERATION_PLAYBOOK.md](ACCELERATION_PLAYBOOK.md). Historic
checkpoints such as [WAVE81.md](WAVE81.md) retain their original scope.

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

From the repository root:

```bash
python3 scripts/build_square_ice.py
```

The script topologically sorts internal imports, uses the installed Lean 4.33.1
and Mathlib, and writes `.olean` files under `.lake/build/lib/lean`. It does not
change the installed Mathlib checkout.

Latest completed full pipeline: `Built 1018 local SquareIce/Carleson/JordanPick
modules (using the verified local cache where eligible).`
All **715** registered audit files passed, with **14,421** permitted axiom groups,
**49 axiom-free declarations in the run**, and only `propext`, `Classical.choice`, and
`Quot.sound`. The retained logs are `BUILD_1018.log` and
`verification/run-1018.log`; exact machine counts are in
`verification/wave98-targeted-pass.json`. See [WAVE98.md](WAVE98.md) and
the preceding checkpoints for the integration history.
The thirteen new Wave 98 sources and aggregate were freshly elaborated in the
member overlays and staged root builds; unchanged baseline modules reused
verified cache. No from-empty-cache rebuild is claimed. The verifier accepts
`--jobs N`; its two-worker controlled benchmark remains in
[PERFORMANCE_AUDIT_JOBS.md](PERFORMANCE_AUDIT_JOBS.md).
The root has 947 aggregate imports, 1,210 artifacts and 2,928 unique
integrated probes. Main probabilistic inputs remain undischarged.

An actual full-plane quenched skeleton and annealed joint law now exist for any
supplied `StationaryModel`; ordinary full-plane tilt/moment identities and
annealed increment stationarity are also proved. These laws may use the actual
weak-cluster stationary measures, but the DKKLM full-limit identification is
not established. `BUILD_160.log`, `BUILD_176.log`, `BUILD_190.log`,
`BUILD_200.log`, `BUILD_244.log`, `BUILD_254.log`, `BUILD_265.log` and
`BUILD_459.log` are historical checkpoints. The current completed global
checks are `BUILD_1018.log` and `verification/run-1018.log`.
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
