# Remaining formalisation obligations

## Status and trust boundary

This file lists the mathematics still needed for the attached square-ice
paper. It is a work order, not a proof or an estimate of completion. The exact
targets are the literal `qip`, full O1, `MainMomentStatement` and `thm:main`;
all remain unproved. A closed Ultramath board, a compiling conditional module
or a registered axiom audit is evidence only for the declarations and explicit
hypotheses in that module, never for the main paper.

### DCKMO comparison on the finite uniform planar law

`DCKMOCrossingComparison.lean` identifies the normalized interval law
with the actual absolute-profile law conditioned on the least absolute
boundary. It proves the same-domain comparison for ordinary crossings at
zero reference level, with factor two in general and factor one when
every crossing path meets the original boundary. The focused build also
checks the conditioning, enlarged-boundary comparison and the existing
conditioning client.

`DCKMOFixedExteriorRestriction.lean` identifies the normalized signed
restriction to a subdomain when the exterior and separating boundary
are fixed to a reference height. The domain-change comparison still
needs the identification with the translated enlarged-boundary law and
the two-unit comparison of the minimal boundary values. The general
connected-set formulation of Proposition 2.6 and the high-height
estimates remain open. See
[the proof](dckmo-crossing-comparison/PROOF.md) and
[the scope](dckmo-crossing-comparison/SCOPE.md).

### Current checkpoint: level-raised minima, obstructions, and highest-path fragments

The current integration covers **1,743 local modules**, with **1,111 unique
registered audits and all 1,743 local sources scanned**. Only `propext`,
`Classical.choice` and `Quot.sound` occur in audited declarations. The latest
full **serial** registry completed in 47:26.92 with no swap and exit status 0,
after the final root build. The five accepted `smx2zti86` submissions and their
335 declarations are scoped in
[SMX2ZTI86_INTEGRATION.md](SMX2ZTI86_INTEGRATION.md); its other three directions
ended without solutions. The compact final record is
`verification/run-SMX2ZTI86-serial-summary.log`; it distinguishes the completed
local gate from any separate GitHub-hosted CI run.

The new level-raised construction proves exact admissibility and leastness on
the finite planar fibre, with boundary-contact crossing comparison only. The
first-contact splice does not establish global highest-path domination.
Exterior-history conditioning is proved, but exterior support of a genuine
highest crossing and the actual `hNC` identification remain missing. A new
auxiliary-edge counterexample rules out raw full-fibre/lift substitution and
requires support-aware transport. A separate low-height completion refutes a
signed-circuit inclusion from unsigned low height alone. DCKMO Section 4 input
is presently finite path/edge combinatorics, not the free-energy estimate.

Consequently (331), a general highest crossing, a scale-uniform positive
protective fraction, `AdaptiveOrderedPairDecrement`, `qip`,
`MainMomentStatement`, and `thm:main` remain unproved. The earlier transport,
finite-energy and geometric mechanisms remain scoped in
[SMX2S7U2N_INTEGRATION.md](SMX2S7U2N_INTEGRATION.md) and
[SMX2W2I95_INTEGRATION.md](SMX2W2I95_INTEGRATION.md). A completed specialist
board or global audit is not proof completion.

**Earlier main-6/E8 checkpoints.** The previous completed gates covered
1,715 local sources and 1,087 audits, including the 204-declaration E8 exterior
extension with all 1,086 captured references byte-identical. Those records
remain in `BUILD_MAIN6_SYNC.log`, `verification/run-MAIN6-sync-summary.log`,
and `verification/E8WindowCircuitComparisonAudit.log`. The initial supplied
E8 geometric/planar integration subsequently covered 1,717/1,089, recorded in
`BUILD_ECF997F_INTEGRATION.log` and `verification/run-ECF997F-serial-summary.log`.

The tracked manuscript `paper/main.tex` is byte-identical to the supplied
`main-6.tex`: 292,865 bytes, SHA-256
`84b7ab36fa9f5f3a57cd8224d9e6e914bf9c80ec72ac6440dfc20361012dda63`.
`paper/main.pdf` is 735,357 bytes, **75 pages**, SHA-256
`e1d64963bae12b641472e4c8f27515cf70fc4d05b1260642b26afcff2d25b6e9`.
The source/PDF review and exact hash manifest are
[PAPER_SOURCE_MAIN6.md](PAPER_SOURCE_MAIN6.md) and
[PAPER_SOURCE_MAIN6.sha256](PAPER_SOURCE_MAIN6.sha256). A fresh compilation was
checked separately because PDF trailer dates make different runs non-identical.
The commit-visible checks are defined in
[`.github/workflows/checks.yml`](../../.github/workflows/checks.yml); a local
pass is not evidence that a GitHub-hosted run has passed.

**Mathematical scope remains open.** This checkpoint establishes none of the
intended realization, changing-cell statistics, actual qcur, physical response,
common predictable covariation, tightness, QIP, `MainMomentStatement` or
`thm:main`, and it discharges none of the retained external/cited assumptions.

### Earlier checkpoint (chronological provenance)

The earlier completed global gate checked **1,615 local sources** and **1,024
registered audits**, reporting **26,271 nonempty permitted-axiom groups** and
**373 axiom-free reports**. The 135 new declarations have full-@/axiom
coverage. Only `propext`, `Classical.choice` and `Quot.sound` occur. Logs are
`BUILD_1615_dependency_aware.log` and `verification/run-1615.log`; build plus
serial registry took 2,488 seconds with unchanged frozen inputs and the
verified cache, not from empty. Scope is documented in
[SMX0URJY2_INTEGRATION.md](SMX0URJY2_INTEGRATION.md). These historical counts
are not the current checkpoint and must not be substituted for it.


Latest proof/scope records:

- [PAPER_SOURCE_MAIN6.md](PAPER_SOURCE_MAIN6.md): Sections 4 and 6 now contain
  the exact massive-resolvent bridge, Lax--Milgram construction, symmetric
  variational response, $L^4$ skew and uniform $L^p$ multiplier estimates,
  detailed `celshort`/`celwide`/`celall`/`celmass2`, transverse-energy
  comparison, matrix-valued inverse/Schur defects, symmetric-coefficient
  analyticity and local occupation estimates. These sharpen the required Lean
  targets; they are not kernel proofs or additional Lean assumptions.
- `E8WindowCircuitComparison.lean`, `E8WindowAssociation.lean` and
  `E8WindowMarkov.lean`: actual normalized both-zero law transfer,
  prescribed-positive-open-contour exchange, and the homogeneous Markov
  identity on the full exterior fibre. Connectivity, support, geometry and
  positive conditioning-mass hypotheses remain explicit. They do not prove
  actual geometric (330), nondegenerate (331), an adaptive decrement, QIP or
  `thm:main`.
- `GeometricPartialCircuitEvents.lean` and
  `NondegenerateSurroundingCircuitBridge.lean`: genuine open circuits and the
  Jordan/noncontractibility requirement. Agreement-only circuits are not the
  DKKLM event; the nondegenerate example does not supply a positive bound.
- `ExposedStartFibreObstruction.lean` and
  `ExposedDomainStabilityObstruction.lean`: a genuinely nonempty odd-support
  resampling region without a canonical all-positive-start blocker (hence
  $\delta\le0$), and a stable one-path-cell correction with positive local
  protective mass. Neither is a general adaptive exploration or decrement and
  neither contradicts DKKLM.
- `FiniteGeometricHighestPathCounterexample.lean` and
  `ProjectedBothZeroFourPointObstruction.lean`: respectively rule out oriented
  lexicographic code-minimality as the desired highest-path construction and
  the generic projected both-zero four-point route, even on a positive-edge
  cylinder. The latter is not a counterexample to DKKLM's particular (330).
  Do not revive either disproved shortcut under a new name.


- `SMX0LFCC5_INTEGRATION.md`: fair augmented fixed-cutoff residual statistics
  with full current and N2/N4 premises retained; raw corrected-skeleton Freedman;
  transverse/qtnorm to `qsize`; exact native flip escape correction conditional
  on vanishing escape; clock integrability and mean-only occupation identities;
  CPST fibre non-uniqueness; finite-period physical source zero-mode exclusion;
  and an AE normalized cell-residual limit with qgood/tail inputs explicit.
  None supplies changing-cell asymptotics, physical response, normalized
  corrected-path convergence or QIP.
- `SMX0N0OJN_INTEGRATION.md`: arrow-only fair marginal and `L²` residual transport
  with explicit `hdecomp`/`hw`; harmonic fair scales and pointwise `qident`/`qadd`
  bounds with actual qident/error convergence still missing; terminal
  divergence-current probability summability with `qcur` as input; exact
  positive nonzero modes at arbitrarily large periods; fourth-moment completed
  clock occupation with spatial/unfinished/random-count inputs retained; and
  two exact obstructions to literal all-time `hnull` and to vanishing native
  escape on positive flat-star sectors. These are not counterexamples to the
  paper, proofs of changing-cell/physical-response statistics, or QIP/results.
- `SMX0OQWBB_INTEGRATION.md`: actual base corrector and omitted-dual operator bound,
  with residual identification, N4/N2 and changing-cell statistics open;
  conditional dyadic normalization convergence with explicit qadd/qident/log
  inputs; two-cutoff cell gauge without probability or centred-sign inputs;
  terminal current integrability without the linear qcur estimate; exact Poisson
  spatial/unfinished occupation tails without qgood; restricted flat-family
  flips without global invariance/positive-mass assumptions; and AE-completed
  projected covariation without a common predictable path or bracket limit.
- `SMX0T361C_INTEGRATION.md`: exact added-sign linear shear cancellation under E3,
  residual covariance defect, qfb terminal/bracket algebra, normalized trial control,
  regular/project bracket bridge and fourth covariance. E3 realization, residual
  matching, changing-cell tail/contraction, qcur and projected limits remain open.
- `SMX0URJY2_INTEGRATION.md`: exact added-sign linear shear cancellation under E3,
  residual covariance defect, qfb terminal/bracket algebra, normalized trial control,
  regular/project bracket bridge and fourth covariance. E3 realization, residual
  matching, changing-cell tail/contraction, qcur and projected limits remain open.
- `SMX0S4RGD_INTEGRATION.md`: trial-skew/residual comparison, persistent qcur
  obstruction, exact global-reversal barrier for mixed shear, two-cutoff massive
  estimate, changing-cell-free omitted tail convergence, completed regular
  covariation under reconstruction, and bracket convergence under projected limits
  plus a literal/projected defect. These remain conditional mechanisms; actual
  residual factorization, changing-cell statistics, qcur assembly, physical
  response and normalized bracket limits are still open.
- `SMX0OQWBB_INTEGRATION.md`: base corrector/omitted residual and completed projected covariation.
- `SMX0JO7MN_INTEGRATION.md`: native flip measurability and restricted-stratum
  mass convergence without flip equimeasure; fixed-mass physical-source and
  Laplace trace identities; fixed-cutoff tiled-cell reality; normalized
  changing-path cell-residual probability summability under retained inputs;
  CPST reflection/fibre non-identification; cumulative fixed-phase celiso; and
  arbitrary bounded stopped lag bounds under supplied right-version/version
  premises. No intended coherent realization, changing-cell statistic,
  physical response or corrected-path convergence is constructed.
- `SMX0G4ZWA_INTEGRATION.md`: restricted finite-cylinder flips and common-limit
  marked signs; cumulative raw/normalized fixed-phase matrix normalization;
  common-cutoff omitted tails; exact full/reversible gap identities and
  arbitrary-mass response transport; abstract spectral obstruction to a
  stand-alone reversible three-halves argument; arbitrary stopped-increment
  identities and corrected-real covariation plus Whitt reduction. None of these
  discharges changing-cell estimates, physical response, actual bracket
  convergence or full realization/QIP.
- `SMX0EMYPP_INTEGRATION.md`: actual finite-sector uniform-source identities,
  per-atom and Shannon-entropy bounds, maximal-colouring recovery, the common
  environment law and its balanced/both-zero-winding full convergence, one
  balanced-plane model, and the DCHLRR-to-radius and both-axis `hMinusEnergy`
  reduction. `RectangularTorusLimitInput`, maximal-entropy uniqueness and
  positive-log DCHLRR remain the three explicit sourced inputs. This closes no
  coherent-component, changing-cell, physical-response, process or QIP gate.
- `SMX0ARC3O_PHASE1_INTEGRATION.md`: compact-window convergence in probability
  for monotone diagonal bracket paths via a deterministic-limit/closed-set
  argument and exact grid error. It requires the actual pointwise bracket
  convergence and creates neither rates nor raw/corrected covariation.
- `HANDOFF_COMMON_TORUS_LIMIT.md`: exact reflected-counting, entropy and
  common-limit/reversible work order; explicit ray-Spinka uniqueness and DCHLRR
  inputs are retained. This work is not yet proof of the common limit or main
  theorem.

- `SMX08TMG1_INTEGRATION.md`: the actual stopped-walk-radius conversion and four
  conditional both-axis `hMinusEnergy`/`reversibleEnergy` clients, with the
  original balanced-plane/DCHLRR/mass-window premises intact. The independently
  reproduced counterexample rules out a constant-one metric shortcut. This is
  not a construction of the height law or physical small-mass response.
- `SMX0991ZQ_WINDING_AUDIT.md`: a balanced nonmaximal-complement witness at
  every larger even torus, preventing reuse of the sharp two-torus striped
  exhaustion; exact cardinal identities and an independent source/finite-count
  scope audit. Neither requested probability-one limit nor a nonzero-density/
  mixing premise is established, and finite counts are not extrapolated.

- `SMX06OR8N_INTEGRATION.md`: exact square-axis environment, normalized-height
  and unsigned physical-drift transport; an actual measure-preserving $L^2$
  transpose unitary; reversible/full-resolvent transport under their respective
  generator hypotheses; and conditional both-component reversible logarithmic
  windows on a supplied balanced-plane model. Full-plane log-height statistics,
  DCHLRR inputs, physical small-mass response, changing cells and QIP remain open.

- `SMWZRQHOG_INTEGRATION.md`: grouped physical-component cumulative fourth
  moments and linear complete old/new absolute-band bound with inverse-third-
  log weighted summability, and exact reversible zero-mode/projections with
  an explicit failure of the unprojected derivative-window shortcut. All
  physical-response, projected-current and changing-scale premises remain.
- `SMWZRQHOG_FIRST_INTEGRATION.md`: unconditional diagonal Green lower window;
  conditional reversible/physical response reductions retaining covariance and
  dual-skew gaps; exact observed bracket-BV/mixed-lag identities; exact
  width-two probabilities and growth; volume-changing conditioning separation;
  and non-stoppingness of the literal arrival count. None of these closes the
  common plane realization, lower-response or normalized-process convergence.
- `SMWZP5SRS_INTEGRATION.md`: the genuine physical next-choice observable and
  almost-everywhere càdlàg observed-arrival assembly; explicit unequal-scale
  band joint budgets and weighted residuals under retained statistics;
  exact nonperiodic covariance/Green and finite-range upper response windows;
  exact larger-transverse width-two enumeration with balanced probability
  uniformly at most $1/2$ on every even size at least four. None of these
  results discharges the common intended realization, lower-response or
  dual-skew bounds, corrected-process normalized convergence or QIP.
- `SMWZNRTNP_INTEGRATION.md`: exact full-kernel projectivity and
  normalized process/bracket law; nonperiodic box-Cesàro zero mode and zero
  invariant observable; native absolute-band quadratic rate and inverse-
  fourth-log summability; nonempty ordered two-row slices with floor 1/9.
  No intended two-dimensional plane, small-mass logarithm or continuous/QIP
  process is asserted.
- `SMWZLU87A_INTEGRATION.md`: unconditional finite-cutoff native joint
  moments; exact period-four source and bounded response; arbitrary-finite
  observed-arrival process and compensated-square martingales; exact N×2
  balanced enumeration. No cutoff-uniform rate, nonperiodic response,
  continuous-time/coherent process or full rectangular realization is claimed.
- `SMWZJ0CDN_SM_WZKAE7N_INTEGRATION.md`: a finite two-period predictable
  martingale and compensated square on the actual finite observed kernel;
  explicit old-minimizer absolute-face conversion; sharp actual two-torus
  slices; exact periodic low/dyadic source bounds and response-amplitude
  floors. Each has explicitly bounded scope. No all-arrival process, uniform
  rectangle realization, small-mass logarithm or QIP conclusion is claimed.
- `SMWZJ0CDN_INTEGRATION.md`: absolute-face L2 reduction for the complete
  old-minimizer band source; evaluated unequal-cutoff finite-orbit mixed-input
  obstruction; conditional coherent rectangular common-law and centred-height
  transport. No absolute-band smallness, changing-cell statistical estimate,
  unconditional intended realization, physical response or QIP is claimed.
- `SMWZH0EHE_INTEGRATION.md`: full four-face weak-(1,1) endpoint with AE
  genuine-corrector dictionary; massive band correction/residual/polarization
  stability preserving B/B_F and integrability; capped current-holding and
  unfinished/mixed brackets with nonzero normalized clients. No changing-cell,
  continuous normalized/FCLT, small-mass or QIP conclusion is claimed.
- `PIVOTAL_GATES.md`: prioritized contracts for coherent realization,
  changing-cell/small-mass response, continuous compensated process and final
  assembly. This is a work order, not a proof-completion assertion.
- `SMWZFLIB6_ASSEMBLY_INTEGRATION.md`: actual normalized four-torus strict
  flux/weak-equator obstruction; full massive-primal/polarization and matched
  residual identities with a nonempty client; conditional residual-gap moments
  on the original observed history-conditioned spatial kernel. No scale-decay,
  physical response, spatial independence or QIP closure is claimed.
- `SMWZFLIB6_INTEGRATION.md`: the two literal augmented B1A1 gradient
  rows with both wnorm and HasWeakType mass-uniform bounds, and a nonzero
  two-torus unit-L1 client. The full weak vector, B1A2/B2A1 and singular-
  kernel transfer are not thereby proved, nor are the main paper's conclusions.
- `SMWZENACD_INTEGRATION.md`: literal residual-current obstruction;
  absolute-datum complete band-forcing comparison; two-scale equator/current;
  arbitrary finite ordered clock paths; finite observed clock/choice kernels;
  augmented massive-resolvent defect; and a conditional same-law centred-height
  variance bridge. None proves physical response, changing-scale contraction,
  omitted-tail smallness, discrete Mikhlin, optional stopping, DCHLRR/winding
  inputs, E1, QIP or thm:main.
- `SMWZDO27Z_INTEGRATION.md`: bounded-carrier Poincare/direct dual
  estimates, exact changing-normalization defect/current identities, ordered
  three-block whole-path clock law and a constant-field complete-band-forcing
  obstruction. None supplies hEnergy, changing-cutoff equator control, actual
  band smallness, an arbitrary n-block/optional-stopping law or QIP.
- `SMWZBYIP3_INTEGRATION.md`: countable disjoint-union independence,
  summable-limit void probability, raw/normalized fourfold mean-cell blocks,
  exact skew-band coercivity and a direct mass/omitted-stream dual budget.
  Band-smallness, full massive response, changing-cutoff defect decay and the
  physical process/QIP conclusions remain unproved.
- `SMWZ9QLA3_INTEGRATION.md`: literal bounded tiled potential and
  finite-cutoff hU4, integrable successor-gradient response, exact cumulative
  mean-cell pressure/inverse-flux correction, and finite-block clock
  independence/product Poisson laws. No infinite-cutoff identification, matrix
  ordering, response asymptotic, arbitrary-Borel PPP or QIP is claimed;
- `SMWZ7AI10_INTEGRATION.md`: bounded augmented-cell covariance,
  observable measurability and fourth-gradient statistics; full cumulative
  raw/normalized excess; joint-carrier N2 and phase N4 at a common cutoff; the
  rate-two whole-residual product law and strict-prefix independence, with an
  exact one-interval Poisson law. Tiled U4, bounded/phase response,
  multi-interval increments and actual real-path-prefix independence remain
  outside the accepted scope;
- `SMWZ6BCUU_INTEGRATION.md`: positive-cutoff raw/multiplicity moment
  dictionary and nonzero client, joint phase-carrier native cutoff and omitted
  increments, finite-range native-budget response assembly with exact carrier
  obstruction, and the literal successor-corrector system/massive polarization.
  E3, cumulative `celiso`, direct bounded/phase response and scale-dependent
  defect control remain outside this proof scope;
- `SMWZ4O153_INTEGRATION.md`: actual phase-joint Poincare and
  massive-primal statistics, precise legacy-only equality with `celmass2Primal`,
  residual current/seam/transverse assembly, and native raw/normalized
  multiplicity with the exact cutoff-zero dictionary. Overlapping Poincare
  proofs are retained only as independent cross-checks. Positive cutoffs,
  `d≤1`, physical response and changing-scale/QIP conclusions remain open;
- `SMWZ36K25_INTEGRATION.md`: actual fair-phase evaluation of the direct
  residual defect, matched zero-boundary `celener` with explicit `d≤1`, and
  exact two-axis seam/transverse residual decomposition. These retain the
  `-2<p,q>` term and original product law. They prove neither strict residual
  positivity, changing-scale smallness, E1 nor plane-law QIP;
- `SMWZ230ND_INTEGRATION.md`: actual fair Young, duality and
  zero-trial bounds, the fair native normalized diagonal matrix and the exact
  matched-axis joint-cell `2*s+s*d/2` and `s*d/2` identities. The actual
  `-2<p,q>` term is retained. These are finite normalized-cell statements,
  not scale-uniform smallness, E1, changing-cell contraction or plane-law QIP;
- `SMWZ10KWN_INTEGRATION.md`: complete-index saturated-field covariance,
  native fixed-band scalar pp/qq blocks and the full `sbar`/`d` diagonal
  normalization, with duality signs and a positive normalized-energy client.
  This is not numerical asymptotics, changing-scale `celiso` or plane-law
  realization; two overlapping covariance proofs were retained as independent
  checks only;
- `SMWYZZR70_INTEGRATION.md`: fixed-band mixed cancellation and one-phase
  positivity/product bounds, same-marked scalarity criteria, and evaluated
  four-observable fair response with exact local residual transport. No full
  same-marked field covariance, numerical source response or scale estimate
  is supplied;
- `SMWYYLH49_INTEGRATION.md`: constructive proof of the previously retained
  `hfair` compatibility, with an off-diagonal fixed/reindexed phase identity
  and a nonzero augmented-law client. Three proof packages were replayed,
  with one canonical package integrated;
- `SMWYWDXRF_INTEGRATION.md`: exact native shear with nonzero finite clients,
  adjacent-dyadic Young comparison, and an explicitly augmented transposition
  construction with `hfair` still retained;
- `SMWYV7HTP_INTEGRATION.md`: direct residual defect, actual positive-energy
  dyadic client, and conditional scalar residual corollary, registered through
  `AEChangingCellResidualDirectDefectAudit` with its own gate/hash records;
- `SMWYSYL0N_REVIEW.md`: four bounded independently checked review bundles,
  the raw/ordered/zero-winding distinction and Whitt/verification corrections;
  these reviews establish no new main mathematical fragment;
- `PROOF_BLUEPRINT.md`: detailed source-faithful chain from Gibbs/component
  statistics through changing cells to response, quenched tightness and
  covariance, with the required formulas and retained hypotheses;
- `SMWYNA2VV_INTEGRATION.md`: direct unphased moments, two-cell fair-phase
  residual gluing and exact diagonal-arrow Doob-grid brackets;
- `SMWYKYR97_INTEGRATION.md`: phase-mean/odd decomposition and budgets,
  sharp winding-conditioning gates, direct local residual dictionary, and a
  deterministic covariation segment on diagonal-arrow data;
- `SMWYISXFI_INTEGRATION.md`: a literal level-zero cumulative-phase
  obstruction, the exact four-torus signed-sector law, covariance transport
  between original and fourfold cell responses, and conditional all-axis
  covariation with pathwise local bounded variation;
- `SMWYHNISK_INTEGRATION.md`: phase-blindness of the scalar-promotion
  interface, exact two-torus flat-sector masses, finite-stratum Hermitian
  covariance and a nonzero fourfold AE mean-cell client;
- `SMWYFGAM2_INTEGRATION.md`: same-law conditional signs, AE mean-cell duality,
  phase-zero N2/N4 and projected moment bounds;
- `SMWYEPGK3_INTEGRATION.md`: conditional four-block mean-cell assembly, weighted phase N4, finite parents and diagonal compensators;
- `SMWYAACAG_INTEGRATION.md`: joint coherent-sign transport, phase cutoff
  dictionary, scalar hN4, square-cell hU4 and the scalar-promotion obstruction;
- `SMWYBBVKF_INTEGRATION.md`: finite flips, phase N2, mean-cell duality and
  conditional diagonal convergence;
- `SMWYCO4JC_PHASE_INTEGRATION.md`: projected joint-natural compensation,
  restricted flat-sector limiting flips, nested parent geometry and phase L4;
- `QIP_STRATEGY.md`: current critical path and distinctions between stages;
- `DEPENDENCIES.md`: chronological provenance record;
- `QIP_CONDITIONAL_TARGET.md` and `QIP_EXTERNAL_REMAINING.md`: retained
  conditional programme and the status of cited mathematical inputs.

Use the declarations in the current source, not historical descriptions of
work in progress, when selecting a target.

### Labels

- **Available:** a Lean declaration exists, with exactly the object and
  hypotheses described. It is not automatically a proof of the corresponding
  manuscript result.
- **Partial:** a meaningful checked mechanism exists, but its intended
  physical instantiation or later argument remains open.
- **Open native:** paper-specific mathematics still required; it must not be
  inserted as an informal axiom merely to finish the formalisation.
- **Cited input:** a named published theorem whose literal hypotheses and
  application to this model must be checked. Being named in the manuscript
  does not itself provide a construction of that theorem in Lean.
- **Planned interface:** a proposed declaration name, not yet an existing
  theorem. Its mathematical content may not be weakened for convenience.

## 1. Current reuse map: what not to prove again

The following distinctions are especially important for selecting new work.
Every item remains bounded by its stated premises and does not solve the
principal target by itself.

### E1, physical components, signs and parent/external geometry

| Available now | Scope that must not be overstated |
|---|---|
| `NativeJointComponentDLR` | Finite flip-word transport proves the coherent E3 observable law from all per-seed native `MeasurePreserving` flip hypotheses on one model, including duplicate marked components. It does not construct that flip family or independence of geometry. |
| `FiniteComponentFlipDLR` | Whole-period flat-family flips preserve their conditional finite law. A single native `boundedComponentFlip` is **not** measure-preserving on any nonzero even zero-winding torus lift. The proof uses heights -1 and 1 at period translates; this is not a counterexample to a limiting full-plane law. |
| `NativeFlatFamilyLimitFlip` | On a real zero-winding weak cluster, native flip preserves the restriction of the law to a full flat-family sector. The proof uses local continuity and residue-unique finite windows. Normalization additionally needs positive sector mass. Arbitrary non-flat families, all-seed hflip and intended E1 remain open. |
| `BalancedDiagonalUniformity` | One rectangular-size-independent conditional slice floor gives `1-(1-ε)^(2*(k+1)) ≤ evenTorusVerticalPeriodProbability k`, hence the full even-square limit with a separately supplied raw rectangular limit. Columnwise floors give only an accelerated diagonal. No uniform slice family or raw rectangular limit is constructed. |
| `NestedParentExternalBoundary` | FiniteParentExternalBoundary now orders active interiors at one face to derive strict parent edges, no-between and uniqueness, with sign reversal and a genuine three-layer nonempty measured client. Raw versus origin-normalized potentials retain their distinct gauges. This is finite/local machinery, not full-plane E4, DLR or a radius law. |
| `orientedComponentPotential` and the source/normalized flip identities | Signed potential has the exact `componentForm s` gradient, finite support and exterior normalization. Source uncentred difference is `2χ`; native origin-normalized difference is `2(χ(z)-χ(0))`. Do not drop the nonzero origin gauge. |
| Radius/crossing, nesting and finite conditional-support modules | Actual statistical probability estimates and simultaneous AE full-plane laws remain inputs. Local circuit existence, raw Jordan inclusion or conditional shapes do not supply the required radius tail, arm exponent, protective shell or entire family of parents. |

### Cell estimates, covariance and physical response inputs

| Available now | Scope that must not be overstated |
|---|---|
| `CellDirichletSobolevL4` and `NativeTiledTrialU4` | Two-coordinate telescoping, zero-boundary Poincare, offset averaging and constant-datum comparison prove actual square-cell `hU4`. The explicit nonnegative constant is `4*correctorGradientConstant` in the response client. `hN2`, `hN4` and `celiso` remain separate client inputs. |
| `NativeN2DyadicBudget` and `NativeN4DyadicBudget` | These discharge scalar hN2/hN4 shapes at common dyadic scales under the real crossing-arm/radius interface and cumulative cutoff dictionary. Geometric inputs and changing-field dictionary are not created by the algebra. |
| `NativePhaseCumulativePathDictionary` | Arbitrary-path endpoint identities hold at both checkerboard phases, including the negative-x, negative-y and diagonal paths. The phase field is covariant under the checkerboard action. It does not identify a scalar four-face promoter by itself. |
| `NativeUnphasedPromotionObstruction` | Even covariance plus agreement at the origin and one odd face forces agreement of a promoter with the original unphased field everywhere. This precisely exposes why the previous scalar four-face promotion route cannot avoid odd covariance. |
| `NativePhaseCumulativeN2Bridge` | Actual Environment×Phase L2 omitted increments use both phase anchors and all three paths. The shared unit-datum bound is `160*dyadicIncrementSecondFactor*(s*d+s⁻¹)` for β≥14. The factor 2 comes from two translated origin tails. |
| `NativePhaseCumulativeN4Bridge` | Actual phase L4 residual has the same path/anchor data and exact `‖T‖⁴ = (‖v₀‖⁴+‖v₁‖⁴)/2` averaging. The bound is `2*nativeShiftedTailBound4` for β>18. Literal three-face omitted increments are constructed; the weighted budget is in the following NativePhaseN4DyadicBudget result. |
| `NativePhaseN4DyadicBudget` | Three literal L4 omitted norms give `3*(2*nativeShiftedTailBound4)`, with the derived budget `(9216/ν)*K²`; the shared unit-datum N2 has constant `160F`. All β>18/geometric/dictionary inputs remain. The new phase coefficient is not identified with scalar `celmass2N4` or its physical response: the augmented covariance/dual-residual dictionary remains open. |
| `AEChangingCellResidualDirectDefect` and `AEChangingCellResidualDirectDefectScalar` | Direct two-axis centre response minus exact datum pairing, with a strict positive local-energy client and a conditional `s*d/2` corollary. No η, 64-fold orbit cap, constructed scalar evaluation, full `celiso` or physical response is supplied. |
| `AEChangingCellResidualConstantShear` | Exact native celgaug conversion for coarse and centre responses, preserving the direct datum pairing at nonzero sheared data. Its actual finite-orbit client is not transpose-invariant and gives no scalar-cell evaluation. |
| `AEChangingCellResidualDirectDefectCutoffComparison` | Finite-range residual difference for two saturated actual bands on one law, with the exact Young constants. Adjacent bands are componentwise disjoint and use one hfinite. Mixed cancellation, a cumulative full-cutoff identity and summable control remain open. |
| `AEChangingCellResidualDihedralModel`, `...Comparison` and `...Client` | Explicit dihedral/reversal average with transported AE finiteness and affine seed reindexing. Fixed-phase transposition is proved, not mistaken for equal bands. The subsequent translated-fair-phase reconstruction discharges `hfair` for this family. Original-law full celiso and scalar evaluations remain open. |
| `AEChangingCellResidualDihedralFourBlock` | Fixed-band four-by-four response with zero mixed blocks by reversal and arbitrary-data fair conversion for a reindexed transposed marked representative. Same-marked covariance remains a separate criterion, not a consequence of the conversion. |
| `AENormalizedMeanCellFixedBand` and `...Scalarity` | Actual fixed-band matrix is symmetric and nonzero, with both mixed blocks zero, `qq00>0` and `pp00*qq00≥1`; pp/qq scalarity is exactly equivalent to explicit same-marked reflection/transpose covariance on native axes. Neither scalarity nor that covariance is asserted. |
| `AESaturatedFairMeanCell` | Four-observable fair four-block with explicit half-two-axis-trace pp/qq coefficients, reversal-cancellation, positive qq and exact local energy/`F-R` transport retaining `-2⟨p,q⟩`. No same-mark scalarity, numerical response, changing-scale defect or QIP conclusion. |
| `AESaturatedSameField` and `AESaturatedFixedBandNormalization` | Complete all-odd seed saturation at a fixed scale determines the band by proof irrelevance; the actual oriented primitives, zero gauges, finite-component fibres and radius interval are stable under reflection/transposition. The native fixed-band matrix has the literal `sbar`/`d` diagonal shape, with `d≥0`, positive flux coefficient and `ν≤sbar`. It is not the changing-cutoff theorem, a numerical response or a construction of the intended plane law. |
| `AEFairMeanCellDuality`, `AESaturatedFairNormalization` and `AESaturatedFairPhysical` | Actual fair Young/duality/positivity and zero-trial normalization; fair native matrix `diag(sbar(1+d/2)I, sbar⁻¹I)` on a complete saturated AE band; exact matched-axis `2*s+s*d/2` and `s*d/2`, including the `-2<p,q>` term. These are finite-cell identities, not scale-smallness, E1 or physical response. |
| `RawComponentConditionalMoments`, `NativePhaseAugmentedBoundedBridge`, `NativeCelmass2ResponseAssembly`, `NativeSuccessorCellCorrector` | Exact positive-cutoff multiplicity excess, literal joint phase-carrier/native path $L^2$ tails, conditional native-budget response plus finite-range replacement obstruction, and successor minimizer Euler equations/integrated massive polarization. E3, canonical cumulative `celiso`, direct bounded operator and changing-scale/physical response remain open. |
| `NativeAugmentedBoundedCellTrial/Response`, `RawCumulativePhysicalComparison`, `NativePhaseAugmentedN2DyadicBudget`, `WholeResidualStrongMarkov` | Literal bounded-cell covariance/measurability and integrated fourth-gradient bound; cumulative cross-band covariance and nonnegative diagonal excess; joint N2 plus phase N4 budgets at one cutoff; full post-straddle exponential future and strict-gap-prefix independence. No tiled hU4, response assumption, multi-interval independent increments or QIP conclusion. |
| `NativeAugmentedBoundedTiledTrialU4`, `NativeAugmentedSuccessorResponse`, `RawCumulativeMeanCellCorrection`, `CanonicalFiniteUnionJointLaw` | Literal bounded tiled L4/hU4; arbitrary-tilt mixed-gradient integrability and successor Euler systems; bounded raw/normalized exact pressure/flux correction; independence and exact product laws on arbitrary finite disjoint clock unions. No infinite-cutoff link, matrix ordering, physical response or all-Borel PPP conclusion. |
| `CanonicalCountableUnionJointLaw`, `RawCumulativeMeanCellDihedral`, `NativeSuccessorBandCoercivity`, `NativeAugmentedBoundedDirectDualBudget` | Independence of countable disjoint interval unions with exact void law; cumulative fourfold blocks; coercive gradient/residual estimates; direct mass and omitted-stream dual bound. No full HasIndepIncrements, small band forcing, matrix order or physical-response conclusion. |
| `NativeAugmentedBoundedDirectPrimal`, `ChangingScaleDefect`, `CanonicalOrderedFutureBlockLaw`, `BandForcingIncrementObstruction` | Bounded Poincare and direct mass/dual bounds; old-normalization defect and current correction; whole-path past/middle/future law; exact nonzero source with zero increment budgets. Statistical hG/N4/N2, hfinite and unit-rate conditions remain explicit; no full hEnergy, changing-scale contraction, actual band forcing or QIP. |
| `NativeAugmentedDirectResidualObstruction`, `BandForcingAbsoluteDatum`, `ChangingScaleEquatorTwoScale`, `CanonicalOrderedWholePathRecursion`, `ObservedFiniteSegmentLaw`, `AugmentedResolventDefect`, `E1BothWindingHeightVariance` | Exact residual-current counterexample and sharp finite-cell forcing estimate; exact equator/current dictionary; arbitrary ordered clock blocks; prefix-conditioned finite observed kernel; two-sided Green resolvent and defect; conditional same-law centred height-variance bounds. Every statistical/equator/DCHLRR/winding premise remains explicit; none of the main theorem or QIP is discharged. |
| `NewB1A1WeakOneTransference` | Weak-(1,1) row bounds at every positive mass for east/diagonal B1A1 first-corrector kernels on the actual augmented carrier, with finite constants and nonconstant client. No full weak vector, other kernel family, physical response or QIP. |
| `ChangingScaleActualStrictFlux`, `AESaturatedFairEnergyAssembly`, `ObservedFiniteSegmentMoments` | Exact numerical normalized-cell flux/current mismatch and positive equator; signed polarization, doubled residual and Cauchy energy estimate; finite observable-gap compensated first/second moments. Finite scopes, hfinite/symmetry/bounded-input and positive-stratum premises all retained; no changing-scale asymptotic, full physical response, tightness, E1 or QIP. |
| `NativeAbsoluteBandJointMoments`, `RowBandSmallMassSpectrum`, `ObservedFiniteSegmentPredictableFinite`, `NativeBalancedTwoRow*` | Finite-cutoff integrability with full old residual; exact period-four source and bounded response; arbitrary-finite martingales with actual spatial histories; exact fixed-transverse balanced probabilities. Cutoff statistics, nonperiodic response and continuous-time coherence remain open. |
| `ObservedFiniteSegmentCoherence`, `CumulativeNonperiodicCesaro`, `NativeAbsoluteBandStatisticalRate`, `NativeBalancedOrderedTwoRow` | Exact kernel/coefficient projectivity; nonperiodic zero-mode control; native absolute-band quadratic rate and weighted summability; nonempty two-row ordered slices with floor 1/9. Unified plane statistics, small-mass/Schur inputs and physical continuous-time convergence remain open. |
| `NativeAbsoluteBandResponseRate` and `ObservedPhysicalCadlag` | Every literal level/new absolute face pair remains explicit, preserving the full old-minimizer datum and physical $2\lambda$ coefficient; weighted residuals follow under retained statistical inputs. A canonical genuine next-choice coefficient yields finite martingales and an AE càdlàg real-time profile, with the actual clock marginal. No unweighted contraction, lower response, full corrected-process adaptation, bracket limit, tightness or QIP. |
| `NonperiodicWalkEnergy`, `NonperiodicEvenLiftResponse`, `NonperiodicFiniteRange`, `NonperiodicGreenLog`, `NonperiodicResponseLogWindow` | Actual augmented covariance/Green identity, finite $(2R+1)^2$ box and uniform $4(1+\log(1+\mu^{-1}))$ Green cap. Phase-even normalization yields finite-range upper physical response windows, not a lower square-root logarithm, dual-skew bound or scale-uniform rate. |
| `NativeBalancedWidthTwo*` | Literal marked transfer trace gives exact balanced cardinality for every positive even width-two transverse size and the upper probability bound $1/2$ at every even transverse size at least four. Clients: $10/18=5/9$, $50/114=25/57$, $322/858=161/429$. Not a square/rectangle limit, floor, winding/mixing coefficient or plane realization. |
| `NativeAbsoluteBandKhintchineRate` | Exact $(1,2^N]$/native-level dictionary plus physical-component Khintchine gives cumulative fourth moments $O((N+1)^2)$, then linear complete absolute-band growth and inverse-third-log weighted sums. The full old-minimizer, mixed terms, physical $2\lambda$, E3/radius/crossing and channel integrability hypotheses are preserved. No unweighted smallness, response or actual intended realization. |
| `ReversibleZeroModeWindow` | Exact scalar kernel formulas, unprojected-window failure at $(K\|V\|+1)^{-2}$, and projection off the unit joint $S,A$ kernel with projected window/operator estimates retained. The evaluated constant-mode failure is not a `D.phi` window or a small-mass response. |
| `NonperiodicGreenLowerWindow` | The diagonal Green lower log window is unconditional; physical reversible/response corollaries retain nonnegative covariance, reversible energy and dual-skew control. Checkerboard negative covariance must not be discarded. |
| `ObservedFiniteSegmentPredictableTwoPeriod`, `NativeAbsoluteBandConversion`, `NativeBalancedSliceSharpTwo`, `PhysicalDyadicSourceBand` | Genuine two-period compensated process; explicit absolute-face old-minimizer datum cap; sharp finite two-slice probability 1/3; complete periodic dyadic source estimates. Next-choice/arbitrary-arrival synthesis, joint-band statistical smallness, size-uniform realization and small-mass response remain open. |
| `NativeAbsoluteBandResponse`, `ChangingScaleActualMixedObstruction`, `NativeRectangularCoherentRealization` | Literal absolute-face second-moment control of the complete old-minimizer source and physical successor responses; nonzero actual mixed-scale finite-orbit inputs; conditional common rectangular law for balanced/zero-winding and centred-height transport. Band smallness, all raw/mixing/radius inputs and main response remain open. |
| `FullVectorWeakOneOne`, `NativeMassiveBandResponse`, `ObservedFiniteSegmentCappedLag` | Full PiLp 1 weak-(1,1) and actual representative endpoints; successor band massive/residual stability; exact holding-capped/unfinished/mixed compensation. Absolute-band smallness, glued-current statistics, multi-arrival predictable bracket and FCLT remain open. |
| `AESaturatedFairLocalStatistics`, `AESaturatedFairLocalMass`, `NativePhaseJointMultiplicityDictionary` | Normalized zero-boundary potential and massive-primal estimates, legacy-law-only exact dictionaries, full residual-current assembly and native cutoff-zero raw/normalized equivalence. `d≤1` remains an input; no positive-cutoff promotion or physical response is proved. |
| `AESaturatedFairResidual`, `AESaturatedFairCelener` and `AESaturatedFairResidualSemantics` | Evaluated actual fair residual `ν∫z_i² ≤ sd/2`; matched finite-cell `celener` conditional on `d≤1`; exact seam/transverse identities `ν(R_i+S_i+T_i)=sd/2`. No positive-residual example, changing-scale asymptotic or QIP. |
| `NativeMeanCellDuality` | Cell energy expansion and celdual give mean Young, `ab≥1`, nonnegative defect, positive inverse-flux coefficient and `sbar≥ν` under explicit four-orbit coarse integrability. Reflection/transposition scalarity proves the pp/qq normalization. Its empty-band client only tests the constant normalization. |
| `Celmass2LocalStatistics` and finite-cell duality/Poincare tools | Local potential, gradient, primal and residual-current consequences of a fixed-datum `celiso` are available. These are not `celshort`, `celwide`, `celall`, full changing-field `celiso`, or a small-mass response theorem. |

### Continuous-time process, bracket and tightness tools

| Available now | Scope that must not be overstated |
|---|---|
| Actual clock/count increments, continuous corrected paths, completed/unfinished arrival decompositions and joint-natural conditional identities | These supply probabilistic representations at prescribed times and ordered pairs, not arbitrary spatial stopping independence or normalized covariation. |
| `CorrectedNaturalProjectedHermitianCompensator` | `B_ij(t)=E[O_ij(t)|N_t]` is strongly adapted at fixed times, pointwise-integrable and zero initially. `V_i conj(V_j)-B_ij` is a genuine joint-natural martingale. The completed/holding residues remain in the all-count proof. |
| Projected Hermitian increment and normalized grid identities | Ordered conditional increments are conditional literal physical-occupation increments, without requiring mixed-occupation adaptedness. A separate version is chosen for each deterministic time: this is not common predictability, càdlàg local BV, a mesh limit or normalized convergence. |
| Corrected-natural optional sampling, stopped-process UI, class-DL and countable stopping-window moment bounds | Exact bounded-horizon controls, with explicit hypotheses. The common terminal fourth budget is not lag-small, does not cover every uncountable stopping rule and is not an Aldous modulus. |
| `CorrectedNaturalContinuousOccupation` and conditional continuous/local-variation occupation versions | These versions need genuine prefix reconstruction and null-visibility hypotheses. The first-prefix collision after a nonzero corrector and enlarged/null-completed filtrations are separate unresolved issues. Do not assume a strong predictable literal product compensator. |
| `CorrectedNaturalRawExitVisibility` | Raw exits are visible for a prescribed zero-corrector/constant-drift path reconstruction. This is not generic nonzero-corrector visibility, an escape probability or a growing-ball corrector maximum. |
| `ScaledSquareIceArrivalMeasurability`, càdlàg accelerated paths and J1 corrector-removal interfaces | Strong path measurability and fixed-time/J1 reductions are checked. They are not tightness, a weak limit or covariance convergence. |
| `WhittContinuousBracketJump` and the corrected Brownian application schema | A supplied continuous covariation discharges only the Whitt bracket-jump premise. The actual covariation, its regularity and deterministic convergence still remain. |

### Multiplier, multiplier-dependent moment and analytic tools

| Available now | Scope that must not be overstated |
|---|---|
| Fejér circle/axis approximation and finite-support transference | Smooth summable examples have explicit operator approximation. They do not instantiate the singular nonperiodic symbol, discrete Mikhlin or augmented action transference. |
| `SingularSheetRawConvolution` and reciprocal weak-(1,1) toolkit | There is a formula on the native raw `L²` domain and an exact weak-(1,1) endpoint on integer/counting L¹. It is not an L¹ strong bound or a phase-compatible norm theorem. |
| Raw/phase cutoff dictionaries and exact mismatch witnesses | Those computations identify where compatibility contributes and exactly where finite cutoffs differ. Derive any required norm approximation from them; existence of a dictionary alone is not transference. |
| `WienerSummableObstruction` and distance-π refinements | Summable approximants cannot converge in the intended raw operator norm. Do not spend another direction repeating a raw summable/norm-closure proof. This does not refute all non-summable or alternative phase-side routes. |
| Finite torus/full-plane Green–Kubo formulas, Schur variation budgets and Tauberian assembly | Genuine bridges reduce moment targets to the physical small-mass response with specified constants. They do not establish a logarithmic response, nonperiodic spectral identification or small-mass concentration. |

## 2. Mathematical constraints and rejected shortcuts

These rules prevent repeating actual false or inadequate claims.

1. **One actual model.** E1, sign/geometry, radius laws, cell statistics and the
   QIP process must be simultaneous on the intended plane model, not transported
   between arbitrary stationary measures chosen separately.
2. **No universal strong all-environment band data.** With unbounded genuine
   components that marked carrier is uninhabitable; use the genuine AE phase/
   band interface. Do not prove an AE statement by committing to an empty band.
3. **No independence from conditional signs.** Independent symmetric component
   signs conditional on geometry do not imply independent component geometries,
   Gaussian/Wick identities or free-fermion contraction. Square ice is not on
   the appropriate free-fermion slice.
4. **Do not rename finite or conditional constructions.** An arbitrary torus
   cluster is not the prescribed balanced full-sequence limit; a single nested
   example is not global E4; a fixed-grid law is not a predictable continuous
   covariation; explicit hceliso is not entire four-block celiso.
5. **Respect the fixed-torus counterexample.** A period-residue flip is not a
   native single-seed flip globally. Use a limiting restricted-law argument
   with positive/clopen conditioning denominators, or establish another true
   mechanism.
6. **Scalars and phases are different objects.** The scalar omitted-face
   consumer does not automatically become valid after replacing it by the new
   phase coefficient. Prove the physical dictionary and norm/covariance
   compatibility before claiming a physical response using the phase bounds.
7. **Preserve boundary/gauge conventions.** The uncentred source potential and
   origin-normalized flip differ by `χ(0)`. Zero-mean or gauge-uniform cell
   bounds are not valid without specifying a gauge section or the same cell
   boundary construction as the paper. Schur correctors are nonlinear in cell
   height.
8. **Do not discard residuals.** The joined-cell coefficient-128 recurrence
   retains baseline/source/boundary terms; dropping them can reverse an
   inequality (the existing counterexample produces `8196 ≤ 4600`). The
   translated residual-majorant gap shows why a source-independent cap is not
   available.
9. **Rejected weighted-norm transport is withdrawn.** Multiplying by signs is
   not generally an isometry for the `R_λ`-weighted resolvent norm. Any idea
   relying on such a comparison must be re-proved at its actual source rather
   than resurrecting the withdrawn estimate.
10. **The original finite orbit is not transpose-invariant.** Do not infer full
    transpose/fourfold scalarity from a constant-stream or one-orbit example.
    The intended `celiso` square symmetry and normalization must come from the
    actual phase and DKKLM orbit law.
11. **Do not confuse sufficient with necessary conditions.** A windowed
    spectrum estimate, positive finite-mass bound or deterministic scale
    window can be useful without proving the whole logarithmic response.
12. **Examine zero/default cases manually.** Positive conditioning masses,
    source integrability, true sums, convergence of random series and normal
    distribution of Brownian limit moments are separate obligations; Lean's
    notation does not establish them automatically.

## 3. Dependency-respecting route

1. Supply the raw rectangular/DKKLM limit interface and construct the intended
   E1 law. Use either a genuine size-uniform diagonal-conditioning estimate or
   the separate infinite-volume DLR/ergodic-uniqueness argument; neither
   ordered cylinders nor compactness supplies the full positive-even balanced
   sequence. Independently identify a full **both-zero-winding** limit to that
   same law before transferring DCHLRR.
2. Establish simultaneously the corrected `CoherentE3Input`, E4/E5 nested
   parents, actual radius/crossing traps and changing-cell dictionary on that
   model, using one common AE finiteness witness. Legacy unrestricted E3 and
   fixed-torus flip invariance are not available for this construction.
3. Finish the actual mean-cell statistics, multiplier/field bridges and
   changing-cell scale sequence `celiso/celdec/celshort/celwide/celall`.
4. Convert the native cell/cutoff and spectral bounds into the physical
   small-mass response. In parallel obtain correct changing-cell qerr/qjump/
   bracket statistics with a common normalization.
5. Build a common augmented raw/environment filtration and a common predictable
   local-BV covariation on it, including the compensated-product martingales;
   do not assume the disproved generic corrected-prefix reconstruction. Prove
   the deterministic normalized bracket and process-jump conditions.
6. Instantiate Whitt on the actual augmented, path-dependent compensator and
   filtration. The current deterministic vector `H` does not encode the
   occupied-time correction. Whitt proves tightness internally once its inputs
   hold; a native re-proof or alternative Aldous route must prove that internal
   tightness explicitly. For raw-path conversion, prove growing-ball correctors,
   the $n$-then-$L$ escape localization and Slutsky removal; a second
   independent raw-tightness proof is not then required.
7. Obtain arrow-AE quenched J1 convergence by removing offsets/phases, and
   annealed J1 convergence from the existing strong-measurability transport.
   Obtain the identity covariance **separately** by direct corrected terminal
   moments and residual $L^2$ removal, generalized to the changing augmented
   family. Terminal-product UI is an optional alternative, not a further
   requirement of this direct route.
8. Independently, feed the Green–Kubo identity and two-sided physical response
   into the proved Tauberian transfer to establish MainMomentStatement and
   then the main theorem. Neither target is a corollary of the other merely by
   restating their definitions.

## 4. Native work orders

### O1 — Intended model, DLR flips, signs, parents and radius laws

**Status:** partial; there are useful finite and sector-restricted limiting
laws, but no same-model full-plane E1/E3/E4/E5 package.

Retain the compactness, torus/rectangular convergence, component geometry and
fair-sign transports already available. In particular, the new flat-family
limiting theorem is a genuine restricted native-flip result, not a global
invariance claim, and the nested parent example uses actual Jordan interiors,
not sup-norm substitutes.

Open work:

1. supply the raw rectangular torus limit and construct the prescribed even-
   square balanced probability limit at the same law, with lattice isometries
   and normalized height/arrow marginal; separately identify the full both-
   zero-winding limit required for the DCHLRR transfer;
2. construct a genuine size-uniform slice/floor estimate, or exchange that
   high-probability route for the full infinite-volume DLR/ergodic-uniqueness
   argument. The ordered cylinder limit and accelerated diagonals are not
   square-diagonal statistics. `E1.BalancedPlaneLimit` is a structure requiring
   these data, not a construction of them;
3. instantiate the corrected `CoherentE3Input` by actual conditional flips,
   with finite parent/external geometry and nonempty changing sectors. Do not
   port legacy unrestricted E3 to new covariance packages. Restricted flat
   sector flipping is not the full-plane sign law;
4. define actual parent/external entries, prove nesting/sign-reversal and
   reconstruct their potentials with finite-record measurability, then take
   the necessary countable AE intersections, sharing one finiteness witness;
5. instantiate actual crossing-arm/radius/circuit interfaces with power tails
   and protective rates. Show every conditional probability required in the
   changing-cell family, not merely the algebraic tail conversion;
6. connect the geometric sign law, finite bands and all three relevant faces to
   the actual changing-field source and covariance data.

The DKKLM boundary/circuit interface has these additional explicit obligations:

1. identify `PolarBoundary = Q ∩ B`, on concrete scar-free and scarred domains,
   rather than accepting a support-only substitute;
2. prove actual both-zero geometric association (330) without the disproved
   generic four-point condition, and then the nondegenerate homogeneous
   positive open-circuit lower bound (331), uniformly at the required scales;
3. replace lexicographic selection by the planar upper-envelope construction,
   with below-path exterior stability and the prescribed open-contour support,
   connectivity and interior-square checks required by the E8 comparisons;
4. construct stable adaptive explored families whose resampling region handles
   every negative start below the last revealed positive crossing; frozen full
   start-index histories and empty-fibre shortcuts are not stable observations;
5. obtain the non-frozen, volume-uniform protective fibre numerator/counting
   bound and adaptive ordered-pair decrement on actual exterior fibres.

**Completion test:** one model-level realization of E1 and a single simultaneous
AE package of the necessary signs, boundaries, radius/count tails, sector
positivity and injective finite-family choices. No cluster relabelling,
empty-band witness or desired conclusion replaced by an input structure.

### O2 — Multiplier and augmented-action transference

**Status:** open at the actual singular nonperiodic and physical norms. There
are exact raw representations, mismatch calculations and useful approximation
obstructions, but no complete general transfer.

Needed:

1. prove the remaining square-ice symbol estimates and direction/mass/cutoff
   bounds, including genuine original-cell and vector/matrix cases;
2. construct approximants consistent with the checkerboard action and its
   translation direction. Check phase sign, projection, sector and normalizer
   conventions in the operator and in the consuming matrix;
3. establish operator-norm or the precise strong topology convergence required
   by the consumer, with no silently changed raw/phase norm;
4. handle mass-zero/high-frequency and off-diagonal effects without converting
   a singular item into a summable model whose limit fails in norm;
5. verify literal dependence hypotheses of discrete Mikhlin and CCW before
   applying them. A smooth period Fejér model is insufficient.

**Completion test:** actual `eq:mul1`/`mul2`/`mul3` consumers with the native
source/matrix kernel, exact augmented action and physical `Lᵖ` norms. A norm
comparison or exact counterexample is an acceptable intermediate result, not a
replacement for the transfer.

### O3 — Finite cells, source equations and changing-cell Moser control

**Status:** strong finite-cell algebra; incomplete physical source and Moser/
statistical iteration. Square-cell hU4 is already checked, but this is one
side of the cell programme, not cell scalarity or changing-field statistics.

Needed:

1. instantiate the real primal and dual source/boundary pairs with correct sign,
   centred offset/gauge data and bounded local coefficients. The weaker
   boundary-compatible pair setting must not be strengthened silently;
2. derive and normalize the true recursion. Keep coefficient 128, predecessor
   energy, mixed lower-order terms and baseline/boundary residual. Prove
   admissible graph/cutoff bounds and admissible time/power choices;
3. establish genuine Moser/Sobolev exponent improvement for both adjoints, then
   integrate in changing fields. Semi-algebraic solitary bounds are not a full
   `L∞` or changing-cell iteration;
4. complete four-block mean `celiso`: actual mixed-block cancellation under
   height/sign reversal and pp/qq scalarity at the same measure/band, with
   `ab≥1`, `d=2(ab-1)≥0`, `b>0`, `sbar=b⁻¹≥ν`; prove all necessary `P,Q`
   coarse integrability on nonempty actual data;
5. derive `celshort`, `celwide` and `celall`, including exact scale ladders,
   any remaining focal-slit effects and real error rates.

**Completion test:** one changing-cell field with actual source equations,
proved iteration form and the expected cell-matrix/error normalization.
A finite zero-border source example or constant-stream mean is not enough.

### O4 — Physical response and logarithmic moment gate

**Status:** decisive physical input, still open. Finite-mass comparisons,
Green–Kubo identities and closed-form scalar dyadic budgets are available, but
not the small-mass two-sided physical logarithm.

The exact response gate `SmallMassMassiveResponseLogBounds D C lam0` requires,
for every sufficiently small positive `lambda`, both-sided bounds on

```text
2 + Σ i : Axis, D.massiveResponse hλ (D.phi i)
```

of order `sqrt(log(1/lambda))`. A fixed finite-mass estimate or positive
periodic witness is not this gate.

Near-term tasks:

1. finish the actual weighted phase N4: three omitted-face L4 amplitudes,
   exact weights, conservative geometric tail bound and shared dyadic choice.
   The native L4 tail is bounded by twice the native scalar bound, so any
   additional constant must be derived (the expected squared fourfold loss
   follows if it is used in the same way) rather than copied;
2. connect that coefficient to the real changing-cell omitted-current/covariance
   consumer, avoiding `phaseCelmass2N2xi`/N4 as a renamed scalar no-op;
3. establish nonperiodic spectral mass/distribution identification and the
   actual cumulative spectral/original-cell comparisons;
4. complete `celiso/celshort/celwide/celall` and their normalized physical
   return. Check decaying defects, radius/source growth and both one-/two-sided
   bounds at the desired log scale;
5. obtain a convergent scale sum of genuine physical remainder bounds through
   the mass ladder, keeping nonlinear Schur/minimizer defects. For comparison,
   the existing bounded-ratio Schur variation budgets control certain weighted
   sums (`4‖V‖²` and trace budget 8) but are not unweighted regularity,
   monotonicity or a logarithmic limit;
6. feed the response into the existing full-plane scaled or ordinary transfer.
   Do not put `SmallMassMassiveResponseLogBounds` into the external bundle as
   if the cited papers supplied it.

**Completion test:** proved response and a genuine convergent small-mass series
with the actual physical source and all cell statistics visible, at every
lambda in an interval, not only along an uncontrolled subsequence.

### O5 — Common continuous-natural covariation and convergence

**Status:** fixed-time projected compensation and grid identities are proved;
predictability/regularity/local BV and normalized convergence are still open.

For each coordinate pair, a true `CorrectedPredictableCovariationCondition`
needs

- pointwise-in-time integrability;
- strong predictability for the actual joint corrected-natural filtration;
- local bounded variation and a common càdlàg representative;
- initial value zero;
- a martingale for the actual product minus that same B.

Near-term tasks:

1. test actual diagonal `O_ii` increment signs and projected-B monotonicity,
   including current/holding contributions. Derive any local variation only
   from the real increasing representation, not by declaring one exists;
2. construct one common predictable/càdlàg representation or counterpart, and
   explain precisely how enlarged prefix and null-visibility information is
   obtained on the intended observation filtration. A separately selected
   `condExp` version at every fixed t does not meet this obligation;
3. prove the product-B martingale under its common representative without
   erasing current/unfinished residuals, and verify that its finite-grid
   identification coincides with the accumulated actual conditional occupation;
4. prove local moment/integrability conditions and normalized bracket error
   convergence, for all coordinate pairs, by the actual polarization/current
   algebra. Sums must be summable when required by `qbrsum`, not just converge
   under an arbitrarily supplied name;
5. use continuous B, if established, for `WhittContinuousBracketJump`, keeping
   the filtration, acceleration and ordinary-versus-augmented path data
   unchanged. Another mathematically valid covariance formula is not this
   covariation object.

**Completion test:** one B satisfying every covariation clause and its actual
normalized deterministic limit `t` on diagonals and `0` off-diagonals.

### O6 — qerr, qcur, qjump and changing-cell scale statistics

**Status:** several conditional annealed and Tonelli jump/error mechanisms are
available. The actual changing-cell scale, summable statistics, quenched
selection and terminal moment control remain open.

Tasks:

1. derive truncated current/drift error probabilities using the real
   forward/backward decomposition, with genuinely applicable bounded-jump or
   bracket assumptions, Freedman where permitted and explicit summability;
2. establish full corrected fourth-jump series estimates with the native
   `r_n²/T_n * sbar_n⁶` or exact corresponding physical normalization. Preserve
   all sparse/dry change times and the eventual-dyadic subsequence;
3. prove actual qsph/qh tail and changing-cell dominant potential moments rather
   than substituting a bounded-observable polynomial or finite-band
   counterexample;
4. derive size/control of remaining finite-time bracket/current residue from
   the same `celiso` and normalized coefficient recurrence. Different consumers
   of these cell statistics are not interchangeable;
5. pass annealed summability to a single AE quenched family covering all required
   dyadic shifts and times. If terminal UI is used rather than direct $L^2$
   residual removal, a bounded-observable or raw-count majorant cannot supply it.

**Completion test:** explicit per-index bounds with quantitative summability or
vanishing normalized limits at the physical scale, including all quenched/null
selection and source/exponent requirements.

### O7 — Whitt-internal tightness, optional Aldous alternative and J1 corrector conversion

**Status:** actual path measurability, knot representation and bounded-horizon
stopped/optional bounds exist. Whitt's own tightness argument, growing-
corrector maxima and its actual application inputs are not established.
On a cited Whitt 2.1(ii) route, tightness is proved inside the theorem from
local-martingale, bracket-jump, process-jump and covariation hypotheses; no
extra raw tightness field belongs in the application type. A native Whitt
re-proof or independent Aldous route instead needs the tightness proof below.

Needed:

1. normalized small-lag control for all required spatial/continuous stopping
   families at the actual scale. Complete versus unfinished clocks and future
   dependence must be treated explicitly;
2. a maximal continuous-path or directed-grid second/fourth-moment estimate
   that supports the whole time interval, not only finite stopping families or
   a terminal count upper bound;
3. a valid tightness criterion in the native J1 target space with a proved
   modulus and any necessary separability/compactness input;
4. a growing spatial-ball corrector maximum with correct cell/spatial-count
   normalization, and a real first-exit probability comparison. Existing exact
   raw-exit dictionary is not that probability;
5. endpoint/collision continuity and actual corrected-minus-raw J1 removal,
   under the physical growth rate and throughout every bounded horizon, rather
   than only at a fixed finite observation time.

**Completion test:** normalized stop time estimate tending to zero uniformly,
or a rigorous corrector-localization/tightness statement for the actual path
family. Finite-grid moments and weak envelope rates alone are not enough.

### O8 — Whitt, quenched/annealed QIP and exact covariance

**Status:** the conditional Whitt application schema and strong-measurability
transport exist. Its square-ice hypotheses are not yet established.

Use the existing `tendstoInDistribution_normalizedAcceleratedCorrectedBoundedPath_of_whitt`
with the same standard planar Brownian model, acceleration, U/H/T/a, N, B and
start as intended by the paper. It needs:

1. zero-initial and càdlàg normalized accelerated paths;
2. actual coordinate-martingale conditional local moments;
3. O5's complete predictable covariation and bracket limit, with a single B;
4. bracket-jump and process-jump bounds from O5/O6;
5. Whitt's own tightness proof if formalized natively, or actual tightness if
   using the alternative native martingale-FCLT/Aldous route; the cited
   `..._of_whitt` theorem has no additional raw tightness premise;
6. an adapter for the real augmented occupied-time compensator, not merely a
   deterministic `H n : ℝ → WithLp 2 (ℝ × ℝ)`, together with corrector-
   localization and completion in distribution on every bounded horizon to
   the specified planar Brownian law, with actual J1 machinery rather than
   an aliased expectation/covariance relation.

After quenched convergence, use `annealedLocalJ1Convergence_of_ae_quenched`
and actual path strong measurability. The removed old `hpath` obstruction
must not be reintroduced without necessity.

For covariance, prefer the paper's direct terminal $L^2$ residual removal:
prove corrected axis and $e_1+e_2$ moments and a vanishing normalized residual,
then generalize `normalizedIdentityCovariance_of_corrected_polarized_L2` (or
the full-product version `normalizedIdentityCovariance_of_corrected_L2`) from
its fixed bounded observable to the actual changing augmented corrector family.
Terminal-product UI is an optional alternative through
`normalizedIdentityCovariance_of_terminal_product_sq_bounds`, not an extra
premise of the direct proof. Raw Poisson count majorants diverge at the
physical scale and serve neither route. `NormalizedIdentityCovariance` is an
independent condition of QIP, not a substitute for it.

**Completion test:** the exact three-part quenched-J1/annealed-J1/identity
covariance theorem for the actual D and its physical slowly varying `sbar`,
without having qip as a premise or relabelling it in a structure.

### O9 — Exact main moment statement

**Status:** deterministic reductions are available; the physical small-mass
gate and source identification remain open. QIP and moment assembly are not
implicitly interchangeable.

Required:

1. use the actual `fullPlaneAnnealedSecondMoment D start`, matching normalized
   height and actual scale, not a raw clock-count upper bound;
2. identify the same plane model for `FullPlaneLaplaceGreenKuboIdentity`, all
   mass/complex/real factors and the source spectral measure;
3. supply both-sided `SmallMassMassiveResponseLogBounds` (or the proven scaled
   equivalent) with a single `C > 1` and `lam0 ∈ (0,1/2]` under the exact
   local definition;
4. prove needed moment finite-boundedness and time-integrability, then apply
   the deterministic Tauberian half-sums exactly, tracking positivity and rough
   a-priori bounds;
5. combine separate constants through `mainMomentStatement_of_separate_constants`
   and the current native response bridge. Keep eventual-time positivity,
   `C⁻¹*t*sqrt(log t)` below and `C*t*sqrt(log t)` above, not a type mismatch
   hidden in handmade scalar scaling.

Scalar Tauberian clients are useful only for constants. They do not prove the
probabilistic logarithm that services the actual moment statement.

## 5. External input package: what still must be checked explicitly

If a future `CitedExternalInputs D sbar` is used as a conditional milestone,
its fields must be meaningful named propositions corresponding to source
statements. `qip`, MainMomentStatement, tightness, normalized qbrsum/qjump,
and final physical response must never be inserted as opaque external facts.

- **E1, DKKLM Theorem 2.2 and associated limit/marginal bridge:** preserve
  the raw arbitrary-rectangle convergence separately from the ordered
  $\lim_L\lim_M$ balanced-cylinder statement and the full positive-even square
  `balancedProbability` limit. Fixed-$L$ slice floors yield accelerated
  diagonals only. A DLR-uniqueness alternative still has to construct the
  full infinite-volume DLR property and ergodic-decomposition input.
- **E2, DCHLRR Theorem 1.1 on both-zero-winding tori:** uniform logarithmic
  height moments must be transferred along a full `zeroWindingProbability`
  limit to the same E1 law, or proved separately on that law. Bounded local
  observables alone do not identify balanced/raw and both-zero-winding
  marginals. The log-algebra conversion tools do not discharge the analytic
  theorem or this same-law bridge.
- **Corrected E3 and actual geometry:** use `CoherentE3Input`; legacy
  `E3PhysicalComponentSignInput` is refuted on a nonzero charged torus client.
  Fixed-torus native-flip invariance is false in general. Restricted flat-
  family limiting results are useful only on their proved positive sectors.
- **One simultaneous AE event:** intersect actual component finiteness,
  conditional coherent signs, parent/external geometry, literal arm/crossing
  counters and their native radius/count comparisons on one `E.model`. Do not
  confuse a tail-record field with construction of its geometric interface.
- **Bounded-local colour versus separated-region coupling:** the anchored-
  colouring law identification and full nested-region coupling/exterior
  independence remain open. Bernoullicity and finite resampling factorizations
  do not furnish these inputs.
- **E3/E4/E5, DKKLM conditional signs, parent geometry, crossing/arm/circuit
  radius results:** exact bounded component and conditioning fields, pinned
  marginals, parent nesting, buffer/remote-conditioning hypotheses, exponent
  format and positive denominators. Not an arbitrary unconditional sign model.
- **E6, Ray–Spinka proper-colouring law and separated-region coupling:**
  genuine exploration, successive separated splices, common-interior coupling,
  two-step rates and limiting local-mixing power. Finite diamond computations
  are not the infinite nested coupling.
- **E7, discrete Mikhlin plus CCW:** exact measure-preserving augmented action,
  symbol order and strengthened conditions, with raw/phase LP norm transport.
  A one-dimensional toy example or Gaussian kernel is not a model-level transfer.
- **E8, standard arguments used by the paper:** conditional Khintchine (the
  verified native result is already available), appropriate Moser iteration,
  Wu forward/backward decomposition, bounded-jump Freedman and Whitt 2.1(ii).
  Whitt does not provide its actual bracket/jump/tightness inputs.

For every retained field, document the original theorem, hypotheses, native
counterpart, actual consumers and unfinished construction. A citation or a
scope record is not a Lean proof of the input.

## 6. Immediate implementation targets

The active next directions, which are not being claimed as completed, are:

1. realize one coherent intended model with common hfinite/sign/geometry,
   radius/crossing data and the normalized cumulative/current dictionary;
2. derive actual changing-cell error estimates with explicit mixed-scale terms
   and their proper hfinite/source/spectral inputs, aiming at small-mass
   response rather than more fixed-cell identities;
3. bound absolute band/omitted-tail and glued current/seam/transverse statistics,
   then join them to the normalized changing-cell and spectral response;
4. extend finite compensator and capped-lag identities to common natural-time
   predictive brackets and the Whitt/FCLT/jump/localization obligations;
5. use the existing Tauberian and QIP interfaces for the true physical scale,
   normalized covariance and final MainMomentStatement / thm:main.


Subsequent high-value targets, in dependency order:

5. intended E1/raw torus and exact diagonal convergence, with positive sector
   mass and DLR/limit transport at the same law;
6. generalized radius/parent and changing-cell statistical dictionaries,
   leading to `celshort/celwide/celall` and physical-scale decay of the defect;
7. nonperiodic source/spectral/cumulative comparisons and the actual physical
   small-mass response;
8. normalized qerr/qbrsum/qjump with a common physical normalization, and its
   interaction with the projected compensator;
9. the actual occupied-compensator/Whitt adapter, growing-corrector maximum
   with the $n$-then-$L$ escape localization, and direct terminal-$L^2$
   covariance generalization (UI only if the alternative route is chosen);
10. faithful singular phase approximants and multiplier transference, choosing
    specifically a route not refuted by the raw summable-norm obstruction.

Whenever a target proves too strong as encoded, retain a checked obstruction
and identify the precise extra geometric/statistical input. Do not weaken the
paper's normalization, replace a finite field with an auxiliary i.i.d. model,
or merely move the desired conclusion into a new hypothesis.

## 7. Acceptance, integration and reading rules

### Review of a member/result

- Read the complete argument and theorem statements, then its actual clients.
  Check carriers, quantifier order, witness sharing, signs, zero/default and
  AE contexts, cell conventions, physical normalization and which hypotheses
  remain external.
- Rerun `reproduce.sh` from the original package: clean source/client build,
  canonical full-`@` declarations, direct and current-root compatibility,
  all relevant `#print axioms` and genuine nonempty numerical or real-object
  clients. A tool's returning running state or a board registration is not proof.
- Accept only standard logical axioms: `propext`, `Classical.choice`,
  `Quot.sound`. No `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`,
  `opaque`, `constant` or `proof_wanted`. An axiom report does not repair an
  unelaborating module or establish source fidelity.
- Preserve negative results and unverified input boundaries. No acceptance
  should silently extend the scope from restricted sector to entire model,
  finite to asymptotic, scalar to phase, fixed time to common process, or
  mathematical input to computed conclusion.

### Root integration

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

### Start here

Read the current integration records listed above, then the declarations
named in this file and their actual clients in `SquareIce/` and
`SquareIce/Probability/`. The newest supplied manuscript is `paper/main.tex`,
byte-identical to the supplied `main-6.tex`; consult it before
claiming a native theorem covers the paper. Sections 4 and 6 contain substantive
changes, audited in [PAPER_SOURCE_MAIN6.md](PAPER_SOURCE_MAIN6.md). The older
`main-5.tex`, `main-4.tex` and `main.tex` are retained for comparison. In
particular, do not rely on the old file's absent `qresp` label.
For the next bounded task assigned to another agent, see also
[HANDOFF_ONE_HOUR.md](HANDOFF_ONE_HOUR.md). Use
`PUBLIC_REUSE_PLAYBOOK.md` only for previously reviewed source mechanisms; a
search result or repository completion label is never proof that its native
premises are available here.
