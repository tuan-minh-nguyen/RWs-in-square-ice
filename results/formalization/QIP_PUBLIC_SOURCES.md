# Public Lean sources for the full `qip` campaign

Scope: these are source references for the still-unproved quenched invariance
principle, not proof inputs already placed on `lean_tools.cube`. No upstream
package was imported or integrated, no toolchain was changed, and any reusable
mechanism must be independently re-elaborated and axiom-checked before it
reaches the root. Public repository descriptions are not proof evidence.

## Scott Armstrong / MarkovProcess

* Repository: `https://github.com/scottnarmstrong/MarkovProcess`.
* Immutable source commit: `2486404169c10c774164626503aba4ed7c1f0da5`.
* Toolchain `leanprover/lean4:v4.35.0`, not the pinned project toolchain.
* Licence digest
  `ef1507f899e7bfe27d1837d02aefb3ca2b0a317da01f00fba42fb4548b49544b`.
* Actual declaration inspected in `MarkovProcess/Main.lean` lines 286–297:
  `IsFellerKernelSemigroup.continuousProcess_condExp_shift_stoppingTime`.
  The following finite stopping-time case has the current-value conditional
  expectation on the stopped sigma algebra, and the countable-range version is
  also exposed. `IsConservative.continuousProcess` and its strong-Markov
  bridge, restart identities, Dynkin formula, measurable parameterized process,
  annealing, and weak path-law convergence with a common Kolmogorov moment
  estimate are all specific available mechanism families.
* Principal-file SHA-256 recording is retained by the checkout. Toolchain and
  licence hashes are listed in addition here to preserve version scope.

**Relevance limit:** these mechanisms concern *continuous* Feller paths with
conservativity/generator/regularity inputs and raw (unaugmented) filtrations.
The square-ice process is càdlàg and its walker has the distinct outgoing
cell-corrector. The Matthews package does not prove J1, a square-ice
invariance principle, its approximate corrector, or its mass/response window.
No formal `qip` is supplied by it.

## `nitromannitol/Centrally-Excited-Random-Walk`

* Repository: `https://github.com/nitromannitol/Centrally-Excited-Random-Walk`.
* Immutable source commit: `20b9f57dff29d5f1194ab02ea3f6da3a663b6988`.
* Toolchain `leanprover/lean4:v4.32.0`; library licence is Apache 2.0.
* `CERW/Support/Norm/QuadraticProcessMartingale.lean` was inspected directly:
  `quadraticMartingale_congr` and `quadraticMartingale_eq_pastPath` establish
  finite-prefix dependence; `stronglyAdapted_quadraticMartingale` proves
  adaptation; and `martingale_quadraticMartingale` transfers the genuine Dynkin
  martingale using the proved almost-sure equality, with integrability already
  inside that theorem. `quadratic_identity_and_martingale` gives the exact
  quadratic identity at the same time.
* `CERW/Support/Stout.lean` assembles the proved lower and upper halves of
  Stout's law into `stoutLIL_full`. Its lower input `Lil.StoutLower` remains an
  explicit structure, not an invented uniform bound. Projection/backtracking,
  finite-filtration, bracket/blocking and Freedman mechanisms below these
  source files are useful research leads.

**Relevance limit:** CERW concerns centrally excited walks and their limit
shapes. It does not supply the square-ice functional CLT, native cell estimate,
sphere/global balanced component, full-field corrector moment or appropriate
J1. Different martingale or blocking assumptions must not be projected onto
the QIP without an explicit proof.

## Existing repeatedly relevant public references

The continuing uses of Elboim–Sly
`3191c5f9c55c0662ee0bc92b8c79ff27f22f7d46`, Atlas
`640a566a380c30f7eaa05a9349e635d32ca710bf`, PottsDiscontinuity
`435fb57856860eda7a65c8fec9e5fb29eff2b46b`, lean-spherical
`f0dde64dcef87118c1d1dc9253e039da8f3f0482`, and
`nitromannitol/Lattice-Probability`
`0b6994229ccf31047ae7b654ecbec59496594700` remain separate references already
reviewed in the campaign. Every direction still has to identify and inspect
substantive proof bodies, exact commits and their true scope rather than
listing these repos without using them.

## What was not found or checked

The current searches did not locate a suitable OpenAI-owned J1/QIP project.
This is only the result of the named searches, not a negative existence claim
about private or future repositories. Search engines also returned textbook
resources and code-authorship notices: those are not code proved by the
credited model or by an organization. No upstream package has been freshly
compiled here in the pinned project; source review and actual root-level
verification are deliberately different.

## Wave 59: mechanisms transferred to actual model inputs

All directions below inspected substantive complete proof bodies at immutable
commit, then independently re-elaborated relevant mechanisms locally. The
resulting root declarations are separately accepted and validated by the
609-module/407-audit checkpoint; these references do not replace any native
model hypothesis.

* `nitromannitol/Centrally-Excited-Random-Walk`, commit
  `20b9f57dff29d5f1194ab02ea3f6da3a663b6988`,
  `CERW/Support/Norm/QuadraticProcessMartingale.lean`: the full bodies of
  `martingale_quadraticMartingale` and `quadratic_identity_and_martingale`
  (lines 108–120 and 126–138) were used to review genuine adaptation,
  conditional-square transfer and `Martingale.congr`. Its own v4.32 toolchain
  and CERW model were retained explicitly. It supplies no square-ice stopping
  tail, stopped bracket, first-arrival normalization or QIP assembly.
* Pinned Mathlib tag v4.33.1, commit
  `0df444a360eaa60ab8c11dca51a86af692955474`, was used for exact full-body
  review of conditional-expectation uniqueness and countable Bochner-set
  integration; `Integrable.norm_condExp_rpow_le` and
  `Integrable.uniformIntegrable_condExp`; the Fatou `eLpNorm` limit; optional
  stopping for submartingales and martingale convergence; and continuous
  mapping in distribution. It also supplied the finite-sum Cauchy–Schwarz
  mechanism used in the actual weighted-cell estimate. Relevant external files
  were byte-compared to the pinned local sources and re-elaborated within this
  toolchain where appropriate. Generic theorems were not given unproved
  square-ice assumptions: good-stratum measurability, Poisson-tail bounds,
  stopping histories and model moment estimates are all proved separately in
  the new modules.
* `nitromannitol/Lattice-Probability`, commit
  `0b6994229ccf31047ae7b654ecbec59496594700`, supplied actual finite
  conditional measure and outer-law construction patterns used to review the
  insertion/tower arithmetic and dissipative/coercive proof routines. Its
  Lean 4.32 namespace/diagonal interfaces were not silently imported or treated
  as evidence for profile-marginal stationarity, a response window or QIP.

These sources explain the reused proof mechanisms only. No CERW quenched
square-ice martingale, universal bracket integrability, natural-path history,
DKKLM geometry, DCHLRR variance bound or logarithmic response theorem is
asserted from them. The previous source-compilation limits above remain in
force.

## Wave 60: path restriction, projective signs and normalized moments

The natural-past, real-time second-moment and horizon-restriction work used
pinned Mathlib proof bodies for conditional expectation, tower rules,
Heine--Cantor, infinite-product projectivity and L²-Hölder. Matching mechanisms
were re-elaborated locally. Strict-prefix reconstruction is proved on good and
regular-fallback clocks without discarding residuals or assuming future
independence for L². The reversible-source floor uses the project's proved
four-arrow Dirichlet-energy bound, not an imported spectral gap.

Finite discrete-coupling and output-normalization proof bodies from
`nitromannitol/Lattice-Probability` at `0b6994229ccf31047ae7b654ecbec59496594700`
provided common-divisor mechanisms for the normalized outer moments. Its
Lean 4.32 and geometric models do not imply an old-profile order or a variance
estimate. Public summability proofs at Mathlib `0df444a...` were re-elaborated
with the actual dyadic denominator. Licences, immutable revisions and model
limitations remain explicit; no foreign compiled artifact or unproved
square-ice hypothesis was introduced.

## Wave 61: occupation brackets, cylinder laws and actual finite geometry

Every direction inspected complete substantive Lean proof bodies at immutable
commits and then elaborated the relevant mechanism locally. Repository names
and declaration lists alone were not accepted as background evidence. These
sources do not discharge any remaining square-ice statistical hypothesis.

* Pinned Mathlib v4.33.1, commit
  `0df444a360eaa60ab8c11dca51a86af692955474` (Apache 2.0), supplied the direct
  stopping-time test-set and optional-sampling bodies used for natural-path
  transport; Gaussian uniqueness, covariance, projective limit and measurable
  limit bodies for the all-time Brownian cylinder law; infinite-product and
  skew-product measure-preservation bodies for gauge-coupled signs;
  conditional-expectation and bounded optional-stopping bodies for the stopped
  holding defect; finite extremizer bodies for residual-optimal packings; and
  adjoint/Lp-zero proof bodies for reversible-source vanishing. Remote bytes
  were compared with the installed pinned sources where required. Bounded
  optional stopping was not mistaken for the separate unbounded first-arrival
  tail theorem, and product projectivity is not topological tightness.
* `scottnarmstrong/CoarseGraining`, commit
  `310d1a6bab3ba2d398cdaffec32f3c9d4b5a24be`, file
  `Homogenization/CoarseGraining/HilbertMinimization.lean` (SHA-256
  `3b11f4c3f843314ab25679eea5583eb3bb9f895b082892c8e67b110f5db2a041`).
  The complete first-variation and quadratic-minimization bodies were reviewed
  for the fixed-field constant-competitor proof. The source is Apache 2.0 on
  Lean 4.35.0-rc2; no foreign artifact was imported. The native proof retains
  half endpoint weights and proves the actual square-cell `50*r^2*s^8`
  specialization, not a changing-cutoff or Moser estimate.
* `nitromannitol/Lattice-Probability`, commit
  `0b6994229ccf31047ae7b654ecbec59496594700` (Apache 2.0, Lean 4.32.0), supplied
  `Prob/FiniteOutputNormalization.lean` and its finite uniform normalization
  body for the exact four-torus `1360/990` versus `76/347` calculation, plus
  `Analysis/DissipativeSkewOperator.lean` bodies for coercive inverse energies.
  These mechanisms do not prove the general original old-law order or a
  positive physical-source response window.
* `nitromannitol/Centrally-Excited-Random-Walk`, commit
  `20b9f57dff29d5f1194ab02ea3f6da3a663b6988`, supplied the full
  `QuadraticProcessMartingale.lean` adaptation/congruence bodies used to review
  the completed-filtration holding bracket. Its CERW assumptions and Lean 4.32
  toolchain are not square-ice occupation, stopped-tail or QIP evidence.
* `scottnarmstrong/MarkovProcess`, commit
  `2486404169c10c774164626503aba4ed7c1f0da5`, supplied the complete
  `Kernel.eq_of_map_finiteRestriction_eq` proof as a finite-cylinder uniqueness
  analogue. Its Lean 4.35.0 package was source-reviewed only. It does not supply
  the Brownian continuous-path modification, a J1 law, or square-ice weak
  convergence; the former was constructed and checked natively with pinned
  Mathlib.

No new foreign package or toolchain was added to the root. The next-arrival
physical occupation, natural-path conditional residues, fixed-field scalar
statistics and AE finite-component conventions remain explicitly bounded. In
particular, none of these references proves `thm:main` or the faithful `qip`.

## Wave 62: natural martingales, path laws and finite certificates

The five probability/analysis directions used complete pinned Mathlib proof
bodies for conditional-expectation tower/bottom rules; adjacent interval
integration and endpoint congruence; uniform-integrability/dominated and monotone
convergence; finite-sum comparison/extremizers; and dissipative/skew resolvent
energy. All were re-elaborated against the actual model. The natural-path
martingale still needs the model's raw/unfinished identities, the physical
occupation keeps its current-jump/residue terms, and spectral lower windows
retain a nonzero-mode premise. Public bodies do not supply these inputs.

The changing-field work again used `scottnarmstrong/CoarseGraining` at
`310d1a6bab3ba2d398cdaffec32f3c9d4b5a24be` for affine minimization and pinned
Mathlib summability mechanisms. It compares a uniform family under explicit
scale hypotheses; it is not a cross-field minimizer or physical cutoff theorem.

`EtienneC30/mathlib4` commit `6a883677c2c3d58e37635371ab8ee06f558fef7e`
(mathlib PR 36815), Apache 2.0, Lean 4.34.0-rc2, supplied the complete 192-line
continuous-map Borel argument and its compact-cover/closure/dense-subset helpers
for the canonical bounded Brownian path law. Four missing helper bodies were
backported privately and re-elaborated under Lean 4.33.1. Later compiled
artifacts were not used or imported. Pinned `Topology/ContinuousMap/Compact`
and `Topology/CompactOpen` bodies supplied the uniform-distance and restriction
mechanisms. These results do not imply square-ice tightness or weak convergence;
the AE Brownian modification and ordinary-function/law transport remain native.

The four-torus direction inspected `nitromannitol/Lattice-Probability` at
`0b6994229ccf31047ae7b654ecbec59496594700` for complete finite-normalization
proofs, and pinned Mathlib `Fintype.sum_equiv`, `Fintype.expect_eq_sum_div_card`
and list-cardinality bodies. These validate separate old/new normalizations,
including the explicit `0/0` convention on empty origin sectors. They provide
no general-modulus comparison or geometric fact. Finite `DataAdj`/height
realization and all 256 pair values were proved locally, with ordinary kernel
arithmetic and structural duplicate-free enumeration, not `native_decide`.

The correlated gaps remain genuine: full-plane mode nondegeneracy, actual
cutoff/moment inputs, normalized two-time brackets, tightness and final qip/
moment assembly. No external body was used to assert them.

## Wave 63: joint filtrations, scale series and tail-to-moment transfer

The joint two-axis and predictable-occupation work used pinned Mathlib proof
bodies for conditional-expectation tower/pull-out, complex-coordinate transport,
Borel `WithLp` integration, residual product measures and exponential moments.
The $L^2$-product and mixed Hermitian increment remain explicit. Atlas exponential
moments were inspected only as documentation for $E[X]=r^{-1}$, with its source
notice retained; the candidate consumes the separately pinned root rate-two
result. No external square-ice martingale or covariation theorem is inferred.

The simultaneous marked geometry uses complete public bodies for countable AE
intersection, arbitrary-index projective products and map restriction. These
validate simultaneous marked finiteness and exact sign-cylinder transport, not
physical DKKLM/Gibbs geometry or sign alternation. The old `ActualBandData` variant
remains excluded by the actual infinite-component counterexample.

The radius-moment construction uses complete public monotone-convergence,
`MemLp` finite-sum, product projection, measure-preserving composition and
`integrable_norm_rpow_iff` bodies. The square-ice work itself handles finite-
component potential bounds, zero-on-infinite and a strict $0<p<\beta$ radius
tail. No public DKKLM tail, endpoint moment, DCHLRR bound or infinite-family
moment is supplied.

For large-mass source windowing, `scottnarmstrong/MarkovProcess` at
`666cda029098a1106914fc9fa7abd1727573284a` supplied contractive-resolvent
normalization bodies, while `nitromannitol/Lattice-Probability` at
`0b6994229ccf31047ae7b654ecbec59496594700` supplied the coercive/skew context.
The new direct source-norm and threshold estimates were elaborated natively,
and an actual $3\times3$ band proves the skew drift. These sources do not transport
nonvanishing through a balanced-torus limit or yield the large-/small-mass log law.

The scalar scale package uses pinned Cauchy--Schlömilch condensation and index
reindexing for $p$-series, plus bounded-range-of-a-convergent-sequence proofs.
Those ratios and exact series inputs are used only under the stated sharp cell
moments. Continued affine-minimization review from `scottnarmstrong/CoarseGraining`
at `310d1a6bab3ba2d398cdaffec32f3c9d4b5a24be` explains only the earlier constant
competitor, not the actual nonconstant changing-cutoff field, Moser iteration,
or DKKLM/DCHLRR estimates.

Finally, finite-expectation conventions and positive-boundary normalization
were revisited through pinned `Finset.expect` and finite-cardinality bodies:
`0/0` empty-sector conventions and nonemptiness-dependent constant averages
are not interchanged. Those mechanisms substantiate adjacent/origin cases, but
do not supply the nonadjacent covariance. Maximal-jump proofs use finite
supremum and Bochner $L^1/L^2$ comparisons rather than a Whitt/Freedman or
tightness assertion. No foreign artifact or unproved model parameter enters
the integrated root.


## Wave 64: covariation, actual arrow projections and quenched transfer

Each of the eight directions inspected complete substantive Lean proof bodies
at immutable revisions, recorded toolchain and licence details, and
re-elaborated the relevant mechanisms locally. Generic bodies are not cited as
proofs of square-ice statistical inputs, and no external compiled artifact is
added to the root. Search for a matching faithful square-ice implementation did
not produce a substitute native proof; that query outcome is not an assertion
of nonexistence.

* **A, joint Hermitian increments:** pinned Mathlib
  `0df444a360eaa60ab8c11dca51a86af692955474` supplied complete conditional-
  expectation pull-out, tower/scalar and `integral_ofReal` bodies. Their source
  hashes were checked and all three files byte-match the pinned local sources.
  CERW `nitromannitol/Centrally-Excited-Random-Walk`
  `20b9f57dff29d5f1194ab02ea3f6da3a663b6988`,
  `CERW/Support/Norm/QuadraticProcessMartingale.lean` (SHA-256
  `391770b9eb819e5ac3f9c55431fa05849cd0bb225f4028a56ab6561da05febb8`)
  was inspected for actual adaptation and martingale congruence. Its Lean 4.32
  model supplies no square-ice Hermitian law or QIP. The actual past factor,
  product integrability and conditional density are retained natively.
* **B, saturated components:** complete pinned `Finset` equivalence/coercion/
  supremum and neighborhood bodies were inspected at the same Mathlib commit,
  with hashes and byte comparisons. They support only relabeling and explicit
  eventual constancy. The odd-seed equivalence, zero-on-infinite geometry,
  radius-one dyadic partition and unique activation are native. They provide
  no DKKLM/Gibbs law, physical alternating signs or global moment bound.
* **C, actual arrow marginals:** complete Bochner integration and
  measure-preserving map bodies on the pinned Mathlib commit were byte-matched
  to the installed sources. They justify reversal/translation/transposition
  transfer and the covariance-extreme AE conclusions, not independent arrows,
  a balanced transpose law, component fair signs or full-plane Gibbs tails.
  Winding sums were recomputed directly on the literal torus measures.
* **D, skew-range sources:** `nitromannitol/Lattice-Probability`
  `0b6994229ccf31047ae7b654ecbec59496594700`, file
  `LatticeProb/Analysis/DissipativeSkewOperator.lean` (SHA-256
  `91ac217febe4291bb974414a1fbe64b6e650bcbd9926a96c74d2cf2afa14c243`),
  was inspected in its Lean 4.32 environment for the coercive/skew machinery.
  Complete pinned Mathlib adjoint and Cauchy--Schwarz bodies were also read.
  The local proof preserves the potential `W` and its forcing `AW`; it neither
  invents a square-ice `W` for `phi i` nor replaces the full and reversible
  resolvent minimizers.
* **E, scaled response:** pinned logarithm and square-root bodies were inspected
  and locally re-elaborated with the actual mass substitutions.
  `scottnarmstrong/SuperdiffusionCLT`, commit
  `86a3370af08834e804bbb307b6f10e9157036dbe`, supplied full response-energy
  comparison and iteration-telescope bodies for mechanism review. That Lean
  4.35-rc2 project has shell-sequence/cube assumptions, not square-ice ones;
  neither its model nor its artifacts was imported. The actual physical trace
  gate remains unproved.
* **F, original origin-neighbour comparison:** complete pinned finite-average
  arithmetic, nonnegative/strict finite expectation and finite-sum reordering
  bodies were checked. The distinct old/new sectors retain their literal
  normalizations and empty average. The actual height step and four-torus
  nonadjacency witness are native computations, not an imported CBC theorem or
  replacement insertion-tilted average.
* **G, finite-grid maximal increments:** complete pinned `maximal_ineq`,
  conditional-Jensen and martingale-subtraction bodies were inspected and
  byte-matched. The candidate freshly proves sampling, random-base subtraction
  and the exact normalization. No all-time `J₁`, corrector-removal or
  square-ice normalized terminal-moment result was attributed to them.
* **H, quenched changing-field jumps:** complete pinned dominated-convergence,
  `lintegral_tsum` and ENNReal-toReal summability bodies were inspected and
  byte-matched to the installed source. The generic Tonelli step was
  re-elaborated to AE summability, not just termwise convergence. Environment
  measurability/integrability, the changing `G_n/U_n` family and its eventual
  governing moment series remain genuine square-ice obligations. No public
  repository supplied the faithful full-plane fourth-jump or QIP transfer.

For the records of the accepted per-direction source and checking scripts,
see the individual Wave 64 integrity entries. External toolchains remain
references only, not dependencies of the pinned root build. These mechanisms
carry no completion claim for `thm:main` or `qip`.

## Supplied NguyenQ manuscript (October 2026)

The complete NguyenQ source is now supplied by the user as
`attachments/autoformalise-the-lean-code-rnuv/main-2.tex`, SHA-256
`767aac5ebea1feaffbd749f0010f31aa29a83fc9b02eff830625eb003b0cf4b8`.
The supplied PDF is
`attachments/autoformalise-the-lean-code-rnuv/Quenched_invariance_principle_for_random_walks_divergence_free_environments.pdf`,
SHA-256
`efd15d2d43a942e015f8bc88072e37504d91a1e663b5e4ac9533a96e165b6b73`.
It is a 59-page manuscript, dated October 21, 2026, with source title
*Superdiffusive invariance principles for the three-dimensional Manhattan walk
and Matheron–de Marsily model*.

The authoritative nested structure to use when resolving the square-ice
citations is: Section 4 “Effective diffusivity”, Section 4.2 “A deterministic
energy estimate”, Section 4.4 “Spatial iteration and the original rate”,
Section 5.1 “Maximum estimates”, and Section 6.1 “Additive functionals of the
environment process”. Its Section 2 contains the weighted rectangular geometry,
potential/solenoidal definitions and gluing identity whose boundary-half
weights $w_Q(e)$ are explicitly retained. Coarse-grained matrices, their dual
formula and unique minimizers are not interchangeable with the square-ice
full/comparison/minimizer or reversible response statements.

Section 3.2, `Proposition 3.1`, is a joint moment comparison with the explicit
operator bounds (39)--(40), the cancelled coarse/Fourier coefficient relation,
bounded-square-summable arrays and a Gaussian polynomial input. It is not a
blanket independence assertion between old and new line variables. One-oriented-
direction conclusions use a separate direct Fourier/random-scenery argument;
GPS2014 Theorem 2.1 is cited there additionally, not as part of the direct
proof retained to establish the joint formulation and covariances.

These documents describe proofs of statements, not imported artifacts. They do
not make the square-ice Gibbs state, its conditional signs, cutoff fields,
small-mass response or QIP automatically true. **NguyenQ is not an external
input to the conditional campaign.** Its statements and mechanisms are read as
data for native ling proofs and proof checking, not as premises to place behind
`CitedExternalInputs`. Any missing adaptation must be formalized locally, and
its global line-environment QIP is neither imported nor asserted about square
ice. This does not license assuming `qip` itself, the physical response gate,
tightness, corrector removal or other paper-specific core conclusions.


## Wave 65: exact local geometry, signs and path-measure mechanisms

The new mechanisms were freshly elaborated natively. Full immutable bodies were
reviewed for the generic constructions they use; they do not supply any
square-ice posterior input or replace the main theorem.

* The two-phase band uses finite Finset reindexing, component equality and
  transport of finite-component proofs. Odd-seed multiplicity is literally
  `m`, not an estimate inferred from project continuity or sign labels.
* The flat-star proof supplies its own actual `OddOpenStep` exclusion and
  periodic height/flip construction. FiniteSignAction computes four physical
  sign fibres in the zero-winding sector; clopen finite indicators and ordinary
  limits transport it through a weak cluster. It does not supply that sector's
  limiting probability or a global conditional sign theorem.
* Joint mesh and endpoint covariance proofs use exact
  `condExp_bilin_of_stronglyMeasurable_left/right`, `condExp_smul` and tower/
  `integral_condExp` bodies at pinned `0df444a360eaa60ab8c11dca51a86af692955474`. These bodies' hypotheses are locally checked and are not axes
  independence, finite-time tightness or residue convergence.
* Bounded `J₁` endpoint proof uses increasing order-isomorphism endpoint
  preservation and bounded distortion, then ordinary continuous mapping in
  distribution. This does not lower any actual square-ice whole-path premise to
  finite marginals.
* The period-two source obstruction uses an ordinary kernel enumeration of the
  existing `TwoByTwo.Raw` family and its proved raw-equivalence; the separate
  skew-derived positive-mass result was checked to have a different premise.
  Source defect/minimizer forms retain the distinction between full and
  reversible resolvents. No general positivity or period window is claimed.
* Quartic statistics reuse the previously read
  `scottnarmstrong/CoarseGraining` at
  `310d1a6bab3ba2d398cdaffec32f3c9d4b5a24be`, with complete first-variation and affine minimum
  bodies in `Homogenization/CoarseGraining/HilbertMinimization.lean`
  (SHA-256 `3b11f4c3f843314ab25679eea5583eb3bb9f895b082892c8e67b110f5db2a041`).
  The native proof keeps exponent 4 rather than the older discarded exponent
  8, retaining the actual family, scale comparison and Tonelli event. The
  original affine and L2/Hilbert bodies do not prove square ice's changing-cell
  geometry, DKKLM radius law or any Moser iteration.
* The nonempty-boundary counterexample uses complete explicit-list/data map
  equivalence with structural duplicate freeness. The tiny `ZMod 4` checks only
  separate geometry; the actual sector filter/numerator uses ordinary `decide
  +kernel`, not native evaluation. It checks that 92*148 - 156*84 = 512 > 0, i.e. a normalized reversal
  rather than an unnormalized difference. The full
  empty-boundary order for the same pair is explicitly preserved.
* `NormalizedContinuousTimeMaximal` uses right-continuity of the corrected path
  and `Monotone.measure_iUnion`, not a weaker grid-level bound summed over
  countably many meshes. It uses complete public finite-grid Doob + conditional
  Jensen already recorded. Its full interval event, positivity and amplitude
  arithmetic were elaborated locally.

These scoped sources do not supersede original research. Full plane DKKLM/DCHLRR
statistics, actual response/cell estimates or FCLT remain obligations. Project
outcomes still use only the logical axioms stated in the root verifier.

## Wave 66: adapted proof bodies and exact scope

All eight accepted modules were freshly re-elaborated independently on Lean
4.33.1 before integration. The following public inputs were actually read and
used; a passing axiom list is not treated as a model-fidelity argument.

* **Fixed-terminal Freedman.** Complete Apache-2.0 source bodies came from
  `nitromannitol/Lattice-Probability`, commit
  `424de9b04279b9aa58364ab227b44c8007e0b5ba`, files `Prob/Bernstein.lean`
  (SHA-256 `a17d1e97673f074fc8f6c1310c4dfa55f1cad4883cade7bb8d14c8b064f154ca`)
  and `Prob/Freedman.lean`
  (`e9fafaa818f323e503ef2f71e18238ebeaa363bdc6cf8c2874c26120c428a997`), and
  from `nitromannitol/Centrally-Excited-Random-Walk`, commit
  `20b9f57dff29d5f1194ab02ea3f6da3a663b6988`, file
  `CERW/Generic/Martingale/FreedmanEvent.lean`
  (`57334fbcab2980161b19d7ec00cc5f031a190b2df1455a633587c9dc44815244`).
  These provide the conditional mgf/bracket/tail and predictable-stop mechanisms.
  They were source-adapted from Lean 4.32 and re-elaborated locally; no foreign
  artifact or model law was imported. The result remains discrete terminal-time,
  not continuous-time/running-max/truncated square-ice current control.
* **Joukowski--Hadamard two constants.** Pinned Mathlib commit
  `0df444a360eaa60ab8c11dca51a86af692955474`, file
  `Mathlib/Analysis/Complex/Hadamard.lean`
  (`fa390c823cb1159cd4e5e03807246a033236c31132b9c68724ed0f16f79ce9cc`), supplies
  `norm_le_interp_of_mem_verticalClosedStrip'` with its zero-boundary handling.
  `PhragmenLindelof.lean`
  (`bfc7d04dc63ca19ed4545a59fba533ea80883bea0414bc6411704f0a29463c78`) and
  `Pow/Continuity.lean`
  (`954afcfdbbc1ad9a7f52b8e6d726f21eb2b78bcab182cae499fac27350831afb`) were
  inspected at the same immutable revision, with sources byte-compared to the
  installed pinned files. Joukowski geometry and both real-target reductions are
  native. The complete Ransford book was not available; no general transcription
  is claimed, and the square-ice holomorphic inputs remain open.
* **Regular scalar `L²` transference.** No new foreign package is imported. Complete
  proof bodies in the local `LowModelL2`, `LowModelEndpoints`,
  `B1A2LowReduction`, `GeneralPPhaseConvolutionTransference` and `PhaseAugmented`
  modules at root commit `3e39cec27917624e013a707812a9103a6e5a738a` were used,
  with their hashes recorded in the member handoff. The direct generic library
  mechanisms are pinned `Equiv.summable_iff` and `ContinuousLinearMap.le_of_opNorm_le`.
  Amri--Kerfaf Theorem 2.8 and CCW remain research context, not discharged inputs.
* **Ray--Spinka scope check.** The complete arXiv-v1 source for Ray--Spinka was
  inspected at `https://arxiv.org/src/2004.00028v1`, archive SHA-256
  `49704367ab0f0a6a108e1617ddd22ba7e0548dc407f086413bb08b37d6f89169`,
  with `3color_bernoulli.tex` SHA-256
  `8377cfa9135753e04da7dcacd9e6479830f563ba8513b5e773f4c8738760219a`.
  Its nested exploration, exterior independence, exponential radius decrement and
  two-iteration success argument are not recreated by the flat-star theorem.
  The new local sign/cylinder factorization uses only the project's actual flips,
  finite equivalences and clopen weak-limit bodies; it is not that coupling.
* **Whitt and corrector removal.** Whitt's primary source, arXiv `0712.1929`,
  Theorem 2.1(ii) was independently read: it requires locally square-integrable
  local martingales, asymptotically negligible expected maximal jumps of each
  predictable covariation and maximal squared jumps of each martingale, plus
  predictable-covariation convergence to `c_{ij}t` at each `t`. The new generic
  Slutsky/corrector result uses pinned convergence-in-distribution, bounded-
  Lipschitz Portmanteau, pseudo-metric and distance-measurability proof bodies.
  It is not a Whitt theorem and does not establish any of those square-ice inputs.
* **Changing fields, second moments and row response.** These are native model
  constructions using complete local component, occupation/martingale, periodic-
  lift and reversible-resolvent proof bodies. No external square-ice finiteness,
  conditional sign, cell moment, source positivity or small-mass response is
  postulated. Their bounded scopes are recorded in `WAVE66.md`.

The complete supplied NguyenQ draft remains a reference for native mathematical
adaptation, especially its two-constants, current/martingale and corrector
arguments. It is not an external hypothesis or a theorem about square ice. No
foreign compiled artifact was added to the root, and no toolchain or dependency
was changed.

## Wave 67: process jumps and a new Aldous source survey

The new continuous-time jump package used complete pinned Mathlib bodies for
`Ioo_mem_nhdsLT`, primitive interval continuity and ordinary limit theorems.
Its mathematical scope was checked against Whitt's primary source arXiv v2
`0712.1929v2`, complete source archive SHA-256
`ae8c9f31c531b980c35b265b81d6b5227b4a7bb0fd752b2a2beb2439c4ed45b7`; the
extracted `ps_2007_122.tex` has SHA-256
`ae6098f181279f7c73e077337f75930adf78efc2b2831c6bbfcbb975a6201f61`.
Whitt Theorem 2.1(ii) still requires bracket jumps, maximal squared process
jumps and predictable-covariation convergence. Only the process-jump interface
is proved locally; the root does not import Whitt as a conclusion.

The other new mechanisms use native optional sampling, grid/matrix analysis,
component gradients, norm closures and local AE positive witnesses, together
with full proof bodies at the same pinned Mathlib revision. A user-directed
survey then found the following additional related Lean project not previously
in the ledger:

* Repository: `https://github.com/nitromannitol/critical-long-range-conductance`.
* Immutable reviewed checkout: `1b03d9726a19c6e6c7bdb09891aecf6858083dee`.
* Licence: Apache 2.0, LICENSE SHA-256
  `b40930bbcf80744c86c46a12bc9da056641d722716c378f5659b9e555ef833e1`.
* Toolchain: Lean 4.35.0-rc2. Its manifest pins Lattice-Probability
  `721505023bc12a20241c73449ec33339fcf4555f` and Mathlib
  `065356127b1dc0016f66b7283ce0ce2c4055aa55`, not the root's fixed versions.
* `LongRange/Support/Prob/Cadlag/HalfLine/AldousFinite.lean`, SHA-256
  `e46e7d745ea219c641abf999b6df813a8dc4b84414e4e5400a9ede2877c97b55`.
  Finite raw-natural stopping control transports to the half-line, extracts a
  uniform late-index window, and assembles tightness from marginal tightness
  with explicit Ethier--Kurtz and Polish hypotheses.
* `LongRange/Support/Prob/Cadlag/HalfLine/AldousHalfLine.lean`, SHA-256
  `a48da007ea7dff91504abf13347580422a223abc68ec28c500a905ba208c1961`.
  The full-sequence stopping-increment condition implies oscillation limits;
  compactness again invokes a named EK criterion. Its complete dependent-
  choice and expectation bounds were inspected.
* `LongRangeHeat/Aldous.lean`, SHA-256
  `33727545c01af495c1faf4c933f93392f19b58af7df1dc4868d0df1f0e1a04d7`.
  Dyadic-grid stopping indices produce deterministic-lag displacement bounds
  and right-continuity at arbitrary stopping times, with the literal raw
  filtration/measurability requirement.
* `LongRangeHeat/InvariancePrincipleProved.lean`, SHA-256
  `c14e0617a16e9600b2ad691482514230d5ab0e39943b99f5cca4d8a1aaea54cc`.
  Displacement estimates yield linear-in-delta stopped-increment bounds,
  compactness and conditional annealed invariance. Its EK/convergence-from-
  FDD and Nash--Davies hypotheses remain explicit.

This is a **research source for the next bounded bridge**, not a repository
claim imported as proof. Its model, filtration and metric are not square ice's.
Any adaptation must identify the actual corrected stopping times and normalized
lag, then re-elaborate on Lean 4.33.1 with a full axiom/model-fidelity audit. No
file from this project was imported or locally re-elaborated yet. The separate
Einstein-relation search result could not be acquired: the clone asked for
authentication and the public URL returns 404. It is not used as evidence.

## Wave 68: the Aldous port and open-support boundary

`Probability/FiniteAldousStoppingWindow.lean` now independently re-elaborates
the relevant finite uniformity mechanism on our own `CadlagInterval` and
`Horizon`, retaining the full-sequence raw-natural stopping condition. It shows
a uniform lag/tail window, individual and supremum stopped-increment bounds,
and the bounded Aldous modulus limit. All 13 declarations use only the three
ordinary logical axioms. This is a direct compilation of native generic
machinery, not an assumption that the corrected square-ice paths satisfy the
stopping condition nor a tightness application. EK/Billingsley, marginal
tightness and the unfinished-current residual remain outstanding.

The same wave identifies the real finite-cell normal-equation solution with the
indigenous primal minimizer through uniqueness, not through energy fit alone.
Its normalized Morera argument uses actual four-sided Fubini, sample Cauchy--
Goursat and compact-local envelopes; the genuine expected diagonal form then
holds. `WhittCorrectedBrownianApplication` spells out predictable covariation,
angle-bracket and process-jump conditions and applies Whitt only as a named
external input. These do not discharge the natural normalized bracket or its
small-mass statistics.

The new finite local band cylinder replaces Wave 67's positive-periodic-
environment singleton hypothesis. Its exact AE statement
`D.skewPart(D.phi i) ≠ 0 ↔ 0 < D.π{directSkewDrift i ≠ 0}`
uses no atom and gives original source positivity under the separate open
support hypothesis. **The singleton hypothesis may be impossible for intended
torus-cluster laws, so it must not be used toward DKKLM.** Current DLR
applicability remains to prove `IsOpenPosMeasure` for the actual full-plane
Gibbs/Gibbs-like specification, with its identifiable local finite-energy law.
Similarly, adaptive exterior independence is a finite exact first-step coupling
—not nested all-area agreement or a power law.

All of these results are independently elaborated on the unchanged root
4.33.1 toolchain against Wave 68's complete private artifact mirror. No code
from inaccessible sources is used.

## Wave 69: native applications without new external dependencies

The nine new modules introduce no new bibliographic assumption or imported
artifact. They use Mathlib Doob decomposition, the native reciprocal Fourier
operator, countable natural optional sampling, actual changing-cell minimizers,
finite DLR fibres, certified loop geometry, the native Joukowski theorem and the
exact two-mass resolvent identity. Every proof was independently re-elaborated
on Lean 4.33.1 and every new declaration audited with only the standard logical
axioms. The finite-arrival, finite-support, finite-volume, deterministic-splice
and finite-mass boundaries remain explicit in `WAVE69.md`; none is an external
QIP theorem hidden under a new name.

## Wave 70: native real-time, cell and support mechanisms

The eight new modules introduce no external Lean artifact or new named theorem
hypothesis. Their arguments use pinned Mathlib Doob decomposition and matrix
continuity, the native deterministic Poisson/martingale interfaces, adaptive
domain–Markov disintegration, an explicit finite ice configuration, resolvent
self-adjointness and one-row reciprocal estimates. The finite-grid,
finite-volume, finite-support, reversible and candidate-bracket boundaries are
recorded in `WAVE70.md`; none is presented as external QIP completion.

## Wave 71: new external Lean source review

The next native steps were chosen after new targeted GitHub searches and
inspection of complete proof bodies. These checkouts are read-only source
provenance, not project dependencies. Their toolchains differ from our fixed
Lean 4.33.1, so no foreign `.olean` was imported.

### De Giorgi–Nash–Moser

- **Repository:** [`scottnarmstrong/DeGiorgi`](https://github.com/scottnarmstrong/DeGiorgi)
- **Commit:** `6614c52af7b7c136c576cde543e9c352a575ab39`
- **Toolchain:** `leanprover/lean4:v4.29.0-rc6`; Apache-2.0.
- **Relevant files:** `DeGiorgi/DeGiorgiIteration/Energy.lean`,
  `Recurrence.lean`, `PreIteration.lean`, `Linfty.lean`, and `BallScaling.lean`.
- **Paper/version evidence:** arXiv:2604.05984v1 identifies the same research
  version and toolchain. Review included weighted Caccioppoli, absorption,
  pre-iteration, nonlinear recurrence/vanishing and rescaling bodies.

The reviewed energy/recurrence mechanisms guided evaluation of discrete cell
work. They do not establish finite-cell graph equations, the native slit
estimate, qhtail, scale-series statistics or square-ice minimizer bounds.
Continuous PDE assumptions were not imported into candidate theorems.

### General Gibbs specifications

- **Repository:** [`YaelDillies/gibbs-measure`](https://github.com/YaelDillies/gibbs-measure)
- **Commit:** `fffe01e3a5d783fbe95b629cd34b97d50939b42b`
- **Toolchain:** `leanprover/lean4:v4.36.0-rc2`; Apache-2.0.
- **Relevant files:** `GibbsMeasure/Specification.lean` and filtration/kernel
  consistency/properness prerequisites.

Review covered `IsConsistent`, proper specifications, `IsGibbsMeasure`, and
`isGibbsMeasure_iff_forall_bind_eq` / `..._frequently_bind_eq`. These are
finite-measure conditional-kernel/bind assertions, not weak-limit closedness,
full-plane open support, loop success or DKKLM identification. Actual Wave 71
DLR/sign results use the native zero-winding cluster and finite-measure π–λ
extension, not the external specification as an assumed theorem.

### Additional exact inspection records

Members also reviewed, with full 40-character commits, paths, licences and
toolchains: `scottnarmstrong/CoarseGraining` (`310d1a6bab3ba2d398cdaffec32f3c9d4b5a24be`),
`scottnarmstrong/SuperdiffusionCLT` (`86a3370af08834e804bbb307b6f10e9157036dbe`),
`nitromannitol/Centrally-Excited-Random-Walk`
(`20b9f57dff29d5f1194ab02ea3f6da3a663b6988`),
`nitromannitol/critical-long-range-conductance` (`1b03d9726a19c6e6c7bdb09891aecf6858083dee`),
and `nitromannitol/Lattice-Probability`
(`0b6994229ccf31047ae7b654ecbec59496594700`). Their minimization,
telescoping, bracket, Aldous and resolvent proof bodies were inspected for
mechanism/hypothesis fidelity. No square-ice statistical conclusion or generic
Coifman–Weiss theorem was inferred from repository names or search snippets.
Any actual reuse remains source-level and was freshly elaborated locally; many
of these reviews were deliberately inspection-only.

## Wave 72: conditional-fibre DLR and multiplier reviews

Further public GitHub Lean code was searched and complete relevant proof bodies
were inspected before choosing native targets. These remain read-only sources,
not dependencies or external theorem assumptions.

### Conditional fibres and Gibbs specifications

- **Repository:** [`or4nge19/markov-semigroups`](https://github.com/or4nge19/markov-semigroups)
- **Commit:** `0b5dd80ad918f7e8ab23bb2fac5eb9c7d373a795`
- **Toolchain:** `leanprover/lean4:v4.30.0`; Apache-2.0.
- **Relevant files:** `MarkovSemigroups/Dobrushin/Specification.lean` and
  `MarkovSemigroups/Dobrushin/CondKernelDLR.lean`.

The review covered `GibbsSpec`, `IsGibbsMeasure`, conditional-fibre measures,
disintegration and `fiberMeasure_dlr_ae`, together with the stronger Dobrushin
and coupling hypotheses of `condKernel_ae_bound`. It did not establish
square-ice weak-limit DLR/open support or DKKLM geometry. The native Wave 72
conditional four-sign law is instead proved from the existing remote law and
`ProbabilityTheory.cond`; no Dobrushin radius result is assumed.

### Harmonic analysis and transference

- **Repository:** [`vltanh/lean4-harmonic-analysis`](https://github.com/vltanh/lean4-harmonic-analysis)
- **Commit:** `4c9fb088fe3ed7452430f825730e3d23fa4d0a6a`
- **Toolchain:** `leanprover/lean4:v4.36.0-rc2`; Apache-2.0.
- **Relevant files:** `HarmonicAnalysis/Transference/ContinuousSymbol.lean`,
  `HarmonicAnalysis/Transference/Homogeneous.lean`, and
  `HarmonicAnalysis/VectorValued/Transference.lean`.

The reviewed scalar degree-zero and vector-valued estimates retain their own
symbol, action, `Lᵖ` and limiting hypotheses. They are not the required
augmented-action CCW theorem and do not supply raw/phase Cauchy convergence.
The new uniform bounded-energy reciprocal-sheet theorem is native and uses no
incompatible artifact. Atlas PR #380 was also located, but its discrete
quadratic-variation mechanism is not existence of the continuous square-ice
bracket. No result was credited from a repository description or PR summary.
Members additionally reviewed exact DeGiorgi, Atlas, CERW, CoarseGraining,
Gibbs, Lattice-Probability and harmonic-analysis proof bodies. Any actual
argument was freshly re-elaborated locally; all unrelated source inspection
remains explicitly labelled inspection-only. The eight Wave 72 exports use
only the standard logical axioms, with boundaries in `WAVE72.md`.

## Wave 73: stopping, finite Gibbs and cutoff reviews

At `facebookresearch/atlas-lean` PR 380 the finite predictable-variation
stopping proof was read at `99015e812c8e83220704d76859a416a3ff6b1e47`, Lean
4.35.0. Its separate usage restriction followed by Apache-2.0 text is recorded.
Mathematical stopping/energy-review did not create an external bracket theorem
or a copied dependency. The native real-time-grid theorem and its finite-time
`L²`, truncated-energy and uniform-integrability proofs were locally elaborated.

`mrdouglasny/lgt` at `b8793ccf6a51e00e9e2b1685ba191b8626e37137`, Lean 4.30.0,
Apache-2.0, provided inspection of exact finite-link gluing, product/Haar
integrals, normalized conditional measures and exterior support. These are not
full-plane square-ice DLR, sign law or open support. TauCeti PR 2685 was inspected
as a roadmap with explicit `sorry` heads and FCLT out of scope, not as a source
theorem. TauCeti PR 42083 at `375a276f19e26ebb0c67add274ba390e221b3d9c`, Lean
4.37.0-rc1, Apache-2.0, supplied inspection of continuous either-sign mass
Caccioppoli/local boundedness. Its assumptions and geometry do not transfer to
the discrete graph, and its PR was closed/unmerged when checked. All relevant
native proofs use pinned Mathlib APIs or independently proved finite formulas.
No external artifact or new named target hypothesis was imported.

The abandoned raw/phase candidate was corrected in scope by its own
counterexample: operator-norm cutoff convergence is false, not an unresolved
positivity condition. The completed two-theorem obstruction is native; the
unfinished raw bridge is not counted as progress. This avoids treating the
scalar bounded-energy sheet estimates as an operator-norm Cauchy statement.

During integration, `TBUGTB/brownian-motion` at
`4b4a72c5ef0048f3cf804407886b9c782c8b5a0d`, Lean 4.30.0-rc1, Apache-2.0,
was also reviewed for a subsequent Brownian-law direction. Its
`BrownianMotion/Gaussian/BrownianMotion.lean` body constructs `brownian` and
`wienerMeasure`, proves finite marginal Gaussian laws and uncurry measurability,
and places the Brownian continuous path in a measurable space of continuous
functions. Other files in that checkout contain unfinished stochastic-integral
and capacity proofs, so there is no repository-wide completeness claim. Most
importantly this construction is not a martingale FCLT, J1-tightness theorem,
normalized continuous bracket or square-ice identification. It is inspection
provenance only, not a newly imported dependency.

## Wave 74: restart, graph and bridge mechanisms

Continued exact public-code review included Atlas stopping-energy at
`99015e812c8e83220704d76859a416a3ff6b1e47` and finite-link Haar/Gibbs code at
`b8793ccf6a51e00e9e2b1685ba191b8626e37137`, under the previous scope/licence
records. Neither is a spatial future strong-Markov theorem for this project.

Continuous either-sign PDE Caccioppoli/local bounds at
`375a276f19e26ebb0c67add274ba390e221b3d9c` provide comparison for nonnegative
and signed cutoff/mass terms only, not a finite-cell graph incidence or Moser
theorem. CoarseGraining and DeGiorgi proof bodies at the already pinned
immutable revisions were inspected for affine competitor/energy comparisons.
The endpoint-incidence, mass-perturbation and coordinate formula proofs are
native finite-dimensional or finite-probability work.

Complete `TBUGTB/brownian-motion` source at
`4b4a72c5ef0048f3cf804407886b9c782c8b5a0d` supplies continuous Brownian
modification, marginal Gaussian laws and `wienerMeasure`. It does not provide
bracket convergence or FCLT, and unfinished stochastic-calculus files elsewhere
in the checkout remain excluded. Harmonic-analysis at
`4c9fb088fe3ed7452430f825730e3d23fa4d0a6a` supplies Euclidean/torus multiplier
comparison, not the counting-measure raw-sheet bridge or augmented CCW action.
The two-sided raw isometry and bounded-row strong approximation are native,
freshly elaborated proofs. No foreign code artifacts or dependencies entered
the root.

DKKLM primary-source review at arXiv 2603.06268v1 records the specific external
component and arm/radius propositions left as hypotheses. Stationary
translation per seed and the countable almost-everywhere intersection are native
proofs, not a purported formal proof of the external statistical tail.

## Wave 75: corrected discrete identities and annealing

Atlas PR877’s exponential-renewal process was read at
`3dbf7405076b3992348128ca79810c9bb9de39f3`. Its joint Poisson increment proof
consumes iid exponential gaps at Lean 4.35.0, not native history-dependent
trajectory independence. Its inspection-only boundary includes a separate usage
restriction sentence before the Apache notice.

TauCeti PR38585 at `ac4141a517161ce2416ff7c063bfbb5e14e056a0`, Lean 4.37.0-rc1,
was scoped to scalar stopped event identities using countable fibres and dyadic
limits. It does not establish spatial skeleton renewal or a square-ice bracket.
The PR recorded closed/unmerged state when inspected. Its bodies are not root
dependencies.

CERW, critical-long-range-conductance and TBUGTB/brownian-motion provided useful
comparison for discrete martingale congruence, annealed mixture notation and
continuous BM modification. They do not discharge the current square-ice
regularity or source-mechanics premises. Native reproduction happened under
pinned Mathlib only, and no foreign artifact was introduced.

Radius-tail moments came from layering with dyadic caps on a proved null event
of infinite components, not by assigning a zero radius to ∞. The primary DKKLM
tail hypothesis remains conditional. Finite flat-pair positivity is atomic and
cannot be extrapolated to weak-cluster support. The annealing theorem preserves
its explicit path-family strong-measurability premise; its mixture identity is
proved from the actual measure/clock/skeleton laws, not from a notation match.

## Wave 76: finite laws, real compensation and path measurability

The required external review was again based on complete immutable bodies, not
on file existence or search excerpts. Atlas PR 877 remains at
`3dbf7405076b3992348128ca79810c9bb9de39f3` (Lean 4.35), inspected only under its
recorded usage-restriction + Apache boundary. Its exponential-renewal/Poisson
increments neither prove disjoint canonical square-ice product laws by
citation nor imply spatial restart. TauCeti PR38585 remains at
`ac4141a517161ce2416ff7c063bfbb5e14e056a0` (Lean 4.37.0-rc1, Apache-2.0;
closed/unmerged when recorded); scalar stopped countable-fibre/dyadic bodies do
not establish spatial-future independence or arbitrary event-wise conditioning.
The native finite count laws and m2 cross-moment accommodate those distinctions
rather than importing a stopped-process theorem.

CERW at `20b9f57dff29d5f1194ab02ea3f6da3a663b6988`, path
`CERW/Support/Norm/QuadraticProcessMartingale.lean` (SHA-256
`391770b9eb819e5ac3f9c55431fa05849cd0bb225f4028a56ab6561da05febb8`), Lean 4.32,
Apache-2.0, was rechecked for genuine `Martingale.congr`/adaptation mechanisms.
The mixed-product work re-elaborates that argument locally, using pinned Mathlib
`Mathlib/Probability/Martingale/Centering.lean` and the two process's actual `L²`
integrability. It does not use CERW's model or claim that CERW supplies square-ice
covariation. All other imported conditional-expectation, product-kernel and
filtration facts are from the unchanged root or pinned Mathlib at
`0df444a360eaa60ab8c11dca51a86af692955474`.

`nitromannitol/Lattice-Probability` at
`0b6994229ccf31047ae7b654ecbec59496594700`,
`LatticeProb/Prob/FiniteOutputNormalization.lean` (SHA-256
`5eda3d70f3bd8682d819b69afe0a8df081bf5cf58a1a31997c75e723753b3838`),
Lean 4.32, Apache-2.0, was reviewed for finite uniform normalization. The original
adaptive law derives its filtered point mass from the original adaptive pair
formula and native four-pair event mass, not from this external theorem or text.

TBUGTB/brownian-motion at
`4b4a72c5ef0048f3cf804407886b9c782c8b5a0d` continues to provide continuous-BM
comparison only. It does not supply the scaled square-ice jump path's measurability,
the custom J1 Borel structure, an approximation theorem or tightness. Wave 76 stops
at correct finite-coordinate/product measurability plus zero-time/horizon J1 cases.
Its remaining positive-U/T functional-space problem is explicit rather than
naming a Brownian theorem as evidence.

All eight new modules are native source using the root and pinned Mathlib.
No foreign artifact, dependency or new statistical hypothesis was introduced.
The detailed directions' `BACKGROUND.md` files record exact immutable paths,
toolchains, licence positions and inspection-only versus actual native mechanism
use. Coordinator reproduction and the root 542-audit sweep establish only the
bounded declarations recorded in `WAVE76.md`.


## Wave 77: exact new source review before starting the swarm

The coordinator's required pre-wave GitHub search and full-body reviews are in
`.scratch/public-review/WAVE77_SOURCES.md`; source hashes are in
`.scratch/public-review/wave77/SOURCE_HASHES.sha256`. The standing procedure is
also committed in `SOURCE_REVIEW_POLICY.md`: **search GitHub before each new
wave**, record immutable commits and licences, then distinguish inspection-only
review from actual native reuse. Broad Ceramic queries returned nothing here;
Linkup follow-up located the three sources below.

* RemyDegenne/brownian-motion at
  `8fd8dc52830cdd07cf9cc8eadd533e284425fa6f`, Lean 4.36.0-rc2, Apache-2.0,
  `BrownianMotion/StochasticIntegral/Cadlag.lean`. Its actual no-accumulation
  and finite-large-jump arguments were natively ported to the project's own
  `CadlagInterval`. Only the selected source is used; other files with proof
  holes, including `DoobLp.lean`, are not evidence or dependencies. This still
  leaves measurable jump parameters, approximation and `hpath` unresolved.
* Percolation-Rigidity at
  `0b11e694aaa28b906f7006d3cfe6486bf8ab1828`, Lean 4.32, Apache-2.0,
  `Rigidity/Proofs/Corrector/DarioCellEnergy.lean`. Its full cluster potential
  and projected-field edge-energy proof was inspected only. It is not used as a
  weighted-Rect, Caccioppoli/Moser, focal-slit or physical-response theorem.
* TauCeti PR35836 at
  `66e2293210855c0689c971f78fe4637a9a34eca3`, Lean 4.36.0-rc2, Apache-2.0,
  with API-recorded closed/unmerged status. The terminal/finite/countable/right-
  continuous Doob-L2 argument was re-elaborated for the genuine shifted joint-
  natural filtration and dyadic grids. It is not a native stochastic-process or
  tightness import; all square-ice filtration, path and moment obligations were
  proved locally.

Detailed attribution and exact source paths/toolchains are retained in Wave 77
`BACKGROUND.md` files, `SquareIce/THIRD_PARTY_NOTICES.md`, and the new
finite-large-jump source comment. No foreign package, compiled artifact,
Mathlib upgrade or new external premise was introduced. The integrated root
build and 550-audit check, not external declarations by name, establish the
bounded declarations listed in `WAVE77.md`.

## Wave 78 — pre-board GitHub search and exact bodies (applied 2026-11-25)

The pre-wave coordinator review is `.scratch/public-review/WAVE78_SOURCES.md`.
It was performed before `smwvjv4at` and was followed by complete source reads,
not merely repository suggestions. Head commits and hashes below were measured
from the actual preserved text. Use under the newer Lean 4.32 toolchains is
inspection/re-elaboration only; the root's 4.33.1 and pinned Mathlib remained
unchanged, and no upstream artifacts entered the build.

### Christian Garry / `cgarryZA/LevyStochCalc`

- Immutable commit: `59d2f3a8da3b6bb807e595b26721177099622dc3`.
- Licence: Apache-2.0, Christian Garry; toolchain Lean 4.32.0.
- `LevyStochCalc/Analysis/CadlagJumps.lean`, SHA-256
  `80aefd60764dd9d5d1edc2042e881dfba15df50b6dd452520e9938b2233a6eae`.
  Inspected in full: isolating radii, countable left-jump sets and AE
  left-limit equality. Inspection only; no positive-time hpath supplied.
- `LevyStochCalc/Poisson/JumpTimes.lean`, SHA-256
  `9d24dfeaafaa38933c5271462af30abcfeb5c6588bbdc888a0e1ed39c9087466`.
  Inspected in full: rational-measurable events, arrival stopping times and
  finite-window monotone enumeration. The finite-window mechanism was
  **natively re-elaborated** in the choice-free `JumpClock.arrivalIocEnum`
  dictionary and credited in the source header and `THIRD_PARTY_NOTICES.md`.
  No spatial-future/filtration stopping result is imported.
- `LevyStochCalc/Martingale/CadlagModification.lean`, SHA-256
  `9d2309b42ae13c80802f46963122cc59aab44a494e88de6a1acac55c8d569b12`.
  Inspected in full. Its right-continuous-filtration hypothesis and
  in-measure/L2 requirements were kept explicit. The new square-ice
  right-continuity results do not discharge the filtration gate.
- `LevyStochCalc/Analysis/FiniteJumpSum.lean`, SHA-256
  `e4c5d9b2a40d1c3a2def02b6083a9253cd81271da87ec450118d2d3350dd532d`.
  Inspected in full, inspection-only: finite jump sums and dyadic Riemann-sum
  mechanisms. No actual J1 or independent-future limit follows.

Selected files contained no scanned forbidden proof placeholder. This does
not imply completeness of the whole external repository or compatibility with
the root's pinned Lean dependencies.

### LeanLevy contributors / `chenle02/LeanLevy`

- Immutable commit: `7e73fd9b23ad52956ec2756a815889a783131ce4`.
- Licence: **MIT**, LeanLevy Contributors; toolchain Lean 4.32.0.
- Exact complete body: `LeanLevy/Processes/Cadlag.lean`, SHA-256
  `2f3a92745aa8e09fd326b014d6bdcc1d46af37273d9262269e91834236e1cee6`.
- Scope: Nat-valued left limits, right-continuous step indicators, admission of
  locally uniform cadlag limits and NNReal composition. Inspection-only here;
  no actual mesh-to-J1 limit or strong-measurability result is claimed. No code
  from this MIT file was embedded, and no licence was replaced by Apache text.

The older Remy/TauCeti/Percolation boundaries in the Wave 77 receipt still
apply. Statements proved in native root sources are Lean-checked results;
these external bodies do not discharge any remaining QIP or main-target input.

## Wave 79 — new source search, inspection-only results

Before `smwvl006z`, fresh Ceramic and Linkup GitHub searches were performed;
`.scratch/public-review/WAVE79_SOURCES.md` and `wave79/SOURCE_HASHES.sha256`
record actual queries, checkouts, toolchains and immutable hashes. All seven
accepted new native modules are independent root elaborations; this receipt
does not represent an external artifact/import or a discharged native premise.

### `facebookresearch/atlas-lean`

`MathlibExt/Probability/Martingale/FunctionalCLT.lean` was read completely at
`686c8b885d3a9b48fd60a85e14ed4d1e22a9cc5e`, SHA-256
`9d997af1692691e6aa0d1d6da490feaa64abc09511976ec256cb0723c09c5505`.
Toolchain 4.36. Meta's repository LICENSE is Apache-2.0 with an additional
first statement restricting ML training; that full text is retained in the
review tree. Genuine scalar J1/finite-step/Slutsky and continuous-to-D transfer
bodies were inspected. Crucially the file *itself* leaves separability,
Billingsley-metric completeness and Borel=projection unproved; its FCLT covers
its explicit iid/Bernoulli settings only. No separation or hpath theorem was
assumed. No code was copied, adapted or imported.

### `TauCetiProject/TauCeti`

The full `Analysis/Fourier/MihlinHormander.lean` was read at
`99132078e53b2537807e50bd1835ab67c46ed3e4`, SHA-256
`88992146b89f1dfced05c14fddd3e720cf649e4a1625f5c89bc588e729bc8750`;
`Analysis/Distribution/Sobolev.lean` at the same revision has SHA-256
`6336a8c6a46b3f5252704906c1028f750d90709d3ff45e37843da0ef7bb96412`.
Toolchain 4.37-rc1; The Tau Ceti contributors, Apache-2.0. It proves real
continuous-volume scalar and operator-valued Mihlin–Hörmander bounds under the
smooth-away-origin derivative scaling and finite-exponent conditions, with
temperate growth where used. The Sobolev wrapper's untempered-symbol multiplier
is the junk value zero; its documentation explicitly excludes origin-singular
symbols. Neither body gives a lattice Mikhlin theorem or augmented-action
transfer. Earlier open tauCeti PR heads were resolved as
`6eee94f69a2f1cb6d8c970aa284c5d2d5e41f1cf` and
`d7cb0f1b178e8bd1ce8d86b8ed57eac9a393c601`, with Bors-merged PR pages,
but the described text is the pinned current-main body. No foreign `.olean`,
dependency or toolchain update was used.

Selected bodies had no proof-placeholder scan hits. This is not a compilation
claim under the root 4.33.1 ABI or their dependencies as a whole. TauCeti's
continuous volume theorem was not used to manufacture an estimate for the new
concrete bounded Fourier band; that band obtained its estimate natively by
exact product differentiation and endpoint integration by parts.

## Wave 80 — fresh source inspection and application boundaries

Before `smwvmflpx`, further Ceramic and Linkup searches were made. The queries
and retained exact text hashes are `.scratch/public-review/WAVE80_SOURCES.md`
and `.scratch/public-review/wave80/SOURCE_HASHES.sha256`. The source reviews
below limit mechanisms; none of these external bodies supplies a native missing
QIP premise or changes the pinned Lean 4.33.1/Mathlib environment.

### Percolation-Rigidity: finite graph estimates

`nitromannitol/Percolation-Rigidity` at
`0b11e694aaa28b906f7006d3cfe6486bf8ab1828`, Lean 4.32.0, Apache-2.0.
`Rigidity/Proofs/Poincare/MultiscalePoincareHolds.lean` proves an all-real-
`q ≥ 2` heat/multiscale box estimate under its own heat kernel, centring and
graph data. `Rigidity/Proofs/Poincare/BoxMaximal.lean` proves discrete maximal
estimates for nonnegative summable inputs at `p > 1`. Both bodies were read
completely. Neither identifies the square-ice doubled joined-Rect weights,
zero-boundary test class or source terms; no automatic all-scale Moser, focal-
slit or response consequence was inferred. The new Wave 80 shifted-power
fragment is a native finite-graph calculation instead.

### Riesz-Gases: periodic Fourier dictionaries, not discrete transference

`matthewrosenzweigwork-max/Riesz-Gases` at
`5569eefb2686e745f3c425cd7635f30ef9e3d3f3`, Lean 4.34.1, HRS licence retained
in the review tree. The inspected `HRS/lean/HRS/Torus/Basic.lean` has SHA-256
`19fe172c269b0ef6f268a685273477067a8f7cb826058ec43ca5c626064b0fa7`.
It supplies torus lift/periodicity, finite-dimensional Fourier modes and
orthogonality/Parseval, plus smooth mode/derivative controls using `Lattice.jp`.
Only these bounded mechanisms were considered. It is not a general discrete
Mikhlin theorem or an augmented-action CCW transfer. No source body was imported
or used as a substitute for the native concrete band estimate.

### Atlas and TauCeti rechecked

Atlas at `686c8b885d3a9b48fd60a85e14ed4d1e22a9cc5e`, FunctionalCLT hash
`9d997af1692691e6aa0d1d6da490feaa64abc09511976ec256cb0723c09c5505`,
continues to leave J1 separability, Billingsley completeness and Borel=
projection explicitly unfinished in its own source; no such theorem was
assumed for the native finite-knot construction. TauCeti at
`99132078e53b2537807e50bd1835ab67c46ed3e4` was rechecked at the same files and
hashes listed under Wave 79. Its continuous-volume smooth-away-origin,
finite-dimensional derivative and temperedness requirements do not become a
lattice or augmented-action theorem by renaming.

All eight accepted Wave 80 modules are native root proofs. Foreign compiled
artifacts, new dependencies and toolchain substitutions were not used. The
individual `BACKGROUND.md` records distinguish inspection-only mechanisms from
native work; acceptance covers the stated finite fragments only.

## Wave 81 native additions, and subsequent mechanism-level research

Wave 81 adds no external dependency. Positive-time scaled-path strong
measurability, real-time finite-grid Hermitian positivity, continuous bracket
jumps, endpoint-to-vertex shift moments, stopped increments on spatial hitting
fibres, positive reciprocal-rate differentiation, full finite-diamond first
height marginal, and all-input raw `L²` reciprocal convolution were proved
natively and integrated. Copies of accepted private modules and full root
verification form its receipt, not external CI.

Later source review before `smwvpd50h` used fresh Ceramic and Linkup searches
and exact public checkouts. The durable coordinator-curated records are
`PUBLIC_REUSE_PLAYBOOK.md` and
`PUBLIC_REUSE_RECEIPTS.md`. They give actual theorem statements and bodies,
whole 40-character commits, Lean/mathlib/toolchain pins, licences,
source-file hashes, applicability failures and independent replay results.
Their recommendations concern proof principles and limited applicability, not
new theorem assumptions on the square-ice model.

Notable new positive mechanisms:

- Atlas `47c3de095f794cbbc4a749c1cacedb091bee7fe2`: conditional-variance CLT,
  Lenglart and step-J1/FDD assembly beyond the older iid-focused survey.
- IDLA-Cylinder-GFF `0fd17de…`, with actual Lattice-Probability dependency
  `fcfd4332…`: McLeish predictable truncation and bounded discrete
  Freedman mathematics, distinct from full square-ice random brackets.
- FejerProject `339e782…`: a full source/axiom probe genuinely elaborating
  under Lean 4.33.1 and using only propext, Classical.choice, Quot.sound.
- Percolation-Cluster-Homogenization `14d0d209…`: reflected triple-cube Sobolev,
  to be translated between actual joined duplicate weights and boundaries,
  rather than assumed from Euclidean lattice Boolean conventions.
- LevyStochCalc `59d2f3a…`: right-L1 filtration continuation and a checked
  set-integral compensation criterion, both privately re-elaborated.
- critical-long-range `a1c5ccd…`: localized killing and large-ball
  concentration patterns, conditional on model-specific statistics already
  proved or separately constructed rather than adopted globally.
- HighContrastHomogenization and SuperdiffusionCLT: independent-shell,
  recurrence/energy examples whose domain assumptions do not transport without
  a full square-ice statistical dictionary.

Negative and narrowing results included in that receipt:

1. **Wiener-symbol conclusion:** a summable kernel gives a continuous symbol,
   whose operator norm is a sup norm. The native sawtooth's two one-sided
   limits ±πi force at least π operator distance from any continuous
   approximant. No arbitrary summable approximants can converge to the singular
   sawtooth at p=2. Fejér has a positive regular C² counterpart, but never
   supplies this singular approximation or direct augmented CCW.
2. **Focal-slit correction:** the literal focal slit [5/3,11/3] is disjoint
   from the unit transport interval [1/2,3/2], and `C_y−C_1` is not `C_y≈I`.
3. **Class DL warning:** current public class-DL code body is helpful, but the
   local `DoobMeyer` and predQuadVariation path has actual `sorry` backed
   definitions/wrappers and optional-sampling dependencies. This cannot be a
   shortcut to a faithful all-real-time natural bracket.
4. **Six-vertex restriction:** `Z6Vn 1 n n (n/2)` supplies only vertical
   half-filling, corresponding to `ZeroHorizontalWinding` and not balancedness,
   both winding constraints or DKKLM; new six-vertex or ancillary code with an
   unresolved licence was used only as an explicitly limited inspection input.
5. **Foundation duplicates:** current MarkovProcess C₀/Feller resolvents and
   Lightlike Karamata don't bridge the actual response/statistics hole. The
   native full-plane Green–Kubo identity and Tauberian assembly already exist;
   importing strong regular variation would be comparing the wrong target.

These conclusions were independently inspected with source hashes and replay
scripts. They do not close DKKLM/DCHLRR/Ray–Spinka, Amri–Kerfaf/CCW, the
normalized bracket, changing-cell Moser, source positivity, spatial maxima,
small-mass response, tightness or MainMomentStatement. No cited external
result silently entered root code, and no foreign `.olean` or toolchain change
was made. No update was made to the indispensable original sources or their
own scope status in the previous receipts.
