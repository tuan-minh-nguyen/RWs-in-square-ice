# O1: what remains, a detailed completion programme, and external sources

## Status and purpose

This is an implementation-oriented work programme, **not a proof of O1 and not a
statement that completion is assured**. It is based on the current committed
Lean project and on independently checked local and primary sources. The main
theorem (`thm:main`), `qip`, and full O1 remain open. Root commit `7501224`
contains many verified supporting modules, not a finished O1 argument.

The newest O1 result is accepted only in its bounded scope and independently
replayed: `.ultramath/smwxy7ekb/m1/SelectedFieldFlatPairSigns.lean`,
`.../ActualE3Obstruction.lean`, and `.../ActualE3ObstructionClient.lean`.
It proves both a real selected-field quarter law and a countermodel to the
literal unrestricted E3 definition. That second result changes the order of
work: an invalid conditional-sign interface cannot simply be strengthened with
more limits or statistics.

There are three distinct categories below which must not be conflated:

1. **already proved native Lean results**;
2. **published mathematical results which may be formalized or cited as
   explicit conditional inputs**;
3. **public Lean code which may be adapted after exact source/version review**.

An input record is not discharged by naming an external theorem. An axiom audit
alone does not establish that the intended mathematical model has been built.
Conversely, an accepted published input is not a Lean definition of the model
which it concerns.

## 1. What is already available, and what it does not solve

The following are useful native foundations, not completion claims:

- finite height/proper-colouring dictionaries and exact finite uniform-law
  transport;
- actual finite planar signed and absolute-height FKG/CBC and ordered couplings;
- abstract Ray–Spinka Proposition 2.2 with original varying domains and correct
  ordered local-mixing limits;
- finite Ray–Spinka path normalization and a level-$(2,1)$ global circuit
  blocker, not general source-quad duality or RSW;
- an exact planar alternating/native law bridge at finite volume, preserving
  the origin-colour fibre and native normalized-height cylinders;
- source-simple eligible-child types, stopping, maximum domain and matched
  height, together with bounded shell saturation and genuine nonterminal
  clients;
- strict nesting of two specified simple diagonal loops;
- a positive simple-raw-outermost comparison plus an actual unit-step,
  two-island obstruction to unconditional raw-list covering;
- balanced/zero-winding weak clusters, with reversal/translation mechanisms;
- spectral additivity, grouped component/energy identities and some moment
  comparisons under explicitly retained statistical hypotheses;
- a selected-field flat-pair law: on any selected-field event at an actual
  zero-winding weak cluster, a fixed physical sign pair has exactly one quarter
  of the mass of the flat-pair/event intersection. The full-plane marked
  physical component family there has two singleton components.

These facts do **not** supply a full-sequence Gibbs identification, arbitrary
nested-component signs, a simultaneous changing-cell law, an actual radius or
crossing theorem, full RSW, a Gaussian free field, `qip`, or `thm:main`.
Percentages in old planning documents are work estimates, not proof progress.

This programme keeps parts that hold under weaker selected-field conditioning,
but does not treat those special flat cases as if they supplied arbitrary
physical-component laws.

## 2. The blocking E3 interface error

The current `E3PhysicalComponentSignInput` quantifies over a bounded observable
family depending on arbitrary good-environment data. A coefficient is allowed
to examine the actual signs being flipped.

For an all-plus flat pair, take a coefficient of the schematic form

$$F(\omega,\varepsilon) = \mathbf 1_{\text{all-plus}}(\omega)
  \operatorname{spin}(\varepsilon_0(\omega)).$$

Its fair average over the resampled Boolean signs is zero. But evaluating it at
the **actual** signs gives the indicator of the all-plus event. The displayed E3
identity therefore forces that all-plus event to have measure zero. A genuine
stationary zero-winding finite two-torus law assigns it positive probability,
through the exact quarter law and the positive flat-pair mass. This is not a
non-integrable integral or a default-zero technicality.

Consequences:

- the existing unrestricted interface cannot be asserted generally and then
  used as though it were the desired physical theorem;
- the counterexample does **not** show that every intended balanced limit has a
  charging-positive all-plus event;
- it certainly does not contradict DKKLM's actual conditional flip theorem;
  rather, the current Lean quantifier allows observables outside the proper
  conditioning field;
- a correct formulation must restrict coefficients to the selected geometry,
  or directly specify an appropriate conditional kernel. Merely requiring more
  integrability, compactness, convergence, radius decay or positivity is not a
  repair.

The two-torus counterexample and its exact companion quarter law have a full
private-current-root replay with 37 declarations, standard logical axioms only.
The next step is a new conditional-sign definition and a consumer audit, not a
proof of the old structure.

## 3. Remaining O1 objectives, with completion tests

### 3.1 Intended full-plane law and symmetries (E1)

**What remains.** Construct the intended full-plane square-ice measure,
including lattice isometries, arrow-flip/reversal compatibility and its
normalized-height/arrow marginal. `StationaryModel` alone is too weak: any
arbitrary stationary measure could satisfy it formally without being the
intended zero-slope square-ice law.

**Source distinction.** DKKLM Theorem 2.2 gives existence of the infinite-volume
measure for $a=b=1$ and $c\in[1,2]$, including square ice $c=1$. It gives a weak
limit with ordered $M\to\infty$ followed by $L\to\infty$ convergence, uniqueness
as expressed in equation (6), and invariance under the automorphism group of
$\mathbb Z^2$. This is not identical to having an arbitrary weak-cluster point.
DKKLM Lemma 18.7 supplies the related full-plane, cylinder and
full-plane-as-limit-of-cylinder limits.

**Remaining work.**

- Build the exact balanced torus/cylinder sequence and convergence fields.
- Decide whether to realize the ordered limit first and then derive a diagonal
  specialization, or prove the manuscript's diagonal specialization with an
  explicit reduction to it. Full-sequence diagonal convergence is not the same
  as `exists_balanced_cluster`.
- Keep balanced, both-zero-winding, wired/alternating planar and Gibbs limits
  distinct. Transfer transpose, reflection, arbitrary generated lattice
  isometries and phase-augmented translations from one *fixed* law.
- Identify normalized height and arrow marginals with that same law; do not
  obtain them by a generic compactness choice.
- Prove `BalancedPlaneLimit` from those explicit data rather than retaining it
  as a name for whatever measure is convenient.

**Completion test.** One model-level `BalancedPlaneLimit`, with the actual
sequence and a proof of full (not merely subsequential) weak convergence,
matching DKKLM symmetries and the native normalized-height lift. If only a
weaker conditional theorem remains available, report it as conditional.

### 3.2 Coherent conditional component signs (E3)

**What remains.** A varying finite family of physical components with fair
independent conditional signs on selected-field cylinders, bounded component
interfaces and the pinned/arrow marginal needed by the consumers.

**Source class.** DKKLM Lemma 14.7 conditions on $(\sigma_\circ,\omega)$ and gives
fair signs for every *bounded* connected component of $\mathbb R^2\setminus\omega$.
Theorem 17.1 gives the full-plane flip property and bounded components almost
surely; Lemma 18.7 transfers that property through cylinder and full-plane
limits. This supplied field is not an unrestricted chosen sigma-algebra and does
not license the counterexample coefficient above.

**Remaining work.**

- Introduce a coherent coefficient/kernel interface. A suitable condition must
  force coefficients to be measurable with respect to the selected geometry
  actually fixed under the flip, or to be a pullback through a documented
  enrichment selected-field map.
- Keep `E3Legacy` only to record and refute the unrestricted version; do not
  pretend it was a valid proof structure or delete its counterexample.
- Construct finite conditional flip kernels where uniformity of alternate
  configurations gives independent conditional signs. Establish uniform mass
  before any normalization, so conditioning on a zero-probability event does
  not manufacture a hidden default law.
- Pass finite-cylinder flip statements to the actual balanced/Gibbs law through
  weak convergence. In general, conditioning and limit do not commute
  automatically: work at the exact clopen events, handle positive denominators,
  avoid normalized divisions by zero and carry boundary classes correctly.
- Map actual `physicalComponents`, `actualComponentSigns`, agreement edges,
  pinned signs and normalized heights into those kernels. Do not replace them
  by an auxiliary iid seed model.
- Audit each consumer of the old sign input and migrate only after replacing
  its requirement with a proved coherent condition.

**Acceptance test.** A varying-component observable theorem with exact
integrability, measurable event ranges, fair *joint* sign products and two or
more components explicitly constructed. The flat-pair quarter law is a useful
first client, not the final test. Test at least one genuinely nested component
family and a pinned marginal rather than just two deterministic singletons.

### 3.3 Nested external boundaries and selected signs (E4)

**What remains.** One common AE event carrying bounded relevant components,
nested external boundaries and alternating signs in the native potential
reconstruction.

**Source class.** DKKLM Definition 20.1 (parent rule), Lemma 20.4(iv), and the
bounded/full-plane conclusions in Theorem 17.1. Merely having a positive circuit
does not prove that every external boundary of every marked component is nested
or that consecutive relevant layers alternate by exactly the prescribed rule.

**Remaining work.**

- Prove the finite parent/circuit dictionary, including exactly what a bounded
  component, its enclosed interior and exterior are in this project's signed
  representation.
- Identify each parent-relevant external boundary as the boundary of a finite
  connected component in the complement of agreement edges. Show nesting,
  sign-reversal and finite-record measurability, then take countable AE
  intersections.
- Preserve orientation conventions. The normalization
  $h^{(+)}-h^{(-)}=2\chi_C$ and the alternating sign are mathematical contents
  of `the potential reconstruction`, not cosmetic matters provable from global
  polarity alone.
- Prove `DKKLMFullPlaneInterface` only after those clauses have actual model
  witnesses. Local nesting already proves neither the global bounded-component
  nor the full parent-reconstruction inputs.

**Acceptance test.** At one nontrivial multi-layer component family, identify
  the total nesting order, the parent's exterior boundary, sign alternation and
  reconstructed potential with exact signs. Some of the current raw-loop
  counterexamples (e.g. two disjoint-island raw unions) should remain visible
  as exclusions and must not be smuggled into source-simple statements.

### 3.4 Actual radius, crossing and arm inputs (E5)

**What remains.** Actual geometric definitions of `E.K`/`E.Z`, deterministic
trapping and count-bounding theorems, and their probability estimates. Merely
having algebraic `CrossingArmTails` is not construction.

- `ActualRadiusCircuitInterface` needs absence of a precisely defined arm/crossing
  configuration to force both finiteness of the component and
  $\operatorname{componentRadiusTop}\le L$.
- `ActualSameScaleCrossingInterface` needs an actual source count bound, not a
  generic count of hypothetical crossings copied from another probability
  model.
- Conditional positive-circuit and protective-tail proofs are still missing.
  `ActualPositiveCircuitRadius` and `ActualProtectiveCircuitOrientation` are
  existence/bounded-radius mechanisms, not the desired power tail.

**A concrete partial geometric result is now independently replayed.** The new tent-height example has two actual signed agreement circuits and Jordan separation. Its alternating-arm number is zero, so its published scaled cut-arm counter is zero, and the already-proved root implication gives `componentRadiusTop ≤ 120` with a finite nonempty physical complement. Its Dirac radius-tail mass is an exact client, not an intended stationary law. The adapter `actualRadiusCircuitInterface_of_K_eq` applies only when the supplied external `E.K` equals that literal counter; it does not manufacture the tails, positivity parameters or the source-count inequality.

**Exact source inputs.** DKKLM Lemma 19.1 is a log-linear crossing-count bound,
with a buffer condition on the conditioning event ($\ell^\infty$-distance at
least $w/5$ from the rectangle). Theorem 19.7 bounds the arm tail by
$(r/R)^{c_{\mathrm{arm}}n^2}$, conditional on even spins and edges that do not
intersect the radius-$R$ ball. Corollary 16.6 and Theorem 17.1(vi) supply the
circuit estimates in the actual percolation representational model. These
hypotheses are different from blanket stationarity or `remote height` alone.

**Remaining work.**

- Give the native geometric K definitions and prove that nonzero K forces the
  corresponding circuit or crossing. Do not define K so that its vanishing is
  tautologically the desired radius inequality, nor use diameter/cardinality
  proxies merely to manufacture a zero case.
- Prove the finite-component envelope: a suitable circuit separates bounded
  interiors from unbounded complement components and controls the dual radius.
  Its primal/dual geometry, parity, source-simple loop constraint and exact
  enclosed set all have to match.
- Formalize the actual conditional arm count, including the buffer field and
  exponent. Then apply exponential-tail or second-moment mechanisms only after
  the geometric bound identifies the correct random variable.
- Derive radius/count tail estimates and protective-circuit probabilities with
  uniform constants from the appropriate conditional field; dependent
  geometries of distinct radial intervals must not be made independent by fiat.

**Acceptance test.** One finite test with an explicit annulus, a nontrivial arm
count and its finite radius, then an AE `ActualRadiusCircuitInterface` instance
whose `K=0` branch correctly returns the `top`-valued radius bound. Also test
`K>0` and an infinite component separately to detect a bogus finite-radius
default.

### 3.5 Simultaneous AE dyadic geometry and the common conditioning field

**What remains.** A simultaneous odd-seed saturated dyadic family on one AE
 event, together with the selected sign/geometry field used by all downstream
 moment and cell proofs.

**Remaining work.**

- Use the existing saturated/marked-AE machinery. Prove which radius-tail input
  gives simultaneous finiteness of all selected components, rather than
  postulating an unbounded-shell one-sign model.
- Pick a common countable conditioning base for sign, normalized height and
  primal/dual local source. Ordinary translation can change component parity;
  use the phase-augmented action instead of silently reordering marks.
- Build countable intersections of finite-local laws with equivalent typeclass
  instances and identical ancestor geometry, not separately selected
  `Classical.choose` families that need not agree.
- Keep the prohibited strong all-environment `ActualBandData` carrier excluded:
  it is uninhabitable and is not a loophole to prove O1 trivially.

**Acceptance test.** One common event and one data family that simultaneously
  instantiate the chosen selected field, finite geometry, conditional signs,
  radius/count bounds and downstream normalized-band evaluation. Never prove
  this using an empty band carrier, finite iid signs, or an unspecified affine
  coefficient.

### 3.6 Transfer into changing cells, cutoff statistics and moment bounds

**What remains.** Translate the common field into actual changing-cell,
protected-cutoff and corrector/statistical consequences, including the missing
 protective power bounds and the original-cell/cumulative moment comparisons.

**Remaining work.**

- Prove the finite extension/coupling probabilities actually used by the
  changing-cell model. A fixed sampled full diamond and its output do not
  handle random nested stopped regions or arbitrary separated regions.
- Establish protective-circuit rates, not just existence and a $(1-p)$ bound.
  The strict quiet-cover condition must imply the intended `ShellConstantAt`
  inclusion rather than be renamed as such.
- Rebuild the required cutoff residual and cross-moment laws with the exact
  changing boundary/toctree, filtration and source references. Retain finite
  support and proper selection only where proved.
- Deliver the actual finite band decomposition used by Khintchine and the
  associated covariance/cumulative estimates, after compatibility of the
  selected field and the replacement-source sign law is proved.

**Technical cautions.** A finite-orbit law is not automatically transpose
  invariant; isotropic or scalar-cell matrices are not automatic. Schur
  corrector terms are nonlinear in the height parameter. Gauge-orbit cell
  matrices need uniform analysis over a specified gauge section, not a
  fabricated uniform (ND). Any weighted norm identity whose reliance on sign
  multiplication was previously withdrawn must not be reintroduced.
  Local $L^2$ spectral bounds are not physical variance until the actual
  dictionary has been proved.

**Acceptance test.** Concrete changing-cell instances with exact finite
  distributions, positive protection/circuit rates when required, and exact
  original/cutoff moment relations. Do not call `qadd` or `qhcomp` complete if
  these statistical inputs remain hypotheses.

## 4. Ordered implementation sequence

1. **Repair the sign kernel first.** Keep the counterexample as a regression
   test; replace the old class with a selected-field/pullback conditional
   observable family. Every consumer must be classified by whether its
   coefficients really belong to that class. If some need only a sign-symmetric
   covariance cancellation factor, state that smaller condition instead of
   claiming full conditional independence unnecessarily.
2. **Prove the finite flip/DLR laws.** Start with actual finite torus DLR and
   finite component flips. Bind all coefficients to the selected geometry and
   prove uniform fibre mass. Generalize from two flat singletons to nested
   physical components and pinned boundaries.
3. **Instantiate the intended full-plane law.** Close the ordered
   balanced/cylinder convergence and symmetries, then connect the height and
   arrow marginals. Keep an explicit distinction between a weak cluster, a full
   balanced sequence and a Gibbs limit certified by DLR or the cited source.
4. **Transport a coherent conditional-sign kernel to the full plane.** Use
   finite cylinder events, exact conditional measures and limiting algebra,
   not labels reusing `E3PhysicalComponentSignInput`.
5. **Build finite maps for parent nesting, positivity, radius and crossings.**
   Prove source-faithful deterministic envelope and count statements, with
   partial progress kept as counterexamples if a raw disconnect defeats them.
6. **One common model and AE intersection.** Realize all those laws at once
   with the intended full-plane measure and one selected geometry/polarized
   field. Only then formulate `CrossingArmTails` or a native radius trap over it.
7. **Apply moment and control mechanisms.** Derive radius moments, Khintchine
   products, protective rates, and the original/cutoff statistics. These use
   actual signs and radius bounds, not generic independence proxies.
8. **Transfer to changing-cell corrector statistics.** Only once the common
   field and radius laws are fixed should the reconciliation of original,
   insertion-tilted and old/conditional outer laws and the feed to QIP continue.

At each gate, independent proof review may show that a proposed target is too
weak, too strong, or false as encoded. In that case, preserve the counterexample
and change the statement rather than hiding the mismatch behind an axiom.

## 5. Use of mathematical sources

### DKKLM: what can actually be borrowed

Primary reference: Hugo Duminil-Copin, Karol Kajetan Kozlowski, Piet Lammers,
Ioan Manolescu, *Gaussian free field convergence of the six-vertex model with
$-1\le\Delta\le-rac12$*, [arXiv:2603.06268](https://arxiv.org/abs/2603.06268).
The official page records 132 pages and the $c\in[\sqrt3,2]$ interval for the
main Gaussian limit. It is unnecessary to formalize the whole GFF theorem for
O1; indeed that result does not directly apply to $c=1$ merely because the
manuscript mentions it.

Use instead the specific clauses actually required:

| Clause | Intended contribution and boundary |
|---|---|
| Theorem 2.2 | Infinite-volume zero-slope measure for $c\in[1,2]$, with the ordered and arbitrary torus limits, uniqueness and automorphism invariance. Not substitutable by a weak cluster. |
| Lemma 14.7 | Exact finite conditional flip: fair coin signs on **bounded** complement components conditional on $(\sigma_\circ,ackslash\omega)$. This fixes the correct coefficient field. |
| Theorem 17.1 | Unique full-plane finite-spin/edge limit, almost sure bounded complement components, the flip property, Markov/FKG/circuit properties. These are separate obligations, not a single generic stationary field. |
| Lemma 18.7 | Torus, cylinder and ordered plane limits plus the marginal/flip bridges needed to connect $\mu_{\mathbb Z^2}$ to the native arrow measure. Every induced map must be proven. |
| Lemma 19.1 | Log-linear crossing count under the specified distant-event/buffer conditioning. Its conditional class and box geometry must be matched literally. |
| Theorem 19.7 | Quadratic arm-decay, conditional on even spin/edge information away from the radius-$R$ ball. The current algebraic tail interface does not discharge this probability statement or the matching component/radius dictionary. |
| Definition 20.1 and Lemma 20.4(iv) | Parent/external boundaries, nesting and alternating signs. Use in E4 only after proving the exact field reconstruction. |
| Discussion following (6) | Ordered-cylinder characterization issues. Do not mistake it for a proof that every arbitrary stationary limit is the intended one. |

For each clause, formalize the narrow tangible proposition required, with its
actual $(\sigma_\circ,\omega)$, even-spin/edge, buffer and cylinder assumptions.
If those inputs remain axioms of our conditional scheme, report the theorem as
conditional; do not call main O1 proved.

### DCHLRR and Ray–Spinka

- H. Duminil-Copin, M. Harel, B. Laslier, A. Raoufi, G. Ray, *Logarithmic
  variance for the height function of square-ice*, [arXiv:1911.00092v2](https://arxiv.org/abs/1911.00092).
  Its Theorem 1.1 is the logarithmic height variance input. Theorem 1.4 and
  the mixed-quad/geometric work (Propositions 3.1–3.2 and Lemma 2.4) are
  necessary for the full crossing machinery, not supplied by CBC or a square
  root trick alone.
- G. Ray and Y. Spinka, *Proper 3-colorings of $\mathbb Z^2$ are Bernoulli*,
  [arXiv:2004.00028v1](https://arxiv.org/abs/2004.00028v1). Abstract
  Proposition 2.2 and several finite/family pieces are already integrated.
  Theorem 3.1 (quantitative local mixing) and the genuine essential-loop
  posterior exploration still need the actual probabilistic construction and
  estimates. A complete Bernoulli isomorphism theorem is not automatically
  required solely to satisfy the square-ice random-walk obligations.

### What not to import from other models

There is no generic Gaussian/Wick shortcut for the present components. At
square ice the signs are only conditionally independent given the appropriate
geometry, not an uncorrelated Gaussian field with freely factorizable moments.
The free-fermion setting and general superdiffusive homogenization results must
not silently replace the actual conditional geometry, spin fibres, boundary
laws or radius estimates. Classic martingale or KMT statements additionally
require explicit almost-sure summability and independence matching the selected
field, not just random-looking samples.

## 6. Possible reusable Lean sources

These are useful **source-level** resources, not drop-in formalizations of O1.
For each one, pin the exact commit, inspect the actual statement and proof,
adapt only the needed mechanism, preserve its notices, and build the adapted
source against Lean 4.33.1 and Mathlib `0df444a3`. Foreign OLEans are not
imported. Checked repository revision `0b699...` in an old survey should not be
silently mistaken for the current API of a different review pin.

| Source | Plausible contribution and precise limitation |
|---|---|
| [DKKLM](https://arxiv.org/abs/2603.06268) | The main mathematical reference for measure, flip, parent, cavity and arm inputs. The source paper is not itself a Lean development; its clauses need source-faithful native proof modules. |
| [PottsContinuity-lean](https://github.com/zijie123123/PottsContinuity-lean) | FK/DLR, comparison, boundary/exterior, planar circuit and exploration mechanics. Do not equate FK or free/wired laws with balanced/zero-winding square-ice Gibbs laws or infer uniform height RSW from a percolation RSW theorem. |
| [PottsDiscontinuity-lean](https://github.com/zijie123123/PottsDiscontinuity-lean), `435fb57856860eda7a65c8fec9e5fb29eff2b46b` | Finite six-vertex/arrow configurations, row/winding, primitive and Perron mechanisms. Its companion Lean 4.35 source has to be ported to 4.33.1, with an explicit arrow/ice/weight bridge. Not the intended full-plane measure or DKKLM tail. |
| [or4nge19/GibbsMeasure](https://github.com/or4nge19/GibbsMeasure) | Generic Gibbs/DLR and uniqueness formulations useful for decomposing conditional state specifications. Do not confuse the Gibbs formalism with a square-ice realization or physical sign kernel. Prior inspected commit `5700da95…` was inspection-only, not an imported proof. |
| [MarkovProcess](https://github.com/scottnarmstrong/MarkovProcess), `666cda029098a1106914fc9fa7abd1727573284a` | Resolvent, kernels, semigroup, stopping-time and optional-sampling machinery. It does not prove conditional physical signs, dyadic radii or changing-cell moments. Later commits require fresh review instead of changing pins silently. |
| [atlas-lean](https://github.com/facebookresearch/atlas-lean), `47c3de095f794cbbc4a749c1cacedb091bee7fe2` | Stopped martingale/window tightness and characteristic-function methods. Atlas explicitly lacks the independent-count increment theorem we need, and its Skorokhod representation theorem needs a preexisting weak limit. Preserve its full ML-use notice. |
| [fpvandoorn/carleson](https://github.com/fpvandoorn/carleson), `7ffacc834e6cbd6bd75bd78b890a275eae7a2d29` | Vendored general Calderón–Zygmund/interpolation chain, locally checked under Lean 4.33. Useful for multiplier/transference infrastructure in **other parts** of the project, not the O1 sign/circuit model. |
| [rkirov/jordan_pick](https://github.com/rkirov/jordan_pick), `7905cd4c75038b823a8204e5474996905dd50800` | Already adopted Jordan/winding/topological-separation support for lattice polygons and adapted native circuit blocking. It proves neither existence of physical circuits, Gibbs convergence nor arm tails. |
| [SuperdiffusionCLT](https://github.com/scottnarmstrong/SuperdiffusionCLT), `86a3370af08834e804bbb307b6f10e9157036dbe` | Useful continuous-PDE/multi-scale approaches and sharp asymptotics. Stationary Gaussian/periodic homogenization settings and independent-shell assumptions are not the present geometry and may not be silently substituted. |
| [CoarseGraining](https://github.com/scottnarmstrong/CoarseGraining), `310d1a6bab3ba2d398cdaffec32f3c9d4b5a24be` | Hilbert projection, first variation and response mechanisms useful as patterns for exact energy calculations. A continuous PDE orthogonality identity does not certify the square-ice cell matrices or true diffusivity. |
| [elboim-sly](https://github.com/scottnarmstrong/elboim-sly), `3191c5f9c55c0662ee0bc92b8c79ff27f22f7d46` | Candidate Poisson-process independent-clique/count future assembly (`greedy_separated`, `es6_six_of_blockprob`). Relevant mostly to later path results, not O1's conditional spin scheme or radius model. Re-elaborate any adapted lemma for finite independence correctly. |
| [Cimino10/FejerProject](https://github.com/Cimino10/FejerProject), `339e782c23aa9e831d11036d601e945fed5e18f8` | Fejér circle/regular periodic machinery, already adapted under the fixed toolchain. It does not deliver general singular-discrete Mikhlin or rough actual-symbol transference. |
| [openai/math](https://github.com/openai/math), `4eaee87548250b2682affda7d05d947c05554bae` | Generic probability infrastructure. The inspected six-vertex GFF preprint has no relevant Lean proof package. A naming resemblance or preprint is not evidence of a verified DKKLM theorem. |
| Mathlib `0df444a…` | Existing finite-measure, probability, filter, order, topology and combinatorics APIs are the basis for reuse. Actual names and signatures are checked against the installed compiler, not an unversioned web tutorial. |

No current public search here should be read as a proof that full O1 code does
not exist anywhere. A search miss is only a miss. Before relying on a candidate,
verify repository, immutable revision, file paths, license and complete
statement/proof locally or by primary source.
**Training-data memory is not evidence of an available formal theorem.**

## 7. Concrete formalization policy for external inputs

For every proposed import or adaptation use this handoff record:

1. repository URL and immutable 40-character revision;
2. exact Lean source path(s) and theorem(s), including implicit binders,
   typeclasses and custom definitions;
3. upstream Lean/Mathlib versions and licences, plus any nonstandard ML-use
   notice (notably Atlas);
4. exact source-paper statement and intended square-ice specialization;
5. native proof of every compatibility obligation: model, boundaries,
   normalization, sign/orientation, type of independence, conditioning field,
   codomain and measure normalization;
6. modifications made to source or statements, with justification and
   adversarial tests;
7. direct and current-root aggregate compilation, all public full-`@` signatures
   plus `#print axioms`, identical outputs, root hash checks, and no `sorry`,
   `admit`, custom axioms/constants, `native_decide`, `unsafe`, `opaque` or
   `proof_wanted` shortcuts;
8. clearly visible remaining external premises or genuinely open native steps.

A named conditional hypothesis is allowed only in a clearly marked conditional
statement, never misrepresented as a proof of it. A dependent declaration built
from a named external theorem is not proved just because it closes using that
hypothesis.

## 8. Verification and milestone declarations

For each bounded module, demand:

- a meaningful client with actual physical objects and compatible measures;
  nonempty/nontrivial component configurations wherever the point of the
  theorem is independence or variation;
- exact full signatures, quantifier order, measure normalizations and equality
  direction;
- an explicit algebraic computation of important cases, including zero/null,
  finite/infinite radius, parity transitions and empty vs nonempty survival;
- no ambiguity between raw circuit lists and actual simple loops; if raw
  countermodels cannot be converted, state that fact rather than weakening
  simplicity, as the two-island obstruction demonstrates;
- the full root build and registry scan. Only `propext`,
  `Classical.choice`, and `Quot.sound` are accepted, together with an actual
  reading of which premises provide the input. Those axioms do not certify
  mathematical fidelity.

A useful declaration tree would separate `FiniteDLRFlipKernel`,
`CoherentPhysicalSignKernel`, `BalancedPlaneRealization`, `NestedParentGeometry`,
`NativeRadiusTrap`, `ActualCrossingKernel`, and `ChangingCellStatistics`
(names illustrative, not claims of existing declarations). The principal file
should assemble them with no ad-hoc new carrier whose type is empty on actual
models. Current `E3PhysicalComponentSignInput` and its child corollaries are
staged for this audit, not privileged as an axiom.

## 9. What remains beyond O1, and where outside work stops

Completing O1 as scoped would still not automatically finish the paper's main
theorem. Subsequent work includes exact small-mass logarithmic physical response,
corrector evolution, jump maximum/escape estimates, natural filtration and
bracket elimination, FCLT/Skorokhod-$J_1$ tightness, and moment assembly. These
also need the common model and its full filtering structure.

General discrete Mikhlin/cutoff transference is not a free corollary of Fejér
summability or interpolation alone. Raw and augmented-action norms have known
obstructions that must be avoided. `J_1` and whole-future independence have
separate technical obligations, and the exact Gaussian-field normalization
must not be guessed from a generic six-vertex theorem headline.

Accordingly, "full O1" should mean the source-faithful model/dictionary/sign/
geometry/statistics inputs needed for those later modules, not a new proof of
the whole GFF or a promise that every later processing theorem is already easy.

## 10. Bottom line

The route is **possible to pursue with these mathematical and Lean resources,
but difficult and not guaranteed by citation alone**. Three genuine points of
hardness remain: a coherent physical conditional sign kernel with all marked
components; full-plane DLR/limit and nested parent realization; and actual
conditional arm/radius geometry feeding changing-cell statistics. The newly
found counterexample makes the first of these an immediate interface repair,
not a thing to leave until the end.

The correct deliverables at the current stage are the bounded positive/negative
sign result and its reproduction plus this programme. Full O1 remains open.
Each next module will be accepted only after semantic/non-vacuity review, a
replay from source, and the root axiom registry—not because a filename or
external citation names the desired conclusion.
