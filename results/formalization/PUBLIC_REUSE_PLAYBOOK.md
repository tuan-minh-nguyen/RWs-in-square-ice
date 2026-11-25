# Mechanism-level public Lean reuse playbook

## 1. Scope and evidence boundary

This document turns public Lean proof bodies into concrete work plans for the
native SquareIce formalisation. It deliberately emphasizes **proof principles**,
not exact-theorem-name matches or advertised package coverage. It complements,
and does not replace, [REMAINING_OBLIGATIONS.md](REMAINING_OBLIGATIONS.md),
which gives the native work orders and [PUBLIC_REUSE_RECEIPTS.md](PUBLIC_REUSE_RECEIPTS.md),
which gives immutable versions, licences, toolchains and selected source hashes.
The execution companion [ACCELERATION_PLAYBOOK.md](ACCELERATION_PLAYBOOK.md)
records the next native mechanisms, completed Wave 93 substitutions, proof
packet layouts and root-gate rules in substantially more detail.

The current verified native scope is **945 modules / 675 audits / 874 aggregate
imports / 1,137 artifacts**, with only `propext`, `Classical.choice` and
`Quot.sound` in the complete audit. The principal moment target, literal `qip`
and the proposed conditional `CitedExternalInputs → qip` remain open. A
successful source reproduction or a research direction marked accepted is not
a proof of those targets.

Every reporting category below means exactly what it says:

* **Native probe:** a private helper was freshly elaborated under our Lean
  4.33.1 environment and axiom-checked. It is still not root integration.
* **Inspection:** exact source text, hypotheses and selected proof bodies were
  read at an immutable revision and hashed. No compilation with native Lean is
  implied.
* **Mathematical derivation:** a derivation was checked logically as prose,
  but has not yet been Lean-proved here. It must not be cited as a native
  theorem until a direct module and audits pass.
* **Rejected route:** a tempting algebra or library wrapper was actually
  tested for suitability and found to be unavailable or deficient for this
  model. Retain the negative result; it prevents wasted work.

The full selected reviews are the eight accepted private reports of
`smwvpd50h`, not a claim that every source or every projects' transitive
axiom closure has been independently proved.

## 2. High-value shortlist

1. **Discrete Lenglart** (m2/B1): preserves the bracket-exceedance event and
   uses a real discrete square-integrable martingale with bounded ordered
   stopping times. This is a clean next finite implementation.
2. **Regular Fejér and its Wiener obstruction** (m4): globally $C^2$ periodic
   symbols admit the norm approximation required by current norm-closure
   transference; however, *no summable* kernel approximates the singular
   sawtooth in operator norm. Choose the regular target, not the old singular
   route.
3. **Physical trial/residual certificate** (m8/H1, refined by m3): one actual
   full-plane minimizer/trial at one mass and axis, with exact energy and dual
   residual, followed by uniform logarithmic both-axis estimates. This is
   preferable to another generic semigroup library.
4. **Conditional-variance sampled-array route** (m2/B2): native scalar
   normalized real grid paths have the precise `hQV` object. This is a possible
   alternative to constructing an entire all-real-time covariation merely to
   state the discrete conditional-variance application—but it is not QIP.
5. **Set-integral compensated-square criterion** (m6/O5-C): prove the
   conditional increment-square identity on past events when it is easier than
   selecting a single `condExp` representative. A physical candidate `A` and
   all its properties must be built natively before it can be used.
6. **Reflected weighted Sobolev** (m7/C3): the triple-cube, product-cutoff
   mechanism is a serious candidate for arbitrary-boundary joined cells. It
   comes after constructing the actual signed-stream/fine operators and the
   correct test function, not instead of them.
7. **Localization and spatial first exit** (m5/F1–F6): use order-$k$
   supremum/cover bounds, raw-walk first exit, and a two-limit escape argument,
   in that order. Neither the bounded-observable stopped estimate nor a
   fourth gradient-energy moment supplies the needed potential maximum.
8. **Right continuation of existing martingales** (m6/O5-A): a useful small
   bridge in any conditional-class-DL route. It does not itself establish
   class DL or the original-natural compensator.

## 3. Adaptation work orders with proof-source detail

### O2 / O5 / O7 — Discrete Lenglart first, then sampled conditional variance

**Sources** (full provenance in the receipt index):

* Atlas (`facebookresearch/atlas-lean`) at
  `47c3de095f794cbbc4a749c1cacedb091bee7fe2`, Lean 4.36, with the extra
  ML-use restriction notice followed by Apache-2.0, which must be retained
  before any expression-level reuse. Files `MathlibExt/Probability/Martingale/`
  `ConditionalVarianceCLT.lean`, `MartingaleTightness.lean` and `AldousD.lean`.
  Inspection only; no foreign `.olean`.
* IDLA and its manifest dependency:
  `IDLA-Cylinder-GFF` at `0fd17ded556a4b952453df7139a119a52d6a997d`, then
  `Lattice-Probability` at `fcfd4332bc9051cf5a6bbabe73e334df3bf28e76`, both
  Lean 4.32, Apache-2.0. Read `Discharge/McLeish.lean` *and* the underlying
  `LatticeProb/Prob/McLeish/MartingaleCLT.lean`, not only the adapter wrappers.

**Exact finite target.** For discrete, square-integrable martingale increments
$X_k$, ordered bounded stopping rules $\sigma\le\rho\le n$, and every
$\varepsilon,\eta_0>0$, prove

$$P(|S_\rho-S_\sigma|\ge\varepsilon)
 \le P\Big(\sum_{j\in\mathrm{Ico}(\sigma,\rho)}E[X_j^2\mid\mathcal F_j]>\eta_0\Big)
 + \operatorname{ENNReal.ofReal}(\eta_0/\varepsilon^2).$$

The Atlas proof is not merely a template name. Set
$A_i=\{\sigma\le i<\rho,\ \sum_{j\in\mathrm{Ico}(\sigma,i+1)}c_j\le\eta_0\}$,
where $c_j=E[X_j^2\mid\mathcal F_j]$. Its measurability is established from
stopping-time properties and cumulative conditional variance, and $A_i$ is
predictable. Form the predictable transform $\sum_i1_{A_i}X_i$. Its integrated
conditional quadratic variance contributes at most $\eta_0$; Chebyshev gives
an $\eta_0/\varepsilon^2$ penalty. On the good event where the terminal
bracket never exceeds $\eta_0$, the transform and original differ nowhere.
Do not suppress the bracket-exceedance event into an unconditional moment.

**Suggested module and native mapping.** Start from
`FiniteGridPredictableVariationConvergence.lean` with an independent
`gridPredictableQuadraticVariation` identity. Then instantiate
`normalizedContinuousWindowGridRealPath` and its sampled joint natural
filtration. The latter is a real, square-integrable sampled martingale; the
full Whitt-type planar, continuous-time application is *not* downstream of
this one finite lemma. Required optional-sampling fields and event/filtration
choices must be literal in the target statement.

**Next conditional-variance (CLT) layer (m2/B2).** Use
$t\mapsto\lfloor nt\rfloor$ and the native normalized real-window process.
Match exactly:
- all-time increments and their $L^2$ bounds;
- `normalizedContinuousWindowGridRealPredictableVariation` through
  `⌊n*t⌋₊` tending in probability to the real-line value $t$ for a unit
  variance observation;
- unconditional or separately stated conditional Lindeberg;
- a measurable continuous scalar Brownian limit with explicit centered
  Gaussian finite-dimensional laws of covariance $\min(s,u)$.

Atlas proves both conditional-variance CLT and the floor-array / step-J1
assembly. A standard wrapper connecting both is still needed; an outdated
comment about missing FDD is contradicted by its current body, so do not copy
that historical gap into new requirements. For a non-unit linear observation
$L$, the target variance is $\sigma_L^2t$, so either renormalize or retain that
Gaussian law rather than forcing identity variance.

**Why not QIP already.** Native grid observations can gather several skeleton
jumps and unfinished current. Brownian FDD plus array tightness does not
supply full-horizon dependent corrector removal, spatial future independence,
normalized projected covariance or quenched real-time limits. The earlier
modeled Whitt `u,H` stream has to be identified with the bounded-observable
`F` specialized grid process or re-derived for `u,H`. Finally, incoming
`F.Corrected` no longer has only independent clock increments—something an
independent PRM source cannot provide.

### O1 — Exact six-vertex dictionary, conditional laws and full-plane statistics

The useful external material here is a **small precise dictionary**, not a
shortcut through DKKLM/DCHLRR or global Ray–Spinka mixing.

**Finite geometry (m1/G1).** `zijie123123/PottsDiscontinuity-lean` at
`435fb57856860eda7a65c8fec9e5fb29eff2b46b` was checked at its actual
`SixVertex/Defs.lean`, `Z6Vn` count and trace/primitive interfaces, alongside
`AdaptiveDomainMarkov` and complement laws under the specified pins. The
`Defs.lean` body elaborates under native Lean 4.33.1, but that is not a
validation of the dependent Perron, trace, exploration or cluster package.
The safe next object is a native bridge `Fin n ≃ ZMod n` for `[NeZero n]`.
Map its Boolean horizontal/vertical arrows to native `Fin 2 → Arrow`, compare
`ArrowConfig.IceRule` (degree two) with the native incoming/outgoing
cancellation, and package `IceEnvironment n ≃` its IceRule subtype. Verify
`w6V1 c = 1` on this subtype before evaluating `Z6V`.

The central convention point is that `Z6Vn 1 n n (n/2)` constrains only
vertical half-filling. It corresponds to native `ZeroHorizontalWinding`, not
to the balanced law. Balancedness is a separate transposition/rotation
calculation; `ZeroWinding` is the conjunction of the two direction
constraints. No `Z6V_eq_trace` or `tendsto_log_Z6Vn` alone establishes this
balanced-torus convergence or conditional signs. Small-torus multigraph and
`Fin` successor/equivalence conventions should be checked with direct
enumeration tests, not imported as implicit boundary mechanics.

**What Poisson-six-vertex replacement code does not do.** A newer
`sixvertex-formalization` package gave local finite-column/height and weight
computations; its new-code licence was not resolved, so no source expression
was copied. Even assuming a reproducible definition checker, it did not
supply global height-process independence, nested coupling or DKKLM. Keep
such geometry without attached probabilistic conclusions separate from the
statistical inputs E1/E3/E4/E5, whose full statements still have to be
formalized or precisely cited.

**Original diamond and genuine nested splice (m1/G2).** The independent
finite original diamond has full output first-height/stitched donor law and
a.e. agreement on `diamond 2`. The independently checked
`OriginalDiamondCoupledClient` has the exact first and second marginals and
interior agreement. It **does not identify the two sampled-height
marginals as equal**, and it is not a Ray–Spinka common-marginal comparison
or covariance identity. If common-marginal covariance is required, first
prove that the stitched first marginal equals the intended original sampled
height law; do not infer that identity from the original interior-vector
map or from first/second aggregate names.

The applicable next work therefore includes:

- scale-indexed actual nested splices, with all marginal changes,
  compatibility-stopping conditions, failure probabilities and scale losses;
- exact conditional complement and boundary simplification, following only
  the *order* of FK reveal--freeze--simplify, not FK open support assumptions;
- native conditional covariance formulas, including $2AB\varepsilon$ and
  $2AB(1-\delta)$ with their explicit finite-event sources, converting
  ENNReal/probability and expectation objects without factor loss;
- one simultaneous AE event for the intended full-plane model, conditional
  selected-field signs with pinning, actual radius/count moments, nested
  external boundaries and the alternating sign rule. Existing Rademacher
  proves Khintchine after this sign model is supplied, but does not create
  it. Use `AEActualBandData` rather than the provably uninhabitable
  universal `ActualBandData`.

In these sign and group translations, phase augmentation is material.
Transfer components with their labels and phases correctly; ordinary
translation with odd parity can swap the two spin fields rather than carry
the original component partition. This is exactly why an independent
Gaussian sign approximation can't replace conditional geometry or a field
whose syntactic stage was already computed with the correct product law.

**Cylinder, DLR and support (m1/G5).** Use genuine fixed-arrow-cylinder
convergence to compare with the intended stationary law, preserving
zero-winding versus balanced conditioning. A finite DLR measure agreeing
with its own exterior resampling proves only the finite identity. Full-plane
DLR-uniqueness requires convergence/separation of boundary kernels, not a
Potts FK open-support comparison. Similarly, finite-cylinder positive
support can degenerate on a weak limit, so any `IsOpenPosMeasure` result must
pass positivity to all cylinder-sufficient conditions from the actual limit.

**Expected next finite product.** A dictionary furnishing exact arrow/zero
constraints and spine geometry, existing native scale counts with tests—then
an actual nested law or a true finite band signed moment, rather than a large
wrapper built on unmatched FK hypotheses or the original diamond alone.

### O2 — Conditional Fourier approximation: Wiener obstruction and regular Fejér

**Mathematical constraint proved in the accepted report (not a Lean theorem
here yet).** Let $K\in\ell^1(\mathbb Z)$. Its Wiener symbol is continuous
because $\sum_nK(n)e^{2\pi i n x}$ converges uniformly absolutely. Under the
Hilbert-basis diagonal theorem, convolution of $K$ on $\ell^2$ has operator
norm equal to the supremum of that symbol. The native sawtooth has two
one-sided limits $+\pi i$ and $-\pi i$, a jump of $2\pi i$. By the two one-sided
limits and the triangle inequality, every continuous $g$ has
$\operatorname{ess\,sup}|g-s|\ge\pi$. Thus all summable approximants stay at
least $\pi$ away in norm; there is no norm-convergent sequence of them at
$p=2$. The sheet $S(x,y)=s(x)$ fails for the same reason along the singular
line.

This strongly refines `not_cauchySeq_partialReciprocalOperator`: it excludes
*arbitrary summable*—not just sharp-cutoff—norm approximants. It also shows
why invoking `exists_phaseSeriesLpOperator_limit_of_tendsto_raw`, whose
approximating-coefficient summability is a premise, would fail regardless of
how carefully a Wiener/Fejér truncation is smoothed. The next native target
should record that obstruction first, rather than trying every lattice
periodization and reporting each one as a new theorem.

For every continuous symbol, its failure distance comes from the exact
jump—not from approximating an $L^2$ representative poorly. The diagonal
unit-fourier/norming and periodic lift proofs are the next reliability work.
TauCeti's `norm_fourierMultiplier` is the relevant proof architecture.

**Positive reusable side.** `Cimino10/FejerProject` at
`339e782c23aa9e831d11036d601e945fed5e18f8` has a full continuous-circle Fejér
proof that *actually elaborates* with our native Lean 4.33.1 and only the three
expected axioms. Its source toolchain is 4.34.0-rc2 and Apache-2.0; foreign
Mathlib syntax is not imported as a dependency. The mechanism is a normalized
nonnegative squared-prefix Fejér kernel, mass-one normalization, off-origin
concentration, and splitting $f(x-y)-f(x)$ by uniform continuity.

Apply it only to a **globally** $C^2$ one-periodic symbol $m$ such that $m$ and
$m'$ are periodic and $m''$ continuous. Let $m_N$ be the Fejér mean and
$K=\operatorname{periodicKernel}(m)$. The coefficient-level relation is
$K_N(n)=w_N(n)K(n)$, with finite triangular Fejér weights. Native
`DiscreteMikhlin.norm_periodicKernel_le` applied to $m_N-m$ bounds the nonzero
second differences. Put $D_N=\int_0^1|m_N''-m''|$ and use

$$S_N=|K_N(0)-K(0)| + D_N \sum_{n\ne0}(2\pi|n|)^{-2}.$$

Show $D_N\to0$ and the zero-coefficient error vanishes, giving $\ell^1$ Young
convergence of the finite summable kernel sequence, then the operator-norm
premise `NormClosureTransference` genuinely wants. This is a regular-symbol
extension module, not a special case of the discontinuous sawtooth. The
second derivative is essential to reach the quadratic coefficient tail.

**Do not conflate smooth Fejér with discrete Mikhlin or CCW.** It supplies no
Amri–Kerfaf lattice restriction, no augmented-action transference, and no
singular $1/n$ phase operator. The following next-native distinctions are
mandatory: continuous torus multiplier, raw counting-measure convolution,
and operator on actual `law D`.

**Useful negative/discarded source claims.** Riesz-Gases supplies torus mode,
Parseval and derivative-normalization patterns, not singular action transfer;
a native probe currently exposes a proof-level issue, so unmodified reuse is
not claimed. ErgodicAverages has an unidentified licence and is not a copy
source. TauCeti's continuous Mihlin machinery has finite-dimensional,
smooth-away-origin/tempered conditions and no lattice action. The separate
TauCeti `Moser.lean` inspected during scouting is a symplectic-deformation
argument, not a Moser cell-moment theorem.

### O3 / O5 — Reflected weighted Sobolev and finite moment stopping

**Primary public pattern:** Percolation-Cluster-Homogenization at
`14d0d209af3261da9a24da0e3f41426c69237885`, Lean 4.32 and Apache-2.0, with
actual upstream CI noted in the provenance file. Read
`Proofs/Cluster/SobolevFold.lean`, `SobolevCube.lean`, `SobolevMeanZero.lean`
and `SobolevZero.lean`. Percolation-Rigidity at
`0b11e694aaa28b906f7006d3cfe6486bf8ab1828` gives local heat/centred ideas,
not a substitute graph identity. DeGiorgi at
`4c1b3077d3782b24065184df4ba59501b2e56fc7` supplies geometric-majorant
iteration structure; it is not a proof of our scalar Bregman estimates.

**Why the public graph proof is not directly a native theorem.** It has
unweighted counting-measure gradients, `IntegerCube` indices and percolation
boundary data. Native joined cells have two Boolean copies, identified
boundary vertices, `1/2 ≤ edgeWeight ≤ 1` and `1/4 ≤ joinedWeight ≤ 2`, with
total moment mass `2*area U`.

**Before Sobolev: construct the actual cell operator and test.**

1. Introduce the true signed dual-stream/fine rate operator with the
   manuscript's `2⁻¹(1 ± σ φ_i(x))` rates and off-diagonal signs, negative
   transpose and boundary/boundary symmetric rates. Prove row and weighted
   column cancellation and the corresponding conductance relationship from
   the local rule. Prove the weighted-column equality
   $m(x)c(x,y)+m(y)c(y,x)=w(e)$ retaining repeated boundary bonds.
   `joinedGenerator` symmetry alone, and `qjoin_at_one` by itself, do not
   provide this. No arbitrary source positivity is needed for cancellation.
2. Establish $D=L^R-L$ and its row/column cancellations. Estimate off-diagonal
   coefficients by $C\lVert v\rVert_\infty w(e)$ for the correct boundary
   convention. This is a new native statement, not a projection wrapper.
3. Use a smooth test $W(t)=\sqrt{t^2+a^2}$, $\Phi=W^k$ and a primitive
   $\Psi$ with $\Psi'=W^{(k-2)/2}$. Verify the first/second difference and
   two-sided Bregman bounds before applying the signed current equation.
   Retain `a↓0`, real-power convention, duplicated boundary treatments and
   absorption smallness separately. Do not secretly replace this by the older
   integer power zero-bound test.

**The reflected Sobolev transport to prove next.**

- Embed each copy into its `IntegerCube 2`, reproducing `pairToJoined` and
  `exists_boundaryAgree_pair` for the same scene.
- Build explicit fold coordinates. Retain the external bound at most
  $3^2=9$ onto points per original point (in dimension two), and derive the
  actual Boolean-copy product cutoff rather than assigning a cutoff of the
  original continuous PDE diagram.
- Prove zero-boundary $\ell^1$ Sobolev/Hölder first, then triple-cube
  reflection and arbitrary-boundary $L^p$ Poincaré. Correct the moment and
  energy measures through the prior positive weight constants. At dimension
  two, quote the external relation with care: $s=6$ corresponds to $t=3/2$,
  not to the three-dimensional $t=2$ case.
- Express the sum condition by the actual dominating bregman exponent/source
  term, not a nonexistent generic Moser hypothesis. Include the
  normalized $\lVert z\rVert_2^2$ term dropped by careless moving of pure
  $L^2$ derivatives. The boundary-compatible $qjoin$ setting is weaker than
  `JoinedZeroBoundary` and should not be strengthened just to apply the
  earlier helper theorem.

**Finite closeout.** Use the external geometric-majorant *algebra only* once
the actual recurrence exists. A useful candidate is $k_j=2⋅3^j$; bound the
geometric sums $\sum(\log C+8\log k_j)/k_j$ and select $k_J$ at the first
value at least $2\log(2+R^3)$ while keeping the corresponding upper bound.
Move from moments to max with the exact, available uniform lower vertex
weight; do not import the unrelated $cR^{-3}$ lower weight if the native
$1/4$ bound is already available. Derive the deterministic envelope on the
absorption-smallness set first, then separately reconstruct the actual
minimizer $(u,\psi)$ from forward/adjoint trials and retain domain-complement
statistics.

### O4 / O8 — Actual physical trial/residual and cell/defect response

**Why stop generic semigroup/Tauberian ports.** The native
`fullPlaneLaplaceGreenKuboIdentity_proved` and
`fullPlane_scaledLaplace_eq_massiveResponse_trace_actual` already prove the
actual path-laplace/operator bridge. Mass interpolation, authoritative massive
response and the custom Tauberian block step also exist. MarkovProcess is
C₀/Feller/Hille-Yosida input; Lightlike proves Karamata power asymptotics;
SuperdiffusionCLT keeps independent/Gaussian shells, a recurrence $hRec$
and J1–J5 premises. Duplicating these earlier foundations does not build the
physical small-mass logarithm.

**Best next target (m8/H1).** At one fixed dyadic `n`, initially
`i=0`, obtain an actual trial `u : D.H` and genuine real parameters satisfying:

```text
0 < M, δ
|2 * D.dissipativeSkewPair.hEnergy m u - s| ≤ e
2 * D.dissipativeSkewPair.hEnergy m u ≤ M
2 * D.dissipativeSkewPair.hMinusEnergy hm
  (D.dissipativeSkewPair.minus m u - D.phi i) ≤ δ
e + 2 * sqrt (M * δ) + δ ≤ η * s
```

with $\eta<1$. The trial should come from a proved full-plane or finite-cell
minimizer, not a convenient arbitrary vector nor a reversible proxy. The
actual field `minus m u - D.phi i` must be written with correct signs and
carrier. The existing full-plane no-check square-root inequality can then
connect to `smallMassMassiveResponseLogBounds_of_trialResidual_sequence`.

**Proof steps.** Start with an exact residual expansion at fixed $n,i$, with
finite/local and nonlocal terms, by using the tiled minimizer / cell flux
dictionary. Establish meaningful `M`, `δ` and source/energy bounds first.
Do not assume a named logarithmic step. Follow the principle of the critical
long-range coefficient expansion only after translating the actual field:
its stochastic sum requires iid uniformly bounded complete-edge conductances,
which square ice does not match.

**Second-stage target (m8/H2).** Introduce a logarithmically bracketed
`s n`, with $1≤s n$, and a common `η<1` for **both** axes, eventually in all
relevant dyadic `n`. Then invoke the existing common-cell or trial-residual
sequence and two-sided mass interpolation/time steps. If cell computations
instead produce a fixed $\nu≥1$ gate, use the alternative scaled-rate transfer
and retain exact threshold/constant dependence. Its formula and assumptions
are not the same as the unit-gate.

**Independent focal-slit correction (m3).** `focalSlit (8/3) (1/2)` equals
$[5/3,11/3]$, disjoint from unit transport $[1/2,3/2]$. There is therefore no
unit-to-focal composition from the existing transport. Moreover `C_y−C_1`
is not a proof of `C_y≈I`, and normalized sampling itself cannot impose
isotropy. The first computation has to be *actual coarse entries near the
identity* at the focal masses, including the endpoint values `5/3,8/3,11/3`.
Only after uniform small errors in the exact quantified ε should Joukowski
and expectation/return assembly be invoked. The small unit-interval toy is a
local composition exercise only, and must not be integrated as a focal
bridge.

**Independent defects.** Compute the H-celeiso/projection-defect at a fixed
scale, with an explicit offset-independent trial and then a nonzero covariant
field. Retain projection/HLambda/interface terms exactly; under a unit
range/coarse ellipticity and independent-shell hypothesis, high-contrast
theorems can be applied, but these are not data currently available in our
model. An explicit independent-word cancellation exists, but a centered
coarse box-matrix and covariance residual are needed first. Do not add it as
a shortcut.

### O4 / O7 — Spatial maximum, first exit and localization

**Sources:** critical-long-range-conductance at
`a1c5ccd14a43495803355f49e532e898417b6dcb`, Lean 4.35.0-rc2, Apache-2.0 +
NOTICE; read `LongRange/Walk/KillingRemoval.lean` and
`Support/Prob/BrownianDirichlet/LargeBallExit.lean` separately from its
large advertised QIP theorems (which retain extra compactness / Nash–Davies
and other conditions). Percolation-Rigidity and Cluster Homogenization
provide finite-cover/supremum structures under model-specific partitions.

**Six staged obligations, not a blanket corrector theorem.**

1. Obtain the **finite-order changing-cell supremum moment** of the local
   zero-boundary potential `$u$`, especially order 8, with actual weights and
   phase scaling. This is not `TiledCorrectorQmomFourth`'s weighted edge-field
   fourth moment. Offset-marginal values must be derived separately rather
   than identified with one phase arbitrarily.
2. Build finite cover bounds at the given radius/radius scale, translation-
   covariant cell-suprema bounds, and use Markov/union counting. Derive the
   actual exponent and sum of probabilities; check the native projection
   correction with $k\ge2$, then instantiate $k=8$, using the actual
   $r^2/T$ and $a^2$ scale relationships, rather than quoting the paper's
   `qspmax` as if those coordinates were already in Lean.
3. Construct the first spatial exit of the raw nearest-neighbour path. Prove
   the inside/outside convention, a.s. finite hitting if that holds for the
   selected event model, and at most unit-coordinate overshoot. Attach it to
   a measurable restricted-horizon event and prove raw-walk containment in the
   enlarged ball after exit. This is not a finite-grid hitting time.
4. Prove an eponymous escape-set topology: a closed set or correct
   boundary-adjusted set and right-continuous family. Derive an escape
   comparison theorem from bounded-horizon continuous motion: compact path
   images choose an integer radius; nested closed exit events have empty
   intersection and exit probabilities vanish. Use proper
   `limsup_measure_closed_le_of_tendsto` rather than informal weak
   convergence. If native paths are not exact continuous cadlag maps,
   occurrence of `hpath` is not this topology proof.
5. Re-elaborate the generic probability-tail two-limit lemma: for $p\ge0$,
   fixed-$L$ sum $q_L\to0$, residual $r_L\to e_L$ and $e_L\to0$, cover
   $p≤q_L+r_L$ implies $p\to0$. Do this at fixed $L$, then scale $n$, then
   let $L$ grow. The independently checked `CandidateLocalization.lean` is a
   toy scalar argument with only permitted logical axioms and Apache source
   attribution, not a QIP theorem.
6. Assemble on the actual native `identityPathDist` interface with the
   existing quenched `J1` removal client, the corrected convergence, the
   separate qerr/current and augmented AE event statements.

Do not assume bounded observable `F.bound` is a maximum of the physical
corrector `u_n`. Do not call an L1 variance equality on a grid, or a
`p=2` Every-CDL assertion, a spatial cell maximum.

### O5 / O6 — Right continuation, compensation and class-DL filters

**Two independent small native probes.** m6's `RightContClient.lean` proves a
general right-L1 lift to `ℱ.rightCont` with a dense linearly ordered,
order-topological time and a complete real Banach target, then the actual joint
corrected vector's right-cont martingale from the existing right-L2 theorem.
Its matching `SquareCompensatorClient.lean` proves set-level compensation:
if M is a square-integrable martingale, A is strongly adapted and integrable
at all times, and for every past event $E$ and $s≤t$,
$\int_E(M_t-M_s)^2=\int_E(A_t-A_s)$, then $M^2-A$ is a martingale.

These mechanisms genuinely reduce proof difficulty, but **they do not define
A**. Summon them only after supplying physical occupation integrals and
residue identities on appropriate past events, strong predictability or
strong adaptivity, local finite variation, zero initialization and all
integrability bounds. For Hermitian entries, retain real/imaginary and
polarized real components, and every mixed same-block/current term. Source
references: LevyStochCalc at
`59d2f3a8da3b6bb807e595b26721177099622dc3`, Lean 4.32, Apache-2.0.

**Stopped class-DL step.** Use the actual terminal Poisson polynomial
for all $\tau≤T$, not a new polynomial chosen independently for each $\tau$.
Monotone clock counts and bounded corrector/drift rates then provide
fixed-horizon stopped fourth moments. Prove stopped-value measurability
(provided cadlag/adapted information), and only afterwards infer the classical
square-boundedness/UI and the precise class-DL semantics consumed by a Doob
route. Normalize by physical acceleration subsequently; the fixed-time
polynomial is not automatic scale-uniform UI.

**Reject incomplete generic wrapper.** Remy's `predQuadVariation` and
`IsLocalSubmartingale.doob_meyer` at `DoobMeyer.lean:2970` are sorry-backed,
even though the class-DL proof body has detailed auxiliary work. Bounded
continuous-time optional-sampling dependencies also need a proper dependency
and axiom closure review. Replace that optional import only after an actual
closure audit; never treat its complete-looking namespace as a proved
result. When direct native criteria suffice, prefer constructing a true
candidate and applying the set-integral criterion rather than dragging in a
premature Doob-Meyer abstraction.

### O2 / O6 / O8 / O9 — Sources to use only as patterns, not shortcuts

**MarkovProcess.** Real contraction semigroups and C₀ Feller resolvents plus
shifted additive Dynkin cancellations are reusable **proof patterns**, not
statements about jump-path 2L^2 state spaces, finite-mass distributions or
current-function Lp objects. The current full-plane Hessian bridge and exact
`D.H`-response already subsume their role here.

**Lightlike.** Power Karamata actually proves a power limit from exact
regular-variation/Laplace assumptions. The requested $t\sqrt{\log t}$ bounds
avoid exact regular variation. Requiring N or its Laplace transform to be
regularly varying would add a stronger unproved premise, and gamma-power
integral asymptotics alone do not recover pointwise N(t) without more
monotonicity/oscillation assumptions. Keep the native explicit block
Tauberian proof.

**HighContrastHomogenization.** It supplies actual matrix averaging, centred
word cancellation, cell cutoff, regularity and PDE moment machinery, but its
coarse ellipticity, unit range, independent-product and positive-definite
normalizer assumptions cannot be silently applied to changing square-ice
faces. Critical-long-range source-step bounds also assume unbounded-edge
identical conductance. Keep the linear coefficient expansion and localized
energy comparisons as possible proof patterns only.

**Riesz-Gases/lean-spherical/TauCeti.** These help Fourier basis, modes,
Parseval, derivative control, Schwartz-tempered dyadic estimates and Fatou
arguments. They do not give periodic singular-lattice Mikhlin or the
implicated augmented-action CCW. No reviewed public repository delivered the
**exact augmented CCW** needed here; that is a bounded search status, not a
claim of nonexistence.

## 4. Policy for external hypotheses versus reusable native code

A publicly compiled theorem is not automatically a theorem we can assert,
and an established mathematical result does not automatically provide its
required native object. Formalisation has to instantiate all project-specific
conditions, not just locate an equally named projection or proposition.

- Cited results belong in the future finite `CitedExternalInputs` structure
  only after the original theorem statements and specialization conditions
  have been read. Their fields should be concurrent on one compatible actual
  square-ice law.
- No physical response bound, changing-cell Moser estimate, normalized
  natural bracket, terminal UI, tightness, raw-to-phase compatibility,
  `MainMomentStatement` or `qip` may be smuggled into that structure merely
  to complete a conditional assembly.
- No independent-phase/Poisson-result may be generalized into independence
  of spatial correctors or changing fields. A conditional fair-sign law
  still must use the literal actual geometry, not an arbitrary finite model.
- No Gaussian heat-kernel/Poincare result may be substituted for a finite
  bounded joined weighted graph if edge weights, boundary conditions,
  symmetries and source fields are not identified exactly.
- Reuse implementation ideas in new privately written helpers with explicit
  attributions, rather than importing external code or making opaque
  compiled dependencies. `.olean`s from different Lean versions are not
  portable.

## 5. Source-to-native verification protocol

For a real candidate, use the following evidence pipeline, not a textual
README inspection alone:

1. **Native target and public statement.** Write the exact native object,
   quantifiers and model constants, plus the actual external theorem under
   consideration. Match every typeclass/name, not just a label.
2. **Immutable receipt.** Obtain a full commit (or an arXiv archive plus
   exact SHA), source paths, declaration name, license(s), toolchain and file
   hash. Inspect the complete relevant proof body, including typeclass and
   theorem fields. Use a clean, private checkout and verify hashes again after
   inspection. Do not attach just a branch-current claim or search snippet.
3. **Applicability audit.** Check stationary model, pedigree, independence,
   measure basis, bounds, finite vs arbitrary horizons, differential/difference
   equations, symmetry/skewness, boundary phase and whitespace costs, sign
   constants, normalization, Hausdorff/Polish/separability assumptions and
   conditional typeclass instances.
4. **Independent selection of useful fragment.** Pick one faithful new lemma
   and explicitly abandon exact-other or stronger-statement phases. Reject
   all identity wrappers that conceal desired assumptions behind a name.
5. **Private native elaboration.** Preserve the pinned toolchain, write the
   definition/proof anew (or copy only with the proper notice), use private
   helper lemmas, and check direct clients to exercise the statement on real
   model data. No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe` or
   `opaque` introduced for convenience. If a public theorem uses `Classical.choose`
   of an existential theorem, verify that theorem and intended uniqueness of
   choice only where the math requires it; do not accept its `sorryAx` export.
6. **Whole aggregate and axiom checks.** Import exact root `SquareIce` plus the
   new module in a private or test aggregate. Give every principal export
   full-`@` signatures designated in its audit and an independent full-`@`
   `#print axioms`. Only the three permitted logical axioms may occur.
   Correct bare private aliases (e.g. `CandidateAggregate`) before root
   integration and make local instances private to prevent generated names
   colliding with other candidate packages.
7. **Full integration gate:** copy with no-overwrite checks and scoped hashes;
   edit root aggregate and verifier registry; rerun
   `TMPDIR="$PWD/.scratch/tmp" python3 scripts/build_square_ice.py --incremental`
   followed by
   `TMPDIR="$PWD/.scratch/tmp" python3 scripts/verify_square_ice_additions.py`.
   Re-run complete root audits after each repair and retain failed logs.
8. **Documentation discipline.** State actual proved formulas and remaining
   assumptions separately, including what was only inspected. No counting of
   private tasks/source/sha as formal completion of the whole paper. Preserve
   non-portable or rejected paths so the spent search is not repeated.

## 6. Full receipts and remaining obligations

For the immutable commits, toolchain pins, licences, selected source hashes,
and negative/compatibility evidence, see [PUBLIC_REUSE_RECEIPTS.md](PUBLIC_REUSE_RECEIPTS.md).
For exact remaining native proof criteria and validation checklists, see
[REMAINING_OBLIGATIONS.md](REMAINING_OBLIGATIONS.md).

All review suggestions are bounded engineering guidance; the last word on
whether any one adaptation mathematically works belongs to a fresh native
proof and its actual axiom and statement-fidelity audits, not to this document.
