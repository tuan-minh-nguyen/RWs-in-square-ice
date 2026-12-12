# Superdiffusive invariance principle for random walks in square ice

Lean formalisation of Theorem 1.1 and Corollary 1.2 of the manuscript
*Superdiffusive invariance principle for random walks in square ice* by
[Tuan-Minh Nguyen](https://sites.google.com/site/minhbsu/).

[LaTeX source of the manuscript](paper/main.tex) · [PDF](paper/main.pdf)

Proof guides · [DCKMO](SquareIce/DCKMO/README.md) · [DKKLM](SquareIce/DKKLM/README.md) · [Ray–Spinka](SquareIce/RaySpinka/README.md) · [Whitt](SquareIce/Probability/Whitt/README.md)

## Model

We consider the uniform six-vertex model on $\mathbb Z^2$ (square ice).
Let $\Omega$ be the space of arrow configurations satisfying the ice rule:
at every vertex there are exactly two incoming and two outgoing arrows.
Let $\pi$ be the translation-invariant zero-slope Gibbs measure.
We first sample $\omega\sim\pi$. Conditional on $\omega$, let
$X=(X_t)_{t\ge0}$ be the continuous-time Markov chain started at the origin
which crosses each outgoing edge at rate one.

We denote its quenched law and expectation by $\mathbf P_\omega$ and
$\mathbf E_\omega$, respectively, and write $\mathbb E$ for annealed
expectation.

## Theorem 1.1 — Quenched invariance principle

There exist a deterministic function $T\mapsto a_T>0$, $T\ge2$, and a
constant $C\in(1,\infty)$ such that

```math
C^{-1}\sqrt T(\log T)^{1/4}\le a_T\le C\sqrt T(\log T)^{1/4},\quad T\ge2,
```

and, for $\pi$-almost every $\omega$, under $\mathbf P_\omega$,

```math
\left(a_T^{-1}X_{Tt}\right)_{t\ge0}\ \Longrightarrow\ (B_t)_{t\ge0}\quad(T\to\infty),
```

where $B$ is standard Brownian motion in $\mathbb R^2$. The convergence holds
in $D([0,\infty),\mathbb R^2)$ with the Skorokhod $J_1$ topology and also
under the annealed law.

## Corollary 1.2 — Annealed second moments

For the normalization in Theorem 1.1,

```math
a_T^{-2}\mathbb E[X_TX_T^t]\longrightarrow I_2.
```

Here $X_T^t$ denotes the transpose of $X_T$, and $I_2$ is the
two-dimensional identity matrix. In particular,

```math
\mathbb E|X_T|^2\sim2a_T^2\asymp T\sqrt{\log T}\quad(T\to\infty).
```

## Verification

[![Lean and manuscript checks](https://github.com/tuan-minh-nguyen/RWs-in-square-ice/actions/workflows/checks.yml/badge.svg?branch=main)](https://github.com/tuan-minh-nguyen/RWs-in-square-ice/actions/workflows/checks.yml)

We use Lean 4.33.1 with the dependencies pinned in
[lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json).

### Verification status

| Manuscript statement | Lean status |
| --- | --- |
| [Theorem 1.1 · Quenched invariance principle](paper/main.tex#L314) | **Formalised from the [cited inputs of Section 6](#external-assumptions).** We prove the [quenched and annealed limits](SquareIce/Analysis/PlanarLocalLimit.lean) as $T\to\infty$ in [the Skorokhod space on the half-line](SquareIce/Analysis/PlanarInfiniteLimit.lean). We [verify the martingale hypotheses](SquareIce/Analysis/PlanarInvariancePrinciple.lean) and apply the [planar martingale functional central limit theorem](SquareIce/Analysis/PlanarMartingaleFCLT.lean) proved in Lean. [Axiom checks](tests/Main.lean) |
| [Corollary 1.2 · Annealed second moments](paper/main.tex#L329) | **Formalised from the cited inputs of Section 6.** We prove the [normalised covariance limit](SquareIce/Analysis/PlanarCovariance.lean) for all times, the trace limit $2$ and the time and Laplace bounds on the [rectangular torus limit](SquareIce/Analysis/PlanarLocalLimit.lean). [Axiom checks](tests/Main.lean) |
| [Section 2.1 · Finite-volume Gibbs measure](paper/main.tex#L406) | **Formalised.** We construct the weighted law on a finite domain with admissible boundary arrows and prove that unit weights give the uniform law. [Lean](SquareIce/FiniteVolumeGibbs.lean) |
| [Proposition 2.1 · Logarithmic height variance](paper/main.tex#L429) | **Formalised from cited inputs.** We transfer the zero-winding torus bounds to the manuscript’s unrestricted rectangular limit using uniqueness of the proper-colouring law of maximal entropy. [Lean](SquareIce/TorusLimit/CommonLimitConstruction.lean#L317) |
| [Theorem 2.2 · Green–Kubo relation](paper/main.tex#L486) | **Formalised for a stationary arrow law.** We identify the Laplace transform of the full-plane walk’s second moment with the resolvent trace. [Lean](SquareIce/Probability/NonzeroTiltTimeHessian.lean#L1526) |
| [Section 2.3 · Massive corrector](paper/main.tex#L548) | **Formalised for a stationary arrow law.** We prove the quenched equation simultaneously at all lattice vertices almost surely. Arrow-reversal invariance gives zero mean. [Lean](SquareIce/Probability/FullPlaneMassiveCorrector.lean) |
| [Proposition 2.3 · Stream identity](paper/main.tex#L592) | **Formalised.** We prove the identity on the torus and on any finite union of plaquettes with the test function zero on its vertex boundary. [Torus](SquareIce/Stream.lean) · [Finite domain](SquareIce/FinitePlaquetteStream.lean) |
| [Proposition 3.1 · Component signs](paper/main.tex#L825) | **Formalised from cited inputs.** We prove almost-sure boundedness of all planar complementary components and the conditional joint fair sign law. The proof uses the unrestricted rectangular limit defining $\pi$ and uniqueness of the stationary proper three-colouring law of maximal entropy. [Lean](SquareIce/TorusLimit/RectangularLimitOddComponentFiniteness.lean) · [Ray–Spinka, §1, p. 2](https://arxiv.org/html/2004.00028v1#S1.p5) |
| [Proposition 3.2 · Component potentials](paper/main.tex#L974) | **Formalised.** For every bounded component we prove the unique finitely supported potential with values in $\lbrace 0,1,2\rbrace$, support in the filled planar region, and the exterior sign and edge reconstruction identities. [Lean](SquareIce/TorusLimit/PlanarComponentPotentials.lean) |
| [Lemma 3.3 · Interface structure](paper/main.tex#L1038) | **Formalised for every bounded component.** We prove support in the bounded side, strict nesting of the planar fills, and opposite exterior signs for consecutive active components. [Lean](SquareIce/TorusLimit/O1PhysicalNestingAlternation.lean) |
| [Proposition 3.4 · Crossing and arm tails](paper/main.tex#L1109) | **Formalised from cited inputs.** Using the log-linear crossing bound and the quadratic arm bound, we prove both estimates for the arrow law with the height anchored at the origin. For $1\le w<2$ we bound the number of starting vertices directly. [Lean](SquareIce/Probability/Section3CrossingArmTails.lean) · [Component estimates](SquareIce/Probability/Section3ComponentEstimates.lean) · DKKLM, [Lemma 19.1](https://arxiv.org/html/2603.06268v1#S19.counterEnvDefault1) and [Theorem 19.7](https://arxiv.org/html/2603.06268v1#S19.counterEnvDefault7) |
| [Lemma 3.5 · Radius tail](paper/main.tex#L1131) | **Proof from Proposition 3.4 formalised.** Using the annulus with radii $4$ and $L/8$, we obtain $2(32/L)^\beta$ for the tail of the filled planar radius. [Lean](SquareIce/Components/O1UnpinnedContinuousNesting.lean) |
| [Lemma 3.6 · Interface crossings](paper/main.tex#L1157) | **Formalised.** We bound the real planar-radius count by the ordered crossing count of one of the four rectangles and by the sum over all four. [Lean](SquareIce/Components/RealPlanarSameScaleCount.lean) |
| [Corollary 3.7 · Same-scale count](paper/main.tex#L1221) | **Formalised from the same-scale crossing bound.** We prove the exponential tail and uniform moments for the count using the radius of the filled planar region. [Lean](SquareIce/Components/RealPlanarSameScaleCount.lean) |
| [Corollary 3.8 · Conditional independence and masking](paper/main.tex#L1259) | **Formalised for the square-ice limit.** Using the even-torus limit, we prove joint conditional independence of the whole planar-radius fields and conditional mean zero given the even spins. We also prove the exact masked height increment and its unit bound on the finite components of Proposition 3.1. [Independence and centering](SquareIce/Components/EvenTorusPlanarRadiusIndependence.lean) · [Masking](SquareIce/Components/RealPlanarRadiusMasking.lean) |
| [Proposition 3.9 · Band moments](paper/main.tex#L1294) | **Formalised from cited inputs.** We prove the $2p$-moment bounds for real bands and cumulative cutoffs of the filled planar region, with constants uniform over all faces. [Lean](SquareIce/Components/RealPlanarRadiusMoments.lean) |
| [Corollary 3.10 · Cutoff covariance range](paper/main.tex#L1327) | **Formalised for the square-ice limit.** Using invariance under bounded-component flips, we prove that the conditional and unconditional mean of the product vanish at separations greater than the planar-radius cutoff. [Lean](SquareIce/Components/EvenTorusPlanarRadiusIndependence.lean) |
| [Proposition 3.11 · Local reconstruction](paper/main.tex#L1460) | **Formalised from cited inputs.** We recover the real-annulus event and, on that event, the planar component, its fill, its radius and its potential from the phase and the arrows in the observation box. We obtain the conditional failure bound at either phase from the cited continuous arm estimate. [Lean](SquareIce/Components/PhaseLocalReconstruction.lean) |
| [Proposition 3.12 · Local mixing](paper/main.tex#L1503) | **Formalised from cited inputs.** Using the finite Ray–Spinka exploration and its conditional estimates, we prove agreement on the whole observation box with polynomial error, pass to the rectangular-limit law, and obtain the conditional covariance bound for every $q>2$. [Lean](SquareIce/RaySpinka/Section3ColoringLimit.lean) · [Ray–Spinka, §4.2](https://arxiv.org/html/2004.00028v1#S4.SS2) |
| [Proposition 4.1 · Resolvent representation of the massive response](paper/main.tex#L1692) | **Formalised for a stationary arrow law with almost surely finite components.** We identify the full corrector on the checkerboard-phase law with the lift of the resolvent corrector and obtain the factor of two in the response. [Lean](SquareIce/InfiniteVolume/PhaseFullMassiveResponse.lean) |
| [Proposition 4.2 · Massive response](paper/main.tex#L1716) | **Formalised on the checkerboard-phase law.** We prove the variational formula and inverse-square-root bound for the bounded skew-adjoint operators in the proposition. From the masked height increments of Section 3, we obtain strong convergence of the planar-radius stream operators and convergence of the forcing and response at fixed positive mass. [Response](SquareIce/InfiniteVolume/PhaseMassiveStreamResponse.lean) · [Planar-radius limit](SquareIce/InfiniteVolume/PlanarRadiusMassiveStreamLimit.lean) |
| [Lemma 4.3 · Two stream estimates](paper/main.tex#L1752) | **Formalised on the checkerboard-phase law.** We prove the centered-height and height-increment bounds for fourth-integrable inputs. The operator agrees with the bounded-stream definition on their common domain. [Lean](SquareIce/InfiniteVolume/PhaseStreamEstimates.lean) |
| [Lemma 4.4 · Massive multiplier estimates](paper/main.tex#L1773) | **Formalised for finite exponents $1<p<\infty$.** The gradient bound and translated-gradient bound have constants independent of the mass, and the scalar estimate has the factor $\mu^{-1/2}$. [Gradient](SquareIce/InfiniteVolume/StreamGradientEqMul1MassUniform.lean) · [Scalar](SquareIce/InfiniteVolume/StreamResolventMultiplier.lean) · [Translated gradient](SquareIce/Analysis/StreamGradientEqMul3FiniteP.lean) |
| [Proposition 5.1 · Finite-cell duality](paper/main.tex#L1893) | **Formalised for rectangular grid cells.** The dual minimum, matrix order and residual-energy identity are proved. [Lean](SquareIce/Analysis/CellDualityGrid.lean) |
| [Proposition 5.2 · Contraction at a fixed cutoff](paper/main.tex#L2053) | **Formalised for measurable heights with the stated moments.** We verify the integrability of the localized energy and flux from the height and coarse matrix bounds. The contraction uses $g_m$, and its constants depend only on $C_0$. Using the squared height maximum, we prove monotonicity of the expected energies under stationary tiling, which gives $g_m\le g_{n_0}$. [Uniform contraction](SquareIce/Analysis/O3MeasurableFixedCutoffUniform.lean) · [Monotonicity](SquareIce/Analysis/O3MeasurableFixedCutoff.lean) · [Cutoff fields](SquareIce/Components/RadiusCutoffCellData.lean) |
| [Proposition 5.3 · Constant-height comparison](paper/main.tex#L2209) | **Formalised for rectangular grid cells.** The exact change of data for a constant height and the two-sided oscillation estimate are proved. [Lean](SquareIce/Analysis/CellGridPerturbation.lean) |
| [Proposition 6.1 · Comparison over a short radius interval](paper/main.tex#L2395) | **Formalised from the earlier estimates.** We prove the scalar mean identities for the planar cutoff fields and both comparison inequalities at the manuscript's dyadic radii and triadic sides. The proof uses the crossing and arm bounds, the conditional component-sign law and local mixing. [Comparison](SquareIce/Analysis/PlanarShortRadiusComparison.lean) · [Mean matrices](SquareIce/Components/RealRadiusCutoffMean.lean) |
| [Proposition 6.2 · Comparison over a long radius interval](paper/main.tex#L2535) | **Formalised from the earlier estimates.** Using square symmetry and the primal and flux tests, we prove the operator-norm bound with the same deterministic $V$ for both tests, uniformly for $\nu\ge1$. We assume the circuit, crossing and arm estimates, the conditional component-sign law and local mixing. [Comparison](SquareIce/Analysis/PlanarLongRadiusComparison.lean#L312) · [Averaging](SquareIce/Analysis/PlanarLongGauge.lean) · [Insertion](SquareIce/Analysis/PlanarLongBlockDefect.lean) |
| [Lemma 6.3 · Transverse energy](paper/main.tex#L2579) | **Formalised from the circuit and arm estimates and the conditional sign law.** We prove the logarithmic lower and upper bounds at the intermediate dyadic cutoff. We also identify the projected energy with the Fourier integral for the averaged planar field. [Logarithmic bounds](SquareIce/Analysis/PlanarLongBandMoment.lean) · [Spectral density](SquareIce/Analysis/RealRadiusCutoffSpectral.lean) |
| [Lemma 6.4 · Scalar comparison](paper/main.tex#L2608) | **Formalised from the earlier estimates.** We prove the scalar estimate for every unit datum. We choose the same mass, intermediate radius and cutoff width for Lemmas 6.4 and 6.5. We derive the crossing estimate from the unpinned source. [Joint estimate](SquareIce/Analysis/PlanarTrialEstimates.lean) · [Scalar comparison](SquareIce/Analysis/PlanarTrialSymmetryScalar.lean) · [Symmetry](SquareIce/Analysis/PlanarTrialSymmetry.lean) |
| [Lemma 6.5 · Insertion of cell correctors](paper/main.tex#L2617) | **Formalised from the earlier estimates.** We compare the normalised mean quadratic form with the expected trial energy at the original lower cutoff for every unit datum. The error is uniform in the interval length. [Insertion](SquareIce/Analysis/PlanarTrialInsertion.lean) · [Lower cutoff](SquareIce/Analysis/PlanarTrialCutoffComparison.lean) · [Centring](SquareIce/Analysis/PlanarTrialCentering.lean) |
| [Proposition 6.6 · Finite-cell estimates at large scales](paper/main.tex#L3162) | **Formalised from the earlier estimates.** On each compact interval of sufficiently large rates, we prove all three bounds for the planar cell means with uniform constants and a common threshold for the triadic side. We can prescribe an arbitrary lower bound for the exponent. [Planar cells](SquareIce/Analysis/PlanarScaleComparison.lean) · [Induction](SquareIce/Analysis/PlanarScaleIteration.lean) · [Initial mean](SquareIce/Analysis/PlanarLongInitial.lean) · [Leading constants](SquareIce/Analysis/PlanarLongLeading.lean) · [Iteration](SquareIce/Analysis/CellScaleIteration.lean) |
| [Proposition 6.7 · Comparison of the cell and massive responses](paper/main.tex#L3325) | **Formalised from the earlier estimates.** We compare the energy of the stationary solution with the cell energy at the mass in the manuscript. The estimate holds for all unit directions, with the same radii as in Proposition 6.6. [Comparison and normalisation](SquareIce/Analysis/PlanarMassiveComparison.lean) · [Energy estimate](SquareIce/Analysis/PlanarMassiveDiscrepancy.lean) · [Stationary equation](SquareIce/Analysis/PlanarMassiveResolvent.lean) |
| [Proposition 6.8 · Comparison with the height variance](paper/main.tex#L3491) | **Formalised from the unpinned source and the conditional sign law.** For every real $r\ge 4$, we compare the planar cutoff energy with twice the height second moment at $\lfloor r\rfloor e_1$. The logarithmic variance estimate enters only in the subsequent growth result. [Proof](SquareIce/Analysis/RealPlanarSourceNormalization.lean) · [Statement and axiom checks](tests/Manuscript.lean) |
| [Proposition 6.9 · Effective coefficient at the original rate](paper/main.tex#L3547) | **Formalised from cited inputs.** For the unrestricted rectangular torus limit, we prove the operator norm bound at rate one and the scalar defect estimate at the same least dyadic cutoff. We [derive the signed circuit estimate](SquareIce/Analysis/PlanarUnpinnedCircuit.lean) from the conditional arm bound on the unpinned spin law. [Proposition 6.9](SquareIce/Analysis/PlanarRateLimit.lean) · [Scale identification](SquareIce/Analysis/PlanarScaleComparison.lean) · [Common cutoff](SquareIce/Analysis/PlanarRateComparison.lean) · [Continuation](SquareIce/Analysis/PlanarOriginalRateBound.lean) |
| [Lemma 6.10 · Dependence on the symmetric coefficient](paper/main.tex#L3564) | **Formalised.** We prove holomorphy on the right half-plane and the bound on each compact subset, uniformly over all rectangles, real streams and real data. [Proof](SquareIce/Analysis/GridComplexCellBound.lean) · [Uniform bound](SquareIce/Analysis/ComplexCellUniformBound.lean) · [Axiom checks](tests/Manuscript.lean) |
| [Lemma 6.11 · Maximum estimate](paper/main.tex#L3727) | **Formalised.** We bound the sum of the two separate suprema with universal constant $2^{12}$. We verify the adjacent face bound for the planar cutoff on every translated square. [Proof](SquareIce/Analysis/PlanarCellMaximum.lean) · [Adjacent faces](SquareIce/Analysis/PlanarCellAdjacent.lean) · [Axiom checks](tests/Manuscript.lean) |
| [Proposition 6.12 · Local energy densities and currents](paper/main.tex#L3813) | **Formalised from the cited inputs of Proposition 6.9.** At the same least dyadic cutoff we prove all six estimates, locality at fixed phase and offset, and both divergence identities on the cell and the lattice. [Rectangular limit](SquareIce/Analysis/PlanarLocalLimit.lean) · [Estimates](SquareIce/Analysis/PlanarLocalEstimates.lean) · [Moments](SquareIce/Analysis/PlanarLocalMoments.lean) · [Stationary extensions](SquareIce/Analysis/PlanarLocalExtension.lean) · [Axiom checks](tests/Manuscript.lean) |
| [Proposition 6.13 · Occupation estimates](paper/main.tex#L3948) | **Formalised from the cited inputs of Proposition 6.9.** We prove the uniform probability bound $C_m\bar{\mathbf s}_n^{-12}$ for both densities and $\lVert p\rVert\le 2$. We prove summability and the simultaneous almost sure bounds for the three directions. [Proof](SquareIce/Analysis/PlanarOccupationEstimate.lean) · [Six events](SquareIce/Analysis/PlanarOccupationSimultaneous.lean) · [Common law](SquareIce/Analysis/PlanarCommonStationary.lean) |
| [Lemma 6.14 · Decomposition of the drift](paper/main.tex#L4105) | **Formalised from the same cited inputs.** We prove the pointwise identity, the second-moment bound $C\bar{\mathbf s}_n^{-100}$ for the current and the maximal eighth-moment estimate for the omitted forcing. [Proof](SquareIce/Analysis/PlanarDriftEstimate.lean) · [Rectangular limit](SquareIce/Analysis/PlanarLocalLimit.lean) · [Axiom checks for both results](tests/Manuscript.lean) |

In [PlanarLocalLimit.lean](SquareIce/Analysis/PlanarLocalLimit.lean),
we prove `rectangular_quenched_invariance_principle` with one deterministic
normalisation for both limits and the second moments.
We state convergence on $D([0,\infty),\mathbb R^2)$ in
[`InfiniteHorizonQIP`](SquareIce/Analysis/PlanarInfiniteLimit.lean).
The statement `qip` in
[QuenchedJ1Statement.lean](SquareIce/Probability/QuenchedJ1Statement.lean)
includes quenched and annealed convergence on every bounded interval and
convergence of the second-moment matrix.
[MainMomentStatement.lean](SquareIce/MainMomentStatement.lean) contains
the additional Laplace and time-domain moment estimates.

### Reproducing the checks

With the pinned Lean toolchain installed, we run the following commands from the repository root.

```bash
lake env true
python3 scripts/check_pinned_dependencies.py
lake exe cache get
lake env python3 scripts/build_square_ice.py --incremental
lake env python3 scripts/check_proofs.py
```

In [Main.lean](tests/Main.lean) we check the two main statements with the same
normalisation. We also check convergence of the diamond laws, the entropy bound,
the construction of standard planar Brownian motion and the planar martingale
functional central limit theorem.
In [Manuscript.lean](tests/Manuscript.lean) we check the proofs of the numbered
results in Sections 2–6. We allow only `propext`, `Classical.choice` and
`Quot.sound` as axioms. The [cited inputs](#external-assumptions)
remain explicit hypotheses.

The [CI workflow](.github/workflows/checks.yml) also checks the tracked
manuscript hashes and compiles the LaTeX source.

[SquareIce.lean](SquareIce.lean) imports the proofs for Sections 2–6 and both
main results. The build also checks the separate modules under `SquareIce/`
for the cited results.

In the [Whitt folder](SquareIce/Probability/Whitt/), we prove the
[scalar functional limit theorem](SquareIce/Probability/Whitt/Scalar/Path.lean)
on $[0,1]$ and [construct standard planar Brownian motion](SquareIce/Probability/Whitt/PlanarBrownian.lean).
We also prove the [planar case of the martingale functional central limit theorem](SquareIce/Analysis/PlanarMartingaleFCLT.lean#L72-L75)
used in Theorem 1.1. Under the jump and covariation hypotheses for square-integrable
martingales with continuous predictable covariations and limiting covariance $tI_2$,
we prove [joint convergence in the Skorokhod $J_1$ topology](SquareIce/Probability/Whitt/Planar/Path.lean)
on every bounded time interval. See Whitt, §2, [Theorem 2.1(ii)](https://arxiv.org/html/0712.1929v2#S2.Thmtheorem1),
hypotheses [(4)–(6)](https://arxiv.org/html/0712.1929v2#S2.E4), pp. 270–271,
and conclusion [(7)–(8)](https://arxiv.org/html/0712.1929v2#S2.E7), p. 271.

In the [Ray–Spinka folder](SquareIce/RaySpinka/), using the finite exploration estimates,
we prove [weak convergence of the uniform colourings on diamonds](SquareIce/RaySpinka/Limit/DiamondLimit.lean#L214-L242)
as in Ray–Spinka, [Proposition 2.2](https://arxiv.org/html/2004.00028v1#S2.Thmthm2),
p. 3, and the [argument after Theorem 3.1](https://arxiv.org/html/2004.00028v1#S3.p4), p. 5.
On a square of side length $m+1$, we bound the [entropy deficit](SquareIce/RaySpinka/Limit/DiamondMass.lean#L187-L199)
by $8(m+1)\log 3$. For a translation-invariant limit, we then prove
[maximal entropy](SquareIce/RaySpinka/Limit/DiamondMass.lean#L203-L221).
For the [counting argument](SquareIce/RaySpinka/Limit/DiamondCount.lean#L137),
see Galvin, Kahn, Randall and Sorkin, [§5, Lemma 5.1](https://arxiv.org/html/1210.4232v1#S5)
and [(31)–(34)](https://arxiv.org/html/1210.4232v1#S5.E31), pp. 22–24.

## External assumptions

We assume the following results for the same square-ice law $\pi$ in Theorem 1.1
and Corollary 1.2.

| Assumption | Reference | Form used in Lean |
| --- | --- | --- |
| [Rectangular torus limit](SquareIce/TorusLimit/RectangularTorus.lean#L476-L479) | Duminil-Copin, Kozlowski, Lammers and Manolescu (DKKLM), §2.1, [Definition 2.1](https://arxiv.org/html/2603.06268v1#S2.counterEnvDefault1), [(3)](https://arxiv.org/html/2603.06268v1#S2.E3), p. 7, and the [paragraph after (6)](https://arxiv.org/html/2603.06268v1#S2.SS1.p6.2), p. 8. | We assume weak convergence to $\pi$ of the unconditioned arrow laws as both side lengths tend independently to infinity, with **no parity restriction**. |
| [Translation invariance of the colouring limit](SquareIce/RaySpinka/Section3ColoringLimit.lean#L28-L32) | Ray–Spinka, [Theorem 3.1](https://arxiv.org/html/2004.00028v1#S3.Thmthm1) and the [argument for lattice automorphisms following the theorem](https://arxiv.org/html/2004.00028v1#S3.p4), p. 5. | We assume that the weak limit of the uniform colourings on diamonds of radius $2(n+2)$ with boundary colour $0$ is invariant under lattice translations. |
| [Uniqueness of the law of maximal entropy](SquareIce/TorusLimit/CommonLimit/MaximalColoringEntropy.lean#L33-L35) | Ray–Spinka, [§1, first paragraph on p. 2](https://arxiv.org/html/2004.00028v1#S1.p5), unnumbered statement on uniqueness. | We assume uniqueness among translation-invariant proper three-colouring laws of maximal entropy, with the entropy criterion stated in [Lean](SquareIce/TorusLimit/CommonLimit/MaximalColoringEntropy.lean#L24-L27). |
| [Finite exploration](SquareIce/RaySpinka/CitedLocalMixing.lean#L27-L55) | Ray–Spinka, [§4.2, proof of Theorem 3.1](https://arxiv.org/html/2004.00028v1#S4.SS2), pp. 15–16, [Step 1](https://arxiv.org/html/2004.00028v1#S4.SS2.p4), [Step 2](https://arxiv.org/html/2004.00028v1#S4.SS2.p5) and [Step 3](https://arxiv.org/html/2004.00028v1#S4.SS2.p6). | We assume a coupling of the two uniform laws with nested domains and agreement on the common interior at success. |
| [Independence from the exterior](SquareIce/RaySpinka/CitedLocalMixing.lean#L35-L43) | Ray–Spinka, §4.2, [Step 1](https://arxiv.org/html/2004.00028v1#S4.SS2.p4), p. 16, and the [independence argument](https://arxiv.org/html/2004.00028v1#S4.SS2.p9) before [(4.6)](https://arxiv.org/html/2004.00028v1#S4.E6), p. 17. | We assume that the colouring on the smaller domain is independent of the colours revealed outside it in the larger domain. |
| [Decrease of the dyadic scale](SquareIce/RaySpinka/CitedLocalMixing.lean#L56-L58) | Ray–Spinka, [Corollary 4.2](https://arxiv.org/html/2004.00028v1#S4.Thmthm2), p. 9, and §4.2, [proof](https://arxiv.org/html/2004.00028v1#S4.SS2.p11.2) of [(4.7)](https://arxiv.org/html/2004.00028v1#S4.E7), p. 17. | Given the exploration up to iteration $i$, we assume that the probability of a decrease of at least $2u+1$ in the next iteration is at most $B e^{-cu}$ for every integer $u\ge0$. |
| [Success within two iterations](SquareIce/RaySpinka/CitedLocalMixing.lean#L59-L62) | Ray–Spinka, [Corollary 4.3](https://arxiv.org/html/2004.00028v1#S4.Thmthm3), p. 10, and [§4.2, two successive iterations](https://arxiv.org/html/2004.00028v1#S4.SS2.p12), pp. 17–18, especially [(4.8)](https://arxiv.org/html/2004.00028v1#S4.E8) and the [following paragraph](https://arxiv.org/html/2004.00028v1#S4.SS2.p13.2), p. 18. | At each even iteration before success, while the retained domain contains a dyadic box centred at the origin of radius at least $N_0$, we assume a conditional probability of success of at least $b$ within the next two iterations. |
| [Ordered alternating crossings](SquareIce/Analysis/PlanarLocalLimit.lean#L39-L43) | DKKLM, [Definition 16.3](https://arxiv.org/html/2603.06268v1#S16.counterEnvDefault3), [(289)–(291)](https://arxiv.org/html/2603.06268v1#S16.E289), p. 67, and §19.1, [Lemma 19.1](https://arxiv.org/html/2603.06268v1#S19.counterEnvDefault1), [(325)](https://arxiv.org/html/2603.06268v1#S19.E325), p. 76. | Taking $E=\Omega$, we assume the crossing bound $(1-p^{\ell/w})^m$ for at least $2m$ crossings of a rectangle of width $w$ and length $\ell$, where $2\le w\le\ell\le48w$ and $0<p<1$. |
| [Conditional quadratic arm bound](SquareIce/Analysis/PlanarLocalLimit.lean#L44-L50) | DKKLM, [§19.2](https://arxiv.org/html/2603.06268v1#S19.SS2), definition of $K_{R,r,x}$ in [(334)](https://arxiv.org/html/2603.06268v1#S19.E334), p. 78, and [Theorem 19.7](https://arxiv.org/html/2603.06268v1#S19.counterEnvDefault7), [(342)](https://arxiv.org/html/2603.06268v1#S19.E342), p. 79. | For $r\ge4$ and $R\ge2r$, we assume the bound $\mathbf P(E\cap\lbrace K_{R,r,x}\ge m\rbrace)\le (r/R)^{\beta m^2}\mathbf P(E)$ for every event $E$ measurable with respect to the exterior even spins, with $\beta>0$. |

**Torus side lengths.** In [Theorem 2.2, p. 8](https://arxiv.org/html/2603.06268v1#S2.counterEnvDefault2),
DKKLM condition on balance and take the limits successively. They state the
unconditioned joint limit after [(6)](https://arxiv.org/html/2603.06268v1#S2.E6), with $L$ even by the
[convention in §2.1](https://arxiv.org/html/2603.06268v1#S2.SS1.p4). By interchanging the axes we cover either even side length.
We retain the case of two odd side lengths as an additional assumption.

**Uniqueness for colourings.** Ray and Spinka specify that the passage from heights
and gradients to uniqueness for colourings requires additional arguments.
For the underlying results, see Sheffield, *Random Surfaces*,
[Theorem 8.6.2, p. 117](https://arxiv.org/html/math/0304049v3#Ch8.S6.Thmthm2) and
[Theorem 9.1.1, p. 132](https://arxiv.org/html/math/0304049v3#Ch9.S1.Thmthm1),
and Chandgotia, Peled, Sheffield and Tassy,
[Theorem 1.2, p. 4](https://arxiv.org/html/1810.10124v4#S1.Thmthm2).

**Finite exploration.** For [one coupling attempt](SquareIce/RaySpinka/Coupling/DiamondSearch.lean#L70)
we prove both uniform marginals, independence from the exterior and a
[bound on disagreement](SquareIce/RaySpinka/Coupling/DiamondSearch.lean#L39-L50).
For the repeated exploration we assume all four properties in the table
for one coupling at the origin on two nested diamonds of radii
$2\lfloor t/8\rfloor$ and $2(t+n+2)$, with $t\ge16$ and $n\ge0$.
The constants $B\ge1$, $c>0$, $N_0\ge1$ and $0<b<1$ are uniform in $t,n$.
We measure the dyadic scale
by $1+\max j$ over integers $j\ge0$ for which the retained domain contains
the box of radius $2^j$ centred at the origin. We set the scale to zero if no such box exists.
In [§4.2, p. 15](https://arxiv.org/html/2004.00028v1#S4.SS2.p1), Ray and Spinka
choose the smaller domain $\Lambda_n^{\mathrm e}$. We assume the adaptation
of their construction to these diamonds. In Lean we prove the estimate for
the entire box and local mixing for the rectangular limit.

### Crossing and arm estimates

We take the square-ice weights $\mathsf a=\mathsf b=\mathsf c=1$.
For both estimates we use the unpinned spin law.
We add an independent uniform element of $\lbrace 0,2\rbrace$ to the height anchored at the origin.
For the full-plane spin law and its arrow marginal, see DKKLM,
[Theorem 17.1](https://arxiv.org/html/2603.06268v1#S17.counterEnvDefault1), [(306)](https://arxiv.org/html/2603.06268v1#S17.E306), p. 71,
and [Lemma 18.7(iii)](https://arxiv.org/html/2603.06268v1#S18.counterEnvDefault7), [(321)](https://arxiv.org/html/2603.06268v1#S18.E321), pp. 74–75.

In Proposition 3.4 we use the full width $w$ of a rectangle.
In [DKKLM, (278), p. 65](https://arxiv.org/html/2603.06268v1#S16.E278)
the width parameter is $w/2$. We apply Lemma 19.1 for $w\ge2$ with aspect
ratio $\ell/w$. In both estimates we take $m$ to be a nonnegative integer.
For $1\le w<2$, we have at most $48$ starting vertices in an alternating
family of even length. Taking $q=\max\lbrace 1-p^{48},47/48\rbrace$, we have
$2q^m\ge1$ for $m\le24$. For $m>24$ the event is empty.

Following [DKKLM, (334)](https://arxiv.org/html/2603.06268v1#S19.E334), we define $K_{R,r,x}$
as the maximum of the alternating arm count between radii $r+1$ and $R-1$
and the indicator that the prescribed pair of circuits is absent between radii $r$ and $R$.
We take the exterior event to be the entire space in [(342)](https://arxiv.org/html/2603.06268v1#S19.E342) for the
unconditional arm estimate. For the signed circuit estimate
we take $R=2r$ and $m=1$ in the same inequality. On the event $K_{2r,r,x}=0$
we have a positive outer circuit and a negative inner circuit. Hence, for
either sign and every event $E$ measurable with respect to the exterior even
spins, we have

$$
\mathbf P(E\cap\{\text{a circuit of the prescribed sign surrounds }x\})
\ge (1-2^{-\beta})\mathbf P(E).
$$

Both circuits lie in the annulus with radii $r$ and $2r$, where $r\ge4$.

## License

This formalisation is licensed under the [Apache License 2.0](LICENSE).
Third-party components retain their respective licenses; see
[third-party notices](SquareIce/THIRD_PARTY_NOTICES.md),
[Carleson](Carleson/LICENSE) and
[PicksTheorem](PicksTheorem/JORDAN_PICK_NOTICE).
