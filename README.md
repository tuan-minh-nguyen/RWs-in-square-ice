# Superdiffusive invariance principle for random walks in square ice

Lean formalisation of Theorem 1.1 and Corollary 1.2 of the manuscript
*Superdiffusive invariance principle for random walks in square ice* by
[Tuan-Minh Nguyen](https://sites.google.com/site/minhbsu/).

[LaTeX](paper/main.tex) · [PDF](paper/main.pdf)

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

For the proofs of Sections 2–6 and the main limit theorems, see the guides to
[components and height cutoffs](SquareIce/Components/README.md),
[the walk and the invariance principle](SquareIce/Probability/README.md) and
[analysis](SquareIce/Analysis/README.md).
For Sections 2–4, see the guides to [finite environments](SquareIce/Environment/README.md),
[torus limits and component geometry](SquareIce/TorusLimit/README.md) and
[the stationary walk and massive response](SquareIce/InfiniteVolume/README.md).
For the finite-volume calculations, see the guide to
[six-vertex weights, transfer matrices and cylinder crossings](SquareIce/SixVertex/README.md).
It distinguishes the local weights used in Section 2.1 from the separate
proofs of the Bethe estimates and cylinder crossings.

### Verification status

| Manuscript statement | Lean status |
| --- | --- |
| [Theorem 1.1 · Quenched invariance principle](paper/main.tex#L314) | **Formalised from the [cited inputs of Section 6](#external-assumptions).** We prove the [quenched and annealed limits](SquareIce/Analysis/PlanarLocalLimit.lean) as $T\to\infty$ in [the Skorokhod space on the half-line](SquareIce/Analysis/InvariancePrinciple/InfiniteLimit.lean). We [verify the martingale hypotheses](SquareIce/Analysis/InvariancePrinciple/InvariancePrinciple.lean) and apply the [planar martingale functional central limit theorem](SquareIce/Analysis/Martingale/MartingaleFCLT.lean) proved in Lean. [Axiom checks](tests/Main.lean) |
| [Corollary 1.2 · Annealed second moments](paper/main.tex#L329) | **Formalised from the cited inputs of Section 6.** We prove the [normalised covariance limit](SquareIce/Analysis/InvariancePrinciple/Covariance.lean) for all times, the trace limit $2$ and the time and Laplace bounds on the [rectangular torus limit](SquareIce/Analysis/PlanarLocalLimit.lean). [Axiom checks](tests/Main.lean) |
| [Section 2.1 · Finite-volume Gibbs measure](paper/main.tex#L406) | **Formalised.** We construct the weighted law on a finite domain with admissible boundary arrows and prove that unit weights give the uniform law. [Lean](SquareIce/FiniteVolumeGibbs.lean) |
| [Proposition 2.1 · Logarithmic height variance](paper/main.tex#L429) | **Formalised from cited inputs.** We transfer the zero-winding torus bounds to the manuscript’s unrestricted rectangular limit using uniqueness of the proper-colouring law of maximal entropy. [Lean](SquareIce/TorusLimit/CommonLimitConstruction.lean#L313) |
| [Theorem 2.2 · Green–Kubo relation](paper/main.tex#L486) | **Formalised for a stationary arrow law.** We identify the Laplace transform of the full-plane walk’s second moment with the resolvent trace. [Lean](SquareIce/Probability/NonzeroTiltTimeHessian.lean#L1525) |
| [Section 2.3 · Massive corrector](paper/main.tex#L548) | **Formalised for a stationary arrow law.** We prove the quenched equation simultaneously at all lattice vertices almost surely. Arrow-reversal invariance gives zero mean. [Lean](SquareIce/Probability/FullPlaneMassiveCorrector.lean) |
| [Proposition 2.3 · Stream identity](paper/main.tex#L592) | **Formalised.** We prove the identity on the torus and on any finite union of plaquettes with the test function zero on its vertex boundary. [Torus](SquareIce/Stream.lean) · [Finite domain](SquareIce/FinitePlaquetteStream.lean) |
| [Proposition 3.1 · Component signs](paper/main.tex#L825) | **Formalised from cited inputs.** We prove almost-sure boundedness of all planar complementary components and the conditional joint fair sign law. The proof uses the unrestricted rectangular limit defining $\pi$ and uniqueness of the stationary proper three-colouring law of maximal entropy. [Lean](SquareIce/TorusLimit/RectangularLimitOddComponentFiniteness.lean) · [Ray–Spinka, §1, p. 2](https://arxiv.org/html/2004.00028v1#S1.p5) |
| [Proposition 3.2 · Component potentials](paper/main.tex#L974) | **Formalised.** For every bounded component we prove the unique finitely supported potential with values in $\lbrace 0,1,2\rbrace$, support in the filled planar region, and the exterior sign and edge reconstruction identities. [Lean](SquareIce/TorusLimit/PlanarComponentPotentials.lean) |
| [Lemma 3.3 · Interface structure](paper/main.tex#L1038) | **Formalised for every bounded component.** We prove support in the bounded side, strict nesting of the planar fills, and opposite exterior signs for consecutive active components. [Lean](SquareIce/TorusLimit/O1PhysicalNestingAlternation.lean) |
| [Proposition 3.4 · Crossing and arm tails](paper/main.tex#L1109) | **Formalised from cited inputs.** Using the log-linear crossing bound and the quadratic arm bound, we prove both estimates for the arrow law with the height anchored at the origin. For $1\le w<2$ we bound the number of starting vertices directly. [Lean](SquareIce/Probability/Section3CrossingArmTails.lean) · [Component estimates](SquareIce/Probability/Section3ComponentEstimates.lean) · DKKLM, [Lemma 19.1](https://arxiv.org/html/2603.06268v1#S19.counterEnvDefault1) and [Theorem 19.7](https://arxiv.org/html/2603.06268v1#S19.counterEnvDefault7) |
| [Lemma 3.5 · Radius tail](paper/main.tex#L1131) | **Proof from Proposition 3.4 formalised.** Using the annulus with radii $4$ and $L/8$, we obtain $2(32/L)^\beta$ for the tail of the filled planar radius. [Lean](SquareIce/Components/Annuli/ContinuousArmSourceProbability.lean#L181) |
| [Lemma 3.6 · Interface crossings](paper/main.tex#L1157) | **Formalised.** We bound the real planar-radius count by the ordered crossing count of one of the four rectangles and by the sum over all four. [Lean](SquareIce/Components/RealPlanarSameScaleCount.lean) |
| [Corollary 3.7 · Same-scale count](paper/main.tex#L1221) | **Formalised from the same-scale crossing bound.** We prove the exponential tail and uniform moments for the count using the radius of the filled planar region. [Lean](SquareIce/Components/RealPlanarSameScaleCount.lean) |
| [Corollary 3.8 · Conditional independence and masking](paper/main.tex#L1259) | **Formalised for the square-ice limit.** Using the even-torus limit, we prove joint conditional independence of the whole planar-radius fields and conditional mean zero given the even spins. We also prove the exact masked height increment and its unit bound on the finite components of Proposition 3.1. [Independence and centering](SquareIce/Components/Radius/EvenTorusPlanarRadiusIndependence.lean) · [Masking](SquareIce/Components/Radius/RealPlanarRadiusMasking.lean) |
| [Proposition 3.9 · Band moments](paper/main.tex#L1294) | **Formalised from cited inputs.** We prove the $2p$-moment bounds for real bands and cumulative cutoffs of the filled planar region, with constants uniform over all faces. [Lean](SquareIce/Components/Radius/RealPlanarRadiusMoments.lean) |
| [Corollary 3.10 · Cutoff covariance range](paper/main.tex#L1327) | **Formalised for the square-ice limit.** Using invariance under bounded-component flips, we prove that the conditional and unconditional mean of the product vanish at separations greater than the planar-radius cutoff. [Lean](SquareIce/Components/Radius/EvenTorusPlanarRadiusIndependence.lean) |
| [Proposition 3.11 · Local reconstruction](paper/main.tex#L1460) | **Formalised from cited inputs.** We recover the real-annulus event and, on that event, the planar component, its fill, its radius and its potential from the phase and the arrows in the observation box. We obtain the conditional failure bound at either phase from the cited continuous arm estimate. [Lean](SquareIce/Components/PhaseLocalReconstruction.lean) |
| [Proposition 3.12 · Local mixing](paper/main.tex#L1503) | **Formalised from explicit inputs.** Using [two finite height estimates](SquareIce/RaySpinka/Estimates/Proposition41.lean#L27), we prove [Ray–Spinka, Proposition 4.1](SquareIce/RaySpinka/Estimates/Proposition41.lean#L102), construct one exploration satisfying both conditional bounds and prove the conditional covariance estimate for every $q>2$. [Lean](SquareIce/RaySpinka/Section3ColoringLimit.lean#L136) · [Ray–Spinka, §§4.1–4.2](https://arxiv.org/html/2004.00028v1#S4) |
| [Proposition 4.1 · Resolvent representation of the massive response](paper/main.tex#L1692) | **Formalised for a stationary arrow law with almost surely finite components.** We identify the full corrector on the checkerboard-phase law with the lift of the resolvent corrector and obtain the factor of two in the response. [Lean](SquareIce/InfiniteVolume/PhaseFullMassiveResponse.lean) |
| [Proposition 4.2 · Massive response](paper/main.tex#L1716) | **Formalised on the checkerboard-phase law.** We prove the variational formula and inverse-square-root bound for the bounded skew-adjoint operators in the proposition. From the masked height increments of Section 3, we obtain strong convergence of the planar-radius stream operators and convergence of the forcing and response at fixed positive mass. [Response](SquareIce/InfiniteVolume/PhaseMassiveStreamResponse.lean) · [Planar-radius limit](SquareIce/InfiniteVolume/PlanarRadiusMassiveStreamLimit.lean) |
| [Lemma 4.3 · Two stream estimates](paper/main.tex#L1752) | **Formalised on the checkerboard-phase law.** We prove the centered-height and height-increment bounds for fourth-integrable inputs. The operator agrees with the bounded-stream definition on their common domain. [Lean](SquareIce/InfiniteVolume/PhaseStreamEstimates.lean) |
| [Lemma 4.4 · Massive multiplier estimates](paper/main.tex#L1773) | **Formalised for finite exponents $1<p<\infty$.** The gradient bound and translated-gradient bound have constants independent of the mass, and the scalar estimate has the factor $\mu^{-1/2}$. [Gradient](SquareIce/InfiniteVolume/StreamGradientEqMul1MassUniform.lean) · [Scalar](SquareIce/InfiniteVolume/StreamResolventMultiplier.lean) · [Translated gradient](SquareIce/Analysis/Multipliers/StreamGradientEqMul3FiniteP.lean) |
| [Proposition 5.1 · Finite-cell duality](paper/main.tex#L1893) | **Formalised for rectangular grid cells.** The dual minimum, matrix order and residual-energy identity are proved. [Lean](SquareIce/Analysis/FiniteCell/CellDualityGrid.lean) |
| [Proposition 5.2 · Contraction at a fixed cutoff](paper/main.tex#L2053) | **Formalised for measurable heights with the stated moments.** We verify the integrability of the localized energy and flux from the height and coarse matrix bounds. The contraction uses $g_m$, and its constants depend only on $C_0$. Using the squared height maximum, we prove monotonicity of the expected energies under stationary tiling, which gives $g_m\le g_{n_0}$. [Uniform contraction](SquareIce/Analysis/Contraction/FixedCutoffUniform.lean) · [Monotonicity](SquareIce/Analysis/Contraction/MeasurableFixedCutoff.lean) · [Cutoff fields](SquareIce/Components/Radius/RadiusCutoffCellData.lean) |
| [Proposition 5.3 · Constant-height comparison](paper/main.tex#L2209) | **Formalised for rectangular grid cells.** The exact change of data for a constant height and the two-sided oscillation estimate are proved. [Lean](SquareIce/Analysis/FiniteCell/CellGridPerturbation.lean) |
| [Proposition 6.1 · Comparison over a short radius interval](paper/main.tex#L2395) | **Formalised from the earlier estimates.** We prove the scalar mean identities for the planar cutoff fields and both comparison inequalities at the manuscript's dyadic radii and triadic sides. The proof uses the crossing and arm bounds, the conditional component-sign law and local mixing. [Comparison](SquareIce/Analysis/Comparison/ShortRadiusComparison.lean) · [Mean matrices](SquareIce/Components/Radius/RealRadiusCutoffMean.lean) |
| [Proposition 6.2 · Comparison over a long radius interval](paper/main.tex#L2535) | **Formalised from the earlier estimates.** Using square symmetry and the primal and flux tests, we prove the operator-norm bound with the same deterministic $V$ for both tests, uniformly for $\nu\ge1$. We assume the circuit, crossing and arm estimates, the conditional component-sign law and local mixing. [Comparison](SquareIce/Analysis/Comparison/LongRadiusComparison.lean#L312) · [Averaging](SquareIce/Analysis/Comparison/LongGauge.lean) · [Insertion](SquareIce/Analysis/Comparison/LongBlockDefect.lean) |
| [Lemma 6.3 · Transverse energy](paper/main.tex#L2579) | **Formalised from the circuit and arm estimates and the conditional sign law.** We prove the logarithmic lower and upper bounds at the intermediate dyadic cutoff. We also identify the projected energy with the Fourier integral for the averaged planar field. [Logarithmic bounds](SquareIce/Analysis/Comparison/LongBandMoment.lean) · [Spectral density](SquareIce/Analysis/HeightSpectrum/RealRadiusCutoffSpectral.lean) |
| [Lemma 6.4 · Scalar comparison](paper/main.tex#L2608) | **Formalised from the earlier estimates.** We prove the scalar estimate for every unit datum. We choose the same mass, intermediate radius and cutoff width for Lemmas 6.4 and 6.5. We derive the crossing estimate from the unpinned source. [Joint estimate](SquareIce/Analysis/PlanarTrialEstimates.lean) · [Scalar comparison](SquareIce/Analysis/Comparison/TrialSymmetryScalar.lean) · [Symmetry](SquareIce/Analysis/Comparison/TrialSymmetry.lean) |
| [Lemma 6.5 · Insertion of cell correctors](paper/main.tex#L2617) | **Formalised from the earlier estimates.** We compare the normalised mean quadratic form with the expected trial energy at the original lower cutoff for every unit datum. The error is uniform in the interval length. [Insertion](SquareIce/Analysis/Comparison/TrialInsertion.lean) · [Lower cutoff](SquareIce/Analysis/Comparison/TrialCutoffComparison.lean) · [Centring](SquareIce/Analysis/Comparison/TrialCentering.lean) |
| [Proposition 6.6 · Finite-cell estimates at large scales](paper/main.tex#L3162) | **Formalised from the earlier estimates.** On each compact interval of sufficiently large rates, we prove all three bounds for the planar cell means with uniform constants and a common threshold for the triadic side. We can prescribe an arbitrary lower bound for the exponent. [Planar cells](SquareIce/Analysis/Normalization/ScaleComparison.lean) · [Induction](SquareIce/Analysis/Normalization/ScaleIteration.lean) · [Initial mean](SquareIce/Analysis/Comparison/LongInitial.lean) · [Leading constants](SquareIce/Analysis/Comparison/LongLeading.lean) · [Iteration](SquareIce/Analysis/Comparison/CellScaleIteration.lean) |
| [Proposition 6.7 · Comparison of the cell and massive responses](paper/main.tex#L3325) | **Formalised from the earlier estimates.** We compare the energy of the stationary solution with the cell energy at the mass in the manuscript. The estimate holds for all unit directions, with the same radii as in Proposition 6.6. [Comparison and normalisation](SquareIce/Analysis/PlanarMassiveComparison.lean) · [Energy estimate](SquareIce/Analysis/MassiveResponse/MassiveDiscrepancy.lean) · [Stationary equation](SquareIce/Analysis/MassiveResponse/MassiveResolvent.lean) |
| [Proposition 6.8 · Comparison with the height variance](paper/main.tex#L3491) | **Formalised from the unpinned source and the conditional sign law.** For every real $r\ge 4$, we compare the planar cutoff energy with twice the height second moment at $\lfloor r\rfloor e_1$. The logarithmic variance estimate enters only in the subsequent growth result. [Proof](SquareIce/Analysis/HeightSpectrum/RealPlanarSourceNormalization.lean) · [Statement and axiom checks](tests/Manuscript.lean) |
| [Proposition 6.9 · Effective coefficient at the original rate](paper/main.tex#L3547) | **Formalised from cited inputs.** For the unrestricted rectangular torus limit, we prove the operator norm bound at rate one and the scalar defect estimate at the same least dyadic cutoff. We [derive the signed circuit estimate](SquareIce/Analysis/Circuits/UnpinnedCircuit.lean) from the conditional arm bound on the unpinned spin law. [Proposition 6.9](SquareIce/Analysis/Normalization/RateLimit.lean) · [Scale identification](SquareIce/Analysis/Normalization/ScaleComparison.lean) · [Common cutoff](SquareIce/Analysis/Normalization/RateComparison.lean) · [Continuation](SquareIce/Analysis/Normalization/OriginalRateBound.lean) |
| [Lemma 6.10 · Dependence on the symmetric coefficient](paper/main.tex#L3564) | **Formalised.** We prove holomorphy on the right half-plane and the bound on each compact subset, uniformly over all rectangles, real streams and real data. [Proof](SquareIce/Analysis/FiniteCell/GridComplexCellBound.lean) · [Uniform bound](SquareIce/Analysis/FiniteCell/ComplexCellUniformBound.lean) · [Axiom checks](tests/Manuscript.lean) |
| [Lemma 6.11 · Maximum estimate](paper/main.tex#L3727) | **Formalised.** We bound the sum of the two separate suprema with universal constant $2^{12}$. We verify the adjacent face bound for the planar cutoff on every translated square. [Proof](SquareIce/Analysis/PlanarCellMaximum.lean) · [Adjacent faces](SquareIce/Analysis/Occupation/CellAdjacent.lean) · [Axiom checks](tests/Manuscript.lean) |
| [Proposition 6.12 · Local energy densities and currents](paper/main.tex#L3813) | **Formalised from the cited inputs of Proposition 6.9.** At the same least dyadic cutoff we prove all six estimates, locality at fixed phase and offset, and both divergence identities on the cell and the lattice. [Rectangular limit](SquareIce/Analysis/PlanarLocalLimit.lean) · [Estimates](SquareIce/Analysis/Occupation/LocalEstimates.lean) · [Moments](SquareIce/Analysis/Occupation/LocalMoments.lean) · [Stationary extensions](SquareIce/Analysis/Occupation/LocalExtension.lean) · [Axiom checks](tests/Manuscript.lean) |
| [Proposition 6.13 · Occupation estimates](paper/main.tex#L3948) | **Formalised from the cited inputs of Proposition 6.9.** We prove the uniform probability bound $C_m\bar{\mathbf s}_n^{-12}$ for both densities and $\lVert p\rVert\le 2$. We prove summability and the simultaneous almost sure bounds for the three directions. [Proof](SquareIce/Analysis/Occupation/OccupationEstimate.lean) · [Six events](SquareIce/Analysis/Occupation/OccupationSimultaneous.lean) · [Common law](SquareIce/Analysis/Martingale/CommonStationary.lean) |
| [Lemma 6.14 · Decomposition of the drift](paper/main.tex#L4105) | **Formalised from the same cited inputs.** We prove the pointwise identity, the second-moment bound $C\bar{\mathbf s}_n^{-100}$ for the current and the maximal eighth-moment estimate for the omitted forcing. [Proof](SquareIce/Analysis/Drift/DriftEstimate.lean) · [Rectangular limit](SquareIce/Analysis/PlanarLocalLimit.lean) · [Axiom checks for both results](tests/Manuscript.lean) |

### Reproducing the checks

With the pinned Lean toolchain installed, we run the following commands from the repository root.

```bash
lake env true
python3 scripts/check_pinned_dependencies.py
lake exe cache get $(python3 scripts/mathlib_imports.py)
lake env python3 scripts/build_square_ice.py --incremental
lake env python3 scripts/check_proofs.py
```

We download the compiled Mathlib modules required by the project and their
dependencies. On subsequent runs the incremental build checks the source
and dependency hashes before reusing a compiled module. For a parallel
build with two workers, we can replace the incremental build command with

```bash
lake env python3 scripts/build_square_ice_parallel.py --jobs 2
```

We run the two manuscript tests in parallel. To run them one at a time on
a machine with limited memory, we can add `--jobs 1` to the proof check.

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

The manuscript tests import [SquareIce.lean](SquareIce.lean), where we collect
the proofs for Sections 2–6 and both main results. Both the incremental
build above and `lake build` include this file and the separate modules
under `SquareIce/` for the cited results.

## External assumptions

We assume the following results for the same square-ice law $\pi$ in Theorem 1.1
and Corollary 1.2.

| Assumption | Reference | Form used in Lean |
| --- | --- | --- |
| [Rectangular torus limit](SquareIce/TorusLimit/RectangularTorus.lean#L476-L479) | Duminil-Copin, Kozlowski, Lammers and Manolescu (DKKLM), §2.1, [Definition 2.1](https://arxiv.org/html/2603.06268v1#S2.counterEnvDefault1), [(3)](https://arxiv.org/html/2603.06268v1#S2.E3), p. 7, and the [paragraph after (6)](https://arxiv.org/html/2603.06268v1#S2.SS1.p6.2), p. 8. | We assume weak convergence to $\pi$ of the unconditioned arrow laws as both side lengths tend independently to infinity, with **no parity restriction**. |
| [Translation invariance of the colouring limit](SquareIce/RaySpinka/Section3ColoringLimit.lean#L30-L34) | Ray–Spinka, [Theorem 3.1](https://arxiv.org/html/2004.00028v1#S3.Thmthm1) and the [argument for lattice automorphisms following the theorem](https://arxiv.org/html/2004.00028v1#S3.p4), p. 5. | We assume that the weak limit of the uniform colourings on diamonds of radius $2(n+2)$ with boundary colour $0$ is invariant under lattice translations. |
| [Uniqueness of the law of maximal entropy](SquareIce/TorusLimit/CommonLimit/MaximalColoringEntropy.lean#L33-L35) | Ray–Spinka, [§1, first paragraph on p. 2](https://arxiv.org/html/2004.00028v1#S1.p5), unnumbered statement on uniqueness. | We assume uniqueness among translation-invariant proper three-colouring laws of maximal entropy, with the entropy criterion stated in [Lean](SquareIce/TorusLimit/CommonLimit/MaximalColoringEntropy.lean#L24-L27). |
| [Decrease of the dyadic scale](SquareIce/RaySpinka/CitedLocalMixing.lean#L29-L31) | Ray–Spinka, [Corollary 4.2](https://arxiv.org/html/2004.00028v1#S4.Thmthm2), p. 9, and §4.2, [proof](https://arxiv.org/html/2004.00028v1#S4.SS2.p11.2) of [(4.7)](https://arxiv.org/html/2004.00028v1#S4.E7), p. 17. | Given the exploration up to iteration $i$, we assume that the probability of a decrease of at least $2u+1$ in the next iteration is at most $B e^{-cu}$ for every integer $u\ge0$. |
| [Success within two iterations](SquareIce/RaySpinka/CitedLocalMixing.lean#L32-L35) | Ray–Spinka, [Corollary 4.3](https://arxiv.org/html/2004.00028v1#S4.Thmthm3), p. 10, and [§4.2, two successive iterations](https://arxiv.org/html/2004.00028v1#S4.SS2.p12), pp. 17–18, especially [(4.8)](https://arxiv.org/html/2004.00028v1#S4.E8) and the [following paragraph](https://arxiv.org/html/2004.00028v1#S4.SS2.p13.2), p. 18. | At each even iteration before success, while the retained domain contains a dyadic box centred at the origin of radius at least $N_0$, we assume a conditional probability of success of at least $b$ within the next two iterations. |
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

**Finite exploration.** In the statements of Theorem 1.1 and Corollary 1.2
we assume the two conditional bounds in the table for one exploration
with uniform constants. We [construct such an exploration](SquareIce/RaySpinka/Section3ColoringLimit.lean#L121)
from the [surrounding-loop estimate](SquareIce/RaySpinka/Estimates/Proposition41.lean#L27)
in Ray–Spinka, [Corollary 4.8](https://arxiv.org/html/2004.00028v1#S4.Thmthm8),
and the [height-two crossing estimate](SquareIce/RaySpinka/Estimates/Proposition41.lean#L36)
in [Lemma 4.9](https://arxiv.org/html/2004.00028v1#S4.Thmthm9).
For Proposition 3.12 we start from these two estimates and
[prove both bounds in Ray–Spinka, Proposition 4.1](SquareIce/RaySpinka/README.md#the-two-annulus-estimates).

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
