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

We write **Formalised** for a Lean proof under the stated mathematical
hypotheses. When the proof uses a cited input, we link to its entry under
[External assumptions](#external-assumptions). We also identify earlier
manuscript estimates used as hypotheses.

| Manuscript statement | Lean status |
| --- | --- |
| [Theorem 1.1 · Quenched invariance principle](paper/main.tex#L314) | **Formalised** from [Ray–Spinka, §1](#ray-spinka-colouring-uniqueness), [DKKLM, Lemma 19.1](#dkklm-conditional-rectangle-crossing) and [DCKMO, Theorem 1.4](#dckmo-finite-volume-height-circuit). Using the [rectangular torus limit](SquareIce/TorusLimit/RectangularLimit.lean#L254), we prove the [quenched and annealed limits](SquareIce/Analysis/PlanarLocalLimit.lean) as $T\to\infty$ in [the Skorokhod space on the half-line](SquareIce/Analysis/InvariancePrinciple/InfiniteLimit.lean). We [verify the martingale hypotheses](SquareIce/Analysis/InvariancePrinciple/InvariancePrinciple.lean) and apply the [planar martingale functional central limit theorem](SquareIce/Analysis/Martingale/MartingaleFCLT.lean) proved in Lean. [Axiom checks](tests/Main.lean) |
| [Corollary 1.2 · Annealed second moments](paper/main.tex#L329) | **Formalised** from [Ray–Spinka, §1](#ray-spinka-colouring-uniqueness), [DKKLM, Lemma 19.1](#dkklm-conditional-rectangle-crossing) and [DCKMO, Theorem 1.4](#dckmo-finite-volume-height-circuit). We prove the [normalised covariance limit](SquareIce/Analysis/InvariancePrinciple/Covariance.lean) for all times, the trace limit $2$ and the [time and Laplace bounds](SquareIce/Analysis/PlanarLocalLimit.lean) for the law constructed by the [rectangular torus limit](SquareIce/TorusLimit/RectangularLimit.lean#L254). [Axiom checks](tests/Main.lean) |
| [Section 2.1 · Finite-volume Gibbs measure](paper/main.tex#L406) | **Formalised**. We construct the weighted law on a finite domain with admissible boundary arrows and prove that unit weights give the uniform law. [Lean](SquareIce/FiniteVolumeGibbs.lean) |
| [Section 2.1 · Rectangular torus limit](paper/main.tex#L413) | **Formalised** from [Ray–Spinka, §1](#ray-spinka-colouring-uniqueness). We prove weak convergence of the uniform square-ice arrow laws as both side lengths tend independently to infinity, with all parities allowed. [Lean](SquareIce/TorusLimit/RectangularLimit.lean#L254) · [Axiom checks](tests/Main.lean#L10-L12) |
| [Proposition 2.1 · Logarithmic height variance](paper/main.tex#L429) | **Formalised** from [Ray–Spinka, §1](#ray-spinka-colouring-uniqueness) and [DCHLRR, Theorem 1.1](#dchlrr-torus-height-variance). We transfer the zero-winding torus bounds to the manuscript’s unrestricted rectangular limit. [Lean](SquareIce/TorusLimit/CommonLimitConstruction.lean#L313) |
| [Theorem 2.2 · Green–Kubo relation](paper/main.tex#L486) | **Formalised** for a stationary arrow law. We identify the Laplace transform of the full-plane walk’s second moment with the resolvent trace. [Lean](SquareIce/Probability/NonzeroTiltTimeHessian.lean#L1525) |
| [Section 2.3 · Massive corrector](paper/main.tex#L548) | **Formalised** for a stationary arrow law. We prove the quenched equation simultaneously at all lattice vertices almost surely. Arrow-reversal invariance gives zero mean. [Lean](SquareIce/Probability/FullPlaneMassiveCorrector.lean) |
| [Proposition 2.3 · Stream identity](paper/main.tex#L592) | **Formalised**. We prove the identity on the torus and on any finite union of plaquettes with the test function zero on its vertex boundary. [Torus](SquareIce/Stream.lean) · [Finite domain](SquareIce/FinitePlaquetteStream.lean) |
| <a name="component-signs"></a>[Proposition 3.1 · Component signs](paper/main.tex#L825) | **Formalised** from [Ray–Spinka, §1](#ray-spinka-colouring-uniqueness). We prove almost-sure boundedness of all planar complementary components and the conditional joint fair sign law. [Lean](SquareIce/TorusLimit/RectangularLimitOddComponentFiniteness.lean) |
| [Proposition 3.2 · Component potentials](paper/main.tex#L974) | **Formalised**. For every bounded component we prove the unique finitely supported potential with values in $\lbrace 0,1,2\rbrace$, support in the filled planar region, and the exterior sign and edge reconstruction identities. [Lean](SquareIce/TorusLimit/PlanarComponentPotentials.lean) |
| [Lemma 3.3 · Interface structure](paper/main.tex#L1038) | **Formalised** for every bounded component. We prove support in the bounded side, strict nesting of the planar fills, and opposite exterior signs for consecutive active components. [Lean](SquareIce/TorusLimit/O1PhysicalNestingAlternation.lean) |
| <a name="crossing-and-arm-tails"></a>[Proposition 3.4 · Crossing and arm tails](paper/main.tex#L1109) | **Formalised** from [Ray–Spinka, §1](#ray-spinka-colouring-uniqueness), [DKKLM, Lemma 19.1](#dkklm-conditional-rectangle-crossing) and [DCKMO, Theorem 1.4](#dckmo-finite-volume-height-circuit). We derive both unpinned tails for the rectangular torus limit. We transfer them to the height anchored at the origin and bound the number of starting vertices directly for $1\le w<2$. We use these tails in [Section 6](SquareIce/Analysis/Normalization/RateLimit.lean#L47). [Circuit bound](SquareIce/DKKLM/Annulus/TailFromCircuits.lean#L414) · [Unpinned tails](SquareIce/DKKLM/Annulus/TailFromCircuits.lean#L382) · [Anchored tails](SquareIce/Probability/Section3CrossingArmTails.lean) · [Component estimates](SquareIce/Probability/Section3ComponentEstimates.lean) |
| [Lemma 3.5 · Radius tail](paper/main.tex#L1131) | **Formalised** using the [arm bound of Proposition 3.4](#crossing-and-arm-tails). Using the annulus with radii $4$ and $L/8$, we obtain $2(32/L)^\beta$ for the tail of the filled planar radius. [Lean](SquareIce/Components/Annuli/ContinuousArmSourceProbability.lean#L181) |
| [Lemma 3.6 · Interface crossings](paper/main.tex#L1157) | **Formalised**. We bound the real planar-radius count by the ordered crossing count of one of the four rectangles and by the sum over all four. [Lean](SquareIce/Components/RealPlanarSameScaleCount.lean) |
| [Corollary 3.7 · Same-scale count](paper/main.tex#L1221) | **Formalised** using the [crossing bound of Proposition 3.4](#crossing-and-arm-tails). We prove the exponential tail and uniform moments for the count using the radius of the filled planar region. [Lean](SquareIce/Components/RealPlanarSameScaleCount.lean) |
| [Corollary 3.8 · Conditional independence and masking](paper/main.tex#L1259) | **Formalised** from [Ray–Spinka, §1](#ray-spinka-colouring-uniqueness). Using the even-torus limit, we prove joint conditional independence of the whole planar-radius fields and conditional mean zero given the even spins. We also prove the exact masked height increment and its unit bound on the finite components of Proposition 3.1. [Independence and centering](SquareIce/Components/Radius/EvenTorusPlanarRadiusIndependence.lean) · [Masking](SquareIce/Components/Radius/RealPlanarRadiusMasking.lean) |
| [Proposition 3.9 · Band moments](paper/main.tex#L1294) | **Formalised** using the [crossing and arm bounds](#crossing-and-arm-tails) and the [conditional sign law](#component-signs). We prove the $2p$-moment bounds for real bands and cumulative cutoffs of the filled planar region, with constants uniform over all faces. [Lean](SquareIce/Components/Radius/RealPlanarRadiusMoments.lean) |
| [Corollary 3.10 · Cutoff covariance range](paper/main.tex#L1327) | **Formalised** from [Ray–Spinka, §1](#ray-spinka-colouring-uniqueness). Using invariance under bounded-component flips, we prove that the conditional and unconditional mean of the product vanish at separations greater than the planar-radius cutoff. [Lean](SquareIce/Components/Radius/EvenTorusPlanarRadiusIndependence.lean) |
| [Proposition 3.11 · Local reconstruction](paper/main.tex#L1460) | **Formalised** using the [arm bound of Proposition 3.4](#crossing-and-arm-tails) for the conditional failure probability. We recover the real-annulus event and, on that event, the planar component, its fill, its radius and its potential from the phase and the arrows in the observation box. The failure bound holds at either checkerboard phase. [Lean](SquareIce/Components/PhaseLocalReconstruction.lean) |
| <a name="local-mixing"></a>[Proposition 3.12 · Local mixing](paper/main.tex#L1503) | **Formalised** from [Ray–Spinka, §1](#ray-spinka-colouring-uniqueness), [DKKLM, Lemma 19.1](#dkklm-conditional-rectangle-crossing) and [DCKMO, Theorem 1.4](#dckmo-finite-volume-height-circuit). Using the conditional arm bound, we [prove the finite height estimate](SquareIce/RaySpinka/Estimates/FourCircuits.lean#L110) needed for [Ray–Spinka, Proposition 4.1](SquareIce/RaySpinka/Estimates/Proposition41.lean#L85), construct one exploration satisfying both conditional bounds and prove the [translation invariance of the diamond limit](SquareIce/RaySpinka/Section3ColoringLimit.lean#L141). We obtain the conditional covariance estimate for every $q>2$. [Lean](SquareIce/RaySpinka/Section3ColoringLimit.lean#L153) · [Ray–Spinka, §§4.1–4.2](https://arxiv.org/html/2004.00028v1#S4) |
| [Proposition 4.1 · Resolvent representation of the massive response](paper/main.tex#L1692) | **Formalised** for a stationary arrow law with almost surely finite components. We identify the full corrector on the checkerboard-phase law with the lift of the resolvent corrector and obtain the factor of two in the response. [Lean](SquareIce/InfiniteVolume/PhaseFullMassiveResponse.lean) |
| [Proposition 4.2 · Massive response](paper/main.tex#L1716) | **Formalised** on the checkerboard-phase law. We prove the variational formula and inverse-square-root bound for the bounded skew-adjoint operators in the proposition. Using the [masked height increments](SquareIce/Components/Radius/RealPlanarRadiusMasking.lean) and almost-sure finiteness from [Proposition 3.1](#component-signs), we obtain strong convergence of the planar-radius stream operators and convergence of the forcing and response at fixed positive mass. [Response](SquareIce/InfiniteVolume/PhaseMassiveStreamResponse.lean) · [Planar-radius limit](SquareIce/InfiniteVolume/PlanarRadiusMassiveStreamLimit.lean) |
| [Lemma 4.3 · Two stream estimates](paper/main.tex#L1752) | **Formalised** on the checkerboard-phase law. We prove the centered-height and height-increment bounds for fourth-integrable inputs. The operator agrees with the bounded-stream definition on their common domain. [Lean](SquareIce/InfiniteVolume/PhaseStreamEstimates.lean) |
| [Lemma 4.4 · Massive multiplier estimates](paper/main.tex#L1773) | **Formalised** for finite exponents $1<p<\infty$. The gradient bound and translated-gradient bound have constants independent of the mass, and the scalar estimate has the factor $\mu^{-1/2}$. [Gradient](SquareIce/InfiniteVolume/StreamGradientEqMul1MassUniform.lean) · [Scalar](SquareIce/InfiniteVolume/StreamResolventMultiplier.lean) · [Translated gradient](SquareIce/Analysis/Multipliers/StreamGradientEqMul3FiniteP.lean) |
| [Proposition 5.1 · Finite-cell duality](paper/main.tex#L1893) | **Formalised** for rectangular grid cells. The dual minimum, matrix order and residual-energy identity are proved. [Lean](SquareIce/Analysis/FiniteCell/CellDualityGrid.lean) |
| [Proposition 5.2 · Contraction at a fixed cutoff](paper/main.tex#L2053) | **Formalised** for measurable heights with the stated moments. We verify the integrability of the localized energy and flux from the height and coarse matrix bounds. The contraction uses $g_m$, and its constants depend only on $C_0$. Using the squared height maximum, we prove monotonicity of the expected energies under stationary tiling, which gives $g_m\le g_{n_0}$. [Uniform contraction](SquareIce/Analysis/Contraction/FixedCutoffUniform.lean) · [Monotonicity](SquareIce/Analysis/Contraction/MeasurableFixedCutoff.lean) · [Cutoff fields](SquareIce/Components/Radius/RadiusCutoffCellData.lean) |
| [Proposition 5.3 · Constant-height comparison](paper/main.tex#L2209) | **Formalised** for rectangular grid cells. The exact change of data for a constant height and the two-sided oscillation estimate are proved. [Lean](SquareIce/Analysis/FiniteCell/CellGridPerturbation.lean) |
| [Proposition 6.1 · Comparison over a short radius interval](paper/main.tex#L2395) | **Formalised** using the [crossing and arm bounds](#crossing-and-arm-tails), the [conditional sign law](#component-signs) and [local mixing](#local-mixing). We prove the scalar mean identities for the planar cutoff fields and both comparison inequalities at the manuscript's dyadic radii and triadic sides. [Comparison](SquareIce/Analysis/Comparison/ShortRadiusComparison.lean) · [Mean matrices](SquareIce/Components/Radius/RealRadiusCutoffMean.lean) |
| [Proposition 6.2 · Comparison over a long radius interval](paper/main.tex#L2535) | **Formalised** using the [crossing, arm and signed circuit bounds](#crossing-and-arm-estimates), the [conditional sign law](#component-signs) and [local mixing](#local-mixing). Using square symmetry and the primal and flux tests, we prove the operator-norm bound with the same deterministic $V$ for both tests, uniformly for $\nu\ge1$. [Comparison](SquareIce/Analysis/Comparison/LongRadiusComparison.lean#L312) · [Averaging](SquareIce/Analysis/Comparison/LongGauge.lean) · [Insertion](SquareIce/Analysis/Comparison/LongBlockDefect.lean) |
| [Lemma 6.3 · Transverse energy](paper/main.tex#L2579) | **Formalised** using the [crossing, arm and signed circuit bounds](#crossing-and-arm-estimates) and the [conditional sign law](#component-signs). We prove the logarithmic lower and upper bounds at the intermediate dyadic cutoff. We also identify the projected energy with the Fourier integral for the averaged planar field. [Logarithmic bounds](SquareIce/Analysis/Comparison/LongBandMoment.lean) · [Spectral density](SquareIce/Analysis/HeightSpectrum/RealRadiusCutoffSpectral.lean) |
| [Lemma 6.4 · Scalar comparison](paper/main.tex#L2608) | **Formalised** using the [crossing, arm and signed circuit bounds](#crossing-and-arm-estimates) and the [conditional sign law](#component-signs). We prove the scalar estimate for every unit datum. We choose the same mass, intermediate radius and cutoff width for Lemmas 6.4 and 6.5. [Joint estimate](SquareIce/Analysis/PlanarTrialEstimates.lean) · [Scalar comparison](SquareIce/Analysis/Comparison/TrialSymmetryScalar.lean) · [Symmetry](SquareIce/Analysis/Comparison/TrialSymmetry.lean) |
| [Lemma 6.5 · Insertion of cell correctors](paper/main.tex#L2617) | **Formalised** using the [crossing, arm and signed circuit bounds](#crossing-and-arm-estimates) and the [conditional sign law](#component-signs). We compare the normalised mean quadratic form with the expected trial energy at the original lower cutoff for every unit datum. The error is uniform in the interval length. [Insertion](SquareIce/Analysis/Comparison/TrialInsertion.lean) · [Lower cutoff](SquareIce/Analysis/Comparison/TrialCutoffComparison.lean) · [Centring](SquareIce/Analysis/Comparison/TrialCentering.lean) |
| <a name="large-scale-cell-estimates"></a>[Proposition 6.6 · Finite-cell estimates at large scales](paper/main.tex#L3162) | **Formalised** using the [crossing, arm and signed circuit bounds](#crossing-and-arm-estimates), the [conditional sign law](#component-signs) and [local mixing](#local-mixing). On each compact interval of sufficiently large rates, we prove all three bounds for the planar cell means with uniform constants and a common threshold for the triadic side. We can prescribe an arbitrary lower bound for the exponent. [Planar cells](SquareIce/Analysis/Normalization/ScaleComparison.lean) · [Induction](SquareIce/Analysis/Normalization/ScaleIteration.lean) · [Initial mean](SquareIce/Analysis/Comparison/LongInitial.lean) · [Leading constants](SquareIce/Analysis/Comparison/LongLeading.lean) · [Iteration](SquareIce/Analysis/Comparison/CellScaleIteration.lean) |
| [Proposition 6.7 · Comparison of the cell and massive responses](paper/main.tex#L3325) | **Formalised** using the [large-scale cell estimates](#large-scale-cell-estimates), the [crossing and arm bounds](#crossing-and-arm-tails) and the [conditional sign law](#component-signs). We compare the energy of the stationary solution with the cell energy at the mass in the manuscript. The estimate holds for all unit directions, with the same radii as in Proposition 6.6. [Comparison and normalisation](SquareIce/Analysis/PlanarMassiveComparison.lean) · [Energy estimate](SquareIce/Analysis/MassiveResponse/MassiveDiscrepancy.lean) · [Stationary equation](SquareIce/Analysis/MassiveResponse/MassiveResolvent.lean) |
| [Proposition 6.8 · Comparison with the height variance](paper/main.tex#L3491) | **Formalised** using the [crossing and arm bounds](#crossing-and-arm-tails) and the [conditional sign law](#component-signs). For every real $r\ge 4$, we compare the planar cutoff energy with twice the height second moment at $\lfloor r\rfloor e_1$. [Proof](SquareIce/Analysis/HeightSpectrum/RealPlanarSourceNormalization.lean) · [Statement and axiom checks](tests/Manuscript.lean) |
| [Proposition 6.9 · Effective coefficient at the original rate](paper/main.tex#L3547) | **Formalised** from [Ray–Spinka, §1](#ray-spinka-colouring-uniqueness), [DKKLM, Lemma 19.1](#dkklm-conditional-rectangle-crossing) and [DCKMO, Theorem 1.4](#dckmo-finite-volume-height-circuit). For the unrestricted rectangular torus limit, we prove the operator norm bound at rate one and the scalar defect estimate at the same least dyadic cutoff. We [derive the signed circuit estimate](SquareIce/DKKLM/Annulus/CircuitTail.lean#L33) from the conditional arm bound on the unpinned spin law. [Proposition 6.9](SquareIce/Analysis/Normalization/RateLimit.lean) · [Scale identification](SquareIce/Analysis/Normalization/ScaleComparison.lean) · [Common cutoff](SquareIce/Analysis/Normalization/RateComparison.lean) · [Continuation](SquareIce/Analysis/Normalization/OriginalRateBound.lean) |
| [Lemma 6.10 · Dependence on the symmetric coefficient](paper/main.tex#L3564) | **Formalised**. We prove holomorphy on the right half-plane and the bound on each compact subset, uniformly over all rectangles, real streams and real data. [Proof](SquareIce/Analysis/FiniteCell/GridComplexCellBound.lean) · [Uniform bound](SquareIce/Analysis/FiniteCell/ComplexCellUniformBound.lean) · [Axiom checks](tests/Manuscript.lean) |
| [Lemma 6.11 · Maximum estimate](paper/main.tex#L3727) | **Formalised** under the bound on differences at adjacent faces. We bound the sum of the two separate suprema with universal constant $2^{12}$. Using the [arm bound of Proposition 3.4](#crossing-and-arm-tails), we verify the adjacent-face bound for the planar cutoff on every translated square. [Proof](SquareIce/Analysis/PlanarCellMaximum.lean) · [Adjacent faces](SquareIce/Analysis/Occupation/CellAdjacent.lean) · [Axiom checks](tests/Manuscript.lean) |
| [Proposition 6.12 · Local energy densities and currents](paper/main.tex#L3813) | **Formalised** from [Ray–Spinka, §1](#ray-spinka-colouring-uniqueness), [DKKLM, Lemma 19.1](#dkklm-conditional-rectangle-crossing) and [DCKMO, Theorem 1.4](#dckmo-finite-volume-height-circuit). At the same least dyadic cutoff we prove all six estimates, locality at fixed phase and offset, and both divergence identities on the cell and the lattice. [Rectangular limit](SquareIce/Analysis/PlanarLocalLimit.lean#L41) · [Estimates](SquareIce/Analysis/Occupation/LocalEstimates.lean) · [Moments](SquareIce/Analysis/Occupation/LocalMoments.lean) · [Stationary extensions](SquareIce/Analysis/Occupation/LocalExtension.lean) · [Axiom checks](tests/Manuscript.lean) |
| [Proposition 6.13 · Occupation estimates](paper/main.tex#L3948) | **Formalised** from [Ray–Spinka, §1](#ray-spinka-colouring-uniqueness), [DKKLM, Lemma 19.1](#dkklm-conditional-rectangle-crossing) and [DCKMO, Theorem 1.4](#dckmo-finite-volume-height-circuit). We prove the uniform probability bound $C_m\bar{\mathbf s}_n^{-12}$ for both densities and $\lVert p\rVert\le 2$. We prove summability and the simultaneous almost sure bounds for the three directions. [Proof](SquareIce/Analysis/Occupation/OccupationEstimate.lean) · [Rectangular limit](SquareIce/Analysis/PlanarLocalLimit.lean#L65) · [Six events](SquareIce/Analysis/Occupation/OccupationSimultaneous.lean) · [Common law](SquareIce/Analysis/Martingale/CommonStationary.lean) |
| [Lemma 6.14 · Decomposition of the drift](paper/main.tex#L4105) | **Formalised** from [Ray–Spinka, §1](#ray-spinka-colouring-uniqueness), [DKKLM, Lemma 19.1](#dkklm-conditional-rectangle-crossing) and [DCKMO, Theorem 1.4](#dckmo-finite-volume-height-circuit). We prove the pointwise identity, the second-moment bound $C\bar{\mathbf s}_n^{-100}$ for the current and the maximal eighth-moment estimate for the omitted forcing. [Proof](SquareIce/Analysis/Drift/DriftEstimate.lean) · [Rectangular limit](SquareIce/Analysis/PlanarLocalLimit.lean#L65) · [Axiom checks for both results](tests/Manuscript.lean) |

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
normalisation. We also check the comparison with the zero-boundary law, the
surrounding loop estimate, Proposition 4.1 of Ray and Spinka, the finite
exploration, convergence of the diamond laws, translation invariance of their
limit and the entropy bound,
the construction of standard planar Brownian motion and the planar martingale
functional central limit theorem.
In [Manuscript.lean](tests/Manuscript.lean) we check the proofs of the numbered
results in Sections 2–6. We allow only `propext`, `Classical.choice` and
`Quot.sound` as axioms. The [cited inputs](#external-assumptions)
remain explicit hypotheses.

The [CI workflow](.github/workflows/checks.yml) also checks the tracked
manuscript hashes and compiles the LaTeX source.

In [SquareIce.lean](SquareIce.lean) we collect
the proofs for Sections 2–6 and both main results. Both the incremental
build above and `lake build` include this file and the separate modules
under `SquareIce/` for the cited results.

## External assumptions

For Theorem 1.1 and Corollary 1.2 we use the first three inputs in the
table. Using colouring uniqueness, we construct $\pi$ as the unrestricted
rectangular torus limit. Using all three inputs, we supply the estimates of
Section 6 for that same law. In Proposition 2.1 we use colouring uniqueness
and the torus height-variance bound of DCHLRR.
[Rectangular limit](SquareIce/TorusLimit/RectangularLimit.lean#L254) ·
[Section 6 inputs](SquareIce/Analysis/Normalization/RateLimit.lean#L47) ·
[Main.lean](tests/Main.lean)

| Assumption | Reference | Form used in Lean |
| --- | --- | --- |
| <a name="ray-spinka-colouring-uniqueness"></a>[Uniqueness of the law of maximal entropy](SquareIce/TorusLimit/CommonLimit/MaximalColoringEntropy.lean#L33-L35) | Ray–Spinka, [§1, first paragraph on p. 2](https://arxiv.org/html/2004.00028v1#S1.p5), unnumbered statement on uniqueness. | We assume uniqueness among translation-invariant proper three-colouring laws of maximal entropy, with the entropy criterion stated in [Lean](SquareIce/TorusLimit/CommonLimit/MaximalColoringEntropy.lean#L24-L27). |
| <a name="dkklm-conditional-rectangle-crossing"></a>[Conditional rectangle crossing bound](SquareIce/DKKLM/Annulus/TailFromCircuits.lean#L371) | DKKLM, [Definition 16.3](https://arxiv.org/html/2603.06268v1#S16.counterEnvDefault3), [Lemma 19.1](https://arxiv.org/html/2603.06268v1#S19.counterEnvDefault1), [(325)](https://arxiv.org/html/2603.06268v1#S19.E325), p. 76. | For rectangles of full integer width $w\ge2$ and length $48w$, we assume a uniform bound $(1-p^{48})^m$, with $0<p<1$, for at least $2m$ ordered alternating crossings starting with a positive crossing. We condition on events of positive probability determined by the even spins at distance at least $w/5$ from the rectangle. |
| <a name="dckmo-finite-volume-height-circuit"></a>[Finite-volume height-circuit bound](SquareIce/DCKMO/Circuit/GeneratedDomainApplication.lean#L90) | DCKMO, [Theorem 1.4](https://doi.org/10.4171/jems/1436). | For fixed positive integers $k$ and $\ell$, we assume a uniform positive lower bound for a surrounding circuit with height at least $k$ in a square annulus of radii $n$ and $2n$, for all sufficiently large $n$. We use the unit-weight law on generated domains with boundary heights between $0$ and $\ell$. [Progress on the strip proof](SquareIce/DCKMO/README.md#from-the-cylinder-to-the-middle-strip) |
| <a name="dchlrr-torus-height-variance"></a>[Torus height-variance bound](SquareIce/TorusLimit/DCHLRRLogConversion.lean#L42) | DCHLRR, [Theorem 1.1](https://arxiv.org/html/1911.00092v2#S1.Thmthm1). | On the uniform zero-winding square tori, we assume the two-sided logarithmic bound on the second moment of a height difference at torus graph distance at least two. We prove the cases of distance zero and one directly. |

**Uniqueness for colourings.** Ray and Spinka specify that the passage from heights
and gradients to uniqueness for colourings requires additional arguments.
For the underlying results, see Sheffield, *Random Surfaces*,
[Theorem 8.6.2, p. 117](https://arxiv.org/html/math/0304049v3#Ch8.S6.Thmthm2) and
[Theorem 9.1.1, p. 132](https://arxiv.org/html/math/0304049v3#Ch9.S1.Thmthm1),
and Chandgotia, Peled, Sheffield and Tassy,
[Theorem 1.2, p. 4](https://arxiv.org/html/1810.10124v4#S1.Thmthm2).

**Finite exploration.** Using the [conditional arm bound](SquareIce/DKKLM/Annulus/TailFromCircuits.lean#L382),
we [prove the surrounding loop estimate](SquareIce/RaySpinka/Estimates/FourCircuits.lean#L110)
used in the proof of [Ray–Spinka, Lemma 4.7](https://arxiv.org/html/2004.00028v1#S4.Thmthm7).
The [lower bound](SquareIce/RaySpinka/README.md#one-surrounding-loop)
is $(1-2^{-\beta})^4$ at every dyadic radius $R\ge200$.
We then prove the
[dyadic case of Corollary 4.8](SquareIce/RaySpinka/Estimates/SurroundingLoop.lean#L93)
and the [single-path bound needed from Lemma 4.9](SquareIce/RaySpinka/Estimates/HeightTwoPath.lean#L101).
Using both bounds in [Proposition 4.1](SquareIce/RaySpinka/README.md#the-two-annulus-estimates),
we [construct one exploration](SquareIce/RaySpinka/Section3ColoringLimit.lean#L123)
and prove the [bound on the decrease of the dyadic scale](SquareIce/RaySpinka/Estimates/RestartLoss.lean#L126)
and the [lower bound for success within two iterations](SquareIce/RaySpinka/Estimates/RestartSuccess.lean#L212).
We apply [Proposition 3.12](SquareIce/Analysis/Normalization/RateLimit.lean#L69)
with this construction in both main results.
See Ray–Spinka, [(4.7)](https://arxiv.org/html/2004.00028v1#S4.E7)
and the [argument following (4.8)](https://arxiv.org/html/2004.00028v1#S4.SS2.p13.2).

### Crossing and arm estimates

We take the square-ice weights $\mathsf a=\mathsf b=\mathsf c=1$.
For both estimates we use the unpinned spin law.
We add an independent uniform element of $\lbrace 0,2\rbrace$ to the height anchored at the origin.
For the full-plane spin law and its arrow marginal, see DKKLM,
[Theorem 17.1](https://arxiv.org/html/2603.06268v1#S17.counterEnvDefault1), [(306)](https://arxiv.org/html/2603.06268v1#S17.E306), p. 71,
and [Lemma 18.7(iii)](https://arxiv.org/html/2603.06268v1#S18.counterEnvDefault7), [(321)](https://arxiv.org/html/2603.06268v1#S18.E321), pp. 74–75.

In Proposition 3.4 we use the full width $w$ of a rectangle.
In [DKKLM, (278), p. 65](https://arxiv.org/html/2603.06268v1#S16.E278)
the width parameter is $w/2$. Using the conditional estimate at aspect
ratio $48$, we obtain the real-rectangle estimate for $2\le w\le\ell\le48w$.
In both estimates we take $m$ to be a nonnegative integer.
For $1\le w<2$, we have at most $48$ starting vertices in an alternating
family of even length. For the constant $p$ in the real-rectangle bound, taking $q=\max\lbrace 1-p^{48},47/48\rbrace$, we have
$2q^m\ge1$ for $m\le24$. For $m>24$ the event is empty.

Following [DKKLM, (334)](https://arxiv.org/html/2603.06268v1#S19.E334), we define $K_{R,r,x}$
as the maximum of the alternating arm count between radii $r+1$ and $R-1$
and the indicator that the prescribed pair of circuits is absent between radii $r$ and $R$.
Using the cited rectangle crossing and height-circuit bounds, we
[derive the square-ice case of the conditional quadratic arm estimate](SquareIce/DKKLM/Annulus/TailFromCircuits.lean#L382)
of DKKLM, [Theorem 19.7, (342)](https://arxiv.org/html/2603.06268v1#S19.E342),
for the rectangular torus limit. We take the exterior event to be the entire
space for the unconditional arm estimate. For the signed circuit estimate
we take $R=2r$ and $m=1$. On the event $K_{2r,r,x}=0$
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
