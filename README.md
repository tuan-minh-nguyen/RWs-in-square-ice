# Superdiffusive invariance principle for random walks in square ice

Lean formalisation of Theorem 1.1 and Corollary 1.2 of the manuscript
*Superdiffusive invariance principle for random walks in square ice* by
[Tuan-Minh Nguyen](https://sites.google.com/site/minhbsu/), in progress.

Manuscript: [PDF](paper/main.pdf) · [LaTeX source](paper/main.tex).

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

Lean 4.33.1; dependencies are pinned in
[lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json).

### Verification status

| Manuscript statement | Lean status |
| --- | --- |
| [Theorem 1.1 · Quenched invariance principle](paper/main.tex#L314) | **Open.** The bounded-horizon convergence and corrector-removal steps have Lean reductions. The required estimates on the manuscript’s walk remain open. [Lean](SquareIce/Probability/QuenchedJ1Statement.lean) |
| [Corollary 1.2 · Annealed second moments](paper/main.tex#L329) | **Open.** The consequences of normalized covariance convergence are formalised. The covariance convergence for the manuscript’s walk remains open. [Lean](SquareIce/Probability/QipMainMomentAssembly.lean) |
| [Section 2.1 · Finite-volume Gibbs measure](paper/main.tex#L406) | **Formalised.** We construct the weighted law on a finite domain with admissible boundary arrows and prove that unit weights give the uniform law. [Lean](SquareIce/FiniteVolumeGibbs.lean) |
| [Proposition 2.1 · Logarithmic height variance](paper/main.tex#L429) | **Formalised from cited inputs.** We transfer the zero-winding torus bounds to the manuscript’s unrestricted rectangular limit using uniqueness of the proper-colouring law of maximal entropy. [Lean](SquareIce/TorusLimit/CommonLimitConstruction.lean#L317) |
| [Theorem 2.2 · Green–Kubo relation](paper/main.tex#L486) | **Formalised for a stationary arrow law.** We identify the Laplace transform of the full-plane walk’s second moment with the resolvent trace. [Lean](SquareIce/Probability/NonzeroTiltTimeHessian.lean#L1526) |
| [Section 2.3 · Massive corrector](paper/main.tex#L548) | **Formalised for a stationary arrow law.** We prove the quenched equation simultaneously at all lattice vertices almost surely. Arrow-reversal invariance gives zero mean. [Lean](SquareIce/Probability/FullPlaneMassiveCorrector.lean) |
| [Proposition 2.3 · Stream identity](paper/main.tex#L592) | **Formalised.** We prove the identity on the torus and on any finite union of plaquettes with the test function zero on its vertex boundary. [Torus](SquareIce/Stream.lean) · [Finite domain](SquareIce/FinitePlaquetteStream.lean) |
| [Proposition 3.1 · Component signs](paper/main.tex#L825) | **Formalised from cited inputs.** We prove almost-sure boundedness of all planar complementary components and the conditional joint fair sign law. The proof uses the unrestricted rectangular limit defining $\pi$ and uniqueness of the stationary proper three-colouring law of maximal entropy. [Lean](SquareIce/TorusLimit/RectangularLimitOddComponentFiniteness.lean) · [Colour-law uniqueness](https://arxiv.org/abs/2004.00028) |
| [Proposition 3.2 · Component potentials](paper/main.tex#L974) | **Formalised.** For every bounded component we prove the unique finitely supported potential with values in `{0, 1, 2}`, support in the filled planar region, and the exterior sign and edge reconstruction identities. [Lean](SquareIce/TorusLimit/PlanarComponentPotentials.lean) |
| [Lemma 3.3 · Interface structure](paper/main.tex#L1038) | **Formalised for every bounded component.** We prove support in the bounded side, strict nesting of the planar fills, and opposite exterior signs for consecutive active components. [Lean](SquareIce/TorusLimit/O1PhysicalNestingAlternation.lean) |
| [Proposition 3.4 · Crossing and arm tails](paper/main.tex#L1109) | **Open.** We prove the crossing tail for each fixed width cutoff and the conditional geometric bound on doubled annuli for each fixed radius cutoff. We verify the finite-volume circuit comparisons and the conditional product bound for partial circuits. For large arm counts we verify the reduction to four rectangles with an exterior buffer and the grid inclusion (343). For small arm counts we use two separated circuits of opposite sign. We verify both estimates in the proposition on the arrow law from the large-width form of DKKLM Lemma 19.1 and the large-radius form of Corollary 16.6. These two estimates remain open in Lean. In the cited circuit proof, we verify the fixed-width cylinder free-energy limit and the strip reversal producing a balanced cylinder with two vertical crossings at the prescribed height difference. The preimage bound, the free-energy limit as the width grows and its quadratic bound, and the passage to planar circuits remain open. [Bounded widths](SquareIce/TorusLimit/DKKLMPlaneBoundedWidthCrossing.lean) · [Bounded radii](SquareIce/TorusLimit/DKKLMPlaneBoundedRadiusArms.lean) · [Proof on the arrow law](SquareIce/Probability/DKKLMAnnulusTailFromCircuits.lean) · [Cylinder free energy](SquareIce/SixVertexCylinderSector.lean) · [Cylinder strip reversal](SquareIce/SixVertexCylinderPathHeight.lean) · [DKKLM, §§16 and 19](https://arxiv.org/abs/2603.06268) · [DCKMO, Theorem 1.4](https://doi.org/10.4171/JEMS/1436) |
| [Lemma 3.5 · Radius tail](paper/main.tex#L1131) | **Proof from Proposition 3.4 formalised.** Using the annulus with radii $4$ and $L/8$, we obtain $2(32/L)^\beta$ for the tail of the filled planar radius. [Lean](SquareIce/Components/O1UnpinnedContinuousNesting.lean) |
| [Lemma 3.6 · Interface crossings](paper/main.tex#L1157) | **Formalised.** We bound the real planar-radius count by the ordered crossing count of one of the four rectangles and by the sum over all four. [Lean](SquareIce/Components/RealPlanarSameScaleCount.lean) |
| [Corollary 3.7 · Same-scale count](paper/main.tex#L1221) | **Formalised from the same-scale crossing bound.** We prove the exponential tail and uniform moments for the count using the radius of the filled planar region. [Lean](SquareIce/Components/RealPlanarSameScaleCount.lean) |
| [Corollary 3.8 · Conditional independence and masking](paper/main.tex#L1259) | **Formalised for the square-ice limit.** Using the even-torus limit, we prove joint conditional independence of the whole planar-radius fields and conditional mean zero given the even spins. We also prove the exact masked height increment and its unit bound on the finite components of Proposition 3.1. [Independence and centering](SquareIce/Components/EvenTorusPlanarRadiusIndependence.lean) · [Masking](SquareIce/Components/RealPlanarRadiusMasking.lean) |
| [Proposition 3.9 · Band moments](paper/main.tex#L1294) | **Formalised from cited inputs.** We prove the $2p$-moment bounds for real bands and cumulative cutoffs of the filled planar region, with constants uniform over all faces. [Lean](SquareIce/Components/RealPlanarRadiusMoments.lean) |
| [Corollary 3.10 · Cutoff covariance range](paper/main.tex#L1327) | **Formalised for the square-ice limit.** Using invariance under bounded-component flips, we prove that the conditional and unconditional mean of the product vanish at separations greater than the planar-radius cutoff. [Lean](SquareIce/Components/EvenTorusPlanarRadiusIndependence.lean) |
| [Proposition 3.11 · Local reconstruction](paper/main.tex#L1460) | **Formalised from cited inputs.** We recover the real-annulus event and, on that event, the planar component, its fill, its radius and its potential from the phase and the arrows in the observation box. We obtain the conditional failure bound at either phase from the cited continuous arm estimate. [Lean](SquareIce/Components/PhaseLocalReconstruction.lean) |
| [Proposition 3.12 · Local mixing](paper/main.tex#L1503) | **Open.** We verify the two-annulus implication for scale loss in the stopped searches at height zero modulo six. An exact-zero selected boundary gives common-interior sampling with the correct marginals. Using stopped loop-count bounds, we give a lower bound for the probability that the first eligible essential loop has height zero and protects the observation box. Given qualitative finite local mixing, we identify the large-diamond limit with the shifted square-ice law. The uniform count estimates and the transfer to the actual retained selector at each restart remain open in Lean. [Stopped searches](SquareIce/Probability/RaySpinkaRetainedHistoryAnnulus.lean) · [Return estimates](SquareIce/Probability/RaySpinkaCor42Unconditioned.lean) · [Colouring limit](SquareIce/Probability/RaySpinkaLargeDiamondTargetIdentification.lean) · [Ray–Spinka, §4.2](https://arxiv.org/abs/2004.00028) |
| [Proposition 4.1 · Resolvent representation of the massive response](paper/main.tex#L1692) | **Formalised for a supplied stationary arrow law.** The full-stream equation and the factor of two in the resolvent response are checked. [Lean](SquareIce/InfiniteVolume/PhaseStreamDictionary.lean) |
| [Proposition 4.2 · Massive response](paper/main.tex#L1716) | **Partial.** The operator variational formula and response bounds are formalised. The complete identification for the manuscript’s cutoff fields remains open. [Lean](SquareIce/InfiniteVolume/ActualMassiveResponse.lean) |
| [Proposition 5.1 · Finite-cell duality](paper/main.tex#L1893) | **Formalised for rectangular grid cells.** The dual minimum, matrix order and residual-energy identity are proved. [Lean](SquareIce/Analysis/CellDualityGrid.lean) |
| [Proposition 5.2 · Contraction at a fixed cutoff](paper/main.tex#L2053) | **Partial.** Nested contraction inequalities are proved with normalized coarse-error and scale hypotheses. The full iteration with the manuscript’s inputs remains open. [Lean](SquareIce/Analysis/O3NestedNormalizedContraction.lean) |
| [Proposition 5.3 · Constant-height comparison](paper/main.tex#L2209) | **Formalised for rectangular grid cells.** The exact change of data for a constant height and the two-sided oscillation estimate are proved. [Lean](SquareIce/Analysis/CellGridPerturbation.lean) |
| [Proposition 6.1 · Comparison over a short radius interval](paper/main.tex#L2412) | **Partial.** The protected-event probability and planar interval comparison are checked. The uniform coarse-matrix error needed for the short-interval recursion remains open. [Lean](SquareIce/Analysis/O3NativeProtectedProbabilityAE.lean) |
| [Proposition 6.2 · Comparison over a long radius interval](paper/main.tex#L2558) | **Partial.** The transverse-energy and corrector estimates have checked components. The full scalar comparison and response estimate remain open. [Lean](SquareIce/Analysis/O2CelwideVariance.lean) |
| [Proposition 6.6 · Finite-cell estimates at large scales](paper/main.tex#L3185) | **Partial.** Individual scale estimates and contraction steps are checked. The selection and control of all scales in the proposition remain open. [Lean](SquareIce/Analysis/O3ChangingCellRecursion.lean) |
| [Proposition 6.7 · Comparison of the cell and massive responses](paper/main.tex#L3348) | **Conditional finite-range comparison.** A response estimate follows from the stated cell and moment bounds. Their verification for the manuscript’s fields remains open. [Lean](SquareIce/InfiniteVolume/NativeCelmass2ResponseAssembly.lean) |
| [Proposition 6.8 · Comparison with the height variance](paper/main.tex#L3514) | **Conditional.** The exact real-radius planar cutoff comparison is proved from the unpinned source and coherent signs. Adding the height-variance input gives the stated spatial scale. [Lean](SquareIce/Analysis/RealPlanarSourceNormalization.lean) |
| [Proposition 6.9 · Effective coefficient at the original rate](paper/main.tex#L3570) | **Partial.** Resolvent mass comparisons are proved. The matrix estimate at the original rate, with the manuscript’s control of the error, remains open. [Lean](SquareIce/InfiniteVolume/ActualMassiveResponse.lean) |
| [Proposition 6.12 · Local energy densities and currents](paper/main.tex#L3836) | **Partial.** Local divergence and current identities are checked. The complete moment bounds for the changing cells remain open. [Lean](SquareIce/Analysis/CellLocalCurrent.lean) |
| [Proposition 6.13 · Occupation estimates](paper/main.tex#L3971) | **Partial.** Occupation integrals and bracket identities are checked. The summable probability estimates for the chosen sequence of scales remain open. [Lean](SquareIce/Probability/TiledQuenchedOccupationClock.lean) |

The Lean target `qip` in
[QuenchedJ1Statement.lean](SquareIce/Probability/QuenchedJ1Statement.lean)
includes both the invariance principle and covariance convergence.
[MainMomentStatement.lean](SquareIce/MainMomentStatement.lean) contains
the additional Laplace and time-domain moment estimates.

[Remaining obligations](results/formalization/REMAINING_OBLIGATIONS.md) ·
[Proof blueprint](results/formalization/PROOF_BLUEPRINT.md) ·
[CI runs](https://github.com/tuan-minh-nguyen/RWs-in-square-ice/actions).

### Reproducing the checks

From the repository root, with the pinned Lean toolchain installed:

```bash
lake env true
python3 scripts/check_pinned_dependencies.py
lake exe cache get
lake env python3 scripts/build_square_ice.py --incremental
lake env python3 scripts/verify_square_ice_additions.py --jobs 2
```

Use `--jobs 1` for serial audits if memory is limited. The
[CI workflow](.github/workflows/checks.yml) also checks the tracked
manuscript hashes and compiles the LaTeX source.

## License

This formalisation is licensed under the [Apache License 2.0](LICENSE).
Third-party components retain their respective licenses; see
[third-party notices](SquareIce/THIRD_PARTY_NOTICES.md),
[Carleson](Carleson/LICENSE) and
[PicksTheorem](PicksTheorem/JORDAN_PICK_NOTICE).
