# Wave 32: verified response infrastructure and remaining probabilistic gates

This ledger supersedes the checkpoint/pending details in WAVE31. Source:
`attachments/autoformalise-the-lean-code-rnuv/main.tex`.

## Current verified checkpoint

The full pipeline passed with **343 Lean source files**:

- 294 `SquareIce` descendant modules and the umbrella, together with 34
  vendored Carleson modules; this is the 329-module project body; and
- 14 independently compiled `JordanPick` dependency modules.

There are **173 registered audits**. Audited declarations use only
`propext`, `Classical.choice`, and `Quot.sound`. All sources were scanned for
placeholders and unsafe/custom declarations. Retained evidence:

- `BUILD_343.log`;
- `verification/run-343.log`; and
- `verification/run.log`.

This does not prove `thm:main`. Accepted-board counts describe reusable
fragments, not closure of the principal estimate.

## Response and cell results now available

`ActualOmittedStream` gives the actual full-minus-cutoff stream's bounded
three-arrow increment representation, separate two-axis forcing remainder,
and explicit strong dual estimates.

`ActualTiledResidualHdecomp` proves the corresponding environment-marginal
residual decomposition for the actual tiled trial with a finite-range L4
representative. It retains the full-minus-cutoff stream and forcing, not just
an unidentified stream operator.

`AugmentedTrialEnergy` and `JointOffsetDissipative` construct the actual
original arrow jump generator on the environment/offset product space. They
prove its adjoint identities, nearest-neighbour symmetric Laplacian and
Dirichlet form, and supply a genuine joint dissipative/skew pair with a
two-sided unprojected cell-energy comparison. No offset-projection error is
silently discarded; its exact relation to the projected energy is retained.

`JointActualResidualHdecomp` proves the residual equation on that augmented
joint space with the literal residual current, finite-range joint L4 trial
and omitted stream-plus-forcing channel. `JointDualResponseComparison`
proves the exact residual gap
`hMinusEnergy(r) = hEnergy(d) + hMinusEnergy(A d)`, and the robust optimized
response/cell error bound, including zero primal/dual budgets. The missing
next steps are a quantitative joint dual-residual budget, omitted-moment
control, and identification of the joint and original arrow-only responses.
These are **not** consequences of the exact equations just listed.

`ActualComponentPotentialValues` proves the deterministic primitive values
`{0,c,2c}` with `c = ±1`, hence `|χ| ≤ 2`, and the positive-index rooted
`S ≤ 4 N` comparison. The separate `S0` convention/analysis and uniform rooted
count moments are still missing.

`CellSignSymmetry` and `CellGlobalAverage` prove exact variational mixed-block
cancellation and the full anchor-independent averaged normalized matrix
quadratic. They do not prove scalar diagonal cell isotropy: every
within-diagonal anisotropic entry is retained.

## Spatial analysis: what is and is not closed

`B1A2LowModelZeroThirdCell` gives full-cell mass-uniform third-symbol controls.
`B1A2LowModelZeroPhysicalDyadic` supplies exact dyadic shell/core telescopes.
`B1A2LowModelZeroCoreArea` and `CoreDifference` prove the literal central-core
coefficient estimate `2/(2^N)^2` and spatial difference estimate
`4π dist(n,n')/(2^N)^3`, without non-straddling restrictions.

`B1A2LowModelZeroDyadicL1` supplies exact physical annular L1 residual masks
and denominator weights. The direct unweighted third-derivative supremum
shortcut is genuinely obstructed (`ThirdDirectObstruction`), not simply
unfinished. Still unproved are the mass-free shell numerator budgets,
including cutoff chain terms, spatial shell differences, and the numerical
two-sided CZ kernel class/weak endpoint. The central-core bounds alone are not
a proof of those missing shell bounds.

## Probability and planar geometry

`WiredRootedShellMomentInput` constructs duplicate-free actual rooted
component classes and exact source `N_t`/`S_j` moments under the finite wired
law. It does not provide volume-uniform moments or an alternating-arm tail.

`SourceJordanArm` proves that explicitly nested Jordan agreement circuits,
with the negative circuit innermost and the root in its bounded complement,
yield the certified alternating-cut event used for radius trapping. Its
simple-polygon conversion, segment-crossing arguments and bounded-side
winding characterization were compiled with all 14 `rkirov/jordan_pick`
dependencies at commit
`7905cd4c75038b823a8204e5474996905dd50800`. The package license is
Apache-2.0; `Vendor/JORDAN_PICK_NOTICE` records the four compatibility lemmas
required by this older Lean project and the exact upstream toolchain
(Lean 4.35). No upstream theorem is taken as an axiom or imported with a
modified statement. Circuit existence/probability and the complete cyclic
arm law remain separate inputs.

`RaySpinkaFiniteExploration` and `RaySpinkaConcreteFibers` prove finite
extension-fiber laws, reveal/resample disintegration and exterior-history
independence. `RaySpinkaAdaptiveLoop` adds constructive outermost/failure
states, deterministic two-iteration records, an exact central-binomial return
law, and a `1/(2√k)` return-probability lower bound. These do not identify
the essential-loop stochastic walk, produce its count/decrement tails, or
establish the domain-uniform conditional two-step success probability.

`HeightCylinderIdentification` reduces full-plane probability-law
identification to convergence of fixed normalized-height cylinders. It does
not prove the actual DKKLM rectangle/balanced/zero-winding convergence or
identify different limiting laws.

## Exact next verification targets

The next campaign `smwrct044` targets the following concrete gaps:

1. the joint dual-residual `Delta` estimate, preserving the omitted stream
   and datum-forcing channels;
2. identification of the joint and original arrow-only responses;
3. mass-free shell L1 and spatial-difference budgets that actually bound the
   residuals above;
4. scalar diagonal cell isotropy, without reviving the false forward-height
   mixed-cancellation shortcut;
5. actual source-rooted arm/radius probabilities and their uniform moments;
6. adaptive Ray--Spinka stochastic loop identification and success bounds;
7. the distinct small-scale rooted `S0` statement.

Beyond those inputs, model-level small-mass response, `celall`, DKKLM/Gibbs
identification, remaining external probability hypotheses and `thm:main`
remain open. No solved board or passing audit count changes that status.

## Public-code and verification discipline

All accepted submissions were rebuilt independently and audited before
integration. Public Lean background was searched on GitHub, including
`scottnarmstrong/CoarseGraining`, `SuperdiffusionCLT`, `MarkovProcess`,
`openai/math`, Carleson, and `rkirov/jordan_pick`; exact commits, licenses and
compatibility boundaries are logged in `UPSTREAM.md`, member reconnaissance
reports and the vendor notice. Upstream Lean 4.35/4.36 code is never made
available by silently migrating this Lean 4.33.1 project.

Reproduce from repository root:

```bash
python3 scripts/build_square_ice.py
python3 scripts/verify_square_ice_additions.py
```

The scripts topologically compile all local modules and vendor imports,
reject forbidden sources, and run all 173 audits. Passing them establishes
code validity for the listed fragments, not source-paper completion.
