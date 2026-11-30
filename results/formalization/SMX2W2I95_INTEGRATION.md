# DKKLM geometric ingredients and bounded probabilistic mechanisms

## Scope and the open theorem

This batch integrates eight bounded submissions from `smx2w2i95`. It proves
useful plane geometry, finite-model facts, exterior conditioning and a
factor-two exact-boundary comparison. It does **not** prove DKKLM (331), the
source's high-height/RSW estimate, the full 44-level intermediate circuit
family, a general highest crossing, a scale-uniform protective `delta > 0`, or
the adaptive ordered-pair decrement. `qip`, `MainMomentStatement` and
`thm:main` remain open.

The completed gate is not a claim of coverage for the paper. The research goal
in `research/dkklm-circuit331-protective` remains open.

## What is actually proved

### Radial arm and intermediate levels

`SquareIce/TorusLimit/RadialCellCrossing.lean` proves the deterministic
four-cell radial-arm decomposition used in DKKLM Lemma 19.5. An arbitrary
continuous arm in a prescribed set has a subsegment in one of four rotated
cells with exact longitudinal contacts `5r/4` and `6r/4`, transverse magnitude
at most `7r/4`, and its entire range still in that set. Backtracking and
self-intersections are allowed. Its 50 declarations were audited. An
independent exact-rational polyline checker replayed 115,712 arms, including
72,944 backtracking arms and 77,072 with repeated vertices, with no failures.

`SquareIce/TorusLimit/DKKLMIntermediateLevelGeometry.lean` gives exact even
levels of normalized signed agreement circuits, period-two sign alternation,
disjoint embedded polygon boundaries and nesting from disjoint traces plus a
vertex exterior to the inner bounded side. The 44 literal levels run from 12
to 98. Constructing that circuit family from low and high inputs, and obtaining
the outer incidence needed to order the family, remain missing. It has 50
audited declarations; its finite nesting client has another 9.

### Highest/envelope geometry

`DiagonalUpperEnvelope.lean` constructs a pointwise greatest **progress-
monotone** signed diagonal trace by maxima in all columns, proves its universal
domination and converts it to the repository's actual self-avoiding crossing
predicate. The 180 audited declarations also include a shared-vertex splice
with explicit freshness conditions. The file proves a positive self-avoiding
backtracking crossing in an actual finite-spin environment **without any
progress-monotone positive representative**, so this is not a general highest
crossing and monotonicity cannot be silently discarded. Independent maximum
checks covered 1,398,100 ordered trace pairs.

`AdaptiveGeometricConditioning.lean` proves that crossing negative scars have
exterior signed support and satisfy `hS`; that exterior positive contours and
read scars contain the whole exterior fibre of a reference satisfying them;
that fully exterior unread edges satisfy `hJ`; and that this makes the actual
exterior conditioning positive. Its real protective consumer still needs the
homogeneous circuit bound (`hcircuit`) and identification/inclusion of the
actual separated highest-path event. The maximal exterior set is not claimed
to be a nonvacuous highest-path prescription. There are 23 audited
declarations.

### Small-scale and finite-energy mechanisms

`SmallScaleCircuitWitnesses.lean` produces uniform subdivided diamonds around
every lattice centre, even or odd. It proves actual observation shape,
`CircuitInAnnulus` at outer radius `2r+3`, determinant positivity/winding one,
and the `8(r+1)` vertex budget. Given actual polar-interior support and an
actual negative open configuration, membership in `negativeCircuitPreimage`
is proved. The local signed-open probability bound remains an input, not a
conclusion. There are 281 audited declarations, with exact integer checks of
relative diamonds for n=1..100 and of 22 radii at 49 even/odd centres.

`PlanarLowHeightFiniteEnergy.lean` gives the actual
`PlanarHeightFibre` a genuine pointwise `DistribLattice`, a uniform-count
Harris inequality, and a reflection preserving homogeneous exterior and even
spin. For any finite `s` of interior faces it derives
`N <= 2^s.card * N_low` and `2^(-s.card) <= N_low/N`. This supplies an explicit
factor 1/2 rather than assuming `eta`. It also handles a fixed ordinary
adjacent low circuit (unit-loop client included). It does not claim that a low
ordinary circuit is a negative signed diagonal circuit. There are 71
declarations; finite models check all reflection, lattice, subset and circuit
assertions on five homogeneous domains.

### Exact finite protective count

`ProtectiveFiniteFibre.lean` constructs a charged period-32 both-zero state
with a positive radius-twelve outer contour and a separate negative radius-
eight centre-surrounding circuit at `(4,8)`. Jordan off-boundary and winding
facts are computed by the kernel, not substituted for coordinate boxes.
`pmf_atom_le_event_ratio` turns the charged atom into a positive lower bound
on the homogeneous and exterior ratios, and on a canonical planar cardinal
ratio. The resulting
`finite_partialNegativeCircuit_fibre_mul_le` uses the partial-circuit
comparison with the homogeneous bound proved above. There are 299 audited declarations. Its `finiteDeltaNN` is positive but depends on the period and
on configuration cardinality; it is not a uniform thermodynamic bound and its
prescription is not claimed to be the adaptive highest-crossing choice.

### Boundary pushing

`SquareIce/Probability/DCKMOBoundaryPushing.lean` proves, under exact
nonnegative boundary data on the actual finite uniform signed planar height
law, that the probability of an absolute path/adjacent-face crossing is at most
twice the probability of the corresponding positive crossing. It transports
uniform law exactly under affine reflection/translation, including exact
weighted `signedAbsoluteProbability`, and constructs a unique least signed
extension through a finite meet. The frozen isolated-face client has 36
audited declarations; the main module has 128. This is genuine new DCKMO
ingredient machinery, not the high-height theorem. Still open are the
level-raised least height and conditional absolute-fibre arguments, spatial
Markov/domain pushing, remaining planar tree/ring and RSW estimates, and the
free-energy increment.

## Canonical files, imports and audits

There are ten new canonical source modules and nine audit registrations:
`RadialCellCrossing`, `ProtectiveFiniteFibre`, `DCKMOBoundaryPushing` plus its
client, `DKKLMIntermediateLevelGeometry` plus its client,
`DiagonalUpperEnvelope`, `SmallScaleCircuitWitnesses`,
`AdaptiveGeometricConditioning`, and `PlanarLowHeightFiniteEnergy`.

Bare imports in private audit wrappers were rewritten to full canonical
imports. Checked client files were moved under canonical `SquareIce/...`
paths so a reproducible root build does not depend on untracked test-only
artifacts. `SquareIce.lean` imports the ten sources; the audit registry has
**1,104 unique filenames**. Source bytes were preserved apart from
canonical import/module-name routing; no theorem was weakened during
integration.

## Verification and limitations

The final checks were:

```sh
python3 scripts/build_square_ice_parallel.py
# canonical audits run individually with warningAsError=true
python3 scripts/verify_square_ice_additions.py --jobs 1
```

Results:

- **1,733 local modules** and **1,104 registered audits**;
- all 1,733 local sources scanned;
- permitted axiom dependencies only `propext`, `Classical.choice` and
  `Quot.sound`;
- final serial registry elapsed 45:03.44, max RSS 7,835,148 KiB, no swap,
  exit status 0;
- Lean 4.33.1/compiler `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`;
  Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`;
- cache-assisted verification, not an empty-cache rebuild claim.

Evidence: `BUILD_SMX2W2I95_INTEGRATION.log`,
`verification/run-SMX2W2I95-serial-summary.log`, and the nine new audit
logs. The original reproducers were rerun serially at the integrated base;
two strict base-equality guards were adjusted in coordinator review only to
verified ancestry. A subsequent wrapper-only import error was corrected before
compilation, without altering the mathematical sources.

### Required next mathematical work

1. Construct the low-to-high nested intermediate circuits and bottom-line
   circuit probability, including large-scale and small-scale inputs.
2. Complete the high-height source argument or prove an alternative uniform
   theorem, with exact analytic and flat-boundary hypotheses.
3. Construct a genuine highest crossing for arbitrary self-avoiding
   backtracking paths, with exterior/prescribed-edge support and nonvacuity.
4. Prove the genuine protective local fibre count with one uniform positive
   delta, then pass that same inequality through the exact adaptive transport
   to `AdaptiveOrderedPairDecrement`.
5. Do not infer QIP, covariance/tightness, `MainMomentStatement` or
   `thm:main` from these bounded ingredients. QIP still lacks its actual
   square-ice quenched/annealed convergence and normalized covariance.
