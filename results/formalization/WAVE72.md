# Wave 72: bounded response, approximation, cell and covariance mechanisms

This checkpoint integrates all eight accepted directions of `smwv7aymb`: **eight
source modules, eight audit files and 48 declarations**. The checked scope is
**717 local modules / 513 registered audits / 646 aggregate imports**, with
**8,734 permitted axiom groups**, **43 axiom-free declarations**, and **909
artifacts** (717 ordinary `.olean` files and 192 sidecars). The new declarations
add 48 ordinary axiom groups, all with `propext`, `Classical.choice` and
`Quot.sound`, and no new axiom-free declaration.

The solved board denotes checked bounded fragments, not completion of the paper.
Literal `qip`, conditional QIP and `MainMomentStatement` remain open.

## Full-response defect upper bound

`Analysis/FullResponseDefectUpperBound.lean` proves, from the sharp response
floor and the exact identity `2a−R=2g`,

```text
g ≤ 2a/(λ+2) ≤ 2‖V‖²/(λ(λ+2)),
g < a                         (V ≠ 0),
2λ²‖V‖²/((λ+2)(λ+‖S‖)²) ≤ R.
```

Applied at dyadic mass `m_N`, the defect bound supplies an explicit terminal
quantity in the original Wave 71 telescope, while preserving the initial defect
and every quadratic response summand. A coarser terminal remainder is also
proved. **Six declarations** are audited.

These formulas do not prove monotone or vanishing defects, divergence of the
square series, a scale-uniform/logarithmic response, reconstruction of the
physical unit, or identification of the full-plane Gibbs model. The terminal
penalty itself grows as masses decrease.

## Uniform global reciprocal-row approximation

`Analysis/ReciprocalSheetUniformRowApproximation.lean` gives a common
sheet-`L²` error estimate for an arbitrary indexed family of rectangular inputs.
Each member has finite horizontal support, individual `Summable (rowL1Mass²)`
and a common `globalRowL1Energy ≤ E`; consequently

```text
‖P_N x_i−Sx_i‖ ≤ sqrt(E) * symbolError(N),
‖P_M x_i−P_N x_i‖ ≤ sqrt(E) * (symbolError(M)+symbolError(N)).
```

One common approximation threshold and one common pairwise-Cauchy threshold
are obtained, independently of index and varying support. **Six declarations**
are audited. This is not uniform operator-norm convergence on arbitrary inputs,
a raw/phase norm limit, general `Lᵖ`/CCW transference, or a cutoff-uniform
square-ice estimate. Raw reciprocal cutoff-mass divergence remains compatible
with all these bounds.

## Explicit finite loop event and exact probability

`Probability/RaySpinkaAdaptiveConcreteLoopProbability.lean` constructs a
radius-two common-zero diamond loop, assigning genuine unit-step heights to
each finite proper colouring. It proves that empty observations make the
common-interior adaptive coupling exactly independent uniform product measure.
The named alternating-plus/minus event is precisely four ordered pairs and has

```text
0 < probability = 4/(N*N) < 1,
```

which yields a strictly positive lower bound for flagged splice success without
positing a loop certificate. **Eleven declarations** are audited, including four
definitions. Five small `ZMod` decisions and one nine-case `Fin 3` injectivity
check are genuine small finite calculations, not mass configuration enumeration.

The proof is restricted to this explicit reveal-empty finite diamond and test
state. It supplies no whole-success-event characterization, selector/random
first post-splice height marginal, almost-sure or scale-uniform loop success,
nested-region coupling, power-law mixing, or QIP.

## Discrete joined-cell Caccioppoli and source absorption

`Analysis/CellJoinedCaccioppoli.lean` proves an exact test-function identity for
a symmetric finite-conductance graph with negative-Laplacian energy:

```text
E(ηf) = 2⟨S,η²f⟩ + cutoffDefect(f,η).
```

Nonnegativity and `2ab≤a²+b²` bound the signed defect by cutoff drift. The
result is specialized to the literal native joined conductance and generator,
including its diagonal convention. Existing source absorption and endpoint
Young then give the explicit bound

```text
bondHalfPowerSum_n ≤ 8 n² β² bondShiftLowerMoment_n,
```

where the actual two-copy bond endpoint moment has exponent `n−1` and the
signed Euler/source hypotheses remain explicit. **Nine declarations** are
audited, including four definitions.

This does not identify the nonzero-stream physical generator, supply its
statistical source equation, prove Sobolev/scale iteration, changing-cell
moments, `qhtail`, `qmom`, or QIP.

## Oscillating bounded correctors and uniform grid families

`Probability/FiniteGridBoundedCorrectorSmallLag.lean` removes the earlier
spatial-invariance assumption for the fixed-grid stopped second-moment
calculation. On jump-free intervals the corrector increments vanish; in general

```text
|ΔK|² ≤ (2B)² N δ²,
I_corr ≤ (2B)² K ((2δ)²+2δ).
```

The exact three-term corrected increment then has a closed clock/corrector/drift
envelope and zero small-lag limit. Two results give a common explicit envelope
and an eventual `∀ᶠ δ, ∀ j` bound for arbitrary families with common observable
bound `B` and `card (insert S grid_j) ≤ K`, including varying mesh locations
and spacings. **Six declarations** are audited.

The result is not Aldous control for arbitrary continuous-time stopping rules,
growing/unbounded grids, path-supremum/J1 tightness, bracket convergence or
complete corrector removal. The common cardinality bound is essential.

## Native sampled-cell rectangle Fubini

`Probability/NormalizedDyadicCellRectangleFubini.lean` uses joint continuity of
the normal-equation continuation and the compact-local `L¹` envelope to prove
all four `RectangleFubiniIntegrable` sides for probability laws. It specializes
to the literal `boundedCovariantCellLaw` and `dyadicNormalizedCellLaw`; both
normalized expected matrices are proved `DifferentiableOn rightHalfPlane`
without the old `hFubini` premise. The dyadic division retains `hfinite`.

**Five declarations** are audited. The compact side images, joint strong
measurability, vertical integrability, restricted interval measures and
`uIoc`/`uIcc` orientations are handled by pinned Mathlib product integration.
Native slit smallness/rates, changing-cell scale estimates and actual physical
response remain separate.

## Conditional four-sign law on a common remote fibre

`TorusLimit/ZeroWindingRemoteConditionalSignLaw.lean` proves, for a genuine
normalized conditional measure on every nonnull remote common flat-pair fibre,

```text
π[|FlatPairEvent x y ∩ C].real(FlatSignedEvent x y s) = 1/4
```

for all four physical sign pairs. It specializes `C` to finite normalized-height
cylinders excluding both centres and proves that the four conditional masses
sum to one. **Three declarations** are audited. Cluster convergence, `x≠y`,
remote measurability/exclusions and common-event positive mass remain explicit.

This neither constructs unsigned-sector positivity nor proves exterior/full
DLR, open support, flipped-coordinate independence, DKKLM identification or
the post-splice random law.

## Random initial-history compensator on real-time grids

`Probability/InitialMeasurableRandomCompensator.lean` considers a genuinely
path-random separable candidate `C(t,z)=A(z)d(t)`. The variable `A` is strongly
measurable in the initial joint natural past and integrable. Under explicit
all-real-time predictability and an exact all-real-time compensated-product
martingale, it proves grid strong predictability, the restricted martingale,
and AE equality of Doob grid covariation with `A(z)d(s+nδ)`. An inverse-square
normalization follows, and `A=1` recovers the deterministic result. **Two
declarations** are audited.

This constructs no square-ice compensator, arbitrary random-candidate
restriction, locally bounded variation/cadlag path, off-grid or mesh limit,
normalized bracket convergence, tightness, response or QIP.

## Background-code review

The wave required and performed public Lean proof-body review. Coordinator-
fetched primary sources were `or4nge19/markov-semigroups` at
`0b5dd80ad918f7e8ab23bb2fac5eb9c7d373a795` (Lean 4.30.0, Apache-2.0) and
`vltanh/lean4-harmonic-analysis` at
`4c9fb088fe3ed7452430f825730e3d23fa4d0a6a` (Lean 4.36.0-rc2, Apache-2.0).
Conditional-fibre DLR/disintegration and scalar/vector multiplier proof bodies
were inspected; neither supplies square-ice cluster DLR/open support, augmented
CCW transference, raw/phase convergence or a native response theorem. Members
also documented exact-source inspection of relevant DeGiorgi, Atlas, CERW,
CoarseGraining, Gibbs, Lattice-Probability and harmonic-analysis code.

The actual new mathematics uses native arguments and reviewed pinned Mathlib
probability, finite-sum and product-integration APIs. Incompatible external
artifacts and dependencies were not imported.

## Verification evidence

All eight submissions were read semantically and independently replayed before
acceptance. The rectangle-Fubini replay freshly ran all **505/505** previous
baseline audits. Native replay checks inspected baseline artifacts, the complete
Wave 71 integrity record, and unchanged root sources/refs; full-baseline sweeps
not included in an individual replay are not attributed to it.

The final root pipeline is authoritative:

- `BUILD_717.log`: **717 modules**, all eight new sources and the aggregate
  freshly elaborated, the other **708 baseline non-aggregate modules** cached,
  and **zero warnings/errors**;
- `verification/run-717.log`: **513/513 audits**, **717 scanned sources**,
  **8,734 permitted axiom groups**, only the three standard logical axioms;
- **48 new ordinary axiom groups**, no new axiom-free declaration, **909
  artifacts**;
- `verification/wave72-sources-and-audits.sha256`: source, aggregate, registry,
  new audit-log and status-document integrity;
- `verification/run-717-checkpoint.sha256`: the two global log hashes.

The final build is cache-assisted, not from-empty. No dependency, Lake manifest,
toolchain, project GitHub synchronization or push was performed.

The principal gates still open include physical small-mass/logarithmic response
and unit return, arbitrary-input raw/phase approximation and augmented-action
transference, native slit errors and scale-uniform changing-cell statistics,
complete finite-cell Moser iteration, post-splice random marginal and
separated-region mixing, full-plane Gibbs/DLR/open support, arbitrary random
continuous-time brackets, mesh-uniform Aldous/tightness, final FCLT/J1 assembly
and both literal main targets.
