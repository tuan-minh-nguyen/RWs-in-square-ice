# Wave 70: real-time grids, integrated cells and support/response bridges

This checkpoint integrates all eight accepted directions of `smwuyvklg`: **eight
source modules, eight audit files and 99 declarations**. The checked scope is
**701 local modules / 497 registered audits / 630 aggregate imports**, with
**8,619 permitted axiom groups**, **43 axiom-free declarations**, and **893
artifacts** (701 ordinary `.olean` files and 192 retained sidecars). Every new
declaration uses `propext`, `Classical.choice` and `Quot.sound`, adding 99
ordinary groups and no axiom-free declaration.

The solved board denotes checked bounded fragments, not proof completion.
Literal `qip`, conditional QIP and `MainMomentStatement` remain open.

## Continuous natural-time grid covariation

`Probability/ContinuousNaturalTimeGridCovariation.lean` applies Doob's
`predictablePart` to the actual continuous corrected path sampled at
`q_n=s+nδ`, under the sampled joint natural-path filtration rather than the
arrival clock. It proves strong grid predictability, integrability, zero start,
compensated-product martingales, the exact conditional same-block Hermitian
increment formula, inverse-square normalization and endpoint covariance
identities. Two further results derive the necessary conditional increments of
an all-real-time compensator and identify a candidate on the grid by Doob
uniqueness under explicit zero-start, integrability and sampled-predictability
premises. **22 declarations** are audited.

This is not a single uncountably indexed bracket. Continuous-time
predictability/local bounded variation/cadlag paths, arbitrary-candidate grid
predictability, mesh limits, physical occupation identification, off-diagonal
vanishing, residue removal, tightness, Whitt/FCLT and QIP remain open.

## Finite-grid small-lag clock and corrector bounds

`Probability/FiniteGridSmallLagClockCorrector.lean` proves a finite-valued
stopped clock second-moment bound by summing deterministic fixed-start Poisson
moments, without optional strong Markov. For the literal corrected process and
Wave 69 grid hitting time it proves, with `K=card(insert S grid)`,

```text
E‖ΔX‖² ≤ 3*(K*((2δ)^2+2δ) + E‖ΔF‖² + (1+8F.bound)^2*δ^2).
```

Both unfinished corrections remain in the stopped values. Constant `F.toFun`
gives an explicit zero limit as `δ ↓ 0`. **Seven declarations** are audited.
There is no mesh/target-uniform Aldous condition, general corrector limit,
lower displacement bound, normalized bracket or tightness claim.

## Adaptive probabilistic common-interior coupling

`Probability/RaySpinkaAdaptiveCommonInteriorCoupling.lean` mixes the finite
conditional common-pattern coupling over an adaptive observation. Domain–Markov
disintegration identifies both mixed marginals exactly with the original
uniform colouring law. Support arguments prove branch stability and zero
adaptive disagreement, including the literal square-lattice specialization.
A flagged common-zero height splice records its exact flag/failure law, retains
the second height marginal and proves zero successful disagreement. **18
declarations** are audited.

The first post-splice full height marginal is not identified. Loop existence,
positive success probability, FKG, nested/all-region coupling, equations
(4.7)–(4.8) and infinite-volume/power-law mixing remain open.

## Zero-winding finite-box band support

`TorusLimit/ZeroWindingBandOpenSupport.lean` constructs an explicit zero-winding
`6 × 6` ice configuration: horizontal arrows depend only on three forward rows
and vertical arrows only on three forward columns. Small finite checks prove
both winding sums and agreement with the original band on every constrained
coordinate. The literal `bandSkewCylinder` therefore has positive normalized
zero-winding six-torus mass and the explicit inverse-cardinality lower bound.
The direct-skew event is charged and the actual finite zero-winding stationary
model has nonzero horizontal physical skew. **Nine declarations** are audited.

No state-space enumeration is used. No volume-uniform positive lower bound,
weak-limit positivity, infinite-volume DLR/open-support or DKKLM theorem is
inferred from this finite witness.

## Normalized envelope and pointwise-cell return

`Analysis/NormalizedGridRateOneCellBound.lean` proves compactness of radial and
Joukowski layers and derives the outer coefficient-one error constant from the
existing compact-local `L¹` envelope, removing separate `hM`. At positive real
rate, a uniform pointwise native finite-cell coarse-matrix slit estimate
integrates under a probability law with no mass loss. Assembly yields the
radius-three two-constants return. **Seven declarations** are audited.

The uniform pointwise slit estimate, its smallness/vanishing and a nontrivial
physical law remain unproved. `hmeas`/`hdom`/`hFubini`, fixed cell/normalization
and positive-real-rate restrictions remain explicit; no scale-uniform `qrate`
or physical response follows.

## Joint changing-cell measurability and integrated moments

`Probability/NormalizedDyadicChangingCellIntegration.lean` proves continuity of
the actual local primal minimizer in its face data through the nonsingular
variation matrix, matrix-inverse continuity and the exact real primal-minimizer
identification. Finite discrete offsets give joint environment/offset
measurability without finite global range/support. The literal fourth energy
is jointly measurable and integrable under the actual independent joint law,
with

```text
∫ fourthEnergy_U ≤ 50 * area(U) * s^4,
```

including normalized dyadic canonical-amplitude and square-cell `N²`
specializations retaining the exact component-finiteness premise. **Seven
declarations** are audited.

No `FiniteRangeFaceField`, scale sum/uniformity, ungradiented values,
`qhtail`/desired cell-moment series, Moser, DKKLM signs/tails, small-mass
response or QIP conclusion is supplied.

## Reversible-resolvent curvature and dyadic increments

`Analysis/ReversibleSmallMassCurvature.lean` uses symmetric-resolvent
self-adjointness and Cauchy–Schwarz to prove

```text
a_λ² ≤ ‖V‖²‖R_λV‖²,
a_λ⁴ ≤ ‖V‖⁶‖R_λ(R_λV)‖²,
2λa_λ⁴/‖V‖⁶ ≤ a_λ''                (V ≠ 0),
a_λ + (λ-μ)a_λ²/‖V‖² ≤ a_μ         (0 < μ < λ).
```

It specializes the last inequality to the original `phi 0` dyadic ladder under
`[D.π.IsOpenPosMeasure]`, using `‖phi 0‖ ≤ 1`, and telescopes all finite initial
segments. **Eight declarations** are audited. This remains reversible dual
energy, not full-minimizer `massiveResponse`; divergence of the weighted square
sum, logarithmic response, upper/scaled/unit response halves and DKKLM open
support remain open.

## Two-index reciprocal-sheet approximation

`Analysis/ReciprocalSheetStrongApproximation.lean` constructs a genuine
non-absolutely-summable reciprocal sheet on `TwoIndex`. It proves finite sharp
cutoff summability and exact mass, raw Young and actual phase-action bounds
with their `p` premises, and exact cutoff/untruncated two-dimensional
rectangular convolution identities. Isometric orthogonal row embeddings yield
explicit row-`ℓ¹`/Fourier-error control and strong `ℓ²(TwoIndex)` approximation
on rectangular finite-support inputs. **21 declarations** are audited.

The untruncated sheet is proved non-summable; no divergent pointwise series is
assigned. The result does not construct a global two-dimensional `L²`
extension, arbitrary-infinite-row/`ℓᵖ`/operator-norm or raw/phase Cauchy limit,
or general Mikhlin/CCW theorem. Growing cutoff mass is not relabelled as norm
approximation.

## Verification evidence

Every submission was semantically reviewed and independently replayed before
acceptance. The continuous-grid, zero-winding and changing-cell integration
replays freshly ran all 489 baseline audits. The other five drivers freshly
checked their candidates, aggregate clients, baseline evidence and integrity
without representing those baseline audits as a new full sweep.

The final integration pipeline is authoritative:

- `BUILD_701.log`: **701 modules**, all eight new sources and the aggregate
  freshly elaborated, the other **692 baseline non-aggregate modules** cached;
- `verification/run-701.log`: **497/497 audits**, **701 scanned sources**,
  **8,619 permitted axiom groups**, only the three standard logical axioms;
- **99 new ordinary axiom groups**, no new axiom-free declaration, **893
  artifacts**;
- `verification/wave70-sources-and-audits.sha256`: source, aggregate, registry,
  new audit-log and status-document integrity;
- `verification/run-701-checkpoint.sha256`: the two global log hashes.

One private bare audit import was rewritten to
`SquareIce.Analysis.ReciprocalSheetStrongApproximation`; the focused audit
passed before the complete successful sweep. The failed first sweep is
preserved as `verification/run-701-m8-import-failed.log`. No mathematical
statement was altered. The final build is cache-assisted, not from-empty. No
dependency, Lake manifest or toolchain was changed.
