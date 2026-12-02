# SMX5OPZ16 integration of eight bounded fragments

Parent source revision: `8f6252a05324672f064ca6ae2ca22b2d278da8ec`, the
published consolidation of `main`.

All eight submissions were read, independently replayed by the coordinator,
and accepted with explicit mathematical boundaries. One first review failed;
its repaired submission was judged separately. The run's `solved` board is not
a proof of O1--O3, QIP, `MainMomentStatement`, or `thm:main`.

## Exact mathematical scope

* **m1 / `NativeO3StationaryCurrentMoments`.** Simultaneous
  environment/phase/offset stationarity identifies predecessor/current edge
  moments, gives zero mean for the full-lattice backward divergence, and gives
  `E[D(V)^2] ≤ 8(E[V_0^2]+E[V_1^2])`. Both actual canonical density means equal
  their base-density means. Finite-range representatives provide
  integrability; there is no independence, far covariance, infinite-cutoff,
  qcur/qmom or changing-cell claim.
* **m2 / `CorrectedNaturalPhysicalResidualMean`.** The initial completed/
  holding Hermitian residual has zero mean by the all-count conditional
  product identity; optional sampling of the actual residual martingale gives
  zero mean at every fixed time. Consequently the normalized mixed covariance
  on every ordered interval is exactly `(a:ℂ)⁻¹²` times the difference of
  physical occupation means. This is an integrated covariance identity, not
  predictability, normalized-bracket convergence, tightness or QIP.
* **m3 / `B2A2MassZeroNonperiodicCovariance`.** Fourier-character
  multiplication defines a raw translation satisfying `U_a v n = v(n-a)` on
  every raw `ℓ²` vector. It is a group of isometries and intertwines the literal
  singular mass-zero B2A2 multiplier and raw kernel action. The proof uses
  scalar multiplication and the canonical basis expansion, not a non-summable
  kernel series interchange, phase transference or cutoff convergence.
* **m4 / `NonperiodicSmallMassLowerTrace`.** Open support makes the explicit
  response constant positive. Horizontal covariance nonnegativity and the
  Green window prove a unit reversible-energy floor beyond an explicit mass
  threshold. With the separate `K`-controlled dual-skew premise, the exact
  Schur lower comparison yields the stated square-root-log lower bound for
  the literal two-axis physical response trace. This is only the **conditional
  lower** side; covariance/skew statistics and the upper response bound remain
  open.
* **m5 / `O3CelstartJointResponse`.** The actual fixed-offset celstart
  increment is integrated over the finite offset law. One finite sum of
  offsetwise circuit constants and the exact old-cell value `2+d/2` yield a
  one-sided new-cutoff response bound; a unit-dyadic client follows. This is
  not a lower/absolute-error bound, scale-uniform constant, budget smallness,
  recursion or qrate.
* **m6 / `PlanarExternalBoundaryRadiusThree`.** The radius-three component is
  exactly its twelve-face shell. Its two dual interfaces lie on radii two and
  four and both have degree two. Every simple interface cycle rooted at `(4,0)`
  has exactly the outer sixteen-edge agreement support, with a concrete inner
  edge excluded. The planar client is conditional on the literal equality of
  `planarExternalBoundaryEdges` with the outer set; that equality is not proved
  here.
* **m7 / `OriginalBackwardStrataBudget`.** The exact zero-count interval
  maximal moment is bounded by `(4BT)^2 exp(-2T)`, with a coarser `(4BT)^2`
  form. The full lintegral splits exactly into zero/positive strata. Assuming
  only the displayed positive-count estimate `8I+(2-exp(-2T))D`, the assembly
  yields the exact original `8I+2D` right side. It does **not** prove that
  positive-count estimate or unconditional `hback`.
* **m8 / `NativePhaseMeanBandCurrent`.** The scalar phase mean of the actual
  one-copy dyadic component band has shifted `bandFaceL4` at most
  `6*dyadicIncrementFourthFactor(beta)*dyadicRate a (N+k)` when `26 < beta`.
  Two anchored phases and three stream directions explain the constant. This
  is not phase-zero/unphased promotion, a proof of the downstream summation or
  a changing-cell/QIP conclusion.

## Independent reproduction and one rejected harness

The coordinator replay logs are
`SMX5OPZ16_M{1,2,3,4,5,6,7,8}_COORDINATOR_REPLAY.log`. All six pin/hash/source
scan checks and fresh native elaborations used the frozen parent. Dynamic
module-index audits include all available signatures and `collectAxioms`, with
only `propext`, `Classical.choice` and `Quot.sound`.

m6's first replay was rejected: absolute-path elaboration produced private
names under `_private.«.ultramath».smx5opz16...`, while the audit requires the
canonical module origin. The driver failure is retained separately as
`SMX5OPZ16_M6_ABSOLUTE_PATH_REVIEW_FAILED.log`. The member changed only the
reproduction working-directory handling. The mathematical source and audit
bytes remained exactly unchanged. An independent replay from `/` then passed
the complete audit.

| Module | Index entries | Available signatures | Private entries | Metadata-only entries |
|---|---:|---:|---:|---:|
| `NativeO3StationaryCurrentMoments` | 40 | 37 | 6 | 3 |
| `CorrectedNaturalPhysicalResidualMean` | 6 | 6 | 0 | 0 |
| `B2A2MassZeroNonperiodicCovariance` | 140 | 46 | 96 | 94 |
| `NonperiodicSmallMassLowerTrace` | 23 | 23 | 0 | 0 |
| `O3CelstartJointResponse` | 9 | 9 | 0 | 0 |
| `PlanarExternalBoundaryRadiusThree` | 256 | 214 | 54 | 42 |
| `OriginalBackwardStrataBudget` | 4 | 4 | 0 | 0 |
| `NativePhaseMeanBandCurrent` | 23 | 23 | 0 | 0 |

## Canonical targeted gate

The eight mathematical source and eight audit files are byte-identical to the
finally reviewed files. Only the umbrella and verifier registration were
added. `BUILD_SMX5OPZ16_INTEGRATION.log` records **1,994 modules**, with the
eight new modules and umbrella freshly elaborated in nine outputs using two
workers. `O123_SMX5OPZ16_TARGETED.log` records all eight independent canonical
audits, **1,259 registered audits**, all 1,994 sources scanned, and permitted
axioms only. No bundle fallback occurred.

This is a cache-assisted targeted gate, not a complete registry replay or
cold release. The full gate is recorded separately. Source/review hashes are
in `SMX5OPZ16_INTEGRATION.sha256`. No dependency change, foreign OLean, legacy
E3 input, O4 source or new hidden mathematical premise was introduced. The
suspended root O4 workspace was not edited. Positive-count `hback`, upper and
unconditional small-mass response, nonperiodic phase transference, normalized
predictable brackets/tightness, changing-cell recursion and both principal
formal targets remain open.
