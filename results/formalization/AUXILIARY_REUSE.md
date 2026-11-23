# Reuse assessment: arXiv:2609.14351v1 and Palomar MSC82B20

## Bottom line

Selective reuse is worthwhile; wholesale external-package import is not.
The reviewed sources do **not** supply the required DKKLM law/components/circuit
tails, DCHLRR height variance, generalized discrete Mikhlin/transference,
canonical whole-future independent increments, continuous-time corrected
martingale or $J_1$ invariance principle. Literal `thm:main` and `qip` remain
unproved.

All eight directions of `smwstfx3d` were reviewed and accepted: seven supply
small mathematical adaptations, and two supply complementary
source/faithfulness audits. Every new Lean declaration was independently
written and compiled with the pinned Lean 4.33.1 toolchain, with separate
imports and axiom checks. No later-toolchain external package is imported.

## Integrated adaptations

### `SquareIce/Analysis/GenericSchurRightInverse.lean`

`fromBlocks_mul_schurRightCandidate` works over an arbitrary `Ring` with
arbitrary finite block-index types. The pivot right inverse and Schur-
complement right inverse are explicit arguments, not inferred. The module
also proves a `CommRing` inverse corollary and a direct `toBlocks` bridge,
with a real `Bool`/`Unit` example. This is finite block algebra, not a cell
inverse or nonlinear residual-norm estimate. No CP source was copied.

### `SquareIce/Analysis/RankOneKernel.lean`

Defines the oblique defect projection
`defectProjection u ell = (ell ⬝ᵥ u)⁻¹ • vecMulVec u ell` over an arbitrary
`Field`. It proves its explicit action and idempotence,
`ker A = span {u}` from `A u = 0` and `B * A = 1 - P`, and dimension/rank
counts when `ell ⬝ᵥ u ≠ 0`. The span equality needs no nondegeneracy:
at zero pairing the left-inverse identity forces `u = 0`. A real `Unit`
example is included. Positive-mass `coarseEquiv` is already injective, so no
current positive-mass zero-mode or cell-response conclusion follows. The
conditional-expectation orthogonal projection is a different object.

### `SquareIce/Probability/ClockBridge.lean`

Identifies the two canonical arrival/count conventions and their good
`JumpClock`s with exact indices. Proves exponential gaps are strictly positive
almost surely, uses a bounded truncation and the strong law for nonexplosion,
and shows the good fibre is almost sure. The regular fallback is therefore
confined to a null fibre. On the good fibre, the actual quenched continuous
path agrees with the canonical count at every nonnegative time. It does not
prove independent increments, whole-future dynamics or a martingale.

### `SquareIce/Probability/KmtEndpoint.lean`

Preserves the inclusive `i ≤ j` KMT convention, proves the final prefix is the
full sum, and passes a supplied uniform-prefix tail bound to the terminal
centered sum. This is not a new coupling, square-ice bracket result or `qip`.

### `SquareIce/Probability/RaySpinkaEnvelopeMax.lean`

Shows a finite outermost selector contains every eligible candidate under an
explicit envelope hypothesis, removing the older pairwise-laminar premise.
Strict cardinality increase supplies the contradiction to non-containment,
and `completeEssentialChildren_domainExhaustive` provides valid genuine
representatives. The geometric containing envelope is still required; no
circuit or DKKLM tail probability is constructed.

### `SquareIce/Components/ComponentExterior.lean`

A generic graph result external to one component of `G.induce Sᶜ`: its labels
remain preconnected, an adjacent exterior vertex must belong to `S`, and the
component's exterior is preconnected when the ambient graph and nonempty `S`
are preconnected. No finiteness, planarity, measure or colour assumption is
introduced. There is no silent identification with the square-ice `EqvGen`
band components or their sign/radius laws.

### `SquareIce/TorusLimit/ZeroWindingClusterFKG.lean`

Passes positive correlation from actual normalized-height finite lattices to
zero-winding weak clusters for nonnegative bounded continuous normalized-
height-monotone observables. It does not prove a unique limit, arbitrary
measurable-event FKG, infinite-volume DLR or DCHLRR variance.

## The CP ancillary archive

Yinjie Li, [arXiv:2609.14351v1](https://arxiv.org/abs/2609.14351v1), source
`source.tar`, SHA-256
`205ec57d4313943ac70f058f3ebbfc0d90d7b2295c0cee732ecc40fe70b66461`.
The recorded package pins Lean 4.19.0 rather than our toolchain.

Its formalization is the **finite-dimensional algebraic core** of
Colomo--Pronko: polynomial identities, signed-Pascal/truncation formulas,
even/odd inverse constructions and finite matrix bridges. Unrestricted ASM
enumeration, the integral/Pfaffian inputs and complete determinant-side
identification are outside that package's own documented boundary.
Normalization record fields are explicit assumptions, not supplied
inhabitants.

Actual checks under Lean 4.33.1:

- `CP/BlockElimination.lean` compiles in isolation with only the existing
  unused-simp warning.
- Original `CP/Polynomial.lean` fails at lines 79/95 (`No goals to be solved`)
  and 121 (`z - 1 - z = -1`). No downstream compatibility is claimed.
- Supplied logs cover all 53 listed modules and 555 axiom lines, with only
  `propext`, `Classical.choice`, and `Quot.sound`. The generated `audit.json`
  and `main-axioms.log` are not packaged. These audit records are not a fresh
  current rebuild.

The article display names CC BY 4.0. No distinct `LICENSE`, `LICENCE` or
`NOTICE` file was found in the ancillary archive, nor a code-licence statement
in the consulted documentation. This is a documentary distinction, not a
legal conclusion about the licence of ancillary code. The preferred local
route has been independent implementations of reusable ideas, not verbatim
integration.

## MSC82B20 results used for the assessment

Detailed declarations and proof mechanisms are classified in
[REUSE_MAP.json](REUSE_MAP.json). Its labels describe compatibility, not a
percentage estimate. There are 17 mechanism rows and ten required-gap rows
(nine `external` and one `conditional` for the PPP route).

* **Elboim--Sly:** genuine disjoint-count product laws, uniqueness in law and
  countable superposition are candidates for a whole-future route. The canonical
  random measure from our independent gaps, exact count identification and
  natural past/future filtration remain to be built. Its interchange paths,
  KMT and Brownian interpolation do not turn dependent square-ice increments
  into a quenched Brownian motion. KMT requires local iid data or a careful
  bounded sign-symmetric covariance-standardized block theorem.
* **Atlas:** explicitly leaves the exponential-count independent-increment
  theorem unfinished. Wanted declarations are not proofs. Its Skorokhod
  representation theorem consumes an existing weak limit on a Polish space;
  it is not the square-ice $J_1$, tightness or corrector-removal theorem.
* **Potts continuity:** free/wired FK comparisons and monotonicity supply specific
  distribution/DMP and box-limit theorems, not balanced/zero-winding square-ice
  weak-limit uniqueness. Small topological envelopes/exteriors are reusable
  only after a faithful agreement-edge dictionary is supplied.
* **Potts discontinuity:** the closest finite six-vertex layer. It has toroidal
  `Fin N`/`Fin M` arrow configurations with cyclic successors and right/up Bool
  arrows, actual row/trace identities, interlaced-jump primitivity and
  Perron/log-trace asymptotics. An explicit ice/weight-one/period-sector bridge
  is a meaningful next target. Its Bethe regime does not apply to square ice
  ($\Delta=1/2$), and this does not produce DKKLM/DCHLRR or a future clock.
* **RP2/RP3:** annular certificates and log-square correlation-limit techniques
  use different observables, couplings and generators. Their data are not the
  nonperiodic square-ice spectral response.
* **Fröhlich--Spencer:** charge-expansion certificates and bounded monotone
  scalar limits are techniques only. The SOS uniform low-temperature variance
  bound is not the square-ice two-sided logarithmic height-variance theorem.
* **`lean-spherical`:** proves Euclidean Mikhlin for Schwartz functions. The
  elementary coordinate derivative bridge has already been independently
  adapted in root. It does not imply the singular periodic discrete theorem or
  generalized augmented-group-action transference required here.

## Current remaining mathematical steps

1. Canonical torus limits, DKKLM bounded components, independent conditional
   signs, nested external geometry and the actual crossing/arm estimates.
2. DCHLRR analytic logarithmic variance on both-zero-winding torus heights,
   followed by faithful representative/full-plane conversion.
3. Nonperiodic spectral mass and the actual finite-cell/corrector estimates.
4. Assembly of finite prefix/overshoot into all future intervals, canonical
   count/count-integrals, filtration and `HasIndepIncrements`.
5. Genuine continuous-time conditional expectations, bracket/corrector
   estimates, FCLT and $J_1$ proof.
6. General singular discrete Mikhlin and augmented-action transference.

## Verification and provenance

The completed root checkpoint is **557 modules / 355 audits**:
[BUILD_557.log](BUILD_557.log) and
[verification/run-557.log](verification/run-557.log). Only `propext`,
`Classical.choice` and `Quot.sound` occur in audited declarations. All seven
accepted sources are byte-identical to their reviewed member versions; only
canonical module names changed in the audit imports.

Integrity files: [wave51-sources-and-audits.sha256](verification/wave51-sources-and-audits.sha256)
and [run-557-checkpoint.sha256](verification/run-557-checkpoint.sha256).
Detailed source reports remain under `.ultramath/smwstfx3d/m{1,...,8}/ASSESSMENT.md`,
with the machine-readable review at [REUSE_MAP.json](REUSE_MAP.json).
