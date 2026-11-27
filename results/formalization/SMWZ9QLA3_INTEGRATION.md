# `smwz9qla3`: tiled response, mean-cell correction and clock blocks

## Accepted scope

Four packages were independently reviewed and replayed. They give eight
library/client modules and four complete-root audits, and establish a direct
finite-cutoff tiled `U4`, bounded successor-gradient response, exact
mean-cell pressure correction, and a genuinely new finite-family clock
independence/product law. Nothing here proves changing-scale
`celiso/celshort/celwide/celall`, E1, physical response, QIP,
`MainMomentStatement` or `thm:main`.

## Literal tiled potential and bounded `hU4`

`NativeAugmentedBoundedTiledTrialU4` constructs the tiled zero-boundary
potential for **every** `AugmentedBoundedCovariantFaceField`. At a lattice
vertex `x` it evaluates the original `localPotential` in the cell containing
zero, at `gridVertex U a.2 x`. This is not the old finite-range
`augmentedTiledTrialL4`, nor a scalar replacement.

The original local potential is proved measurable by inverting its Dirichlet
gradient on the range. The gradient is proved injective on `Rect.dirichlet`,
so no alternative potential or gauge is selected. Boundary vanishing, the exact
cell-vertex restriction, and the L4 representative follow. A fourth-power
integrability constructor provides a bounded `Lp ℂ 4` representative on every
finite measure, and its actual value is the original potential almost
everywhere. `Lp.compMeasurePreserving` then gives exact covariance under the
simultaneous environment/phase/offset translation, including odd phase increments.

The module also gives a bound for the direct local potential at every fixed
vertex using only the field bound, cell width, mass and datum. All fourth
moments therefore have explicit integrable bounds; there is no inferred
finite-range or random-sign regularity.

The fourth stationary moment is converted to a cell-vertex fourth moment by
phase/offset translation invariance,
$$∫u(0)^4=∫(\mathrm{area}\,U)^{-1}\sum_{v\in U}w_U(v)u_0(v)^4.$$
The calculation supplies actual phase equivalences, offset product integration,
vertex residue weights and original duplicated boundary conventions. Applying
the existing vertex-to-gradient fourth estimate and direct local-gradient bound
yields
$$\|u\|_{L^4}^2\le4(U.m)\sqrt{\mathrm{area}\,U}\,
  \texttt{correctorGradientConstant}(\nu,G.bound)\,s^2.$$
Consequently, for a square cell of width `r > 0` and matched datum
`P=(p,s*p)` with `‖p‖=1` and `s≥1`,
$$\|u\|_{L^4}^2/(r^2s^2)
 \le 4\,\texttt{correctorGradientConstant}(\nu,G.bound).$$
This is the literal bounded augmented-cell `hU4` estimate. The real
BalancedPlaneLimit/native fields can instantiate it at any finite cutoff and
at positive cutoff one on arbitrary positive square cells. A separate
alternating covariant witness gives pointwise unit cell-square and the same
`hU4` bound. The alternating witness is not a native surrogate, and the proof
does not construct an infinite-cutoff stationary object, identify the new
object with the old finite-range one, or infer N2/N4/celiso/defect bounds.

Its complete-root audit checks all 33 declarations and local instances.

## Bounded successor-gradient response

`NativeAugmentedSuccessorResponse` establishes the required arbitrary-tilt
integrability on `(law D).prod(offsetLaw U)`: the local gradient moment, the
mixed old/new inner product and the actual difference moment. With no
old/new independence it proves
$$\mathcal D=G_1+G_0-2C_{10},\qquad
 \mathcal D\le2(K(\nu,G_1.bound)+K(\nu,G_0.bound))\|Q\|^2,$$
for the literal gradient-difference second moment, with
`K=correctorGradientConstant`. It also proves the corresponding translation
invariance of arbitrary scalar observables of the actual pair of cell data.

The native successor weak Euler system uses the literal cumulative augmented
field, the normalized next-band stream operator, the actual old minimizer, full
`cellOperator`, and the explicit adjoint/mass band source. The source is not
replaced by the omitted-increment N2 amplitude.

For an arbitrary tilt and any probability measure, the exact integrated mean
flux difference between two fields is zero. This is the subtraction of two
separately established means; it does not make the random residual current
or its gradient zero. The native and balanced-plane clients restrict only to
finite cutoffs and retain the supplied P/E/hradius data. A unit supported tilt
has nonzero datum mean, proving nonzero local flux at every sample. It is not
a nonzero successor increment or any decay statement.

The member's declaration audit covered 39 declarations/local instances. Its
audit did not import the full aggregate, so the coordinator strengthened it
with `import SquareIce` and re-elaborated it jointly with the other packages.
The remaining work is the precise dictionary from that band source to actual
stationary omitted-increment currents and coercive-gradient defect estimates;
it was not smuggled in as a hypothesis.

## Raw/normalized mean-cell correction

`RawCumulativeMeanCellCorrection` gives measurable bounded fixed-phase cell
responses on `D.π.prod(offsetLaw U)` without a finite-range representative.
It proves Young's inequality on two arbitrary datums, the zero trial,
$$pp_{00}\,qq_{00}\ge1,\qquad qq_{00}>0,\qquad \nu\le qq_{00}^{-1},$$
by the actual cell-duality/competition argument, not a positive-field
assumption. The same derivative coercivity supplies strict pure-flux
positivity even for degenerate input fields.

The raw matrix uses the true cumulative raw phase field; the normalized matrix
uses the canonical one-copy field. They share cutoff, phase, square cell, mass,
and `nativeMeanCellBasis`. With local pressure `P=pp00*qq00`, inverse flux
`qq00⁻¹`, and defect `2(P−1)`, exact algebra gives:
- the raw-minus-normalized pressure difference equals the defect difference
  divided by two, with both denominators kept nonzero;
- the inverse-flux difference is the corresponding difference of `qq00`
  divided by their product; and
- the potential correction is the inverse-flux difference plus the
  defect-weighted inverse-flux surplus divided by two.

These are actual normalized-cell response correction identities, not ordering
of matrices or conversion of covariance surplus into `d≤1`. Under explicit E3
and hfinite, the separate scalar covariance surplus remains exact and
nonnegative. It is not equated with the matrix response correction. An explicit
arithmetic counterexample rules out a universal potential-response ordering
from nonnegative surplus/defects alone, not any environment-wide statement.

The four-mark finite-orbit client, at the established positive level
`k≥2`, has genuine strict conditional cumulative multiplicity excess and,
on the same positive-cutoff `2×2` cell and unit mass, strictly positive raw
and normalized pure-flux responses, nonnegative local defects and the exact
pressure correction. Its 39-declaration full-root audit passed.

## Finite-family disjoint clock unions

`CanonicalFiniteUnionJointLaw` uses the existing flat independence theorem and
`Measure.infinitePi_map_piCurry` to prove preservation of mutual independence
by sums over arbitrary finite blocks of independent `ENNReal` variables. It
does not assume independence of the sums or of block tuples.

For finite outer and arbitrary finite inner block sizes, if the flattened
family of half-open intervals is pairwise disjoint, the module proves:

1. mutual independence of counts of each union;
2. an exact `Measure.pi` product of extended-Poisson laws with block rates
 `2 * Σ(b-a)` using truncated `NNReal` subtraction; and
3. the corresponding joint `HasLaw` statement.

Reversed and empty intervals/blocks are permitted; no endpoint monotonicity
premise is introduced. Pointwise countable measure additivity and finite-index
reindexing identify the sums with literal unions. Counts remain
`ℝ≥0∞`-valued, so no finiteness assertion is made on exceptional paths.

The concrete client demonstrates two disjoint finite interval unions
`(0,1] ∪ (2,3]` and `(4,5] ∪ (6,8]`, with independent extended-Poisson counts
of exact respective rates 4 and 6. All arithmetic and disjointness obligations
are discharged rather than vacuously assumed. Nine complete-root
declaration/axiom reports passed. This is a genuine finite-family extension,
not arbitrary-Borel PPP, an optional-stopping/choice-prefix result, full
`HasIndepIncrements`, or a QIP conclusion.

## Gate and remaining inputs

All original scripts pinned Lean 4.33.1 and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474` and passed their source, axiom and
hash checks. The complete aggregate with all four results was compiled and
all four root audits passed, totaling **120 full-@ checks and 120 permitted
axiom reports**. The successor audit was explicitly augmented with the full
aggregate import before acceptance.

The dependency-aware gate verified **1380 local Lean files** and **886
registered audits**, with **22,732 permitted axiom groups** and **348
axiom-free declaration reports**. All eight new modules and the aggregate were
compiled, with 1371 other cached modules reused. Frozen source fingerprints
were unchanged:
`174d26b26d7aa6b8b9f86c4d9e4fdcb7e2fa1eb3bb29f6aedfc81d2ffdaf1a28`.
Build plus audit took 1110 seconds; it is a cache-assisted complete registry,
not a from-empty rebuild. Eleven nonfatal linter/deprecation warnings do not
hide a proof bypass.

See `BUILD_1380_dependency_aware.log`, `verification/run-1380.log`,
`verification/final-1380-gate.json`, `verification/source-1380-scan.txt` and
`SMWZ9QLA3_INTEGRATION.sha256`. The unrelated modified
`verification/IntegratedAudit.log` is excluded from the package manifest.

Immediate remaining work is a bounded/phase massive primal-dual response,
the band-source/current coercive-gradient dictionary, extension beyond finite
clock unions, and actual changing-cutoff `celiso` block structure/decay. These
finite-cutoff or conditional fragments do not establish E1, matrix contraction,
physical response or the main theorem.
