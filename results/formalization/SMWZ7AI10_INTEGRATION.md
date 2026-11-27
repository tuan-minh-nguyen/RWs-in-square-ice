# `smwz7ai10`: bounded cell response, cumulative covariance and renewal clocks

## Accepted mathematical fragments

Four packages were reviewed, replayed and accepted with bounded scope. Their
nine library/client modules and four complete-root audits are integrated here.
They are **not** a completed formalisation of the square-ice QIP or of `thm:main`.
Plane-limit/E1, E3, radius/crossing data and numerical changing-cell inputs
remain explicit wherever a theorem needs them.

## Bounded augmented-cell response and fourth gradient statistics

`NativeAugmentedBoundedCellTrial` restricts a genuine
`AugmentedBoundedCovariantFaceField` to a cell, without constructing a
`FiniteRangeFaceField` or identifying the phase/offset product with the older
`jointLaw`. It proves joint environment/phase/offset measurability, covariance
under `augmentedJointTranslate` including odd phase increments, preservation of
`(law D).prod(offsetLaw U)` under that translation, every `Lp` face moment, and
integrability of arbitrary mixed face products.

`NativeAugmentedBoundedCellResponse` constructs and measurably integrates the
actual local minimizer, flux and Dirichlet gradient through the existing
normal-equation/continuous-response argument. Local normal-equation helpers
and generated instances were separately checked in-module. The integrated mean
flux is the fixed second datum on every probability law. For the matched datum
`(p,s*p)`, the literal fourth gradient satisfies the integrated upper bound
$$∫‖∂u‖^4\le 4\,\texttt{correctorGradientConstant}(\nu,G.bound)^2s^4$$
on `(law D).prod(offsetLaw U)`. The balanced-plane client uses the canonical
native cumulative field, with `P`, its radius/crossing data and actual
finiteness still supplied, and has cutoff-one instances on arbitrary positive
square cells.

A separate alternating covariant field has square one, including after
independent uniform-offset averaging. This gives a real nonzero carrier/field
client, but is explicitly **not** identified with the native cumulative field.
The missing next mathematical step is the stationary tiled potential and its
exact `hU4` conversion. This package does not prove `hU4`, `hN2`, `hN4`,
`celiso`, `fairDefect <= 1`, or a physical response asymptotic.

Its supplied full-root import audit makes ten public signature checks and six
axiom reports; its two defining-module libraries and client separately check
54 declarations, including local instances and private normal-equation helpers.
The complete direct replay therefore covered 60 permitted axiom reports, not
only six public declarations.

## Cumulative raw/normalized comparison

`RawCumulativePhysicalComparison` extends the previously accepted single-band
multiplicity comparison. On a common finite good cylinder, marks active at
distinct native dyadic levels cannot lie in one physical component, because
the physical component has one radius. Coherent physical signs therefore make
all raw cross-level sign averages zero, including duplicate marks. The raw
cross covariance and its checkerboard-phase version then follow using the
explicit `E3PhysicalComponentSignInput D` and stationarity. The corresponding
normalized cross covariance uses the existing E3 bridge.

Expanding the entire finite double sum, with integrability proved for each
band product, gives for every finite cutoff and every ordered pair of faces:
$$ M^{raw}_{N,xy}-M^{normalized}_{N,xy}
 =\sum_{m\le N}∫\texttt{physicalMultiplicityMomentExcess}\;m
    (x-\mathrm{anchor}(\sigma),\ y-\mathrm{anchor}(\sigma)).$$
The result is not achieved by dropping cross terms. The diagonal excesses are
nonnegative at coincident faces, so cumulative normalized second moments are
dominated by raw second moments under E3 and almost-sure finiteness. No
matrix/response ordering or universal raw/normalized ratio follows.

The actual saturated dyadic fields assemble into a bounded covariant
`cumulativeRawPhaseField`; the one-copy sum is definitionally the canonical
`cumulativeNormalizedPhaseField`. At the four-mark defect's actual positive
level, band uniqueness kills every lower-level term. This produces the exact
finite cylinder sign-average `cumulative raw = 16 * cumulative normalized` and
strict excess. It is not plane-law statistics, a response ratio or a proof of
E3 itself.

`RawCumulativePhysicalComparisonAudit` checks all 26 new declarations and
their axiom reports.

## Joint-carrier omitted-increment budget

`NativePhaseAugmentedN2DyadicBudget` defines the three-face forcing amplitude
on the **literal full-height-minus-cutoff increments** on `Environment × Phase`.
The south, west and diagonal `L^2` elements have representatives on one event
under `law D = D.π.prod phaseLaw`. Their norms identify the original native
phase complex tails, with the retained factor two for phase-anchor transport.
The resulting `N2` budget, general rate scale and common-dyadic-cutoff theorem
preserve the true product-law carrier and the inherited exponent/radius/scale
assumptions.

At that same canonical cutoff and dictionary, the package also records the
pre-existing phase `N4` budget. It does **not** invent a new joint-carrier
`L^4` construction or a massive/primal response bound. The balanced-plane
client keeps its plane-limit and crossing/radius hypotheses. Its explicit
`β=26`, positive band three, `r=s=2`, `d=0` example verifies both rate-scale
inequalities by `8 ≤ 8` and positivity of the fourth budget constant, not a
nonzero physical tail or a logarithmic response. There are twelve fully
checked declarations in its complete-root audit.

## Whole residual future and exact rate-two increments

`WholeResidualStrongMarkov` proves the whole future where the earlier clock
reduction had left it external. For independent measurable exponential gaps, it
separates the strict prefix, current arrival and straddling gap from all later
coordinates. An unnormalized renewal-cylinder identity preserves the true
exp(-rate) overshoot and factors arbitrary finite later-gap events. Finite-tail
triple laws then yield the full independent exponential product law for
`postStraddleGap`, by `Measure.eq_infinitePi` on finite product cylinders.
Finite restrictions similarly extend, using `IndepFun.indepFun_process`, to
independence of the entire residual from the complete strict gap prefix. The
zero/later residual coordinates and (possibly zero) start of the generic time
are handled explicitly.

For the literal rate-two canonical clock,
`rateTwo_wholeResidual_conditional_package` discharges both named hypotheses
used by `ConditionalResidualIncrement` at every positive-time straddle.
Consequently `hasLaw_rateTwo_count_sub` proves
$$N_t-N_s \sim \operatorname{Po}(2(t-s)),\qquad 0<s\le t,$$
and `rateTwo_conditional_increment_law_and_gapPrefix_indep` gives both the
conditional Poisson law and independence from the strict gap prefix at every
straddle event. Positive stratum mass is the existing theorem, not assumed or
inferred from an energy bound. Equal endpoints are allowed.

A client on the actual canonical clock proves `N_3-N_1 ∼ Po(4)` and a
nonzero-index second-straddle whole-future/prefix package. The complete-root
audit checks all thirteen public library/client declarations. This is still
**not** multi-interval independent increments, an optional stopping result, or
independence from the real clock/choice path prefix. It proves no QIP or
physical-response statement.

## Verification and reproducibility

All four original reproduction scripts passed under Lean 4.33.1 and the pinned
Mathlib revision. Canonical integration preserved each proof statement and
rewrote only the member import paths/comments needed by the library structure.
The clock audit was rebuilt with the full root and all thirteen public
signatures; the first coordinator wrapper's missing namespace context was
fixed and only the wrapper re-elaborated, not used as a substitute for member
checks.

The nine canonical modules and their aggregate were compiled with all four
root audits. A later full dependency-aware proof gate verified **1372 local
Lean sources** and **882 registered audits**, with **22,612 permitted axiom
groups** and **348 axiom-free declaration reports**. Only `propext`,
`Classical.choice` and `Quot.sound` occur in audited declarations. The
before/after frozen-input fingerprint was
`95d89af5f9ff3c62d982b7fd1d0272c007333f854394da4b9fcf3e50d01a178c`.
Build plus audit took 1102 seconds. Thirteen nonfatal deprecation/linter
warnings are recorded separately from proof failures.

The complete gate compiled the two clock modules and the aggregate, using
1369 verified cached modules. All seven other new modules had been compiled in
the preceding compatible canonical integration. This is incremental,
cache-assisted validation of local fragments, not a from-empty rebuild or a
count of newly completed paper theorems.

See `BUILD_1372_dependency_aware.log`, `verification/run-1372.log`,
`verification/final-1372-gate.json`, `verification/source-1372-scan.txt` and
`SMWZ7AI10_INTEGRATION.sha256`. The unrelated modified
`verification/IntegratedAudit.log` is outside this package manifest.

## Remaining work

The next required steps are the genuine tiled `U4` interface, the direct
bounded/phase primal-dual response, the actual mean-cell consequences of the
cumulative multiplicity error, and ordered multi-interval clock increment
independence. Full changing-scale `celiso/celshort/celwide/celall`, E1, physical
response, tightness, QIP, `MainMomentStatement` and `thm:main` remain open.
