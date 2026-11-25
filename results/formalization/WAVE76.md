# Wave 76: interval laws, grid covariation and path evaluations

This checkpoint integrates the seven accepted submissions of `smwvgcanz` and a
late, independently reviewed m2 artifact. The accepted board had **seven
fragments**; m2 did not submit before its run ended and has **no member verdict**.
Its proof was checked separately by the coordinator before integration and is
recorded as a coordinator-reviewed artifact, not as an eighth accepted swarm
solution.

The checked scope is **746 local modules / 542 registered audits / 675 aggregate
imports / 938 artifacts** (746 ordinary `.olean` files and 192 sidecars). There
are **9,138 permitted axiom groups**, **43 axiom-free declarations**, and **46
new declarations**. The new exports occur once in their per-module audits and
once in the integrated probe set, adding **92 groups** and 46 integrated probes
(the integrated total is 281). Sources and the full root audit sweep have no
Lean warnings or errors. Only `propext`, `Classical.choice` and `Quot.sound`
occur.

**The literal `qip`, conditional QIP and `MainMomentStatement` remain unproved.**
A compiled aggregate and solved fragment board are not proof of these targets.
General positive-time J1 strong measurability, normalized continuous brackets,
tightness, physical small-mass response and full output/statistical laws remain
open.

## A — Finite natural-number disjoint interval laws

`Probability/CanonicalNatDisjointIntervalLaw.lean`, from **m4**, supplies six
theorems for the actual canonical count. A private measurable retract
`ENNReal → Nat` is correct on every natural cast. On the full-measure
`GoodRateTwoGaps` event, the native point-measure interval mass is exactly that
cast of the truncated natural count increment. No finiteness value is assigned
on bad paths.

For arbitrary finite families of pairwise-disjoint `Ioc` intervals, the module
proves mutual independence, the `Measure.pi` map law and its `HasLaw` packaging.
Each marginal is Poisson with rate `2(b_i-a_i)`. Ordered pair and fixed-lag
specializations give the literal product `Po(2δ) × Po(2δ)`, including touching
or empty intervals. This does not rediscover global independent increments or
prove generalized Borel PPP, spatial-future, stopped-time or tightness statements.

## B — Finite-cell unit-centred mass transport

`Analysis/FiniteCellUnitSlitTransport.lean`, from **m6**, adds seven declarations.
It computes the two-mass transport coefficient as
`(1+ν⁻¹)(Eν+E1)`. On `[1/2,3/2]`, the coefficient is at most `9 E1`.
The native rectangular datum is norm-preserving. Under `|h x|≤δ`, the actual
stream estimate gives `E1 ≤ (2+8δ²)‖Q‖²`, hence

```text
|A_ν[i,j] − A_1[i,j]| ≤ 9 (2+8δ²) |ν−1|.
```

Polarization includes diagonal entries. A capped window derives both the mass
slit and the prescribed entry error `ε`. This deterministic nearest-unit transport
does not prove focal-slit smallness, a scalar/identity coarse matrix, Moser or
scale-uniform statistics, or the original coefficient-one physical response.

## C — Actual normalized scalar grid compensation

`Probability/FiniteGridNormalizedCompensatedSquare.lean`, from **m8**, adds three
declarations. It identifies the conditional square of the actual
`realizedCorrectedVectorIncrement` with the conditional difference of squared
observations on the sampled natural filtration. The cumulative conditional
quadratic variation is AE-equal to Doob `predictablePart`, and the square minus
this literal variation is a genuine martingale. Existing path martingale and
finite-time `MemLp 2` results discharge every premise; no extra `a≠0` assumption
is added. This is fixed discrete grid Doob compensation, not continuous-time
bracket or mesh convergence.

## D — Scaled-path evaluations and boundary-case J1 measurability

`Probability/ScaledSquareIceEvaluationMeasurability.lean`, from **m1**, supplies
13 declarations. At every clock/skeleton sample, including the regular fallback,
a nonnegative-time continuous state is the skeleton at the realized count.
Consequently every scaled-path coordinate is measurable and Euclidean-strongly
measurable. The full trajectory is measurable only in the ordinary product
sigma-algebra, not by identified J1 Borel algebra.

The module proves an exact annealed bounded-test expectation mixture for finite
evaluation vectors without the `hpath` premise. This is a fixed-`T` identity,
not an annealed finite-dimensional convergence theorem. The actual
`CadlagInterval`/J1-valued map is strongly measurable for `U=0` (all `T`) and
`T=0` (all `U`), where it is constant in the sample. Positive-`U,T` J1 Borel
generation, separable-range or finite approximation remains unresolved. In
particular this does not discharge the general `hpath` premise in
`annealedLocalJ1Convergence_of_ae_quenched`, nor prove QIP.

## E — Late two-successor walker cross-moment

`Probability/RealTimeWalkerTwoStepCrossMoment.lean`, from **m2**, has one
theorem on the actual positive straddle `s>0`. For raw completed-jump innovations
`Iₖ` it proves

```text
E[I_(a+1) conj(I_(a+2)) | realTimePast a] = 0
```

almost everywhere after conditioning on `quenchedStraddle s (a+1)`.
The strict past and straddle are measurable for the completed history through
`a+1`, where the later innovation is centred. Conjugation, `L²` product
integrability, adapted-factor pullout and set-integral uniqueness are checked;
the age--drift term of the first innovation is untouched. This uses neither
spatial iid restart nor arbitrary event-wise tower preservation. It establishes
a two-successor finite-stratum cross-moment, not normalized covariance,
walker elimination, continuous brackets or tightness. It is not an accepted
member submission; independent source/audit/client/aggregate reproduction and
the integrated root audit establish only the bounded theorem stated above.

## F — Original adaptive good-event conditional PMF

`Probability/RaySpinkaAdaptiveOriginalGoodLaw.lean`, from **m3**, adds five
exports. It filters the actual original reveal-empty adaptive pair law on its
explicit four-pair good event, after exhibiting a good pair in its support.
The native `4/N²` event mass and exact original point mass give conditional
point mass exactly `1/4` on every retained pair and zero off the event.
The literal `originalDiamondSplicedCentre` on each ordered donor pair gives the
fair two-point law on `{2,-2}` via the uniform Bool pushforward.

The proof preserves original fibres, filter normalization and dependent
fallback/assigned-height branches. It says nothing about the off-event centre,
full common-zero success law, unconditional output, interior support or nested
mixing. Only tiny `ZMod` decisions use ordinary `decide`.

## G — Weighted finite-family component-radius moments

`Components/ComponentRadiusWeightedFamilyMoments.lean`, from **m5**, has four
exports. From exactly one stationary odd-seed DKKLM tail, with `C≥0` and
`0<q<β`, every nonnegative weighted finite family has bound

```text
∫⁻ weighted-radius-moment ≤ ofReal ((Σw) * componentRadiusRealMomentBound C β q).
```

When `0<Σw`, the weighted finite-family mean has the common per-seed bound.
No independence, disjointness or collision-free assumption is needed.
`ENNReal.rpow` retains infinite components honestly; no `toReal ⊤=0` substitution
is made. This is not an infinite-family sum, component count/tail theorem,
cell statistic or proof of the underlying DKKLM tail.

## H — Real two-process grid covariation

`Probability/FiniteGridCompensatedProduct.lean`, from **m7**, has seven exports.
For two square-integrable martingales on the same discrete filtration, it takes
the cumulative conditional product of increments and proves

```text
E[ΔX ΔY | past] = E[X'Y' − XY | past]
```

almost everywhere. Product integrability is established, adapted left and right
factors are separately pulled out, and only their centred cross terms vanish.
The compensator is AE-equal to Doob `predictablePart`, so the product minus this
conditional covariation is a martingale.

The construction is instantiated for arbitrary `L,K,i,j` observations of the
actual normalized corrected path on one grid. Its successor formula preserves
both literal normalized increment factors and its mixed compensated product is
a martingale. This supplies off-diagonal as well as diagonal real entries, not
an identity covariance, continuous bracket or FCLT.

## Verification and performance

Every candidate was read for statement meaning and independently replayed.
Native modules, exact full-`@ #check`s, `#print axioms`, clients and candidate
aggregates passed. The coordinator replay logs are
`.scratch/review-smwvgcanz/m1.log` through `m8.log`. This was candidate-level,
cache-assisted checking, not a substitute for the root pipeline.

The integrated pipeline was
`TMPDIR="$PWD/.scratch/tmp" python3 scripts/build_square_ice.py --incremental`,
then `python3 scripts/verify_square_ice_additions.py`. The root log
`BUILD_746.log` shows the eight new modules and aggregate freshly elaborated;
unchanged baseline modules reused their checked artifacts. No from-empty
rebuild is claimed. `verification/run-746.log` records the serial 542-audit
sweep, with the final verified count and only the three standard axioms.

`verify_square_ice_additions.py` now accepts `--jobs N`, using two workers by
default and preserving `--jobs 1` as serial mode. It keeps registration-order
combined output and independent per-file logs. The complete two-worker sweep
passed in 653.14 seconds; all 542 individual logs and its combined body are
byte-identical to the saved serial sweep. See
`PERFORMANCE_AUDIT_JOBS.md` and `verification/run-746-jobs2.log`. This changes
scheduling, not any proof term, declaration, hypothesis or dependency pin.

The immutable integrity records are
`verification/wave76-sources-and-audits.sha256` and
`verification/run-746-checkpoint.sha256`. No GitHub push or synchronization was
performed after the earlier one-time Wave 74 operation.
