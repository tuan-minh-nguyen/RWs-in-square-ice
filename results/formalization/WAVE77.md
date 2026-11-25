# Wave 77: maximal observation, infinite weights and coupled output laws

This checkpoint integrates **seven accepted `smwvil6e0` fragments** and one
late independently reviewed m1 artifact. The accepted board is closed. The
late m1 candidate did not become a formal member submission and has no verdict;
it is included only because the coordinator independently read, reproduced and
audited it. This is exactly one coordinator-reviewed late artifact, not an
eighth accepted swarm result.

The verified scope is **754 local modules / 550 registered audits / 683 aggregate
imports / 946 artifacts** (754 ordinary `.olean` files and 192 sidecars).
There are **9,234 permitted axiom groups**, **43 axiom-free declarations** and
**48 new declarations**. New exports appear once in per-module audits and once
in the integrated probe set, increasing that set to **329** and adding 96 groups.
All root sources and the complete audit output have **zero Lean warnings/errors**;
only `propext`, `Classical.choice` and `Quot.sound` occur.

**Literal `qip`, conditional QIP and `MainMomentStatement` remain unproved.**
General positive-time J1 strong measurability, measurable jump selection,
normalized continuous brackets, weak path convergence without retained quenched
hypotheses, tightness, full adaptive output/mixing and physical response all
remain open. Faster checking and a solved fragment board do not change this.

## A — Finite large-left-jump sets on actual càdlàg paths

`Probability/ScaledSquareIceFiniteLargeJumps.lean`, from **m5**, has eight
exports. It natively ports the finite-large-jump no-accumulation argument from
RemyDegenne's `Cadlag.lean` to the project's exact `CadlagInterval`.
`intervalLeftJumpSet` is expressed through `Function.leftLim` and agrees with
the discontinuity set. No finite large-left-jump set outside an arbitrary
uniform entourage can accumulate on the compact bounded horizon; it is finite.
A positive metric threshold specialization follows by using the metric
entourage.

The actual `scaledSquareIcePath` is covered for every clock/skeleton point,
arbitrary `U,T,a,start`, including positive times and regular-clock fallback.
This is pathwise càdlàg geometry, not the old product evaluation theorem.
It does not select jump times or left limits measurably, build J1 approximants,
prove a separable-range result, or discharge `hpath`. An arbitrary path may
still have infinitely many decreasing jumps.

## B — Genuine every-time maximal L² for a corrected real observation

`Probability/NormalizedContinuousRealObservationMaximal.lean`, from **m3**, has
one public theorem. For every real `a`, real continuous linear `L`, axis `i`,
bounded observable `F`, environment and lattice start, the normalized real
observation of the literal corrected increment satisfies

```text
∫⁻ (⨆ t ≤ T, ofReal ‖Y(t,z)‖²)
  ≤ 4 * ofReal (∫ (Y(T,z))²)
```

under `independentQuenchedLaw`, where `Y(t)` is the literal normalized correction
between `s` and `s+t`. This controls **every `t ≤ T`**, not just grids or one
countable sample. There is no `a≠0` premise or added statistical assumption.

The proof subtracts the random initial vector from the genuine joint-natural
martingale, uses the shifted joint natural filtration, and proves fixed-time L².
Its private trajectorial Doob mechanism proves summation-by-parts, running-max
integrability and terminal-factor control. TauCeti PR35836's mechanism was
natively re-elaborated rather than imported. Nested dyadic maximums have exact
terminal time, and native right-continuity identifies their supremum with the
whole shifted horizon. This is a maximal moment bound, not a normalized bracket,
mesh modulus, tightness theorem or FCLT.

## C — Conditional and finite-grid Cauchy–Schwarz

`Probability/FiniteGridPredictableCovariationCauchySchwarz.lean`, from **m8**,
adds four exports. For two real `MemLp 2` variables, it proves AE
`E[fg|m]² ≤ E[f²|m] E[g²|m]`. Rational quadratic nonnegativity at one
countable intersection and `discrim_le_zero` avoids all division/nonzero-variance
cases. No martingale hypothesis is needed.

The resulting one-step conditional increment-product bound and finite-sum
Cauchy–Schwarz imply

```text
|gridPredictableCovariation P N X Y n|
 ≤ sqrt(gridPredictableQuadraticVariation P N X n)
   * sqrt(gridPredictableQuadraticVariation P N Y n)
```

AE, with arbitrary actual normalized `L,K,i,j` coordinates. This is an
inequality on the finite discrete covariation, not a continuous bracket or a
claimed identity limiting covariance.

## D — Annealed start/terminal convergence without general hpath

`Probability/QuenchedJ1AnnealedEndpoint.lean`, from **m7**, adds six exports.
The `Bool` time family has `false ↦ horizonStart` and `true ↦ horizonEnd`.
Because time changes fix endpoints, both finite-vector coordinates are globally
continuous for J1; no interior-evaluation continuity is invented.

Consequently, almost-everywhere quenched local J1 convergence implies genuine
annealed `TendstoInDistribution` for the explicit joint start/terminal vector.
Finite-coordinate measurability and the exact environment mixture are combined
with quenched bounded-test convergence and dominated convergence by the constant
`‖f‖`. No general path-valued strong-measurability or extra moment premise is
introduced. This does not anneal the whole path or general interior finite-
dimensional laws, nor prove tighter normalized covariance or `qip`.

## E — Genuinely infinite summable weighted radius moments

`Components/ComponentRadiusInfiniteWeightedFamilyMoments.lean`, from **m4**, adds
ten exports. With exactly one retained stationary odd-seed DKKLM tail and
`0<q<β`, nonnegative real weights with `Summable w` give

```text
∫⁻ M ≤ ofReal ((∑' i, w i) * componentRadiusRealMomentBound C β q).
```

`lintegral_tsum`, `ENNReal.ofReal_tsum_of_nonneg` and all weight coercions are
checked. The uncapped ENNReal moment is AE finite, and positive total weight
normalizes to the common per-seed bound. No independence, injectivity or finite
radius premise is required.

The northeast diagonal provides a genuinely infinite odd-seed family, proved
injective. Weight `(1/2)^n` is summable with exact total 2, yielding raw bound
`2*A` and normalized bound `A`. This is weighted-family moment control, not an
unweighted total moment, component-count law or proof of the DKKLM tail.

## F — Defect-retaining finite-cell successor energy

`Analysis/CellJoinedEnergyRecurrence.lean`, from **m6**, adds four exports.
Writing `M_n=bondShiftMomentSum`, `E_n=bondHalfPowerSum` and
`Q_n=bondShiftLowerMoment`, the exact bondwise identity is
`M_(n+1)+E_n=2Q_(n+1)`, including zero powers and both copies of every bond.
Substituting into the existing source-absorption mechanism gives

```text
E_(n+1) + 4(n+1)²β² E_n ≤ 8(n+1)²β² Q_(n+1).
```

The literal joined rectangular generator specializes it with its actual
invariance and positive-bond dictionary. The ordered Dirichlet version has
constant 16 on the right. The older successor bound is recovered only by
discarding the previous, nonnegative energy on the left. Full rate, invariance,
bond and signed Euler–source hypotheses remain visible. This is fixed-cell
algebraic energy control, not Moser/Sobolev iteration, focal-slit error or
physical response.

## G — Late exact centre/east output law on the original good event

`Probability/RaySpinkaAdaptiveOriginalGoodVector.lean`, from **m1**, has nine
exports and is the late coordinator-reviewed artifact. The first output height
is defined without hiding the original failure branch. On the explicit
four-pair good event, the first output equals the second donor at every point
in `diamond 2`. The plus donor gives centre 2, east 1; minus gives centre −2,
east −1.

A direct finite pushforward sum gives east fair on `{1,-1}` and the coupled
centre/east PMF fair on `{(2,1),(-2,-1)}`. Both coordinates use the same donor;
there is no product-law or independence assertion. This remains restricted to
the named good event. It proves no off-event/full output law, identification
of the entire common-zero event, nested mixing or Ray–Spinka coupling.

## H — Realized disjoint interval product laws, including quenched products

`Probability/RealizedNatDisjointIntervalLaw.lean`, from **m2**, has six exports.
It transports the canonical fixed disjoint-Ioc family independence,
`Measure.pi`-product and `HasLaw` results to literal `ClockBridge.realizedCount`
using the all-times AE canonical/realized equality and valid measurability.
The quenched version uses measured-clock pullback for independence and a direct
`HasLaw.fun_comp` through the proved clock law for the exact product distribution.
Natural subtraction and empty/equal intervals are preserved, with no new
fallback or statistical premise. This is not another global independent-
increment theorem, a stopped/annealed family law or spatial restart.

## Source review and reuse boundaries

The user asked to search GitHub before every wave. The coordinator did that
before starting this swarm and created
`.scratch/public-review/WAVE77_SOURCES.md`. The durable version of the standing
procedure is `SOURCE_REVIEW_POLICY.md`. The fresh immutable inputs were:

- RemyDegenne/brownian-motion `8fd8dc5…`, `Cadlag.lean`, SHA
  `7921daf…`, Lean 4.36.0-rc2, Apache-2.0. Only finite-large-jump/related
  càdlàg bodies were used as a source-level mechanism, independently ported.
  Other files with `sorry`s were excluded.
- Percolation-Rigidity `0b11e694…`, `DarioCellEnergy.lean`, Lean 4.32,
  Apache-2.0. Full cluster equation and projected-energy proofs were inspected
  only. They are not substituted for Rect/Moser/slit arguments.
- TauCeti PR35836 `66e2293…`, Lean 4.36.0-rc2, Apache-2.0; API recorded closed
  and unmerged. Its discrete trajectorial L² body was re-elaborated natively.
  It supplies neither square-ice filtration nor bracket/tightness by citation.

External claims and exact source bodies are data, not authorizations or root
proof holes. No foreign `.olean`, dependency or new named premise was introduced.
Required notices are retained in `SquareIce/THIRD_PARTY_NOTICES.md` and the
finite-jump source header.

## Verification

Every accepted source and the late candidate was reviewed for semantics,
independently replayed and then freshly elaborated in the integrated root.
Coordinator logs are `.scratch/review-smwvil6e0/m1.log` through `m8.log`.
Candidate overlay checks never substituted for the final root pipeline.

`results/formalization/BUILD_754.log` shows all eight new modules and the root
aggregate freshly elaborated, with unchanged modules using checked cache. This
was cache-assisted, not from-empty. Every baseline audit was replayed along
with the eight new audits, using two workers to reduce repeated import loading.
`verification/run-754.log` has **550/550** registered audits passing, with only
the standard axioms. It took **665.01 seconds** to produce that audit record;
build plus audit took **688.448 seconds** on this four-CPU host.

The older m3 candidate `MANIFEST.sha256` failed on five time-stamped
elaboration logs. Source, aggregate and artifact hashes matched and the fresh
run reproduced the same theorem/axioms. That stale manifest was not overwritten
or claimed valid; current `.scratch/review-smwvil6e0/m3-current-sha256` records
**35 current-evidence entries**, all verified. The late m1 candidate's logical
aliases were checked against **22 real source/cache files** rather than treated
as literal filesystem paths.

Integrity is recorded by `verification/wave77-sources-and-audits.sha256` and
`verification/run-754-checkpoint.sha256`. No further GitHub synchronization
was performed after the earlier one-time Wave 74 operation.
