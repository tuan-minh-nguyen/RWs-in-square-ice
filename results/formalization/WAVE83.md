# Wave 83: bounded stopping, covariance, operators and finite laws

`smwvsfu4z` closed with **eight accepted native directions**. Every candidate
was read against its actual dependencies and independently reproduced before
acceptance. The full root now verifies **801 modules / 596 audits / 722+8 = 730
aggregate imports**. This remains a bounded formalization campaign, not a proof
of `thm:main`, conditional QIP, literal `qip` or `MainMomentStatement`.

## Eight verified directions

### A — Finite stopped-window families (`m1`)

`Probability/FiniteGridStoppedWindowUnion.lean` proves three theorems. Every
ordered pair of bounded random indices has its bracket-exceedance event
contained in the deterministic double union over `0 ≤ s ≤ r ≤ n`. Applying
the previously proved Lenglart estimate gives a finite-family bound:

`I.card * deterministicBracketProbabilityDoubleSum + I.card * ofReal(η₀/ε²)`.

The actual normalized-grid version keeps the genuine stopping/filtration and
bounded-observable hypotheses. The cardinality factors and all grid-value
union losses are explicit rather than hidden. No mesh-uniformity,
continuous-time Aldous control, common bracket or tightness follows.

### B — Arbitrary bounded stopping-time dyadic ceilings (`m6`)

`Probability/CorrectedNaturalDyadicCeiling.lean` has 31 audited declarations.
The finite dyadic floor/ceiling arithmetic proves order and grid-step bounds,
antitonicity, convergence and stopping-time preservation. For a bounded
`WithTop ℝ≥0` time, `untopA` is related back to the actual time only via its
finite bound: no ceiling-at-infinity property is asserted.

For every bounded corrected-natural stopping time `τ ≤ T`, the new constructor
packs its level-`n` ceiling into `CorrectedNaturalCountableStoppingTime` with
*common horizon `T+1`*. The ceilings dominate τ, decrease and tend pointwise
to τ, including the actual finite-grid hitting-time client. It does not prove
a stopped-path limit, fourth-moment extension, class DL or tightness.

The finite-NNReal body is adapted and natively re-elaborated from
`scottnarmstrong/MarkovProcess` commit
`2486404169c10c774164626503aba4ed7c1f0da5`, Apache 2.0, retaining Scott
Armstrong's notice and complete `LICENSE-MARKOVPROCESS`. The WithTop and actual
corrected-natural bridge is new. Proof status and normalizations were checked
separately from the upstream Lean 4.35 toolchain.

### C — Finite-family maximal fourth moments (`m4`)

`Probability/ContinuousCorrectedFiniteFamilyFourth.lean` proves eight
declarations in the actual continuous corrected process, unfinished current
included. If `s : Finset ℝ≥0` is nonempty, bounded above by one horizon T,
then its literal `Finset.sup'` coordinate norm has measurable fourth power,
dominated by the common terminal realized-Poisson/corrector/drift majorant.
Consequently its fourth moment has exactly `continuousCorrectedFourthMomentBudget`
on the right, with **no `s.card` factor**.

The normalized result divides both sides by `a^4` and deliberately retains the
ordinary inverse-zero convention, so no nonzero-`a` assumption is hidden.
The attained-maximum argument is genuinely finite. No uncountable-time or
stopping-time supremum, scale-uniform UI, growing-corrector bound or compactness
conclusion is asserted.

### D — Actual-grid Hermitian off-diagonal bound (`m7`)

`Probability/ContinuousNaturalGridHermitianOffDiagonal.lean` proves four
declarations. Almost everywhere:
- `C_ji = conj(C_ij)`;
- diagonal entries are real and nonnegative;
- `normSq C_ij ≤ 2 * Re(C_ii) * Re(C_jj)`;
- the same statement holds with the inverse-square normalized entries.

The proof expands the established Hermitian form at coefficients 1,i and
rational real/imaginary values. Rational density and nonnegative quadratic
discriminants bound both squared components. Multiplying by the nonnegative
square of the scale inverse proves the normalized form **including a = 0**.
This is an algebraic fixed-grid result, deliberately not a sharp phase
optimization, common continuous representative, Brownian bracket or qbrack
normalization.

### E — Raw first exit at canonical arrivals (`m3`)

`Probability/RawWalkFirstExitArrival.lean` has two theorems. On a good canonical
clock and under an explicitly supplied finite positive-radius exit witness,
arrival `n` advances the literal quenched path to skeleton state `n+1`. Hence
the first-exit index k has predecessor n: the path attains radius a at arrival
n, lies in the enlarged ball of radius a+1, and prior arrivals lie in the
original ball.

The realized count at arrival n is exactly n+1. The realized exit at arrival n
plus absence at every prior arrival is therefore equivalent to
`rawFirstExit = n+1`. The tests at radius 1/2 and unit gaps are non-vacuous.
Good gaps and finite hitting are hypotheses, not new existence proofs. There is
still no natural-filtration optional time, a.s. finite hitting or escape-rate
comparison.

### F — Smooth-axis raw and phase operator limits (`m2`)

`Analysis/RegularFejerOperatorApproximation.lean` proves ten declarations.
`firstAxisKernel K` is the one-frequency zero-second-fibre embedding on
`TwoIndex`, through `finTwoArrowEquiv ℤ`, not a periodization. It preserves
summability and the exact complete `ℓ¹` norm. The raw convolution operator
difference is bounded by the one-frequency coefficient-error tsum for each
supported `1 ≤ p`. The same-model phase-to-raw norm comparison applies to the
actual phase-series subtraction.

The smooth periodic Fejér error bound `D_N * quadraticTail` therefore controls
both real raw and supplied-model phase-series operator norms. Both operator
limits are proved in norm, with the limit explicitly the operator of the
axis-embedded summable limiting kernel. Summability, derivative witnesses,
chosen stationary model, and p≠0 are all retained. This is not a product-
symbol theorem, a nonsummable/sawtooth approximation, Mikhlin/CCW completion,
a physical small-mass response or a general phase-transference theorem.

### G — Exact strong-L1 obstruction (`m5`)

`InfiniteVolume/SingularReciprocalStrongL1Obstruction.lean` proves six
declarations. On the genuine counting-L¹ unit mass at zero, raw reciprocal
convolution is literally the complex reciprocal kernel, including its zero
diagonal. Restricting its norm series to positive integers gives the harmonic
series, so its output is not counting-L¹. Hence **no finite strong-(1,1)
constant** exists for the raw operator.

This coexists with the weak endpoint already verified: the same mass has
absolutely convergent rows and the same finite weak constant. Divergence is
absolute and is not an error in conditional/principal-value summation. It does
not make any two-dimensional or phase-operator inference.

### H — Horizontal-zero-winding normalized law (`m8`)

`SixVertexHorizontalZeroWindingLaw.lean` proves 14 declarations. Under an
explicit nonempty-horizontal-sector premise, `horizontalZeroWindingMeasure n`
is a normalized finite uniform probability law. Its inclusion pushforward is
exactly `uniformMeasure n` conditioned on `ZeroHorizontalWinding`. On every
even nonzero torus each real event probability is the event cardinality divided
by the literal `Z6Vn 1 n n (n/2)`.

The balanced subtype is equivalent to `ZeroWindingEnvironment n` by the
conjunction `Balanced ∧ ZeroHorizontalWinding`. Consequently the probability
of balance under the horizontal-first conditional law equals the both-zero
cardinality divided by the same source restricted partition function. The
positive-even checkerboard supplies the premise. An empty both-zero numerator
is permitted. This does not identify balancedness with half-filling, prove
the two conditionings interchangeable globally, or provide a full-plane/Gibbs
limit or height law.

## Reproducibility and large combined gate

The accepted reproducers retained baseline source/cache integrity, native
schema checks and standard-only direct/aggregate axiom reports, with fresh
modules and private absolute-symlink imports. All source, direct-audit and
licence files copied here are byte-identical to the selected member files;
`verification/wave83-sources-and-audits.sha256` contains the 17 hashes.
There are no modified member statements, foreign artifacts, new proof holes
or from-empty-cache claims.

The final root retains **993 artifacts** (801 ordinary oleans plus the 192
baseline sidecars), **718 integrated probes**, **10,013 permitted axiom-report
groups** and **43 axiom-free declarations**. Only `propext`, `Classical.choice`
and `Quot.sound` occur in the permitted reports. All 596 registered audits and
all 801 source scans passed. The exact reference logs are `BUILD_801.log` and
`verification/run-801.log`, with `verification/run-801-checkpoint.sha256`.
Unchanged baseline modules use the verified cache; all eight new sources and
the 730-import root aggregate are compiled by the checkpoint.

## What remains open

The new countable dyadic approximation is not a full arbitrary-stopping-time
path/moment theorem. The finite maximum has not yet been refined to all times.
The discrete union has not removed its cardinality loss. PSD off-diagonal
control is not covariance-limit control. Good-clock finite exits are not
natural-filtration stopping times. Smooth axis operators are not the required
singular multi-dimensional transfer. Vertical half-filling and both winding
constraints must not be conflated.

The native small-mass physical response and logarithmic moment gate, actual
changing-cell statistics and normalized jump errors, continuous-natural
predictable covariation, normalized bracket convergence, unbounded/growing
corrector control, tightness, Whitt/FCLT assembly and both principal targets
remain open.
