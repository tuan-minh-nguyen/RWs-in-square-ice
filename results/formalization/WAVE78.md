# Wave 78: measurable step paths, jump dictionaries and terminal moments

This checkpoint integrates **seven accepted `smwvjv4at` submissions** and the
late, independently reviewed m2 artifact. The latter direction ended without a
member submission, so it is **not** counted as an eighth accepted swarm result.
The coordinator read its complete proof and independently reran its reproduction
before integration.

The checked root scope is **762 local modules / 558 registered audits / 691
aggregate imports / 954 artifacts** (762 ordinary `.olean` files and 192
sidecars). There are **9,370 permitted axiom groups**, **43 axiom-free declarations**, and **68 new exports**. Each new export occurs in its direct
module audit and in the integrated probes, increasing those probes to **397**
and adding 136 groups overall. All root sources and the complete audit output
have zero Lean warnings/errors. Only `propext`, `Classical.choice` and
`Quot.sound` occur.

**Literal `qip`, conditional QIP and `MainMomentStatement` remain unproved.**
The accepted-fragment board state does not change this. In particular, general
positive-time J1 strong measurability, normalized continuous brackets,
unconditional terminal covariance convergence, tightness, full Ray–Spinka
mixing and physical small-mass response are still open.

## A — Actual finite-grid càdlàg step paths (`m1`, accepted)

`Probability/ScaledSquareIceStepApproximants.lean` has 13 exports. A finite
vector produces a genuine bounded-horizon `CadlagInterval` through the regular
jump-clock construction. The identity time change proves

```text
j1EDist (uniformGridStepPath v) (uniformGridStepPath w)
  ≤ ∑ k, boundedEDist (v k) (w k).
```

Consequently finite-data path formation is continuous in the literal J1
topology. For every `U,T,δ>0,N,a,start`, `scaledSquareIceGridStepPath` really
samples `scaledSquareIcePath`, retains every clock/fallback branch, and is
`StronglyMeasurable`. `stronglyMeasurable_scaledSquareIcePath_of_tendsto_gridStep`
reduces full-path measurability to the **explicitly retained** pointwise J1
convergence premise `hconv` for a supplied mesh sequence.

No such convergence is proved. The theorem does not identify J1 Borel and
product sigma algebras, does not assert general positive-time `hpath`, and does
not establish pathwise-uniform approximation, tightness or an FCLT.

## B — Actual corrected right-continuity (late `m2`; no member verdict)

The independently reviewed late artifact
`Probability/JointCorrectedRightContinuity.lean` proves three declarations:
pathwise right-continuity gives `TendstoInMeasure` for the literal joint
corrected vector; for an actual real continuous-linear observation of a shifted
corrected increment, the `eLpNorm ... 2` of the right-time difference tends to
zero; and that observation also converges in measure on `𝓝[>] t`.

The L2 proof uses the Wave 77 maximal estimate on `[0,t+1]` as a true integrable
dominator and ENNReal dominated convergence, not a new UI or higher-moment
premise. It does **not** establish right-continuity of the literal joint
natural filtration, nor construct a strongly adapted càdlàg modification. It
is not a joint-vector L2 theorem, path-valued strong-measurability result,
bracket, tightness or QIP statement.

## C — Exact arrival and discontinuity dictionary (`m3`, accepted)

`Probability/CorrectedArrivalJumpDictionary.lean` exports 11 declarations.
`JumpClock.arrivalIocEnum s t` is an explicit strictly monotone
`Fin (count t - count s)` enumeration whose range is exactly the arrivals in
`(s,t]`, including the endpoint convention and arbitrary unordered times.
On `GoodRateTwoGaps` the range uses literal exponential partial sums. Realized
arrival times and fixed-window arrival events are globally measurable,
including the regular fallback.

For the actual corrected vector path with explicit `Continuous H`, public
`Function.leftLim` formulas identify all left discontinuities with the image
of arrivals having nonzero corrected jumps. Zero jumps are correctly absent.
Existence of such a discontinuity in `(s,t]` is therefore a measurable
countable union on clock samples; a good-fibre partial-sum description follows.

This is not a stopping theorem, spatial-future independence result, path-valued
strong-measurability proof, filtration modification, bracket or tightness
argument. `Continuous H` is retained.

## D — Two-step finite-cell defect recurrence (`m4`, accepted)

`Analysis/CellJoinedEnergyTwoStepRecurrence.lean` has three exports. Writing
`E_k = bondHalfPowerSum U k b f`, `Q_k = bondShiftLowerMoment U k b f` and
`c_k = 4 k² β²`, adding the Wave 77 inequalities at two successive steps gives

```text
E_(n+2) + (1 + c_(n+2)) E_(n+1) + c_(n+1) E_n
  ≤ 2 c_(n+2) Q_(n+2) + 2 c_(n+1) Q_(n+1).
```

The general version keeps both possibly distinct source fields, the common
source bound, nonnegative off-diagonal entries, zero row sums, weighted zero
column sums, both bond dictionaries and both signed Euler-source identities.
The joined-generator specialization and ordered Dirichlet form preserve the
actual weights and boundary copies; the latter has factor 16 on the right.

No previous energy or endpoint moment is discarded. There is no recurrence cap,
uniform closure, Moser/Sobolev limit, source construction, statistic, focal-slit
or physical-response conclusion.

## E — Deterministic cutoffs with L2-sup error (`m5`, accepted)

`Probability/NormalizedContinuousRealObservationCutoff.lean` exports the
actual scalar observation, its explicit `min r t` stopped version and three
theorems. Every stopped path is right-continuous. For `t≤r` and every horizon
`T`, the whole-horizon squared-sup error satisfies

```text
∫⁻ (⨆ u ≤ T, ofReal ‖Y_r(u)-Y_t(u)‖²)
  ≤ 4 * ofReal (∫ (correctedIncrement t r)²).
```

The pointwise cases before `t`, between `t,r`, and after `r` reduce to the
exact Wave 77 maximal estimate. When `t<r_n≤t+1` and `r_n→t`, pathwise
right-continuity plus dominated convergence with an integrable
countable-supremum dominator makes the terminal moment tend to zero, hence
these whole-horizon L2-sup errors tend to zero. A direct reciprocal-cutoff
client checks admissibility.

This is not pathwise-uniform convergence, J1 approximation, a simple-step
construction, an oscillation modulus, path-valued strong measurability,
normalized bracket, tightness or an FCLT.

## F — Genuine derivative of the coarse quadratic (`m6`, accepted)

`Analysis/FiniteCellCoarseMassDerivative.lean` exports the positive-mass
coarse function with an explicit zero fallback off `ν>0`, a two-sided
`HasDerivAt` at mass one, and its literal rectangular specialization. If `X₁`
is the unit-mass primal minimizer, `F₁=fst X₁` and `J₁=snd X₁`, then

```text
d/dν ⟨Q, coarseOperator ν … Q⟩ |_(ν=1) = ‖F₁‖² - ‖J₁-KF₁‖².
```

The sign is potential minus raw residual, as forced by
`ν‖F‖²+ν⁻¹‖J-KF‖²`. The exact variational gap plus unit transport forces
potential and residual convergence; affine competitors squeeze left and right
slopes without assuming minimizer differentiability. This is not a derivative
near zero or arbitrary-mass package, scalarity/isotropy statement, coarse
identity, focal-slit estimate or physical small-mass response.

## G — Annealed terminal product moments (`m7`, accepted)

`Probability/QuenchedJ1AnnealedEndpointMoments.lean` has 11 exports. The exact
Wave 77 annealed joint-endpoint distribution transport maps to terminal
coordinate products. For every nonnegative clipping radius, hard-clipped
expectations converge to the explicit bounded Brownian clipped integral under
the same retained AE-quenched local-J1 premise. No whole-path `hpath` premise
is introduced.

`integral_standardBrownianTerminalCross` evaluates the terminal product to
`if i=j then U else 0` from standard Gaussian covariance and integrability.
A native scalar Vitali proof chooses a common cutoff, estimates source and
limit tails, and upgrades distribution convergence to genuine expectation
convergence given `UniformIntegrable ... 1` and limit integrability. The
square-ice terminal covariance limit therefore holds under that **explicit**
terminal-product UI premise, or under integrability of every product square
plus one uniform second-moment bound. A diagonal premise is a fourth-moment
condition on the terminal coordinate.

Those premises are not discharged. Wave 77 maximal-L2 is not used as a false
substitute for fourth moments. There is no unconditional normalized physical
covariance/bracket, corrector-removal, tightness, QIP or moment-target claim.

## H — Full interior output vector law (`m8`, accepted)

`Probability/RaySpinkaAdaptiveOriginalGoodFullVector.lean` has 19 exports.
`OriginalDiamondInterior → ℤ` records every point of `diamond 2`, not just the
centre and east coordinate. On the named four-pair good event, the literal
first output vector equals the second donor everywhere, retaining the original
fallback and compatibility branches.

The normalized good-pair PMF maps to a fair two-vector law on the full plus and
minus donor restrictions. Off-event pairs have zero mass, and the pointwise PMF
also handles possible vector equality. Centre, east and coupled centre/east
laws are genuine projections of this full-vector law; they are not obtained
by multiplying scalar marginals or asserting independence.

This is restricted to the four-pair event. No off-event output law, complete
common-zero success, nested mixing, full Ray–Spinka coupling, DKKLM input or
QIP conclusion is established.

## External source review and provenance

The fresh pre-wave GitHub review is recorded in
`.scratch/public-review/WAVE78_SOURCES.md`; complete exact bodies were inspected
before the board started. Two new source families were used within bounded
scopes:

- `cgarryZA/LevyStochCalc`, immutable commit
  `59d2f3a8da3b6bb807e595b26721177099622dc3`, Lean 4.32, Apache-2.0,
  Christian Garry. `Analysis/CadlagJumps.lean`, `Analysis/FiniteJumpSum.lean`,
  `Poisson/JumpTimes.lean` and `Martingale/CadlagModification.lean` were read
  in full. The explicit finite-window enumeration mechanism was natively
  re-elaborated in the new arrival dictionary with its source header retained.
  Other inspected bodies were inspection-only; right-continuous filtration
  hypotheses were not invented or discharged.
- `chenle02/LeanLevy`, commit
  `7e73fd9b23ad52956ec2756a815889a783131ce4`, Lean 4.32, **MIT**, LeanLevy
  Contributors. The complete `LeanLevy/Processes/Cadlag.lean` provided
  inspection-only step/locally-uniform cadlag mechanisms. No foreign import,
  proof hole, compiled artifact or inference to the actual uniform/J1 limit
  was used. Its licence is not confused with the Apache sources.

Earlier Remy, TauCeti and Percolation mechanisms retain their separate Wave 77
boundaries. No external `.olean`, dependency or toolchain change was made;
root remains Lean 4.33.1 with pinned Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`.

## Verification

Every accepted source was read for statement fidelity and fresh member
reproduction before its verdict, and the late m2 artifact had the same checks
without a board verdict. Coordinator logs are
`.scratch/review-smwvjv4at/m1.log` through `m8.log`, with
`m2-late.log` for its independent replay. Candidate aggregate clients were
compiled only as overlay checks; they never replaced the integrated pipeline.

After copying all eight sources, direct audits, aggregate registrations and all
68 integrated probes into the root, the coordinator ran:

```sh
TMPDIR="$PWD/.scratch/tmp" python3 scripts/build_square_ice.py --incremental
TMPDIR="$PWD/.scratch/tmp" python3 scripts/verify_square_ice_additions.py
```

The retained outputs are `BUILD_762.log` and `verification/run-762.log`.
All eight new sources and the root aggregate were freshly elaborated; eligible
baseline modules used checked cache. The complete **558/558** audit sweep
re-elaborated every baseline and new independent audit and scanned all **762**
sources. Its elapsed time is 659.60 seconds, with maximum recorded RSS
7,106,068 KiB; the combined build/audit command took about 693 seconds. This is
**not a from-empty-cache rebuild**. Integrity is recorded by
`verification/wave78-sources-and-audits.sha256` and
`verification/run-762-checkpoint.sha256`.
