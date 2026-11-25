# Wave 79: positive-mass derivatives, graph normalization and endpoint control

This checkpoint integrates **seven accepted `smwvl006z` fragments**. The board's
`solved` label concerns these bounded directions only, not `qip`, conditional
QIP or `MainMomentStatement`. The actual-clock finite-arrival direction did not
submit a solution and is explicitly incomplete. Its generic knot/reparametrization
work was not promoted into an eighth accepted artifact.

The checked root has **769 local modules, 565 registered audits, 698 aggregate
imports and 961 artifacts** (769 ordinary `.olean` files and 192 sidecars).
There are **53 new declarations**, **9,476 permitted axiom groups**, **43
axiom-free declarations**, and **450 integrated probes**. Every new export
appears in its direct audit and the integrated probe set, adding 106 groups.
Only `propext`, `Classical.choice` and `Quot.sound` occur, with zero Lean
warnings/errors in the complete record.

## A — One interior jump with an exact time change (`m7`, accepted)

`Probability/CadlagSingleJumpTimeChange.lean` has ten exports. A two-piece
affine, continuous, strictly increasing and surjective map on the bounded
horizon sends the interior knot `p` to `q` and fixes both endpoints. Its uniform
time distortion is at most `ofReal |q-p|`. After that reparametrization, the
one-jump path error is bounded by the maximum of the left/right errors, giving

```text
j1EDist (singleJumpPath p l r) (singleJumpPath q l' r')
  ≤ max (ofReal |q-p|) (max (boundedEDist l l') (boundedEDist r r')).
```

Equal values give genuine J1 convergence from convergence of interior jump
times. All four interior inequalities are explicit hypotheses. No identification
with `sampledGridStepPath`, multi-knot collision estimate, infinite-shrinking-
jump approximation, general `hconv`/positive-time `hpath` or QIP is proved.

## B — Actual-clock path measurability (`m2`: unfinished, not accepted)

The finite-arrival direction ended without a submission or a complete package.
Its private knot/ramp draft and two generic public reparametrization declarations
remain on disk at `.ultramath/smwvl006z/m2/`. They are not an explicit finite-
arrival step-path dictionary, model count-fibre strong-measurability result,
infinite-jump approximation or `hpath`, and are **not integrated or counted**
in the totals above. This route must be completed rather than relabeling those
general lemmas as an accepted fragment. m7's separate interior-one-knot result
does not repair the missing model/count/multi-knot argument.

## C — Genuine corrected-vector L2 right-continuity (`m4`, accepted)

`Probability/JointCorrectedVectorRightContinuity.lean` has two theorems. The
literal corrected-vector increment and the full corrected-vector process in
`EuclideanSpace ℂ Axis` have `eLpNorm`-2 tending to zero along `𝓝[>] t`.
The `PiLp.single` decomposition plus real/imaginary triangle bounds reduces
the vector estimate to a finite coordinate sum; the Wave 78 scalar theorem
is used only at `a=1` with `Complex.reCLM/imCLM`. No new moment, UI or
independence premise is introduced, and no filtration right-continuity,
modified cadlag process, bracket formula, tightness or FCLT is asserted.

## D — Arbitrary-positive-mass coarse derivative (`m6`, accepted)

`Analysis/FiniteCellCoarsePositiveMassDerivative.lean` proves, for the actual
minimizer components `F,J` at every `ν₀>0`,

```text
HasDerivAt coarseQuadraticAtUnitExtension
  (‖F‖² - (ν₀²)⁻¹ * ‖J - K F‖²) ν₀,
```

plus the literal rectangular specialization. The exact general two-mass
variational gap forces continuity of potential and residual; affine competitors
squeeze both one-sided slopes. There is no assumption of minimizer
differentiability, scalarity, isotropy, a derivative at zero, operator-norm
or matrix derivative, focal-slit smallness, physical small-mass asymptotic or
principal-target completion.

## E — Raw fourth moments and the exact remaining UI gate (`m1`, accepted)

`Probability/QuenchedJ1AnnealedEndpointFourth.lean` has ten exports. The rate-
two Poisson moment is computed exactly:

```text
E[N(t)^4] = (2t)^4 + 6(2t)^3 + 7(2t)^2 + 2t.
```

It transports to the literal realized count, including the regular fallback.
For the actual terminal coordinate product, every sample obeys

```text
‖annealedTerminalCross‖² ≤ paperSpatialScale⁻¹^4 * N_(T*U)^4,
```

including `T=0`. The paper denominator version is
`P(TU)/(T*sbar(sqrt T))²`; every terminal product square is integrable.
A client of Wave 78's covariance theorem additionally assumes the retained
AE-quenched J1 premise, `0≤S` and an explicit uniform raw-count scale bound.

That uniform bound is not proved: the leading term is
`16 U^4 T^2/sbar(sqrt T)^2`. Finite fourth moments alone do not give product
UI. No physical-sbar growth, sharpened cancellation, unconditional normalized
covariance, normalized bracket, tightness or moment-target result is claimed.

## F — Joined-cell Poincare and localized moments (`m3`, accepted)

`Analysis/CellJoinedDirichletPoincare.lean` has six exports. It proves the
exact ordered/once-per-bond normalization and, for `JoinedZeroBoundary f`,

```text
orderedVertexMoment (joinedWeight U) f
  ≤ m²/2 * orderedDirichletEnergy (joinedConductance U) f.
```

The actual unequal weights, doubled boundary masses and both rectangular copies
are retained. Applying the native horizontal-path Poincare proof separately on
both copies produces the factor `m²/2`. With the native positive-conductance
cutoff-jump bound, a signed graph source equation and vanishing of `ηf` on the
common boundary (not an invalid requirement on `f` itself),

```text
M(ηf) ≤ m² * ∑ Sη²f + 4m²δ²M(f).
```

The literal shifted-power specialization is included. No source is discarded,
made positive by assumption or instantiated to the actual nonzero-stream cell;
no general Moser iteration, uniform maximum bound, cell statistic, focal-slit
or physical-response result follows.

## G — Unconditioned finite-diamond donor/output law (`m8`, accepted)

`Probability/RaySpinkaAdaptiveOriginalOutputVector.lean` has 13 exports. Every
literal `diamondSampledHeight` is the height of an adaptive fibre, including
an incompatible colouring's explicit regular plus-fibre fallback. The already
proved universal zero-circuit certificate therefore makes the subsequent
`splice failure` branch unreachable **in this sampled-height model**.

The literal common-zero-loop flag has outer measure one. Every full interior
first output vector equals its second donor, and the unconditioned PMF is the
uniform second-donor pushforward, with exact finite sums over possibly equal
vectors. The earlier regular height-sampling fallback still operates. No claim
is made that the unconditioned law is Wave 78's conditional fair two-point law,
nor that arbitrary height assignments, adaptive nested regions or separated
regions couple. No coordinate independence or global Ray–Spinka mixing follows.

The coordinator's task suggestion that the splice failure branch necessarily
operates off the four-pair good event was mistaken for this concrete model.
The submitted source corrected that framing by comparing the two different
fallbacks; this is a local wrapper correction, not a new general coupling result.

## H — An endpoint-flat concrete Fourier band (`m5`, accepted)

`Analysis/SingularSawtoothBand.lean` has ten exports multiplying the literal
affine sawtooth on the fundamental period by `x³(1-x)³`. It gives exact product-
rule first/second derivative witnesses and global second-derivative continuity.
The endpoint value and derivative compatibility yields two integrations by parts:
`‖D2‖≤54π` on `uIcc 0 1` and, for nonzero integer `n`,

```text
‖periodicKernel smoothSawtoothBand n‖ ≤ 54π/(2π|n|)².
```

Summability follows from the genuine integer quadratic series. The function is
nonzero at `1/4`. This is not global periodic C² smoothing of the original
sawtooth at integer jumps, a dyadic-band or Schwartz periodization theorem,
continuous-to-discrete multiplier transference, general Mikhlin, augmented CCW,
actual massive-symbol `Lᵖ` estimate or QIP completion.

## Source inspection and native-use boundary

The coordinator performed fresh public GitHub searches before starting this
wave and recorded `.scratch/public-review/WAVE79_SOURCES.md` and exact hashes
under `wave79/`. Two actual immutable sources were read completely and remained
inspection-only for these seven native modules:

- `facebookresearch/atlas-lean`, `686c8b885d3a9b48fd60a85e14ed4d1e22a9cc5e`,
  Lean 4.36, Meta/Apache-2.0 with its additional initial licence statement
  preserved. `MathlibExt/Probability/Martingale/FunctionalCLT.lean`, SHA-256
  `9d997af1692691e6aa0d1d6da490feaa64abc09511976ec256cb0723c09c5505`.
  Its finite-step, Slutsky and continuous-to-J1 transfer mechanisms were checked
  in full. It still explicitly leaves separability, Billingsley completeness
  and Borel=projection unproved; it does not discharge `hpath`, the actual
  interval topology or corrected square-ice martingales.
- `TauCetiProject/TauCeti`, `99132078e53b2537807e50bd1835ab67c46ed3e4`,
  Lean 4.37-rc1, The Tau Ceti contributors, Apache-2.0.
  `Analysis/Fourier/MihlinHormander.lean`, SHA-256
  `88992146b89f1dfced05c14fddd3e720cf649e4a1625f5c89bc588e729bc8750`,
  and `Analysis/Distribution/Sobolev.lean`, SHA-256
  `6336a8c6a46b3f5252704906c1028f750d90709d3ff45e37843da0ef7bb96412`.
  The checked continuous-volume theorem needs finite-dimensional smooth-away-
  origin derivative bounds; temperated-growth assumptions and the library's
  zero convention for untempered symbols are not erased. It supplies neither
  discrete Mikhlin nor an augmented-action transfer, and is not applied to this
  concrete sharp-cutoff/smoothed endpoint band.

The seven native proofs use the root and pinned Mathlib. No foreign compiled
artifact, dependency or toolchain change is made. TauCeti PR heads
`6eee94f69a2f1cb6d8c970aa284c5d2d5e41f1cf` and
`d7cb0f1b178e8bd1ce8d86b8ed57eac9a393c601` were resolved during provenance
inspection; the summaries above describe the exact current-main bodies, not
assumed branch states. No unreviewed upstream rehearsal is interpreted as a
proof of a native or external input.

## Verification

Every accepted native statement was read and checked against the model-specific
definitions before its verdict, and every reproducer was independently run at
the clean Wave 78 baseline (`ba2cbe6f...`). Logs are
`.scratch/review-smwvl006z/m1.log` through `m8.log`. These 692-import private
aggregate/client overlays were evidence for acceptance, not root integration.

After adding the seven source modules, direct audits, aggregate imports and all
53 probes to the root, the coordinator ran the normal two commands:

```sh
TMPDIR="$PWD/.scratch/tmp" python3 scripts/build_square_ice.py --incremental
TMPDIR="$PWD/.scratch/tmp" python3 scripts/verify_square_ice_additions.py
```

`BUILD_769.log` records the new native modules and aggregate elaborated with the
eligible local cache; `verification/run-769.log` records all **565/565** audits
and the scan of **769** local source files. It takes 679.05 seconds (maximum
recorded RSS 7,119,412 KiB). Integrity is recorded by
`verification/wave79-sources-and-audits.sha256` and
`verification/run-769-checkpoint.sha256`. This is cache-assisted, not from-empty.
