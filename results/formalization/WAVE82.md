# Wave 82: bounded stopped estimates, finite geometry and singular endpoints

This wave concerns the bounded directions in `smwvqqtfn`, not completion of the
paper. The literal `thm:main`, `MainMomentStatement`, conditional QIP and
literal `qip` remain unproved. Integrating checking fragments does not supply
the changing-cell statistics, the physical small-mass response, a normalized
predictable bracket, spatial-corrector removal or tightness.

## Native accepted components

### A — Discrete Lenglart stopped-window estimate (`m1`)

`Probability/FiniteGridLenglartStoppedIncrement.lean` adds three public
theorems. For a square-integrable, conditionally centred, strongly adapted
increment sequence, ordered actual stopping times `σ ≤ ρ ≤ n` satisfy

`P(|Sρ − Sσ| ≥ ε) ≤ P{η₀ < Σ[j∈Ico(σ,ρ)] E[x_j²|F_j]} + ofReal(η₀/ε²)`.

The predictable indicator truncation is stopped before its cumulative
conditional-square budget exceeds `η₀`. A genuine finite discrete Itô
isometry, maximally selected-truncation argument and Chebyshev bound give the
budget; the bracket-exceedance event is retained. The second theorem rewrites
this using the native grid predictable quadratic variation, and the third
applies it to the literal normalized real observation on the actual sampled
continuous corrected path with its existing martingale/MemLp hypotheses.

This is not a continuous-time Lenglart or Aldous condition, a bracket limit,
tightness or an assertion that every stopping time is a spatial hitting time.

Its source adaptation is explicitly attributed to
`facebookresearch/atlas-lean` at immutable commit
`47c3de095f794cbbc4a749c1cacedb091bee7fe2`, upstream toolchain Lean 4.36.0.
The new source, `LICENSE-ATLAS` and `THIRD_PARTY_NOTICES.md` preserve the
upstream Meta copyright, complete initial notice and Apache 2.0 licence.
It is re-elaborated under the root Lean 4.33.1/pinned-Mathlib environment and
imports no foreign artifact.

### B — Fixed-horizon stopped fourth-moment/UI budget (`m7`)

`Probability/ContinuousCorrectedStoppedFourth.lean` adds two definitions and
six theorems. On the actual corrected natural path, with its unfinished
current correction intact, a terminal realized-count fourth power plus the
bounded-corrector and occupied-drift terms dominates every bounded stopped
fourth power. The resulting stopped integrability and explicit integral
budget use the exact rate-two Poisson fourth moment, not a moment polynomial
chosen from the stopping time.

The public `CorrectedNaturalCountableStoppingTime` subtype records the true
natural stopping property, common horizon bound and countable range. The
UniformIntegrable families of stopped fourth powers and stopped
`Complex.normSq` values are indexed by precisely that subtype. Countable
range is used to invoke the established optional-sampling measurability
interface. These are fixed-horizon domination facts, not general class DL,
UI uniformly in acceleration scale, or an FCLT/tightness premise.

### C — Raw-walk first spatial exit (`m5`)

`Probability/RawWalkFirstExit.lean` defines the `WithTop ℕ` least skeleton
index at which the actual Euclidean displacement reaches an open-ball
threshold. Finite fibres are exactly attainment at that index with strict
prior insideness; the top fibre is exactly all-index insideness. At positive
radius the native unit-step identity gives both threshold attainment and
strict containment in the ball enlarged by one. Actual earlier walk positions
are in the original ball around the start.

Measurable `WithTop` fibres, bounded-horizon exit events and the realized-clock
count bounded event are proved on the whole clock/skeleton product, including
fallback clocks. A concrete radius-`1/2` client shows every unit-step path
exits at index one. No finite-hitting probability, escape bound, real-time
optional-exit identity or Brownian comparison follows yet.

### D — All-input reciprocal weak endpoint (`m6`)

`InfiniteVolume/SingularReciprocalAllWeak11.lean` defines the raw unconditional
reciprocal tsum, proves every row absolutely summable for
`MemLp f 1 Measure.count`, and identifies it exactly with the totalized CZ
integral at radius `1/2` (the vanishing diagonal contributes nothing).
Dominated convergence along finite-set truncations plus a finite-subset
supremum argument extends the existing bounded-finite-support weak-(1,1)
bound to the literal all-input `HasWeakType` statement with unchanged
`C10_0_3 4` constant. It does not assume summability of `1/n`.

This is the raw one-dimensional integer/counting-measure endpoint, not a
2D singular-sheet bound, norm approximation to a discontinuous symbol,
general discrete Mikhlin result or augmented-action transfer.

### E — Exact original-diamond sampled-height marginal (`m2`)

`Probability/RaySpinkaOriginalSampledHeightMarginal.lean` proves that every
adaptive lift has the same height outside `diamond 2`: the radius-three shell
is frozen, the zero circuit gives a common anchor, explicit path increments
agree, and exterior connectivity propagates equality. The full stitched
output is therefore the *literal second sampled height as a function*, not
just an interior restriction. Both the full original output law and the
literal adaptive-splice first-height PMF are the unchanged uniform
`diamondSampledHeight` pushforward.

This does not make the coupled heights pointwise equal or their joint law a
product, and proves no nested/infinite-volume Ray--Spinka coupling.

### F — Finite six-vertex winding dictionary (`m8`)

`SixVertexWindingDictionary.lean` proves a row's signed Boolean arrow sum is
`2 * rowUp − N`, exports the `Fin n ≃ ZMod n` bridge for every `NeZero n`, and
identifies the native ice configuration predicate with the source incoming-
degree ice rule. On every even nonzero torus, the native zero-horizontal-
winding constraint is exactly vertical half-filling in the source's row-zero
index. Consequently the unit-weight `Z6Vn 1 n n (n/2)` is exactly the
horizontal-zero-winding sector cardinality. The balanced cardinality is a
separate consequence through the already-proved transposition result.

Vertical half-filling is not relabelled as balancedness or both-winding. No
trace/Perron limit, conditional sign law, both-winding dictionary or
asymptotic statement is imported. The literal row/partition definitions are
source-attributed to `PottsDiscontinuity-lean` at commit
`435fb57856860eda7a65c8fec9e5fb29eff2b46b` under Apache 2.0, with a retained
license file.

### G — Constructive regular Fejér raw approximation (`m3`)

`Analysis/FejerCircle.lean` co-elaborates the complete selected Fejér source for
continuous complex-valued functions on a positive circle. Its weighted finite
Fourier sum, normalized nonnegative kernel and uniform approximation results
are used rather than assumed. The source contains Nicholas Cimino's Apache 2.0
notice and comes from `Cimino10/FejerProject` at commit
`339e782c23aa9e831d11036d601e945fed5e18f8`, upstream Lean 4.34.0-rc2,
with its complete licence retained at `LICENSE-FEJER_PROJECT`.

`Analysis/RegularFejerRawApproximation.lean` exports 15 audited declarations.
On one-period symbols with periodic value and first derivative, globally
specified derivative witnesses and continuous second derivative, native
line/circle transport gives the triangular coefficients and uniform Fejér
approximation. Finite-term differentiation and the nonzero Fourier identity
prove the actual second-derivative formula including the zero mode. There is
no zero-mode junk: `regularFejerKernel m N 0 = periodicKernel m 0` exactly.
The nonzero coefficients are controlled by the actual second-derivative
interval error times the quadratic frequency, so

`∑' n : ℤ, ‖K_N n − K n‖ ≤ secondDerivativeL1Error(m₂,N,m₂) * quadraticTail`,

where `quadraticTail` is the real literal sum indexed by `{n : ℤ // n ≠ 0}`.
Uniform approximation of `m₂` makes this genuine `ℓ¹` error tend to zero.
All 15 direct and 15 aggregate axiom reports were independently checked.

The two ordinary linter diagnostics in this member's source are retained rather
than hidden behind a claimed warning-free proof. They are an unnecessary
sequencing warning and an unused `mul_inv` simp argument; both are only lint
messages in successful elaboration. The accepted code was not edited after
its reproduction. Most importantly, the discontinuous sawtooth fails these
regularity premises. The `TwoIndex` raw and phase carriers also remain
separate; no operator-norm closure or augmented-action conclusion has been
inferred from the one-frequency `ℓ¹` limit.

## Independent review and reproduction boundaries

The seven accepted submissions were reviewed against their native dependencies
and full public statements, not just module names. Their unchanged
reproducers freshly elaborated the candidate, direct/aggregate clients and
full-`@`/axiom audits against the exact baseline. Only `propext`,
`Classical.choice` and `Quot.sound` occur. Direct and aggregate axiom reports
passed for every declaration. The reproducers confirm root/cache preservation
in their private baseline setup.

m8's review reproduction was run from an unchanged copy of its script against
a clean pre-integration worktree/cache mount, since five other accepted
modules had meanwhile been integrated. Its initial staging failure was only a
wrong private cache directory layout; the corrected mount let the unchanged
script complete successfully. The accepted member source did not change.

Source and direct-audit copying uses an explicit no-overwrite guard and
byte-for-byte comparisons. Private candidate checks never replace the complete
root gate. Exact declared hashes are recorded in
`verification/wave82-sources-and-audits.sha256`.

## Root integration and full verification

All seven accepted submission directions are represented by eight native
source modules and seven direct audit files. The complete wave contributes
**74 independently audited principal declarations** (helper declarations in
the byte-identical Fejér source are not counted as new principal outputs).
There is no assumption at the root beyond `propext`, `Classical.choice` and
`Quot.sound` in those declarations or the source-wide placeholder scan.

The `smwvqqtfn` board ended **solved with seven accepted bounded directions and
one abandoned direction**. This board label is only bookkeeping: no one accepted
or integrated the missing Wiener norm-approximation obstruction, main moment
or QIP conclusion from m4.

The first five modules were gated separately to 790 sources/586 audits/719
aggregate imports in `BUILD_790.log` and `verification/run-790.log`. The late
Fejér and six-vertex sources were then integrated without weakening any
statement. Their private 722-import aggregate with the five existing modules
and both late direct audits passed before registration. The final root has:

- **793 local modules / 588 registered audits**;
- **722 aggregate imports / 985 artifacts** (793 ordinary oleans and 192
  sidecars);
- **640 integrated probes**, **9,857 permitted axiom-report groups** and **43
  axiom-free declarations**;
- only `propext`, `Classical.choice` and `Quot.sound`.

A fresh incremental build followed the full registered audit. `BUILD_793.log`
ends `Built 793 local SquareIce/Carleson/JordanPick modules (using the verified
local cache where eligible).` and `verification/run-793.log` ends with 588
audits and 793 scanned local Lean sources passing. This is a cache-assisted
checkpoint, not a from-empty build or a claim that Mathlib was rebuilt. The
two Fejér ordinary linter messages are also present in that build log.
`verification/run-793-checkpoint.sha256` and
`verification/wave82-sources-and-audits.sha256` record log and source hashes.
The integrated aggregate exposed no declaration/instance collision; no
semantic integration repair was needed.

## Remaining open directions

The Wiener operator-norm obstruction direction (`m4`) ended without a
solution. Seven other directions were accepted and independently reproduced.
Neither the sawtooth approximation nor the physical augmented multiplier
transfer is inferred from the raw one-dimensional endpoint or the regular
Fejér fragment. The completed board denotes only these bounded directions.

The bounded stopping results do not supply all-time maximal control or a
random-bracket modification. The raw exit construction supplies no escape
probability. The original sampled-diamond marginal supplies no general
separated-region coupling. The combinatorial dictionary supplies no limiting
Gibbs law. All principal targets therefore remain open.
