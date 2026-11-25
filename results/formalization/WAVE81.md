# Wave 81: literal path measurability, predictable positivity and finite advances

Eight accepted `smwvnf4jw` solutions, 34 public declarations, are integrated.
This board is solved only for those bounded directions. The literal `qip`,
its proposed cited-input conditional assembly and `MainMomentStatement` are
still unproved. No external square-ice state or missing probabilistic estimate
has been silently promoted because code now compiles.

The closed run ended after independent review and reproductions of all eight
packages. One packaging-only replay-consistency defect in m1 was rejected and
repaired; the mathematical module hash is identical before and after that
repair. The coordinator then copied all eight proof modules and eight direct
audits with an explicit no-overwrite guard, registered 34 aggregate probes and
completed the full build/audit sweep. No late coordinator proof fragment was
smuggled into this run.

The verified root is **785 local modules / 581 registered audits / 714 aggregate
imports / 977 artifacts** (785 ordinary `.olean` files and 192 sidecars). There
are **566 integrated probes**, **9,706 permitted axiom groups** and **43
axiom-free declarations**, with only `propext`, `Classical.choice` and
`Quot.sound`. Gate totals differ from the previous Wave 80 totals only by
eight modules/audits plus their declarations. No delta is a proof of the
remaining full paper.

## A — Actual positive-time path measurability (`m2`, accepted)

`Probability/ScaledSquareIceArrivalMeasurability.lean` proves exactly two
unweakened theorems:

- `stronglyMeasurable_scaledSquareIcePath_of_pos` when horizon and acceleration
  are positive;
- `stronglyMeasurable_scaledSquareIcePath` for all horizons, accelerations,
  real scales and starts, with no extra premise.

The proof uses finite arrival count/terminal-status strata for a true
nonexplosive clock scaled by positive `T`. It regularizes invalid knot data by
a deterministic reference vector solely to get a total measurable selector;
only the actual strata enter the path identification. The old `hpath`
obligation in `annealedLocalJ1Convergence_of_ae_quenched` is discharged in a
client while retaining `hquenched` unchanged.

The delicate horizon arrival receives its own construction. A trimmed clock
retains the preterminal jumps and moves the next arrival beyond the horizon;
`withRightValue` then replaces exactly the post-arrival endpoint value. It is
proved càdlàg and jointly J1-continuous because every time change fixes its
right endpoint. The unique terminal index and before/at-endpoint count
identities are proved, not claimed from a finite-arrival schematic. The zero
terminal-count case cannot occur and is eliminated natively.

Every sample, including the ordinary regular fallback and terminal arrival, is
covered through a countable indexed partition. This proves no uniform bound
on counts, tightness, quenched convergence, or convergence of the older
uniform-grid approximant family. Infinite shrinking jumps are handled by
bounded-horizon finite count per sample, not by a universal finite truncation.

## B — Hermitian positivity on actual natural-time grids (`m1`, accepted revised package)

`Probability/ContinuousNaturalGridHermitianPositivity.lean` adds seven public
exports, including its two definitions. The true covariation entry is an
almost-everywhere sum of conditional Hermitian increments. For arbitrary
complex `c` and `G_k = Σ_i conj(c_i) Δ_k V_i`, the quadratic form is

`Q_c(n) = Σ_{k<n} E[G_k * conj G_k | correctedGridFiltration k]`.

Consequently it is almost everywhere real and nonnegative. Its inverse-square
version is exactly `(a²)⁻¹ • Q_c` and has the same property at every real
scale, including zero under Lean's inverse-zero convention. Conditional
expectation integrability, expansion and positivity are explicit, with all
same-block mixed/current terms retained.

This is a random finite-grid Doob/PSD mechanism, not an all-real-time
predictable càdlàg bracket, common uncountable-time representative, mesh
Cauchy estimate or normalized covariance limit.

The first reproduction passed Lean elaboration and axioms but failed its
manifest: compiler artifacts and generated per-run hashes had been frozen as
if stable across replays. That packaging gap was rejected. The repaired
resubmission retained the same module hash `509ebba2404d…` and separated a
stable 11-entry source manifest from freshly generated artifact hashes. Both
passed a fresh independent rerun. This was not a weakening of the theorem or
a claim of deterministic compiler artifacts.

## C — Continuous brackets have zero Whitt bracket jumps (`m3`, accepted)

`Probability/WhittContinuousBracketJump.lean` has three declarations. For
continuous or left-continuous-on-every `Iic t` real path `X`, the exact
`realPathMaxJump X T` vanishes at every nonnegative horizon. Empty and
nonempty supremum conventions are separated. For arbitrary real bracket
families on the actual clock space and any measure `P`, pointwise path
continuity discharges the existing literal `CorrectedBracketJumpCondition`.

This can remove a separate Whitt premise once an actual continuous normalized
`B` is supplied. It supplies neither that `B`, strong predictability, local
bounded variation, compensated-product martingale identity nor convergence
to identity covariance. Nor does it prove tightness or the external Whitt
FCLT itself.

## D — Joined-Rect endpoint-to-vertex shift moment recursion (`m4`, accepted)

`Analysis/CellJoinedShiftedMomentVertexRecursion.lean` has four theorems. The
lower bond endpoint sum is exactly the joined conductance-degree weighted
square moment, with both copies and both endpoints retained. The native degree
bound gives, for every `U,n,b,f`,

`bondShiftLowerMoment U n b f ≤ 8 * joinedShiftPowerMoment U (2 * (n-1)) b f`.

Combining this with Wave 80 gives genuine successor defect/moment estimates
with coefficient `64 = 8 × 8`, retaining predecessor energy, mixed lower power
and exact `2*area(U)*b^(2(n+1))` baseline. Squaring supplies nonnegativity
without assuming an even lower exponent, and natural subtraction at `n=0` is
kept rather than hidden. The signed source identity, `0 < b`, bounded bond
field and `JoinedZeroBoundary` all remain exact hypotheses. The weaker
boundary-compatible pair setting, source instantiation, actual nonzero-stream
two-adjoint equations, mixed-term normalization, general Moser iteration and
statistical changing-cell conclusion remain open.

## E — Cardinality-free finite-grid stopped-increment moments (`m5`, accepted)

`Probability/FiniteGridMeshUniformStoppedIncrement.lean` proves three
declarations. On the actual value fibres of a finite-grid spatial hitting
time, partitioning the stopped squared realized clock lag combines with the
proved corrected-past/future-clock independence. Every fibre, including the
terminal one, is included. Hence its exact integral is `(2δ)^2 + 2δ`, with no
target or grid dependence.

The literal walker--corrector--occupied-drift increment obeys

`E normSq ≤ 3 * ((1 + (2 F.bound)^2) * ((2δ)^2 + 2δ)
  + (1 + 8 F.bound)^2 * δ^2)`.

The corrector is not assumed constant or small, and there is no
`card (insert S grid)` factor. The walker and corrector share the same stopped
clock majorant. Arbitrary families of targets/grids with a common observable
bound have an eventual right-neighbourhood small-lag estimate uniformly in the
family index, explicitly allowing unbounded grid cardinalities.

This is an integrated second moment at one specified spatial finite-grid
hitting time and deterministic lag. It is not a two-time Aldous modulus,
arbitrary-stopping supremum, all-time maximal-path bound, growing-ball
corrector maximum, general tightness theorem or FCLT.

## F — Positive finite-cell reciprocal-rate derivatives (`m6`, accepted)

`Analysis/FiniteCellNormalizedFluxRateDerivative.lean` proves five theorems.
If a mean/datum map satisfies `m(c d)=d` and vanishes on the two variation
submodules, any nonzero input has strictly positive native coarse energy at
every positive mass. Zero energy forces its minimum potential and raw residual
to vanish, so datum recovery contradicts nonzero input. The literal Rect case
uses the actual mean-constant/solZero/potZero facts.

For `q(ν)` the actual coarse energy and `r(ν)=q(1)/q(ν)`, arbitrary positive
mass and coefficient-one derivatives are exact:

`r'(ν₀) = q(1) * (-(‖F‖² - (ν₀²)⁻¹‖R‖²) / q(ν₀)²)`,

and at one `r'(1) = -(‖F‖² - ‖R‖²)/q(1)`, where `R=J-KF` is the raw residual.
The pure-flux nonzero datum with zero stream has exactly `r(ν)=ν`. There is no
assumption of minimizer differentiability, scalarity, isotropy, zero-mass
response, focal-slit smallness or expected changing-cell coefficient-one
return.

## G — Full first-height law of a finite original diamond (`m7`, accepted)

`Probability/RaySpinkaAdaptiveOriginalFullOutput.lean` supplies two output
maps/definitions and five public theorems (seven integrated public declarations
when the two definitions are included). The successful splice identity is
proved for every pair with its fallback semantics: the first sampled height is
retained outside `diamond 2` and the second inserted inside it. For empty
observations, an explicit extension equivalence identifies the original pair
law with two independent original uniform colourings. Therefore the literal
`adaptiveCommonZeroHeightSplice` first-height marginal on all of `ℤ×ℤ→ℤ` is
exactly the independent uniform product mapped by that stitching rule.

The full pointwise PMF is a finite uniform sum over every producing colouring,
retaining all fallback and duplicate contributions. This extends the
interior-only vector law and past-dependent centre/east result to the whole
height function and actual first marginal. It does not prove independence of
height coordinates, nested conditional products, a random stopped-region
coupling, global Ray--Spinka mixing or infinite-volume output convergence.
No "reveal all cells are independent" confusion is introduced.

## H — Every-input raw `L²` nonsummable-sheet convolution (`m8`, accepted)

`Analysis/SingularSheetRawConvolution.lean` proves three declarations. The
reciprocal sheet is not `ℓ¹`, but it is `ℓ²` by quadratic tail bounds. Every
shift is consequently also square summable, so Hölder gives absolute
convergence of `m ↦ K(n-m) v(m)` and of the corresponding norms for every
`v : RawLp 2` and output site `n`. The existing global singular sheet operator
has the exact untruncated two-index `kernelConvolution` formula. The value is
independently identified via `lp.hasSum_single` and continuous evaluation, not
by assigning a value to a divergent series.

This is a genuine all-input pointwise representation result. It is not a
sharp-cutoff operator-norm approximation (a known obstruction remains), CCW,
phase transference, general discrete Mikhlin, an `Lᵖ` theorem for `p ≠ 2`, a
weak-(1,1) endpoint or a physical probability statement.

## Integration corrections and retained failed logs

The separate candidate proofs passed, but the integrated aggregate initially
failed because two Ray--Spinka modules independently generated the same
auxiliary decidability-instance name from their local instance declarations.
The new module's instance is now explicitly named and **private** to its own
source. This is a privacy change to an auxiliary instance, not a change to
mathematical quantifiers or premises, and it avoids the generated-name
collision. The original failed log is retained at
`BUILD_785-instance-collision.log`.

The m8 file was itself an aggregate test, importing the private generated
module `CandidateAggregate`. At root it was normalized to `import SquareIce`.
The old failed full sweep is retained at
`verification/run-785-audit-wrapper-failed.log`. That file is not a successful
checkpoint. The direct fixed audit then passed, and a *fresh complete* full
audit was rerun, not merely appended to the partial run.

These integration packaging fixes do not alter the accepted theorems. Root
integration exposes the instance-collision issue that private aggregate tests
alone cannot detect.

## Source and selection boundaries

All eight proofs and definitions were selected after inspection of their
exact native theorem declarations and complete relevant proof bodies. No
external repository, external `.olean`, new dependency or toolchain update
entered these modules. The full-paper reference remains the supplied main
manuscript; relevant external residual inputs are not repackaged as native
results here. Source research for following waves is a separate activity and
does not change the status of these eight modules.

The package copies are identified by exact paths and hashes recorded in
`verification/wave81-sources-and-audits.sha256`. Private candidate proof
logs are under `.scratch/review-smwvnf4jw/`, including both m1 replays
that document the packaging repair and the m2 final locking/atomic replay.

## Full root verification

After integration repair, the normal pipeline was run and read to completion:

```sh
TMPDIR="$PWD/.scratch/tmp" python3 scripts/build_square_ice.py --incremental
TMPDIR="$PWD/.scratch/tmp" python3 scripts/verify_square_ice_additions.py
```

The log `BUILD_785.log`ends at:

`Built 785 local SquareIce/Carleson/JordanPick modules (using the verified local cache where eligible).`.

`verification/run-785.log` reports **581 audits and 785 scanned local source
files**, with 9,706 permitted axiom groups, 43 axiom-free declarations and only
`propext`, `Classical.choice` and `Quot.sound`. Audit-two-worker elapsed time:
**687.50 seconds**; maximum reported resident memory: **7,119,604 KiB**.
Eligible roots reused the verified cache; the new local modules were freshly
elaborated. This is not an empty-store or source-faithfulness proof.

Hashes: `verification/run-785-checkpoint.sha256` and the source/test hash
record above. The broader remaining native obligations are collected in
`REMAINING_OBLIGATIONS.md`, not swept under the successful wave status.
