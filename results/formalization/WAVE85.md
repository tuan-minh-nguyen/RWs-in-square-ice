# Wave 85: stopped dynamics, occupation defects and finite normalizations

`smwvvqdfe` closed with **seven accepted bounded directions and one abandoned
direction**. The abandoned covariation direction was not awarded a verdict or
counted as an eighth accepted solution. Its late m2 artifact was read and
independently rebuilt by the coordinator, with a documented three-line client
proof repair, and is integrated under that separate label.

Neither `thm:main`, `MainMomentStatement`, conditional QIP nor literal `qip` is
proved. In particular, a full natural predictable covariation and its normalized
convergence are still absent.

## Accepted fragments

### A — Strict-prefix physical occupation (`d2/m4`)

`Probability/PhysicalNaturalPrefixOccupation.lean` and its named client contain
14 audited declarations. They prove discrete strict-prefix monotonicity,
completed density/cumulative and raw-gap/age measurability, an exact good-
stratum representative for the literal `fixedTimePhysicalBracketOccupation`,
and global measurability for `realTimePreStoppingMeasurableSpace`. All signed
completed-holding corrections and the current-age outgoing density remain.
The one-arrival and next-arrival conditional-expectation clients preserve both
the old completed interval and the unfinished current term.

This does **not** prove `StronglyAdapted` or `IsStronglyPredictable` on
`correctedNaturalFiltration` or `jointCorrectedNaturalFiltration`. No reverse
reconstruction of clock/choice information from the corrected path past is
asserted. Continuity therefore cannot yet be promoted to strong predictability.
This is not a covariation or martingale statement.

### C — Arbitrary-time stopped corrected martingale (`d6/m1`)

`Probability/ContinuousCorrectedNaturalStoppedMartingale.lean` and its client
prove three declarations. For every corrected-natural stopping time, including
unbounded and `⊤` values, the literal complex corrected stopped process is a
`Martingale` on the original raw corrected natural filtration at deterministic
observation times. Its integral at each deterministic time is zero. The
explicit deterministic-stop client writes both pre-/post-stop values directly.

The proof uses strong progressivity and a capped piecewise time `η` with
`s ≤ η ≤ t`; all optional-sampling calls have finite deterministic upper
bounds. It does not prove optional sampling at the unbounded stopping time
itself, construct a stopping time, establish class DL or tightness, or supply a
product/covariation compensator. The unfinished current is not discarded.

### D — Scaled massive-response tails and windows (`d7/m8`)

`Analysis/DyadicMassiveResponseScaledWindow.lean` has four theorems. With
`m_n = (1/2)^n`, the shifted mass-squared source tail is bounded by
`4*m_N*‖V‖²`, the arbitrary window defect by
`2*m_(N+k)*(1-(1/2)^k)*‖V‖²`, and the exact two-axis trace tail/window by
`8*m_N` and `4*m_(N+k)*(1-(1/2)^k)` respectively. Both shifted families are
summable, and the nonzero `finiteVolumeStationaryModel 2` clients are included
in the registered audit. This is not monotonicity, a response asymptotic or the
small-mass logarithmic gate.

### E — Left-row residual normalization and obstruction (`d4/m5`)

`Analysis/CellJoinedBoundaryResidualNormalization.lean` proves nine
declarations: the exact left-row reduction `A = 2*m*R = 2*area(U)*N`, the full
shifted-defect expansion
`A_n = 2*m*RShift_(2n) - 4*m*b^n*RShift_n + 2*area(U)*b^(2n)`,
an exponent-one positive-field joined-gradient source identity, and the
successor recurrence with final residual `4*area(U)*N`. Coefficient 128,
predecessor energy, mixed lower-power and negative baseline terms are intact.

The nonconstant `rect22` client uses `f(i,j)=30+j` on both boundary-agreeing
copies. It satisfies the genuine bounded-source premises, yet removing the
residual would assert `8196 ≤ 4600`. Thus the example is a checked obstruction
to residual deletion, not residual smallness, Moser completion or a physical
adjoint-minimizer source theorem.

### F — Real-time raw first exit (`d3/m3`)

`Probability/RawWalkFirstExitRealTime.lean` defines the skeleton exit on the
actual realized clock: initial exit at zero, successor exit at the matching
jump, and no exit at `⊤`, including the genuine regular fallback. It proves
strict joint clock/choice pre-stopping event measurability, exact bounded
optional fibres for positive radius, and a genuine stopping time for the new
`rawRealTimePreStoppingFiltration`, with deterministic caps. Stopped raw paths
retain threshold crossing and unit overshoot. Unit-clock, non-good-zero-gap
fallback and stopped-geometry clients are exported in
`Probability/RawWalkFirstExitRealTimeClient.lean` and checked in the direct
audit. There are 16 audited declarations in total.

This is not a stopping time for the smaller corrected natural filtrations and
proves no almost-sure hitting, escape probability, spatial future independence,
optional sampling, tightness or Brownian comparison.

### G — Normalized both-winding bridge (`d1/m7`)

`SixVertexBothWindingNormalizedBridge.lean` and its named client contain 16
audited declarations. The inclusion pushforward of the both-winding law is
exactly horizontal-zero-winding conditioning on `Balanced`. The balanced-
indicator weight
`Z6Vn 1 n n (n/2) / card (ZeroWindingEnvironment n)` is nonnegative, has
horizontal expectation one and transports every real observable to the actual
both-zero-winding law. No empty-sector or vertical-half/both-winding distinction
is erased. The six-state nonconstant two-torus client has centre-height-square
sum 8 and expectation `4/3` through both normalizations. These are finite laws,
not a full-plane Gibbs/zero-slope limit.

### H — Annealed maximal-jump and changing-field tails (`d5/m6`)

`Probability/ChangingFieldMaximalJumpBudget.lean` and its client contain 11
audited declarations. They prove joint environment/path measurability and
outer environment integrability of the actual maximal normalized squared jump,
then two-stage Cauchy--Schwarz against the annealed normalized fourth-jump
moment. The changing tiled corrector preserves its varying cell/data, time
`2^n*m`, and `qpaperNormalization (2^n) (s n)`.

Conditional on the explicit sharp coordinate cell moments, scale comparison,
radius and amplitude inputs, the square-root bound and shifted summability have
constant
`sqrt(16*m*K*Cscale*(Cradius/radiusC^(2r)))` and exact Basel remainders for
`r ≥ 2`. The harmonic endpoint majorant is proved nonsummable, without asserting
divergence of a square-ice process. A zero-corrector unit-time/unit-scale client
retains the nonzero raw skeleton jumps and has bound 4. These are annealed
expected squared-jump estimates, not quenched tails, sharp statistics,
covariation, tightness or physical response bounds.

## Separately reviewed late artifact: occupied-square conditional defect

The abandoned `d8/m2` direction left
`Probability/PhysicalOccupationConditionalDefect.lean`. It was **not** accepted
as a board solution; no `ultramath_verdict` was issued for that direction.

Its 18 audited declarations prove ordered first-arrival optional sampling for
the completed compensated square using actual stopped-square UI and
`condExpL1CLM`, plus the corresponding stopped-holding-defect sampling. Their
difference, `physicalSquareResidualProcess`, is a genuine real-time martingale
on `completedArrivalRealTimeFiltration`. It is AE equal to

`|X_t|² - O_t - (U_t + R_t)`, where `U` is remaining-current occupation and `R`
is the full unfinished self/cross residue. Consequently, for every ordered
`s ≤ t`, the exact conditional law is

`E[|X_t|²-O_t | firstArrivalPastSigma s]
 = |X_s|²-O_s + E[U_t+R_t | firstArrivalPastSigma s] - (U_s+R_s)` AE.

The named `PhysicalOccupationConditionalDefectClient` proves genuine L1
convergence of the natural truncations to the first-arrival compensated-square
value, giving 19 declarations for this late artifact. No `|X|²-O` martingale,
natural strong predictability, cancellation or negligibility of `U+R`, bracket
construction or normalized limit is claimed. The completed-arrival filtration
includes the next arrival/choice and is not the corrected natural filtration.

The member's original `reproduce.sh` failed before compilation because seven
stable source/script hashes were stale; this is retained at
`verification/wave85-late-client-stale-hashes.log`. Its newly added convergence
client also needed three proof-only repairs: an explicit natural-index binder,
explicit arguments to `tendsto_stoppedValue_min_const`, and projection of
`UniformIntegrable` to `UnifIntegrable`. The statement is byte-identical. The
coordinator independently compiled the current late module, direct/aggregate
clients and both audits, obtaining 18 identical standard-only reports for each
of the two module audits. The exact repair is
`verification/wave85-late-client-repair.diff`.

## Integration and verified checkpoint

There are **14 new source modules** (eight principal modules plus six
named-client modules). Eight audits are newly registered. The accepted
directions contribute **73** probes and the late artifact **19**, hence
**92 new direct and 92 new integrated
axiom probes**. Example-only nonzero boundary/response clients live in their
registered audits; named convergence, winding, maximal-jump and stopped-process
clients are root modules.

The source/import normalizations were conservative: client imports were put in
required modules, and the response audit's second import was moved to its legal
header position. Two integration failures are retained:
`verification/run-823-import-failed.log` for the misplaced import and
`verification/IntegratedAudit.wave85-client-export-failed.log` for three exit
client probes that had not yet been exported into the root. No mathematical
statement was weakened during these repairs.

Final successful logs: `BUILD_824.log` and `verification/run-824.log`.
The complete gate establishes:

- **824 local modules / 612 registered audits / 753 unique aggregate imports**;
- **1,016 artifacts** = 824 ordinary `.olean`s plus 192 retained sidecars;
- **872 integrated probes** and **10,321 permitted axiom-report groups**;
- no Lean proof placeholders in scanned local sources and only `propext`,
  `Classical.choice` and `Quot.sound` in audited dependencies (with the
  verifier's standard universe-suffix normalization).

The build used the verified local cache where eligible. It is not a from-empty
Mathlib rebuild. Source/audit hashes are in
`verification/wave85-sources-and-audits.sha256`; final build/audit hashes are
in `verification/run-824-checkpoint.sha256`.

## Remaining decisive gaps

The corrected natural adaptation/strong predictability of the actual
occupation, a product-minus-occupation compensator on that filtration, the full
normalized predictable covariation family and bracket convergence remain open.
The exact current-residue conditional defect now identifies more precisely
what must be controlled. Boundary residual smallness, physical changing-cell
statistics, genuine small-mass two-sided logarithmic response, Gibbs/DKKLM/
DCHLRR inputs, singular multiplier transference, Aldous/tightness/corrector-J1
removal and FCLT assembly are likewise not supplied by this wave.

The source review receipt is `.scratch/public-review/WAVE85_SOURCES.md`. The
TauCeti PR27622/PR31917 mechanisms remain inspection-only at their recorded
closed-unmerged heads and different toolchains; no foreign artifact was used.
