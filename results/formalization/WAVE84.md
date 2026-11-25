# Wave 84: bounded moments, occupation, response and optional sampling

`smwvtpmd6` closed solved for **seven accepted bounded directions and one
abandoned direction**. A later m6 optional-sampling artifact was separately
reviewed and reproduced by the coordinator; it is not counted as an accepted
member of that abandoned direction. Every accepted submission, and that later
artifact, has the exact mathematical limits below. Neither `thm:main` nor
`MainMomentStatement`, conditional QIP or literal `qip` is proved.

## Accepted ingredients

### A — Arbitrary bounded stopping-time moment budgets (`m7`)

`Probability/CorrectedNaturalArbitraryStoppedFourth.lean` gives ten declarations.
It proves actual stopped values converge along bounded corrected-natural dyadic
ceilings, using the literal càdlàg process (including unfinished current).
Countable-range approximants plus that pathwise limit yield AE strong
measurability without range countability.

The arbitrary-time fourth moment is bounded by the exact
`continuousCorrectedFourthMomentBudget F T`, with domination at τ≤T, **not** at
T+1. `Complex.normSq` gives integrability and the weaker bound 1+budget,
explicitly not a sharper optional-sampling identity. The new
`CorrectedNaturalBoundedStoppingTime` subtype contains *every* pointwise
bounded natural stopping time; its fourth/square UI bounds retain that exact
index class. Dominated convergence of ceiling fourth moments separately uses
the common integrable T+1 majorant. The private generic from-above stopped
limit is adapted from TauCeti PR32193 and retains its notice.

This is not conditional sampling, a stopped martingale, class DL, arbitrary
unbounded-time or top-limit sampling, Aldous or tightness.

### B — Physical occupation regularity (`m5`)

`Probability/NaturalPhysicalOccupationCandidate.lean` proves 12 declarations.
For the actual `fixedTimePhysicalBracketOccupation`, adjacent interval
integration shows the exact increment formula. Nonexplosiveness of the realized
clock gives continuity on every fibre (including regular-clock fallback), and
outgoing-energy nonnegativity gives monotonicity. Its ordered increment/norm is
at most `2*completedJumpEnergyCap*(t-s)`.

The path therefore has exactly
`eVariationOn = ENNReal.ofReal (O(t)-O(s))`, has locally bounded variation, and
has that explicit elapsed-time variation cap. Its Whitt strict-left maximum
jump is zero, so that statistic is integrable with zero expectation. The
second-moment client preserves both current density and full unfinished self/
cross residue.

This supplies initial, continuous/càdlàg, finite-variation and zero-jump clauses
for **one** diagonal candidate. It does **not** prove strong predictability,
product-compensating martingale, `CorrectedPredictableCovariationCondition`,
off-diagonal or normalized covariation.

### C — Countable refinement to the true horizon maximum (`m2`)

`Probability/ContinuousCorrectedCountablePathMaxFourth.lean` proves 11
declarations. Nested dyadic finite families contain both window endpoints.
The countable real-valued supremum of their maximum norms equals the literal
supremum over every `t : Set.Iic T` of the corrected norm.

At nonterminal t, strict exit positivity is detected from the **right**, and a
sufficiently fine dyadic point is selected using the real grid construction.
At T the terminal member of the level-zero grid supplies the inequality
separately. There is no left-continuity assumption. Boundedness, nonnegativity,
measurability and `Real.iSup_pow` prove integrability and the exact
`continuousCorrectedFourthMomentBudget F T`, again with no cardinal factor.
The normalized statement keeps Lean's ordinary inverse-zero convention.

The literal full-supremum client at T=1 and zero-horizon client are both
non-vacuous. This is a deterministic bounded-horizon path statistic, not an
all-time or arbitrary-stopping-time maximum, class DL, Aldous or tightness.

### D — Common nonzero-boundary cell residual recurrence (`m1`)

`Analysis/CellJoinedBoundaryResidualRecursion.lean` has seven declarations.
BoundaryAgree alone gives an exact two-copy moment dictionary. Left-row
anchoring supplies `defectMoment ≤ m²·Dirichlet + 2·leftBoundaryMoment` while
keeping doubled boundary weights and both energy contributions. The successor
shifted-moment estimate no longer assumes `JoinedZeroBoundary`, but it has
coefficient **128** and adds an explicit **2 times left-boundary residual**;
predecessor energy, negative baseline, mixed lower-power term and both cell
copies remain visible. The arithmetic deliberately retains the predecessor
coefficient-four/needed-two margin rather than changing signs.

The constant nonzero-boundary client is executable, including its nonzero
residual and literal zero-source identity. It is not a nonconstant minimizing
pair or boundary-smallness theorem. Actual source bounds, residual control,
Sobolev/Moser iteration and changing-cell statistics remain open.

### E — Mass-squared full-response total variation (`m4`)

`Analysis/DyadicMassiveResponseTotalVariation.lean` has eight theorems. The
actual Schur comparison for arbitrary positive masses with bounded ratio gives

`|R_mu−R_lambda| ≤ (rho⁻¹−1) R_lambda` when `0<rho≤1` and
`rho*lambda≤mu≤lambda`, using nonnegativity but no monotonicity hypothesis.
Dyadically the coefficient is one. Coercivity gives
`m_n² |R_(n+1)−R_n| ≤ 2*m_n‖V‖²`, hence summability and `tsum≤4‖V‖²`.

The exact two-axis trace retains its additive 2, which cancels in the absolute
increments. Triangle and `norm_phi_le_one` then give summability of
mass-squared trace increments with `tsum≤8`. FiniteVolumeStationaryModel 2
supplies a genuine nonzero-source client. There is no unweighted increment
summability, monotonicity, response limit, log bound, celres/celmass2, or
Gibbs/moment completion assertion.

### F — Explicit changing-field fourth-jump tail (`m8`)

`Probability/TiledCorrectorQjumpQuantitativeBudget.lean` has seven declarations.
The hypotheses force the quartic scale term
`b_n ≤ (Cradius/radiusC^k)/(n+1)^k`. For k≥2 and every cutoff j, comparison
with x⁻² and the precise positive Basel remainder prove summability and

`Σ_n b_(n+j) ≤ (Cradius/radiusC^k) * (π²/6 − Σ_{i<j}(i+1)⁻²)`.

At the actual changing-field annealed fourth-jump error, both ratios and mixed
cell terms give `e_n ≤ 16 m K Cscale b_n`. Every shifted series of that process
then has the explicit budget `16 m K Cscale * (Cradius/radiusC^k) * B_j`.
The dyadic parameter is not restarted, nonnegativity and scale signs are
proved where needed, and total budgets follow at j=0. This is conditional on
the sharp cell-moment, scale-comparison, amplitude and radius inputs, not a
proof of those statistical hypotheses. No quenched/pathwise tail, escape,
bracket, physical response or main moment is inferred.

### G — Discrete raw-exit skeleton stopping times (`m3`)

`Probability/RawWalkFirstExitStopping.lean` proves two stopping-time theorems,
one for the literal lattice-position-generated filtration and one for the
completed-choice filtration. At finite n, minimum exit equals `rawExitWithin`,
a finite union of measurable adapted displacement inequalities. At successor
completed-choice index n+1 the exit depends only on choices through n;
time zero is precisely univ or empty according to the radius sign. The original
WithTop no-exit branch remains top, never a finite fallback. Unit-step clients
connect the concrete fibre to canonical arrivals.

This is not a real-time corrected-natural optional exit construction, an escape
probability or a spatial-future independence result.

## Late coordinator artifact: bounded optional sampling

The m6 direction for full progressivity and bounded sampling ended abandoned
without an accepted swarm report. The late native file
`Probability/ContinuousCorrectedNaturalArbitraryOptionalSampling.lean` was read
in full and independently reproduced separately by the coordinator, and is
integrated under that distinct label. No `ultramath_verdict` was issued for it.

Its progressivity proof does not assume a completed/right-continuous filtration.
At each fixed horizon it rounds times from the right at capped dyadic ceilings.
Countably many ceiling fibres preserve strong measurability of sections, while
right-continuity identifies their original values. This gives true
`IsStronglyProgressive` for the literal corrected process.

For every arbitrary-range bounded natural stopping time, L¹ convergence and
conditional-expectation UI upgrade the earlier countable-range identity to
`X_τ = E[X_T | F_τ]` AE. Ordered sampling yields
`X_σ = E[X_τ | F_σ]` AE for σ≤τ, with only the later time bounded. Capping is
explicit at T. Both identities retain the unfinished corrected current. A
separate deterministic-pair client is also integrated explicitly; it is not a
substitute for strong progressivity or a sampling theorem.

The proof re-elaborates TauCeti PR36784 at
`85cb88f567651e41d29f2ac3100d1b3d7ed92b58` (closed and unmerged metadata) and
the stopped-limit interface of PR32193 at
`94ac3a4f16f080d638dee2403b3e347e22939c61`. The strong-progressivity
construction itself is new. Tau Ceti copyright notices and full Apache 2.0
`LICENSE-TA_CETI` are retained. No unbounded-time, stopped-martingale,
arbitrary-moment or bracket-normalization claim is made.

## Integration/reproduction status

Seven accepted modules and the late optional-sampling module plus its explicit
client are registered. The wave covers **61 principal theorems and one
additional deterministic-pair client** (62 audit probes). Every member's
reproducer was independently rerun; the late artifact's reproducer also passed
from a pristine baseline overlay and untouched root cache. All audit and source
hashes, toolchain pins and standard-only axiom reports were checked.

A pure coordinator audit-name error, incorrectly assigning the trace theorems
to `SquareIce.InfiniteVolume.StationaryModel`, was found and corrected to
`SquareIce.FullPlaneWalk`. Its failed log is retained as
`verification/run-810-audit-namespace-failed.log` and the immediate integrated
failure as `IntegratedAudit.namespace-failure.log`. That was not a proof-logic
error and did not change any theorem. The only other integration normalization
was to give the deterministic-pair client its own explicit root source and
qualified import.

## Full verified checkpoint

The complete combined root has:

- **810 modules / 604 registered audits / 739 aggregate imports**;
- **1,002 artifacts** (810 ordinary oleans and 192 baseline sidecars);
- **780 integrated probes**, **10,137 permitted axiom-report groups** and **43
  axiom-free declarations**;
- only `propext`, `Classical.choice` and `Quot.sound` in audited findings.

`BUILD_810.log` built every local module and the aggregate.
`verification/run-810.log` ran all 604 audits and scanned all 810 sources with
no standard-only axiom violation or proof placeholders. New modules and the
aggregate were compiled; eligible baseline dependencies used verified cache.
This is not a from-empty rebuild of Mathlib.

The source/test/client/licence hashes are in
`verification/wave84-sources-and-audits.sha256`; build/audit hashes are in
`verification/run-810-checkpoint.sha256`. No board status, private report or
module count is a proof of the remaining physical response, normalized
predictable covariation, changing-cell statistics, tightness, principal moment
or QIP targets.

## Next mathematical gaps

The bounded optional sampling identity needs its stopped-process and motion
interfaces lifted from observation time to actual dynamics. The one-diagonal
occupation needs full **strong predictability** and product-compensating
martingale property before it meets the covariation condition. Growingly scaled
corrector/ball errors and normalized jump/bracket sums remain distinct from a
fixed-horizon majorization. The left-boundary cell residual needs a genuine
smallness/normalization, not just a recurrence. Repeated scalar response
remainders must be assembled into the actual two-sided log window with the
proper model statistics. Those are all open.
