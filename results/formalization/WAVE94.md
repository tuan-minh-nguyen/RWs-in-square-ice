# Wave 94: residual cancellation, common clusters, exact paths and scale thresholds

Swarm `smwwnq029` finished with **six accepted bounded submissions**:
D (`d4/m4`), A (`d3/m8`), H (`d5/m2`), G (`d7/m7`), F (`d8/m3`) and E (`d1/m5`).
Directions B (`d2/m6`) and C (`d6/m1`) ended without accepted solutions.
Their complete useful artifacts were independently read and compiled by the
coordinator, and are integrated only as **late independently reviewed artifacts**.
They are not retroactive board acceptances or solutions.

The principal target is **literal `qip`**, the quenched annealed invariance
principle. The second-moment theorem `thm:main` is its corollary. Neither is
proved, nor is the conditional QIP or `MainMomentStatement`. This file records
native mechanisms and their exact remaining inputs, not a completion estimate.

## Accepted D — common balanced/zero-winding density clusters (`d4/m4`)

`TorusLimit/BalancedCommonCluster` and its client provide **18 declarations**.
Starting from an exact balanced weak cluster `B ∘ φ → π`, sequential
probability-measure compactness and [0,1] compactness give a single
strictly increasing refinement along which: balanced laws still tend to `π`,
both-zero-winding laws tend to some `ν`, and the additional horizontal
zero-winding probabilities tend to a real `p ∈ [0,1]`.

Exact conditioning gives
`charged integral = p times conditional integral` at each finite stage.
Consequently every bounded continuous charged integral has limit
`p * ∫ f dν`, while the complete complementary-winding integral has limit
`∫ f dπ − p * ∫ f dν`. Nonnegative observables preserve charged domination.
centred/raw height second-moment comparisons follow using the existing
reversal-invariance theorems.

The proof does **not** establish `p > 0`, a full-sequence density limit,
uniqueness, fixed-cylinder mixing, `π = ν`, or DKKLM/Gibbs identification.
The extra balanced conditioning event is not confused with balancedness
itself. The two-torus charged value `4/5` retains the complementary integral.
No upper moment estimate follows from the charged piece alone.

## Accepted A — a genuine single-axis lost-prefix counterexample (`d3/m8`)

`Probability/CorrectedNaturalPrefixLoss` and its client provide **13 declarations**.
The general collision theorem says that two good paths sharing a corrected
past but having different strict real-time prefix data are incompatible with
literal `CorrectedNaturalPrefixReconstruction`.

On the deterministic diagonal environment, the bundled local east-arrow
observable is nonconstant and bounded by one (values `1` and `−1` on diagonal
and its reversal). Its exact corrected process is the raw count/displacement
minus `t` times the diagonal drift `(1,−1)`. On the good one-arrival stratum
before time one, every vertical step has zero axis-zero displacement. Every
such axis-zero path therefore collapses to `t ↦ −t`.

The constant first gaps `2/3` and `3/4` therefore collide while retaining
different clock prefixes. North/south first choices on one `2/3` clock also
collide, with different choice prefixes. South has exact outgoing mass `1/2`.
There can consequently be no fixed-time or all-time reconstruction in this
single-axis example.

This is a counterexample to generic strict-prefix reconstruction for this
observable/environment. It is **not** a universal impossibility for joint paths,
AE-only versions, enlarged filtrations or intended square-ice models. It does
not make the exact constant-gap sequences positive-measure samples. The actual
nontrivial restriction is that subsequent work must choose observations or a
completed interface carefully, not assume the lost prefix information exists.

## Accepted H — the whole raw relative future and its history-dependent kernel (`d5/m2`)

`Probability/QuenchedRawRelativeFuture` and its client provide **16 declarations**.
For every deterministic `s`, it constructs the actual path
`Y_u = X_u − X_s` on the whole `Ici s`, not just finite time points.
On a good stratum with `N_s=k`, all `u≥s` satisfy
`N_u=k+N_{u−s}(residual gaps)` and therefore the actual relative displacement
is reconstructed from the residual count and original choice sequence.

For each positive-count stratum, the literal joint past/future law equals its
past pushforward composed with a new full path kernel obtained by mapping the
existing `realTimeFullFutureKernel` through that reconstruction. This is a
history-dependent `compProd`, **not an independence assertion**. It does not
require a `StandardBorelSpace` instance on the uncountably indexed path space.

The zero-count case has the explicit initial full-trajectory product law.
The separate canonical-clock future-law transport is not relabelled as
spatial independence. The unit-clock client computes a genuine first spatial
jump with squared norm one.

Missing are current-state-only simplification, a deconditioned raw Markov
statement, stopping-time restart, off-good fallback reconstruction and the
law at `s=0`. This does not provide an exit probability or QIP.

## Accepted G — the literal sextic fourth-jump tail and its threshold (`d7/m7`)

Two modules provide **20 declarations**. With genuine cell-moment hypotheses
`M_i(n) ≤ K r_n² sCell_n⁸` and `sCell_n² ≤ Cscale s_n²`,
the actual changing-field annealed fourth-jump error is bounded by

`16*m*K*Cscale * (r_n²*sCell_n⁶/2^n)`.

The radius hypothesis `r_n²/2^n ≤ Cradius*sCell_n^(−2(k+3))`
and amplitude growth `radiusC*(n+1) ≤ sCell_n²` yield
`(Cradius/radiusC^k)/(n+1)^k`. For `k≥2`, shifted Basel estimates preserve
both the exact dyadic denominator and the finite consumed tail, giving a
summable changing-field error series and total `π²/6` bound after normalization.

Radius `√(2^n)/(n+1)²` and amplitude `√(n+1)` satisfy all unit-constant
`k=1` hypotheses, yet produce exact harmonic summands `1/(n+1)`. Thus sextic
summability is sharp at this threshold. A second real-valued sequence with one
more polynomial decay factor has exact `1/(n+1)³` summands and total at most
`π²/6`.

No actual square-ice field is proved to satisfy the cell-moment or
radius-to-scale hypotheses. These are not cell models or stochastic proofs,
and no quenched tail or tightness conclusion follows. The `k=1` counterexample
is scalar arithmetic, not a counterexample to `k≥2` or to the physical theorem.

## Accepted F — the constant-field degeneracy on the common mass scale (`d8/m3`)

Two modules provide **25 declarations**. The actual common-scale optimized
comparison is extended to zero primal and dual budgets by deriving both energy
bounds and their nonnegativity before applying the product/monotonicity step.

For a constant face height `c`, the constant affine competitor is the primal
minimizer, and the zero-boundary corrector vanishes. The full coarse quadratic
is `1+s²+4c²`, keeping every mixed pp/pq/qp/qq block. Consequently the exact
`celiso` defect is `8c²`, and the actual tiled Dirichlet/primal budgets are
zero. In particular, the old strict positive-primal premise is impossible on
this data.

At positive mass satisfying the common-scale relation, coercivity makes the
actual tiled vector and its `L⁴` representative vanish. The complete residual
budget is therefore
`64c² + 8(2λ)⁻¹ N_forcing(D,c)²`.
The separate omitted datum forcing is retained. The optimized cap on
`abs (D.massiveResponse hλ (D.phi i))` has exactly that form.

On the genuine finite-orbit, `rect22`, `c=1/2`, `λ=1/4` client, the coarse
response is `(2,1,1,-1)` up to the declared pairing convention, the residual
budget is `16+16*N_forcing²`, and the coarse-versus-tiled energy gap is `3`.
This exposes the degeneracy: it is not a small-response approximation or an
actual changing-cell scaling theorem. A nonconstant field or perturbation is
needed to obtain a positive primal budget, and inverse-mass forcing still
precludes an unconditional small-mass conclusion.

## Accepted E — exact unit-radius finite-exit probabilities (`d1/m5`)

Two modules provide **15 declarations**. Every raw skeleton step has Euclidean
length one. Hence for every `0<a≤1`, every start and every choice sequence,
the raw first exit has index one (with strict initial insideness for `a>0`).
Skeleton exit at index one by unit radius is universal, and the corresponding
full-horizon escape event and its quenched probability are both one.

At deterministic nonnegative time `t`, realized exit at unit radius is exactly
the event of positive realized count. The actual product clock has native
rate-two Poisson law, so complementation evaluates

`P.real (realizedRawExitEvent 1 start t) = 1 − exp (−2t)`.

The literal extended raw first-exit-time distribution function is identical.
The value is zero at `t=0` and positive whenever `t>0`, with exact value
`1−exp(−1)` at `t=1/2`.

No theorem at `a>1`, multi-step kernel estimate, uniform-family radius,
growing-ball corrector localization, Brownian escape comparison or tightness
statement is inferred. Unit-radius full-horizon probability one is not
confused with a general spatial-escape estimate.

## Late B — signed cancellation of the complete current correction (`d2/m6`)

`Probability/CorrectedNaturalProjectedCurrentMartingale` and client provide
**13 declarations**. This abandoned board direction received no verdict; it
was integrated only after independent mathematical reading, fresh principal/
client compilation and a new complete coordinator audit.

The actual next-correction kernel gives

`E[unfinishedStraddleCorrection² | stratum past] =
  (1/2) * physicalJumpBracketDensity`.

Meanwhile the signed complete unfinished self-/cross-residue has conditional
mean **minus** the same physical density/2. The remaining-current occupation
has opposite density/2, so the complete current occupation plus unfinished
residue has conditional mean zero. Integrating on the positive-time
pre-stopping past and then using the tower property for the smaller joint
natural past gives, at every positive deterministic time,

`jointNaturalCurrentResidueProjection s =ᵐ[P] 0`.

Zero initialization is derived separately. Every projection is therefore AE
zero at every time, so its conditional projections form a martingale. The
corresponding squared-increment-minus-occupation-version conditional mean
also vanishes for every strongly adapted occupation version. With the explicit
`R` and `hnull` from Wave 93, this yields the literal martingale for
`‖V(i)‖²−physicalOccupation` on the joint natural filtration.

**Quantifier warning:** the observed residual `physicalCurrentResidueCorrection`
is not proved zero. This is cancellation of its conditional mean, with AE
statements at individual times, not a common negligible path process or a
common right-continuous modification. Nor are model-specific reconstruction,
null visibility, off-diagonal covariation, mesh limits or tightness supplied.
The abandoned B decision must not be presented as an accepted board solution.
The client's zero observable has nonzero physical jump energy on its initial
stratum, so this is not won by taking all physical observables zero.

## Late C — the mixed Hermitian occupation/product dictionary (`d6/m1`)

`Probability/CorrectedNaturalNormalizedGridHermitian` provides **16 declarations**.
This also received no board verdict. The module defines the mixed completed
Hermitian bracket density, physical occupation density, centered-holding
defect, fixed/current occupation, full mixed unfinished self/cross-residue,
and completed-holding residual.

The occupation integral through a completed arrival is proved to equal the
completed Hermitian bracket plus its explicitly accumulated centered-holding
defect. On each good fibre, the next-arrival occupation splits as the fixed
occupation plus the current-jump occupation. The actual mixed corrected product
then has the exact decomposition

`raw product = fixed occupation + full current/unfinished correction
  + completed-holding residual`.

The expansion includes `R_i conj R_j + M_i conj R_j + R_i conj M_j`,
with `M_i conj M_j` retained separately. Diagonal specialization recovers the
existing real unfinished second-moment residue.

This source supplies genuine mixed API and an explicit residual; it does not
construct a mixed conditional-increment compensation or cancel its completed/
holding residual. It is not normalized planar covariance, a mesh limit,
tightness or QIP. Its definitions are elaborated independently of the
real-diagonal cancellation rather than simply replacing every `i,j` by one.

### Coordinator repair of late C

The source received five elaboration failures in the last interval-process
rewrites. Its first imports/coercion convention used `untopD`, whereas the
current finite-untop interface uses `WithTop.untopA_eq_untop` plus unfolding
`WithTop.untop`. Six occurrences at four error sites were replaced by one
**private**, independently checked helper `untopA_natCast`. The final interval
sum was made left-associated before applying `hsplit,hfirst`.

The original member source and initial failure log are preserved outside the
root. The accepted/coordinator-repaired input adds no public declaration,
weakening, custom axiom or extra hypothesis to any of the 16 named results.
All 16 direct declarations and all 16 aggregate declarations passed again with
only the permitted logical axioms and no errors, after re-elaboration.
This is a source-port repair, not a mathematical concession. The full root gate
was rerun after the merge-format correction described below.

## Integration and evidence

The accepted packages add twelve source modules / six independent audits /
107 unique declarations. Late B adds two modules / one audit / 13 declarations,
and late C adds one module / one audit / 16 declarations.
The total is **15 modules, eight direct audits, 136 direct and 136 aggregate
public probes**, with every declaration's full qualified name retained.

All six accepted replays were rerun (the final two at a clean pinned baseline
where necessary to separate the concurrent documentation-only header edits).
The late B initializer, client and direct/aggregate audits were affected by no
errors other than disclosed non-fatal linter warnings. Late C received the
mechanical repair above before integration; its repaired source was then
freshly replayed through the pinned root aggregate. One partly incorrect
coordinator replay invocation and incomplete packaging manifests were preserved
as setup failures, not disguised as proof failures. The completed final replay
compared both late source/audit sets and all baseline source/cache inventories.

The initial integrated root build passed **960 local modules**. The first
aggregate audit run exposed a coordinator **formatting** defect: the newly
appended names lacked `#print axioms`, causing a parser error in the final
`IntegratedAudit.lean`. The failure log is preserved in
`verification/run-960-audit-generation-failed.log`. The wrapper was regenerated
from the unchanged eight direct audits with the proper command before every
name, checked once for all 136 statements, and the complete gate rerun.
No theorem proof or conclusion was changed in this packaging repair.

## Verified final checkpoint

The complete integrated gate, including the regenerated aggregate format,
passed on Lean 4.33.1 with the pinned Mathlib:

- **960 modules / 683 unique registered audits / 889 aggregate imports**;
- **1,152 artifacts** (960 ordinary OLEans plus 192 retained sidecars);
- **2,260 unique integrated probes**;
- **13,093 permitted axiom groups** and **45 unique axiom-free declarations**;
- only `propext`, `Classical.choice` and `Quot.sound`, with no scanned
  placeholders or `sorryAx`.

All 136 new declarations have individual direct and aggregate axiom reports;
the 272 new permitted groups comprise 136 direct + 136 aggregate. No new
axiom-free declaration is added beyond the previous 45. The full audit rerun
took approximately 14 minutes and returned status zero after the format repair.

The authoritative logs are [`BUILD_960.log`](BUILD_960.log) and
[`verification/run-960.log`](verification/run-960.log), with hashes in
[`verification/run-960-checkpoint.sha256`](verification/run-960-checkpoint.sha256).
The machine-derived full checkpoint is
[`verification/wave94-targeted-pass.json`](verification/wave94-targeted-pass.json),
and exact source/audit/comment-header hashes are in
[`verification/wave94-sources-and-audits.sha256`](verification/wave94-sources-and-audits.sha256).
The old late-C coercions and first aggregate-format parser failure are retained
as separate logs, not omitted from verification history. The build and audit
are incremental against verified cache, not a from-empty rebuild.

Standalone command: `python3 scripts/build_square_ice.py --incremental`, then
`python3 scripts/verify_square_ice_additions.py`, using
`TMPDIR="$PWD/.scratch/tmp"`. The six accepted submissions and both reviewed
late artifacts are included. No principal target is proved.

## Remaining decisive obligations

Actual nonconstant changing-cell statistics, physical `H⁻¹` small-mass
logarithmic response, normalized planar predictable covariation and convergence,
actual `R`/`hnull` or an honest enlarged observation/null-completion interface,
conditional Gibbs/sign/radius inputs on one compatible model, corrector maxima,
higher-radius escape probabilities, Aldous/tightness/corrector removal, and
final Whitt/FCLT/moment assembly all remain open. Common-cluster density `p=0`
is still allowed, and complementary-winding upper bounds are unproved. The
sextic thresholds are conditional on unbuilt actual cell statistics. The new
cancellation is diagonal, not a normalized full planar bracket.

A solved board, a useful late artifact, new pairs of martingale projections,
or a high module/probe count must never be used to infer that `qip`,
conditional QIP, `thm:main` or `MainMomentStatement` is proved.

## Documentation and third-party licence consolidation

The root README now states `qip` first, including the exact three-part Lean
proposition `∃M`, quenched AE-`J₁` convergence, annealed convergence and
normalized identity covariance. `thm:main` is explicitly treated as its
second-moment corollary. No shortcut from the new cancellation to the full QIP
is claimed.

All third-party attribution and full upstream licences for recycled code under
`SquareIce/` are now carried by the single
[`THIRD_PARTY_NOTICES.md`](../../SquareIce/THIRD_PARTY_NOTICES.md).
Seven separate licence/notice files were removed only after verifying that all
their exact contents remain verbatim there, including the Atlas opening ML-use
restriction and the MarkovProcess copyright footer. Relevant source-header
links were updated. Carleson and JordanPick retain their separate vendored
notices. No external OLean was imported, no theorem was weakened, and no new
per-package licence file was introduced for the native Wave 94 mechanisms.

`FIVE_WAVE_CADENCE.md` records the requested external-source scouting, review,
five-wave synchronization and honest reporting cadence. Synchronization of the
already verified Waves 89–93 checkpoint to the connected GitHub repository was
completed and independently read back. Wave 94 becomes eligible for the next
five-wave report only after this whole integrated gate actually passes.
