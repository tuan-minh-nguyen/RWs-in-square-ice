# Wave 64: joint covariation, saturated cutoffs and quenched fourth jumps

The complete **650-module / 447-audit** checkpoint integrates all eight
independently reviewed directions of `smwu7jfdo`. There are **8 new source
modules**, **8 new audits**, **579 aggregate imports** and **177 new declaration
audits**. Complete verification reports **7,747** permitted axiom groups. The
solved board is not a proof of the faithful `qip` or `thm:main`.

All eight new sources and the aggregate were freshly elaborated; the other 641
modules reused their verified cache. The complete verifier and source scan
passed, with only `propext`, `Classical.choice` and `Quot.sound` in audited
declarations. This is an incremental cache-assisted checkpoint, not a
from-empty-cache rebuild. The `qip` proposition and `MainMomentStatement`
remain unchanged and unproved. No member assertion of completion is used as a
proof.

## A. Consecutive-block Hermitian covariation and age/current residue

`Probability/JointHermitianCovariationBridge.lean` proves both Hermitian
future/past cross-block orientations on the actual joint natural past. For
`r≤s≤t`, it establishes adaptedness of the past increment by filtration
monotonicity, uses the common two-axis martingale for the future increment and
justifies the conditional-expectation pull-out by genuine `L²` product
integrability. This is not an independence assumption. Integrated cross-block
orthogonality follows, and two-block Hermitian covariance telescopes while
retaining all same-block mixed products.

For positive `r≤t`, exact endpoint subtraction expresses diagonal increment
second moments as the difference of fixed-time physical occupation, one-half
outgoing density and unfinished self/cross residue. Inverse spatial scaling
carries the exact inverse-square factor. At positive `s`, tower restriction to
the joint natural past gives remaining-current occupation in terms of a
conditional outgoing physical density. That density is not asserted to be
natural-past measurable. Zero-left-endpoint physical occupation,
normalized bracket/covariance convergence and same-block off-diagonal zero are
not established.

## B. Seed-saturated actual dyadic fields

`Components/SaturatedActualDyadicBand.lean` reindexes literal finite active
fibres while preserving actual signed zero-on-infinite values. Saturating over
every odd seed turns shifted-seed covariance into pointwise even-translation
covariance without the refuted all-environment finite-component carrier. A
radius-tail constructor retains the literal DKKLM-tail hypothesis; it is not a
construction of the tail or Gibbs measure.

The dyadic bands `(2^n/2,2^n]` cover all radii at least one, with radius one in
band zero, uniquely. Consequently the actual scale-varying fields are bounded
and even-covariant separately at each scale. Unique activation, finite-sum
reindexing and a finite supremum prove exact finite-cylinder stabilization and
identify the limit with `fullCylinder` at actual odd spins. No global finite
range, odd-translation covariance, uniform-in-scale moment, infinite-family
estimate, or original full-plane `G_n` analytic bound is proved.

## C. Actual balanced-arrow marginal laws

`TorusLimit/BalancedArrowOrientationLaw.lean` derives complete one- and
two-arrow real test-function expectations from global reversal on literal ice
environments. The latter depends only on the uncentered product covariance;
same/opposite weights are `(1±C)/2`, with `|C|≤1` and the exact extremal
almost-sure relationships. Independence is neither assumed nor inferred.
Translation, transposition and periodic-lift covariance bridges are specialized
only to the appropriate actual laws and weak cluster points. Balanced-sector
transpose invariance is not asserted.

Balanced columns and zero-winding columns/rows have exact finite arrow-
covariance sums with `ZMod` wrapping. These are finite boundary/winding
projections, not a Gibbs uniqueness result, DKKLM/DCHLRR tail inputs,
conditional component fair-sign law or ergodic full-plane limit.

## D. All-positive-mass skew-range sources

`Analysis/SkewRangeSourcePositiveMass.lean` derives
`aλ(AW)/‖W‖ ≤ ‖A Hλ⁻¹(AW)‖` from skew adjointness and Cauchy--Schwarz, together
with `aλ(V) ≥ λ‖V‖²/(λ+‖S‖)²`. It proves nonzero reversible source and
positive dual-skew energy whenever `AW≠0`, and an explicit rational response-amplitude
floor. The actual uniform `3×3` application has forcing `A(phi 0)`, not `phi 0`.
A skew potential for the original physical source is still missing. The result
is not a full-plane original-source positivity theorem, normalized period-limit
or small-mass logarithmic law.

## E. Two-way scaled small-mass response transfer

`Analysis/ScaledSmallMassResponseTransfer.lean` gives the exact trace sandwich
for symmetric coefficient `ν≥1`. Unit-to-scaled transfer has explicit constant
and positive threshold; scaled-to-unit return uses the opposite half of the
sandwich at mass `νλ` and a square-root logarithm constraint. The free term two,
proof terms, positivity and threshold arithmetic are retained without response
monotonicity or full/reversible-minimizer identification.

The conditional moment corollary proves `MainMomentStatement` from precisely
the actual scaled-response gate via the existing Green--Kubo/Tauberian
assembly. That actual gate is not supplied here, and the module gives no
uniform-in-ν or unconditional main theorem.

## F. Original old-law covariance at two origin-neighbours

`TorusLimit/BoundaryInsertionOuterMomentOriginNeighbours.lean` proves the
original differently normalized old-law order in every modulus when both
vertices neighbour the normalized origin. Actual height increments force
absolute height one; positive double wiring therefore forces both values to one
and the new average to zero. The old average is exactly four times its sign-
disagreement probability, including literal empty/zero-division conventions.
Equality/strictness criteria, a free/free geometric strictness bridge and a
genuine nonadjacent non-origin four-torus witness are proved. This does not
solve general nonadjacent/non-origin covariance, inverse-tilt normalization or
all-profile comparison.

## G. Finite-grid normalized maximal increments

`Probability/NormalizedFiniteGridMaximal.lean` samples the joint natural
filtration at a deterministic grid and subtracts an integrable random base to
obtain a Banach-valued increment martingale. Conditional Jensen makes its
squared norm a nonnegative submartingale. Mathlib's weak Doob maximal estimate
bounds the finite-grid tail by the terminal second moment, with exact positive
amplitude/threshold normalization and a conditional `K/ε` corollary. No cross
terms or fourth-moment assumption are discarded.

It is a finite-grid increment result, not a continuous-time maximum, uniform
terminal second-moment estimate, J1 tightness theorem or corrector-removal
argument.

## H. Quenched changing-field fourth and maximal jumps

`Probability/QuenchedChangingFieldFourthJump.lean` proves bounded-corrector
environment measurability/integrability of the literal full-plane quenched
fourth-jump moment through its fixed-clock skeleton representation. Tonelli
transfers summable annealed normalized fourth-jump errors to summable quenched
errors on one probability-one environment event. The changing dyadic family
uses the actual `tiledTrialVector` and its per-index finite-range band, not a
fixed field or globally bounded corrector.

On the same AE event, fixed-environment expectations of canonical normalized
maximal squared corrected skeleton jumps tend to zero. The corollary retains
precisely the two existing cell-moment series. It supplies neither those sharp
statistics, continuous-time maxima, pathwise control, tightness, corrector
removal nor a final QIP assembly.

## Remaining work

Original full-plane Gibbs and conditional-component sign/radius laws, DKKLM/
DCHLRR inputs, actual bounded-covariant/cutoff analytic estimates and cell/moment
summability remain open. Also open are the normalized natural bracket, terminal
residue convergence and maximal path/J1 tightness, general insertion covariance,
original-source small-mass response and both actual physical response halves.
Finite-cylinder stabilization, event-dependent AE limits and conditional moment
reductions do not discharge them. Both faithful targets remain unproved; no
counterexample to the paper has been established.

## Evidence

[BUILD_650.log](BUILD_650.log) builds all **650** local modules: eight new
source modules and the aggregate fresh, with 641 baseline modules cached.
[verification/run-650.log](verification/run-650.log) verifies **447** audits
and scans **650** local Lean source files, with **7,747** permitted axiom
groups. The root has 650 ordinary `.olean` files plus 48 each of the retained
sidecar kinds, 842 artifact files altogether. Only `propext`,
`Classical.choice` and `Quot.sound` occur in audited declarations. All eight
new source/audit pairs are byte-preserved from the independently checked
member handoffs.

Integrity records:
[verification/wave64-sources-and-audits.sha256](verification/wave64-sources-and-audits.sha256)
and [verification/run-650-checkpoint.sha256](verification/run-650-checkpoint.sha256).
The complete public proof-body review and its model limitations are recorded
in [QIP_PUBLIC_SOURCES.md](QIP_PUBLIC_SOURCES.md). This wave was developed
locally without GitHub synchronization; the `solved` board state is not
mathematical completion.
