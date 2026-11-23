# Wave 33: response comparison, shell summand, isotropy obstruction and exploration inputs

Source: `attachments/autoformalise-the-lean-code-rnuv/main.tex`.
This supersedes the pending/next-campaign details in [WAVE32](WAVE32.md).
The previous completed global checkpoint was 347 sources and 177 audits. The
seven accepted `smwrdjwop` directions below are integrated as **eight new Lean
modules**, each rebuilt in the root and checked with its own separate-import
audit (**eight new audit files**). Their 126 separately audited declarations
use only `propext`, `Classical.choice`, and `Quot.sound`. The complete root
pipeline now passes **355 sources and 185 audits**; see `BUILD_355.log`,
`verification/run-355.log` and `verification/run.log`.

The accepted campaign's `solved` board means only that its seven submitted
directions were judged with bounded scopes. One spatial phase-difference
direction ended without a submission. **`thm:main`, `celall`, genuine
small-mass response, and `qip` remain unproved.**

## Deterministic response comparison

`SquareIce/InfiniteVolume/JointCelmass2Comparison.lean` combines the checked
actual arrow-only joint resolvent, optimized residual-gap comparison and
literal joint dual residual budget. It gives the original model's scaled
massive-response comparison on the actual forcing, with exact upper pair
`cellError + 2√(primal*dualUpper) + dualUpper`.

At `lambda*r²*s² = 1` it separates all coefficients in the common-scale
comparison, retaining the real cell-isotropy input and every moment constant
`CU, CM, CZ, CG, CU4, B4, C2`. The `L⁴`, `L²`, trial-mass and cell-gradient
coefficients are proved algebraically, including the factor 256 and residual
mass `2*lambda`. The normalized omitted amplitudes are not shown to be small;
the raw scale `r⁻¹*s⁻³/²` in the fixed-normalization case is a quantitative
remaining gate, not an assertion of decay. The base-mass comparison is also
proved. This is not an unconditional proof of the source proposition
`celmass2`.

## Spatial analysis

`SquareIce/Analysis/B1A2LowModelZeroUncutRiesz.lean` proves an actual periodic
`L¹` bound for the literal untruncated-Riesz third-outer physical shell
summand:
`26624π³(2π)³ * 2^j`. The numerical scaled contribution is bounded by
`3328(2π)³*2^j/R³`, under the stated positive scale and nonzero-frequency
conditions. It uses the weighted third-derivative estimate on the actual
annular support, not the disproved unweighted-supremum route. The distinct
cutoff-derivative Leibniz terms remain explicitly separated and are **not
estimated**, so no full shell bound, CZ class or shell Cauchy difference is
claimed.

`SquareIce/Analysis/CelisoCornerCounterexample.lean` computes the complete
weighted squared-variational cell response for the literal 2×2 corner stream.
Transpose/sign averaging leaves the potential and flux within-block
off-diagonals `-191/1488` and `3/62`, both nonzero. This disproves the
transpose/sign-only scalarity argument, not `thm:main` or full square-isotropic
cell response. An oriented one-axis reflection preserves the weighted inner
product, variation subspaces and stream intertwining, and supplies exact
minimizer/coarse-entry covariance; the four-stream algebraic average cancels
those off-diagonals. The sample is not realized by `ActualBandData` and no
real band-law pushforward or expectation has been obtained.

## Finite square-ice probability and radius geometry

`SquareIce/Components/CrossingFirstMoment.lean` proves that a literal
all-plus left boundary excludes an alternating crossing family of length at
least two. Under the explicit finite-cardinality predicate
`LeftBoundaryPlusBranching`, it derives the first-pair expectation bound
`1-k^(-(48n+1))`, strictly below one for `k≥2`; it also specializes this to
the literal normalized-height zero-winding square-ice ensemble. The
branching hypothesis remains to be proved for that ensemble. No ordered
pathway, `q^m` decay or uniform-in-`n` DKKLM radius tail follows.

`SquareIce/TorusLimit/RadiusTailStrictCalibration.lean` computes flat odd
profile's positive even spins, zero alternating arm number and unit cut-arm
counter. It proves a strict normalized full-profile radius-tail/cut-arm
comparison with a positively weighted witness, on empty-wired even tori for
odd seed and `L≥64`. This rules out an unqualified reverse/equality estimate;
it is not an arm probability bound.

`SquareIce/TorusLimit/ArmCompactActualBand.lean` proves that the **complete**
top-valued component-radius tail is locally persistent, including infinite
components. A finite agreement path preserves remote membership; in the
finite-component case oddness puts both seed and remote face in the dual fill
and forces the required radius. Consequently Portmanteau transfers uniform
complete-tail bounds to weak clusters without assuming a.e. finiteness first,
and vanishing uniform tails imply finite components and conditional
`AEActualBandData` storage. The actual uniform vanishing DKKLM arm/radius
bounds, weak approximation and full-plane law remain missing.

## Ray–Spinka exploration

`SquareIce/Probability/RaySpinkaReflection.lean` constructs color-0 region
reflection on actual finite proper colorings, its extension-fiber equivalence,
path-height negation and fair sign averages. It proves exact conditional
history/sign factorization for the supplied reflection-compatible finite
exploration data.

`SquareIce/Probability/RaySpinkaEssentialLoops.lean` adds first-inside index
specification, inside/outside count identities on strongly nested traces, the
corrected return length, actual enclosed dyadic-box exponent and prefix
filtration measurability. An `EssentialExplorationSign` with invariant trace
and genuine two-unit increment has exact conditional fair increment law on
the actual resampling fiber. The adaptive outermost-loop selection still
needs the trace, nesting/reflection and increment witnesses; no essential-loop
existence, stopped joint-process, scale-loss probability, two-step success or
DKKLM tail is thereby supplied.

## Remaining gates and public-source policy

The next campaign `smwrexkt6` works on cutoff derivatives and inner/mixed
shells, actual shell spatial differences, reflection covariance of the real
band law, the omitted `N4`/`N2xi` moments, square-ice finite energy and ordered
crossings, adaptive essential-loop stochastic identification,
finite-cylinder/weak-limit identification and actual large-scale rooted
probability. Missing probabilistic inputs cannot be renamed as new
assumptions to obtain a completion claim. A `solved` campaign board does not
constitute a proof of the main estimate.

Each direction is required to inspect current public GitHub and primary
sources, with exact commit, license, toolchain and actual adapted content.
No upstream Lean 4.35/4.36/4.37 migration is allowed. Local Lean 4.33.1 builds
and separate-import axiom audits, not repository descriptions or build cache,
are the verification evidence. See [UPSTREAM](UPSTREAM.md) for adopted upstream
sources; new searches must be recorded individually rather than inferred from
this historical inventory.
