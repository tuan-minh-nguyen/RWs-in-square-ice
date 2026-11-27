# Finite compensation, band conversion, sharp slices and dyadic source bands

## Scope and proof boundary

This integration combines four bounded packages:
`ObservedFiniteSegmentPredictableTwoPeriod`,
`NativeAbsoluteBandConversion`, `NativeBalancedSliceSharpTwo`, and
`PhysicalDyadicSourceBand`. The first establishes a genuine
finite two-residual-period predictable clock/coefficient process on the actual
`observedFiniteKernel`/`Kernel.partialTraj` spatial law. It is not an
all-arrival continuous-time covariation, a next-choice synthesis of the whole
spatial walk, a normalized FCLT or QIP, or a small-mass/physical-response
argument. `MainMomentStatement` and `thm:main` remain open.

## Construction and conditional moment calculation

The carrier consists of two independent rate-two residual gaps and an arbitrary
spatial law. The prefix towers are
`initialPast = current state`, `firstPast = (g0,current state)`, and
`secondPast = ((g0,g1),current state)`. Their comaps form a monotone filtration,
with terminal constant process after time two. The later residual is proved
independent of the completed earlier clock/space pair, not of the full spatial
future. No IID spatial-choice or global strong-Markov law is introduced.

For bounded measurable `F₀` and `F₁`, with explicit measurability on
`ℝ × Lattice`, the innovations are
$$\Delta_0=(g_0-\tfrac12)F_0(\mathrm{initialPast}),\qquad
  \Delta_1=(g_1-\tfrac12)F_1(\mathrm{firstPast}).$$
All required `L²` bounds derive from the exponential moments and coefficient
bounds. Conditional on the appropriate prefix, innovations have zero mean,
second moments `F²/4`, and zero first/later cross moment. The cap and unfinished
parts retain their nonzero mixed covariance; they are not declared orthogonal.
Consequently the finite process `M` and compensated square `M_t²-B_t` are both
actual `Martingale`s on the constructed filtration. Scaling by `a` gives the
process `aM` and bracket `a²B`, not the incorrect factor `a`.

The direct actual-kernel corollaries replace the arbitrary spatial factor by
the original prefix-conditioned `Kernel.partialTraj` law projected to the
observed finite walk. The second predictable coefficient does not inspect the
next spatial choice; this restriction is explicitly part of the result's scope,
rather than evidence that the whole continuous path has been constructed.

## Nonconstant native client

The diagonal current client uses the actual `exitVisibilityDiagonalEnvironment`
and `observedRealTimeFuture`. Its second coefficient is the first residual,
clamped to `[0,1]`, times the east-current indicator. At scale
`a=(sqrt 2)⁻¹`, the terminal bracket on an east-current prefix is
$$(1+\operatorname{clamp}(g_0)^2)/8.$$
At residual zero it is `1/8`; at residual `1/2` it is `5/32`, a strict increase.
At residual `1/2` and lag `log 2`, the normalized mixed coefficient is
$$\log(2)/64-3/512>0.$$
Both finite-kernel martingale theorems are instantiated on these nonconstant
coefficients. All coefficient measurability and boundedness hypotheses are
proved, not inferred from countability of a non-countable carrier.

## Absolute-band datum conversion

`NativeAbsoluteBandConversion` bounds the complete old-minimizer weight by the
constant-datum trial, retaining the true unscaled residual. With
`S(g)=Σf|g(f)|²`, `p=WithLp.fst Q` and `q=WithLp.snd Q`, it proves
$$E_{old}\le\|p\|^2+\nu^{-2}\|Cq-K_0(Cp)\|^2,$$
$$\|K_0(Cp)\|^2\le4S(g_0)\|p\|^2,$$
$$E_{old}\le(1+8\nu^{-2}S(g_0))\|p\|^2+2\nu^{-2}\|q\|^2.$$
The constant-stream case is an equality for the first trial comparison, with
unit-rate pure-potential evaluation `(1+4c²)||p||²`. Thus the old residual is
not dropped in the variational step.

The integrated conversion multiplies this bound by the literal next-band
absolute face energy. It retains both integrability hypotheses and the
original augmented law product the independent offset law, with no old/band
independence assumption. The nonzero-old-field client uses an actual bounded
covariant constant datum of height `1/2`, not an asserted cumulative successor
pair, and the charged actual native band. Their face square sums are one,
the old-minimizer energy and Dirac statistic are exactly two, and the converted
cap is nine. There are 18 signatures and permitted-axiom reports. This is an
explicit local moment conversion; it leaves the finiteness and statistical
smallness of the joint old/new face moment unproved.

## Sharp actual two-torus slices

`NativeBalancedSliceSharpTwo` constructs two literal horizontal-arrow-pattern
events on the native `RectIceEnvironment 2 2` carrier. Ordinary kernel
`decide`—not `native_decide`—evaluates the actual eighteen-state space: the
slices have six and four states, are disjoint, lie inside balancedness, and
cover its ten-state sector. Their successive conditional probabilities are
exactly `6/18` and `(4/18)/(12/18)`, namely `1/3`, and the generic product
estimate becomes the actual balanced probability `5/9`.

For **every** two-slice family contained in balancedness, with `ε≤1` and two
conditional probabilities bounded below by `ε`, the library proves `ε≤1/3`.
It also proves that any size-uniform family satisfying the native rectangular
slice-floor assumptions must have `ε≤1/3`, by specializing to the side-two
cell. The ordinary checkerboard and its distinct global reversal supply
nonempty clients in the two slices. All 42 public declarations, including the
five decidable instances and eight client declarations, have full-root
signatures and permitted-axiom reports.

This is a sharp finite necessary condition and a useful local construction.
It does not create a size-uniform rectangle family, produce raw convergence,
mixing, DKKLM/radius statistics, an intended E1 realization or QIP.

## Periodic low/dyadic physical source bands

`PhysicalDyadicSourceBand` proves `spectralLambda≤4`, decomposes the exact finite
periodic resolvent sum into the low window and open-left/closed-right dyadic
shells, and exhausts the complete finite spectrum once `4≤2^Nλ`. With `M_j`
the literal spectral mass on shell `j` and `R_j` its resolvent contribution, it
proves
$$((1+2^{j+1})\lambda)^{-1}M_j\le R_j
  \le((1+2^j)\lambda)^{-1}M_j,$$
with the corresponding low-window `(2λ)⁻¹`/`λ⁻¹` bounds and complete two-sided
scalar sums. No zero-frequency atom or unavailable tail is discarded.

The actual dual-skew-energy specialization uses the physical Fourier weights of
the reversible-minimizer source `A H_λ⁻¹ V`, not an arbitrary weight. Retaining
one band or the low window gives a lower bound for the nonnegative dual-skew
energy and for the full-minimizer response amplitude, with the existing `λ³`
and `(‖S‖+3)²‖V‖²` normalization intact. The actual uniform `3×3` lifted-law
client proves eventual positive low-window source mass, dual-skew energy and
response amplitude at large mass. All 16 new public declarations have
full-root signature/axiom checks; the member's layered source/spot audits give
35 permitted reports in total.

This does not evaluate a nonzero small-mass dyadic client, supply spectral-mass
rates, give an upper massive-response estimate or establish the logarithmic
trace gate. Periodic finite examples are not a substitute for the intended
nonperiodic plane law.

## Verification and open next steps

The coordinator reran the submitted reproduction against the complete 1,430/911
root. Fresh library/client elaboration, canonical full-root auditing and
stripped-source scans passed. There are 125 public full-root signature/axiom
reports, two local-instance reports and three private-helper reports; all 130
use only `propext`, `Classical.choice`, and `Quot.sound`, with no errors or
warnings. Submitted source hashes were unchanged and the complete root snapshot
before/after the replay had digest
`fed9e649f7fd0dcc677557196eb6e7112326e05235c5dc6b5d5f48afdae546dc`.

The conversion reproduction also passed all 18 declarations with only the
permitted axioms, unchanged root inputs, and no compiler diagnostics.
The slice and spectral reproductions also passed, with 42 and 35 layered
reports respectively. The coordinator additionally ran a full-root audit of
all 16 spectral declarations, not merely the member's three root spot checks.
There are 201 new full-root signature/axiom reports across this integration,
plus the five process private/local reports and the separately counted layered
spectral checks. The combined dependency-aware root build and registry are recorded in
`BUILD_1438_dependency_aware.log`, `verification/run-1438.log`,
`verification/final-1438-gate.json` and
`verification/source-1438-scan.txt`; exact source and evidence hashes are in
`SMWZJ0CDN_SM_WZKAE7N_INTEGRATION.sha256`. Historical diagnostics, including the
unrelated modified `IntegratedAudit.log`, are not in the publication manifest.

The unresolved process work is now sharper: extend beyond two periods without
losing the original spatial history, handle next-choice arrival synthesis,
prove the deterministic normalized bracket limit and Whitt/FCLT inputs, then
remove localization and establish tightness/J1 quenched and annealed limits.
Those remaining steps are not implied by the finite martingale results.
