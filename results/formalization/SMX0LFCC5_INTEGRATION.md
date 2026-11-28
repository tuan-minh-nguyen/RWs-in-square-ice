# Integration of `smx0lfcc5`: fair-carrier, normalization, flip and residual fragments

## Status and scope

All eight members of `smx0lfcc5` submitted checked bounded results, and all
were accepted only after coordinator review and private reproduction.  This is
not a solved-paper claim.  The packages below combine into useful fixed-cutoff,
raw-skeleton and conditional path/cell mechanisms; they leave the intended
statistical realization and main physical limits open.

| Package | New declarations | Scope |
|---|---:|---|
| `CumulativeFairResidual` | 39 | Finite-range phase/offset infrastructure, fair cumulative mean-cell normalization, physical residual-current and full augmented fixed-cutoff dual budget. |
| `CorrectedSkeletonRealFreedman` | 12 | Real corrected outgoing-skeleton conditional-second-moment bracket and two-sided running-maximum Freedman estimate. |
| `PhysicalQsizeBridge` | 4 | Transfer of transverse logarithmic lower energy and `qtnorm` to the dyadic lower `qsize` normalization, including finite prefixes. |
| `NativeTorusFlipDefect` | 18 | Exact finite-volume native-flip escape correction, one-sided measure bias and common-limit cylinder equimeasure under vanishing escape. |
| `TiledQuenchedOccupationClock` | 12 | Every-fibre clock occupation integrability, exact raw `qgood` equivalence and annealed mean identities from supplied `hceliso`. |
| `CPSTColoringFiber` | 8 | Surjectivity and anchored uniqueness of proper-colouring lifts; exact vertical-six fibre and non-uniqueness of CPST height laws after colouring reduction. |
| `PhysicalSourceZeroMode` | 9 | Zero-frequency exclusion of the actual physical source on a stationary finite-period model, and fixed-period nonzero-spectral-window reductions. |
| `TiledCorrectorQbrsumResidualAELimit` | 2 | Outer-measure Borel–Cantelli lemma without measurability of events and normalized AE signed cell-residual limit from the retained probability inputs. |

The total is **104 declarations**, each with a full-`@` signature and its own
axiom report in the canonical registry.  A solved swarm board is not used as
evidence of mathematical or canonical completion; the completed root gate and
frozen-input comparison are authoritative.

## 1. Fair cumulative augmented-cell comparison

This wave's central cell advance uses the actual bounded covariant augmented
field.  For finite-range scalar phase sections, it constructs the actual
fixed-phase, fixed-offset and joint cell-data maps.  Translation invariance of
the full environment/fair-phase law handles odd anchors with the true
checkerboard covariance; finite-range bounds justify Fubini and the
environment/offset integrations.  There is no invented whole-function
`FiniteRangeFaceField` section for the normalized cumulative field.

The residual estimate retains both incident cells and the physical
`coordWeight` seam half-weights.  With `Z_i` the two-axis glued physical
residual, it proves

$$\nu\int Z_i^2
  \le \int_\sigma \mathrm{centreResponse}_\sigma(P,P)
      -2\langle p,q\rangle.$$

The fair matrix is the phase average of matrix entries, not a choice of one
phase's inverse flux or defect.  All sixteen entries are included.  Full-cell
Young comparisons and zero trials prove pressure at least one, positive pure
flux and `nu ≤ s`.  For the normalized cumulative field, the accepted
per-phase diagonality persists after averaging, yielding its own fair
`(s,d)` with `d ≥ 0` and `s > 0`.  No equality `s₀=s₁` or `d₀=d₁` is used.

At aligned datum `P = pair p (s•p)`, with `p` a unit vector, this gives
`8*nu*augmentedResidualCurrentSq ≤ 8*s*d`.  Under the explicit `d ≤ 1`
hypothesis, the corresponding `celener` estimate gives native
`hG ≤ (2*nu⁻¹)*s`.  The final theorem adds mass, actual `u/u₄`, N4/N2 and the
full physical residual-current term.  With `T=s*d+s⁻¹` and literal
`lambda*r²*s² = 1`, its right coefficient is
`4*(2*nu⁻¹) + 8 + 4*C_nu(G)*B4 + C2` multiplying `T`; none of the
residual-current channels is silently omitted.

This remains fixed cutoff.  `hfinite`, reflection/transposition/reversal,
`1 ≤ s`, `d ≤ 1`, square-cell/radius/common-scale inputs and N4/N2 are all
retained.  No augmented `hdecomp`, base-generator massive-response identity,
changing-cell evolution or small-mass logarithm is asserted.

## 2. Physical normalization and the finite-period zero atom

For positive `sCell`, let `V` be the transverse energy and assume an eventual
lower bound `c*log r ≤ V r` together with actual `qtnorm` for
`transverseEnergyAmplitude V = sqrt V`.  Eventually `qtnorm → 1` gives
`sCell > sqrt(V)/2`, hence `sCell² ≥ V/4`.  At dyadic times,
`log(sqrt(2^n)) = n*log(2)/2`; for `n ≥ 1`, `n+1 ≤ 2n`, producing a fixed
positive eventual coefficient.  A separate induction changes that coefficient
on the finite prefix only, yielding `radiusC > 0` with
`radiusC*((n:ℝ)+1) ≤ sCell n²` for every natural `n`.  The DCHLRR corollary
still takes the original strict subsequence torus limit, positive-log input,
and `qhcomp` comparison between the two energies.  No identity
`sCell = sbar` is inserted, and no upper `qsize` bound is derived.

Independently, for every `TranslationPeriod D n`,
`modeOperator D 0 (D.skewPart V) = 0`: the zero Fourier mode has zero
Dirichlet energy, the actual ice rule kills `A` there, and skew-adjointness
proves orthogonality to its range.  The physical source, including `driftXi`,
consequently has zero zero-frequency spectral weight.  Low-frequency source
resolvents can erase zero exactly.  When every nonzero spectral eigenvalue
exceeds `lambda`, the whole low window vanishes; a finite positive set supplies
a positive extinction cutoff at each fixed period.  There is no
uniform-in-period spectral gap, nonperiodic limit or three-halves/mixed-time
estimate.

## 3. Exact native torus-flip escape defect

For an involutive `T` and injective finite lift `L`, define survival by
`T(L ω) ∈ range L`.  A chosen surviving partner is unique by injectivity,
and involutivity makes it an involution, including on any lift-invariant
carrier.  Surviving counts therefore cancel exactly:

$$\mathrm{full}(T^{-1}C)-\mathrm{full}(C)
 = \mathrm{escaping}(T^{-1}C)-\mathrm{escaping}(C).$$

Each escaping contribution lies between zero and the total escape count, so
the normalized real-measure bias on any measurable invariant carrier and
cylinder is at most the **probability of native flip escape**, with factor one.
No torus flip invariance is assumed.

For the original finite-height marked cylinder, openness and the existing
full-plane finite/radius interfaces establish null frontier and torus-mass
convergence.  Together with the accepted flipped-stratum convergence, squeeze
and uniqueness of limits imply equality of common-limit flipped and original
`GoodSeeds/FiniteComponent` cylinder masses **if**
`nativeTorusEscapeSet (2*(k+1))` has real probability tending to zero.
The hypothesis is explicit and unproved.  The package establishes neither its
nonvacuity, a global `MeasurePreserving` law, restricted DLR/fair-sign
invariance nor intended square-ice realization.

## 4. Corrected real skeleton and running maximum

The raw corrected outgoing skeleton supplies an actual real coordinate and
its conditional-second-moment bracket.  At time zero this is the initial
second moment; after a revealed prefix it is the outgoing-kernel integral of
the squared real next corrected increment.  Prefix information is retained;
no independent spatial response is invented.  The cumulative densities are
nonnegative, predecessor measurable and start at zero.

With the existing uniform bound `b(F)` on corrected innovation and terminal
bracket `Q_n`, the resulting two-sided running-maximum event satisfies

$$\mathbf P(t\le\max_{0\le k\le n}|M_k|,\;Q_n\le v)
 \le \operatorname{ofReal}\!\left(2\exp\!\left({-t^2\over2(v+b(F)t/3)}\right)\right).$$

The specialization uses the true tiled coordinate-unit datum with stream
component retained for both axes.  This is raw skeleton time, not continuous
physical time or the separate augmented-environment bracket.  The
completed-arrival process was not substituted for it: its centred exponential
holding increment is unbounded, so naive bounded-jump Freedman is unavailable
without an additional truncation argument.  This is a limitation of that
route, not a counterexample to continuous-time statistics.

## 5. From clock occupation integrability to `qgood`

Every observable of the actual tiled skeleton subordinated by
`realizedJumpClock` is a finite piecewise-constant sequence on a bounded
interval.  It is therefore integrable on every `Ioc`, with the exact sum of
completed holding contributions plus the current unfinished interval.  This
proves the `cellBracketG`, `cellBracketD` and raw difference-energy
integrability conjuncts on every quenched fibre; no finite-moment assumption
is introduced.

For `s > 0`, `cellBracketG = s⁻¹‖F-R‖²`, so the literal
`TiledQuenchedGoodOccupation` is exactly equivalent to

$$\int_0^T\|F-R\|^2 \le CTs^{1-\delta}
\quad\land\quad
\int_0^T(\|F\|^2+\|R\|^2)\le CTs.$$

The real-power identity `s*s⁻ᵟ = s¹⁻ᵟ` is used, not integer exponent
rewriting.  This discharges integrability but proves neither scale inequality.
The zero-boundary primal decomposition also gives the necessary datum energy
lower bound.

At a supplied literal `hceliso` evaluation, stationarity of the original
joint environment/offset law gives exact annealed changing-time means

$$\mathrm{Occ}_{ann}(\|F-R\|^2)=T\,sd/(2\nu),
\qquad \mathrm{Occ}_{ann}(g)=T\,d/(2\nu).$$

For positive `T`, the resulting `g` mean budget is equivalent to
`d ≤ 2νCs⁻ᵟ`.  These are mean-only identities, not a pathwise `qgood` event,
concentration inequality, `qavsum`, `qmom` or good-complement tail.

## 6. Actual AE cell-residual limit and its retained inputs

A finite-measure outer Borel–Cantelli argument needs no measurability of the
exceptional events.  Summable real probabilities at thresholds `1/(k+1)`
supply, after `toNNReal` and finite-measure non-top conversion, a common AE
event where every such threshold binds eventually.  Countable intersection
and `tendsto_zero_iff_abs_tendsto_zero` give real convergence.

Applying this to the already-integrated changing-path residual estimate gives
AE convergence to zero of the signed
`tiledQuenchedCellBracketErrorIntegral / physicalDyadicSpatialScale²` at
horizon `2^n*m`.  The denominator is the exact paper scale, with `sCell` and
`sbar` kept distinct.  Required `hgood/qgood` occupation budgets and
integrability, `hbadBound`, `qsize`, `qtnorm`, positive amplitudes, changing
fields/cells/data and nondegeneracy constants are all unchanged.  The clock
package above discharges only the integrability part of the residual
consumer's `hgood` input, not its two budgets or event tail.

This proves neither the divergence-current and centered-`d_r` contributions,
sup-time control, full `qbrsum`, the three normalized corrected-bracket
limits, tightness/FCLT/J1 nor QIP.

## 7. Proper-colouring fibres do not determine CPST heights

Every proper three-colouring with an even integer origin representative of
its colour has a unique CPST homomorphism-height lift: unit increments and
even anchor propagate the required coordinate-sum parity, and anchored
path-integral uniqueness gives the height.  Representatives `0,4,2` cover
every `ZMod 3` value, so unanchored colouring reduction is surjective.

Two unanchored heights have the same colouring precisely when they differ by
a unique vertical six-shift (`verticalShift (3*k)` adds `6k`).  Parity gives
divisibility by two, colouring gives divisibility by three, and the native
height extension theorem promotes their equality globally.  For every
probability law `μ` on CPST heights, its vertical-six pushforward `ν` is
nonetheless different from `μ`, by the impossible nonzero-translation
invariance of its integer origin marginal, but has exactly the same colouring
law.  These derived comparison laws are not asserted to be square-ice/Gibbs
realizations.  No CPST uniqueness theorem, entropy affinity, ergodic
extremality or `MaxEntropyColoringUniquenessInput` follows.

## Explicit nonclaims and next obligations

Nothing integrated here constructs the intended complete realization or
discharges its sourced common-limit/radius/DCHLRR data; proves changing-scale
`celiso/celshort/celwide/celall/celmass2`, direct physical dual-skew or
`SmallMassMassiveResponseLogBounds`; supplies all N2/N4, qgood, qsize/qtnorm
or radius statistics; finishes continuous-time subordination for the
skeleton estimate; proves normalized tightness/FCLT/J1 and identity
covariance; or proves `qip`, `MainMomentStatement` or `thm:main`.

The next obligations remain precise rather than inferred from counts:
carry the fixed-cutoff fair augmented budget to the actual nonperiodic
base-generator response; establish the statistical changing-cell
contraction; control flip escape or the alternative restricted-flip input;
prove the actual occupation bounds and exceptional tails; and join those
inputs to the continuous-time corrected-process and normalized-limit chain.

## Completed canonical verification

The completed canonical check verified **1,575 local Lean source files** and
**985 registered audits**, reporting **25,644 permitted nonempty axiom groups**
and **372 axiom-free reports**. The 104 new declarations have registered
full-`@` signature and individual axiom coverage. Only `propext`,
`Classical.choice` and `Quot.sound` occur in the audited declarations. No Lean
warning or error was reported. Eight new library modules and the umbrella were
elaborated against the verified cache; the other modules reused it.
The dependency-aware build and serial registry took **2,363 seconds in total**,
cache-assisted and not from empty.

Frozen source, configuration and registered-audit hashes were identical before
and after the registry, with digest
```text
ac97e8d6488a357e4d8920744366ea9e8b47be929c0e1a60d51bda6d650e5894
```
The exact records are `results/formalization/BUILD_1575_dependency_aware.log`,
`results/formalization/verification/run-1575.log`,
`results/formalization/verification/final-1575-gate.json`, and
`results/formalization/verification/source-1575-scan.txt`. The build and
registry SHA-256 values are
```text
0a54313849f114b728e070669292c5ff6d808a180663004fbf1f9eff92642371  BUILD_1575_dependency_aware.log
3b6279aa5dd20437c0077e90aea27d049b302bd795611a87316da263e788729f  verification/run-1575.log
```
This checkpoint is evidence for the bounded declarations above. It does not
establish any retained sourced statistical input or the attached paper's main
theorem.

For publication hygiene, one trailing blank line was removed from
`tests/square_ice/CumulativeFairResidualAudit.lean`. Its rerun reproduced
`verification/CumulativeFairResidualAudit.log` byte-for-byte, including all
39 reports. The digest above reflects that formatting-only repair; the original
full gate's frozen before/after comparison is retained separately.
