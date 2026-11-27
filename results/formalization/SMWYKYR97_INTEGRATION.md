# `smwykyr97`: phase channels, winding defects, local residuals and a deterministic bracket

## Verified root checkpoint

The complete cache-assisted dependency-aware root build and serial audit run
passed for **1,308 local modules** and **852 registered audits**. It reports
**22,030 permitted axiom groups** and **348 axiom-free declarations**. Only
`propext`, `Classical.choice` and `Quot.sound` occur in audited declarations.
The extra local scan found no placeholders, forbidden declarations or
`native_decide`, and the root build had no warnings or errors. Evidence:
`BUILD_1308_dependency_aware.log` and `verification/run-1308.log`.

All four submissions were independently read and replayed. Nine source/client
modules and four audits are integrated, with 62, 20, 22 and 36 signature/axiom
probes respectively. Direct proofs were compared with the complete root
aggregate. In particular the direct 62-declaration phase audit is a literal
prefix of its root audit; the extra two root reports only audit the still
unproved `qip` and `MainMomentStatement` definitions.

The first candidate build failed only because four client imports had an
extraneous literal `.lean` suffix. Those import paths were corrected without
changing mathematical statements or proofs, and the failure log was preserved
in `.scratch/integrate-smwykyr97/`. The independent root gate above, not that
failed launch, is the integration certificate. Hashes are in
`SMWYKYR97_INTEGRATION.sha256`.

`qip`, full O1, `MainMomentStatement` and `thm:main` remain unproved. This
integration builds on the independently verified 1,299/848 checkpoint. It is
not a from-empty rebuild, probability-model construction or discharge of
model/geometry hypotheses.

## Phase-mean and odd channels

`SquareIce/InfiniteVolume/NativeCumulativePhaseFourier[Client/BalancedClient].lean`;
`NativeCumulativePhaseFourierAudit.lean` (62 declarations).

For any bounded covariant phase field `F`, `phaseMeanField` averages its two
phases. Odd translations swap these phases, so the mean is genuinely bounded
and covariant under every lattice translation. `phaseOddField` is the
half-difference, with even covariance and odd sign-reversing covariance.
Neither construction assumes phase blindness.

Pointwise and for every cumulative cutoff,

```text
F₀ = M + O,    F₁ = M - O,    U = M + O.
```

The mean equals phase zero exactly when its odd channel vanishes. The scalar
mean omitted increment is the average of the two phase increments; the odd
channel is their half-difference and phase zero is their sum. Averaging the
two native phase-path identities yields the mean path identity at arbitrary
cutoff. Another representative, `paritySelectedField`, has an exact
same-parity increment **minus an origin defect**: this defect vanishes on even
faces but remains visible on odd faces.

Convexity of the phase average gives exact `L²` and `L⁴` contractions on the
fair two-phase probability law. All three scalar-mean omitted norms and the
corresponding phase-mean N2/N4 coefficients are therefore dominated by the
actual augmented coefficients, with constant one. A separate
`boundedCelmass2N4` definition recovers the old finite-range coefficient only
when genuine finite-range data is supplied.

On the canonical least common dyadic schedule, these **phase-mean** coefficients
obtain `160F` and `(9216/ν)K²`. The supplied `BalancedPlaneLimit` client uses
the actual cumulative phase and canonical dictionary, retaining the crossing-
arm, radius, `18 < β`, unit-vector and scale hypotheses. The old `640F` and
`(36864/ν)K²` bounds were for a different legacy scalar coefficient. Neither
this mean nor its sharper budget identifies the unphased coefficient, bounds
the odd residual, or proves a physical response.

### Positive-cutoff finite client

The same package also proves that every marked component on the actual defect
orbit is a singleton of radius one or a non-singleton with radius at least
three. The four exceptional components are even translates of a four-point
diamond and contain points at plane distance two. Translation transports the
classification to every seed. Consequently no component lies in the dyadic
shell `(1,2]`: radius one fails the strict lower endpoint and radius at least
three fails the upper endpoint. This forces every normalized level-one value
to vanish at every seed, face and phase on the orbit.

Thus the **cumulative cutoffs** `N=1` and `N=0` coincide on this orbit, while
phase one, the phase mean and the odd channel at the charged origin are
nonzero. No scalar promoter exists for the old four-face interface at `N=1`.
This is the next dyadic-shell calculation, not merely the old level-zero
argument. It remains an exact finite-model result with no `N ≥ 2` or intended
DKKLM stability conclusion.

## Sharp conditioning and a clearer limit-law gate

`SquareIce/TorusLimit/NativeWindingConditioningDefect[Client].lean`;
`NativeWindingConditioningDefectAudit.lean` (20 declarations).

For any probability measure `μ` and measurable conditioning event `H`, let
`p = μ.real H`. For every measurable `C`,

```text
|μ.real(H ∩ C) - μ.real C * p| ≤ p*(1-p),
|(μ[|H]).real C - μ.real C| ≤ 1-p.
```

The first follows by decomposing `C` into `C∩H` and `C\H`, and is attained at
`C=H`. The second includes the null-conditioning convention and is also
attained by the changing winding event on every nonnull sector. Specialized
to the actual balanced period-zero laws, these bounds and their optimality
hold at **every** `k`, not merely for finite examples.

They yield `1-p_k` loss in passing an event floor from the balanced to the
both-zero-winding law. With an eventual balanced floor `δ>0` and `p_k→1`, an
eventual `δ/2` floor follows; neither premise is proved. With `p_k→1`, the
charged bound proves all fixed-cylinder winding-mixing premises. A supplied
raw rectangular limit together with `q_k→1` and `p_k→1` therefore identifies
both the balanced and both-zero-winding positive-even full sequences with
one law. Raw convergence and those two asymptotic probabilities remain open.
This is not a claim of eventual flat-sector positivity, exterior DLR or E1.

The two-torus faithful calculation `p₀ = 3/5` gives exact optimal coefficients
`6/25` and `2/5`, both realized by the changing event. This checks nonvacuity
without substituting finite examples for asymptotic inputs.

## Direct physical residual dictionary

`SquareIce/Components/AEChangingCellResidualDictionary[Client].lean`;
`AEChangingCellResidualDictionaryAudit.lean` (22 declarations).

The joint `phaseJointCellDataMap` is a finite-range map on
`Environment × GridOffset U`, using the finite union of previously established
fixed-offset ranges. It proves joint measurability and integrability without
whole-lattice finite range, periodicity or an auxiliary stationarity premise.
Fubini identifies the corresponding quadratic with `centreResponse`.

For local minimizing gradient `F` and physical residual `R`, the established
cell identities give

```text
ν(F²+R²) = <P,cellCoarse(P)>,
ν(F-R)²  = <P,cellCoarse(P)> - 2 <p,q>.
```

Under `(16 : ENNReal)⁻¹ • μ ≤ η`, transport to the same fourfold response on
`η` consequently bounds `ν(F²+R²)` and `νR²` by `64*O_eta`. The `F-R` bound is
`64*O_eta - 2<p,q>` and includes the full datum subtraction rather than an
energy-only replacement. **No `celiso` is required for these three bounds.**

Native quadratic coercivity implies strictly positive integrated local energy
for every nonzero datum. The actual finite-orbit client has original source
moment `3/4`, a nonzero unit datum and all three transport bounds. Separate
conditional `celener` results preserve
`|νG²-(s-ν)|≤s√d` and `G²≤2s/ν`. Their generic gradient moment is definitionally
the original scalar `celmass2CellGradient`, so the existing constant is not
recast as an AE-band theorem. Conversely no `celiso` is constructed for the
joint changing-cell client.

These are local object-level dictionary bounds. They do not glue cells,
establish hN2/hN4/hU4 or changing-field celiso, or bound global omitted
currents/residuals or small-mass response.

## A deterministic covariation segment without reconstruction

`SquareIce/Probability/DiagonalArrowDeterministicCovariation[Client].lean`;
`DiagonalArrowDeterministicCovariationAudit.lean` (36 declarations).

On the nonconstant diagonal-arrow observable and diagonal square-ice
environment, translation invariance makes the generator zero, corrected drift
constant and outgoing choice kernel site-independent. Every strict-prefix
next-arrival Hermitian moment is therefore the initial one. Doob's completed
conditional-expectation representatives are equal almost everywhere, not
claimed equal pointwise on ill-behaved fibres.

The completed-arrival coefficient is `I_2/2`; multiplying by rate two gives
occupation rate `I_2`. On a full-measure all-time event, the literal Hermitian
occupation is `sI_2`, still with its completed, centred-holding and unfinished-
current integral. Its joint-natural projection is this deterministic linear
process. The actual product minus the same process is a joint-natural
martingale, obtained from the proved projected compensator rather than by
pretending an arbitrary literal Doob representative is adapted.

This process is strongly predictable, integrable, continuous, locally of
bounded variation and zero initially. For nonzero `T`, the diagonal part obeys
`(sqrt(T)^2)⁻¹ * B(Ts) = s` exactly; the off-diagonal part is zero, with the
corresponding exact limits. The positive-mass initial-stratum client has a
nonconstant observable, pointwise diagonal occupation one and cross occupation
zero. It explicitly retains `diagonalArrow_allTime_reconstruction_unavailable`;
no `R` or null-visibility assumption is supplied.

This is a bounded model segment with exact regular covariation and normalized
bracket. It is not E1 or the intended random plane process, and does not prove
changing-cell qbrsum, FCLT, tightness, terminal UI or any QIP/moment goal.

## Governing remaining work

The unphased coefficient requires the missing odd-channel and origin-defect
analysis. The genuine raw torus limit, balancedness and horizontal-period
probabilities and eventual flat-sector floors remain unconstructed. Local
residual identities need compatible changing-cell/offset/scale gluing and
all omitted-boundary statistics before reaching the physical response. The
actual process still needs normalized jump/tightness/corrector-error control,
quenched selection and terminal UI on the intended model. The separate moment
assembly also remains open.
