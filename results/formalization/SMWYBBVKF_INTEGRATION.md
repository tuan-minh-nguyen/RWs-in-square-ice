# `smwybbvkf`: finite flips, phase N2, mean-cell duality and diagonal limits

## Status and trust boundary

All four submissions were independently replayed and accepted under explicit,
bounded scopes. Their eight source/client modules and four canonical audit
files are integrated together with the preceding nine modules from
`smwyaacag`. The resulting complete root gate passed:

- **1,258 Lean modules and 828 registered audits**;
- **21,425 permitted axiom groups and 341 axiom-free declarations** in the
  combined run;
- only `propext`, `Classical.choice` and `Quot.sound`;
- no `sorryAx`, compiler error or forbidden source construct in the successful
  build or registry output;
- 2,546 probes in `IntegratedAudit.lean`, with 2,488 distinct probe names.

Logs: `BUILD_1258_dependency_aware.log` and
`verification/run-1258.log`. The registry finished with exit status zero and
`Verified 828 audits and scanned 1258 local Lean source files.` The root gate
was incremental and dependency-aware, not a from-empty rebuild.

**QIP, full O1, `MainMomentStatement` and `thm:main` are not proved.** No
accepted finite example below substitutes for the intended full-plane law,
its DKKLM flip property, geometric arm/radius inputs or changing-cell limits.

## Accepted mathematical scopes

### Finite flips and a counterexample on fixed periodic lifts

Source/client: `SquareIce/TorusLimit/FiniteComponentFlipDLR[Client].lean`.
Audit: `FiniteComponentFlipDLRAudit.lean` (20 declarations).

The positive theorem proves equimeasure of the **whole period-residue**
`flatFamilyFlip` on a nonempty actual flat-family zero-winding sector, with a
positive conditional denominator. It is not another standalone fair-sign
example. The native single-seed flat-star formula flips exactly one height and
leaves every other height unchanged.

The complementary negative theorem proves that this single native flip does
not preserve the actual zero-winding finite-volume lift law on any nonzero
even torus. A flat-odd witness gives `-1` at the flipped seed and `1` at its
period translate; every same-torus zero-winding lift instead has equal heights
there. The relevant lift range has mass one, while its flipped complement has
positive sample mass. The two-torus client makes this numerical obstruction
concrete.

This is **not a counterexample to the intended full-plane flip law**, which is
not constructed here. It does disprove deriving that law simply by asserting
per-seed native-flip invariance for each fixed periodic lift. The full
`MeasurePreserving` premise of `coherentE3Input_of_all_native_flips` remains
open for the intended law.

### Balanced diagonal convergence: exact uniform-floor gate and acceleration

Source/client: `SquareIce/TorusLimit/BalancedDiagonalUniformity[Client].lean`.
Audit: `BalancedDiagonalUniformityAudit.lean` (11 declarations).

The square/rectangle dictionary identifies the positive-even square balanced
probability exactly with `evenTorusVerticalPeriodProbability k`. One uniform
`0 < ε ≤ 1` conditional floor for the ordered slice families at every pair of
native rectangular sizes implies

```text
1 - (1-ε)^(2*(k+1)) ≤ evenTorusVerticalPeriodProbability k.
```

The geometric-series consequence is the full even-square probability limit,
and, with the separately retained raw rectangular torus limit, it constructs
the existing `E1.BalancedPlaneLimit`. The two-torus endpoint client evaluates
the actual probability as `5/9`.

The fixed-transverse-size slice estimate alone yields only a `Nat.find`
accelerated diagonal: the chosen horizontal side tends to infinity, but need
not be `2*l+1`. A further theorem transports high-probability conditioning to
the conditioned probability measures along that selected diagonal, preserving
its nonzero denominators.

Neither an actual uniform slice family nor an unconditional square-diagonal
probability limit is constructed. The raw rectangular limit remains an input.
Thus this package does not by itself construct E1 or prove `BalancedPlaneLimit`
exists.

### Native mean-cell Young duality and diagonal normalization

Source/client: `SquareIce/Components/NativeMeanCellDuality[Client].lean`.
Audit: `NativeMeanCellDualityAudit.lean` (42 declarations).

Cellwise nonnegative energy at `R-Q`, where the coarse map sends `R` to `S P`,
proves the inverse-dual Young inequality. The existing celdual order eliminates
the dual in favor of the two coarse quantities. Environment and offset
integration then give `ab ≥ 1`; the zero primal trial at pure flux gives
`b ≤ ν⁻¹‖q‖²`. Consequently `b > 0`, `d = 2(ab-1) ≥ 0`, and the inverse-flux
scale satisfies `sbar = b⁻¹ ≥ ν`.

The diagonal normalization theorem actually uses the existing native
reflection/transposition scalarity results with their explicit
`MeasurePreserving` symmetry premises. It proves the pp block
`sbar*(1+d/2)*I₂` and qq block `sbar⁻¹*I₂`. All-P,Q
`OrbitYoungIntegrable` remains visible and consists of the coarse observable
integrability conditions, not an assumed product or scalarity conclusion.
The empty-band client exactly checks `a=ν`, `b=ν⁻¹`, `ab=1` and `d=0`; it is a
normalization computation, not a nonempty full-plane model.

The mixed-block cancellation stays in the separate native reversal module
with its own premise. This package does not construct the intended law,
nonempty actual band data with all required symmetries, or unconditional
full-plane `celiso`.

### Phase-augmented native omitted-face N2 bridge

Source/client:
`SquareIce/InfiniteVolume/NativePhaseCumulativeN2Bridge[Client].lean`.
Audit: `NativePhaseCumulativeN2BridgeAudit.lean` (22 declarations).

The module constructs a literal `L²(Environment × Phase)` tail by combining
the two phase sectors as orthogonal even/odd Hilbert lifts. Its exact
squared-norm identity is the average of the two phase norms. At either phase,
an arbitrary finite path represents the anchored full-minus-cumulative
residual; the proof uses the two origin-tail representatives, not an
independent restart or an unspecified field.

The three omitted increments still use the supplied bounded covariant phase
field. Their representatives are the literal full height minus that field;
validating them via the native tail changes no agreement or anchor convention.
All three path dictionaries, the two axis weights and the distinct diagonal
weight are retained.

The geometric estimate has an explicit factor two from the two shifted
endpoints. The shared least-dyadic unit-datum bound therefore has constant
`160*dyadicIncrementSecondFactor`, exactly four times the scalar `40` budget.
Balanced-plane clients retain the crossing/radius inputs and exponent `β ≥ 14`.
No scalar full-covariance promotion is used.

The new `phaseCelmass2N2xi` is not silently substituted for the legacy scalar
`celmass2N2xi`. No phase N4, physical-response, `celiso`, `MainMomentStatement`
or QIP conclusion follows from the bridge alone.

## Coordinator checking and retained failures

For each member, `reproduce.sh` passed freshly. The coordinator also produced
canonical full-name `#check @` and `#print axioms` reports for all 20, 11, 42
and 22 public declarations respectively, and compared each direct report
byte-for-byte with a complete-root import. Counts and permitted axiom groups
were mechanically checked, not inferred from blank logs alone.

The earlier 1250-module N4 audit initially retained a private `.ultramath`
import. The full registry stopped there, and no passing standalone 824-audit
claim was recorded. The import was corrected and all four new earlier audit
files were elaborated individually before this global gate.

Two superficial style edits were also reverted/fixed after fresh compiler
failure: the finite-flip client needs its classical context for elaborating
the noncomputable concrete uniform model, and an unused-variable-directed
edit had selected the wrong one of two `ha` facts. One failed output printed
`sorryAx` from an unelaborating declaration; that output is deliberately kept
in `verification/BUILD_1258-open-classical-failed.log` and
`verification/BUILD_1258-style-cleanup-failed.log`. The successful root build
and full 828-audit run contain no such axiom. The added mean-cell source itself
was never accepted from an unelaborating build; its full declaration audit was
performed before integration, and the successful ring-form change was rebuilt
and re-audited globally.

Exact current source/audit hashes are in
`SMWYAACAG_INTEGRATION.sha256` and `SMWYBBVKF_INTEGRATION.sha256`. Member
`SOLUTION.md`, reproduction scripts and coordinator review evidence remain in
`.ultramath/smwybbvkf/` and `.scratch/review-smwybbvkf/` respectively.

## Next genuine gaps

- intended full-plane E1/DLR realization and its actual per-seed flip family;
- actual uniform diagonal slice floors or another proof of the prescribed
  square probability limit, together with raw torus convergence;
- nonempty changing-cell symmetry/integrability data and the assembled full
  four-block mean `celiso` theorem;
- phase-augmented N4 and moment statistics connected to the physical response;
- parent/external-boundary geometry, nested physical components and arm/radius
  probability estimates;
- actual natural-process covariation/convergence, bracket/tightness assembly,
  terminal moment control and the three-part QIP conclusion.
