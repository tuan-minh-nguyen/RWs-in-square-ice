# Wave 37: actual low-model endpoints and marked-band interface correction

Source: `attachments/autoformalise-the-lean-code-rnuv/main.tex`.

The preceding completed global checkpoint is [WAVE36](WAVE36.md), with
**389 sources and 216 audits**. This wave integrates all eight accepted
bounded directions of `smwrit12l`, comprising **11 modules and 8 separate
audit files**, hence **400 sources and 224 audits**. The eight-direction
board is closed as `solved`; this is not a solution of `thm:main`, `celiso`,
`celall`, or `qip`.

Every submitted source was independently read and its reproducer run before
acceptance. The eight audit packages contain **175 independent-import axiom
reports**, using only `propext`, `Classical.choice`, and `Quot.sound`. No
source-hole, custom axiom, `native_decide`, or unsafe computational shortcut
was accepted. Root path/import integration and all eight audits were checked
again before the global build was started.

## 1. Literal low-model weak endpoints (m4/d8)

`Analysis/LowModelScaledEndpoint.lean` provides an actual
`IsTwoSidedKernel 4` for the zero model after multiplication by the explicit
positive, mass-independent scale

  `ε = CK / (CK + A + S + 1)`,

with `A = 27(C+2)` and `S = 9(32C+32π)`. The proof obtains `ε*A≤CK` and
`ε*S≤CK` without numerical bounds on the selected transition majorants.
It then proves the CZ size and both quarter-Hölder fields, including the
literal off-diagonal zero and ENNReal left-variable estimate.

The CZ endpoint is rescaled back to the original convolution exactly. The CZ
contribution is divided by `ε`, while the original diagonal contributes `+2`:
`b1A2LowModelZeroWeakConstant = 2*(C10_0_3 4/ofReal ε + 2)`. This constant is
proved finite. Literal X transport costs twice this constant and literal Y
transport preserves it. The full literal `massiveB1A2Kernel` weak-(1,1)
statement uses the already proved tight-high/phase/denominator strong inputs,
and has the exact nested `b1A2LowEndpointConstant`. Only `μ>0` occurs in these
final mathematical statements; there is no remaining CZ typeclass or numeric
cap premise.

This does **not** prove `IsTwoSidedKernel` for the unscaled zero kernel. Full
`lem:mult` strong-Lp bounds, `μ^(-1/2)`, summed shift `mul3`, and the actual
matrix/transference assembly remain separate tasks.

## 2. Strong marked-band countermodel (m2/d6)

`Components/ActualBandDataInfiniteComponent.lean` constructs, for every odd
seed, a normalized full-plane one-Lipschitz height with an injective northeast
ray in the literal complement component. Selected even corners have height 2;
the origin exception preserves normalization. The actual `arrowOfHeight`
environment therefore witnesses infinitude.

The strong requirement `finiteComponent : ∀ ω i, ...Finite` is consequently
unsatisfiable at any marked index. The proved conclusions are
`actualBandData_no_index` and `actualBandData_isEmpty`. Thus the earlier
“non-vacuous actual-model instance” descriptions of nonempty-marked
fixed-phase/four-orbit/strong-band specializations are withdrawn. Conditional
proofs remain valid; `AEActualBandData`, almost-sure component finiteness, and
the source's `celiso` are not refuted. The corresponding comments in
`PhaseSquareOrbitScalarity` and the Wave 36 ledger now state this boundary.

## 3. All-stage fourth-recombined zero shell (m8/d4)

`Analysis/B1A2LowModelZeroSpatialFourthRecombination.lean` salvages the
exact mixed derivative/cutoff channel and the normalized XXX reciprocal-
denominator phase bound. `...SpatialFourthShell.lean` inserts that result into
the literal full zero-model shell and genuine core, with the uncut fourth term
and all three third-order cutoff corrections kept at their true scales. At
outer-axis scale `R`, the finite-stage shape is

  `C4*(2^N-1)*dist/R^4 + 2*Ccut*(2^N-1)/R^3
      + 4*pi*dist/(2^N)^3`.

This is not a fourth estimate for the YYY/YXX/XYY channels and does not invent
a fourth cutoff oscillation. The actual endpoint above is an independent use
of the previously integrated spatial assembly, not a consequence of mistaken
scalar orbit identifications.

## 4. Concrete adaptive finite sign factorization (m6/d6)

`Probability/RaySpinkaAdaptiveConcrete.lean` and
`...EssentialFactorization.lean` prove the exact singleton genuine one-step
history on the concrete nonempty compatible diamond fibre. The selected head
has domain `{0}` and is an actual `EssentialLoopStep`; its literal
`essentialIncrementSign` flips under the height-level reflection. Both the
normalized PMF and `Fintype.expect` factorizations for arbitrary history and
sign observables are proved, with sign probability 1/2.

The inherited redundant `ring` after a closing `field_simp` was the sole
syntax repair. No mathematical definition/statement was changed. The finite
history is constant on this restricted fibre, so this is not a general
stopped-sign independence theorem, a multi-step exploration law, a DKKLM
Gibbs realization, or an outer-loop tail estimate.

## 5. Reversal cancellation for phase-labelled cells (m7/d5)

`Components/PhaseCellReversal.lean` proves both literal checkerboard phase
values negate under height reversal, including the translated odd anchor.
The corresponding mixed qp and pq blocks of the actual weighted variational
cell vanish under every reversal-invariant environment law. The cancellation
is transported through the literal uniform offset average, separate
`phaseCentreResponse`s, the explicit uniform two-phase average, and the
four-representative orbit. Finite-torus and supplied torus-cluster reversals
are specialized at the same level.

These are algebraic/conditional phase-cell identities, not nonempty marked
`ActualBandData` realizations. The m2 countermodel means no such nonempty
realization exists under the current strong field. Unsymmetrized diagonal
scalarity, relation to the almost-everywhere source band, and the numerical
`celiso` normalization/duality remain open.

## 6. Capped-radius source moment bridge (m1/d2)

`TorusLimit/WiredSourceRadiusBridge.lean` writes the actual almost-everywhere
band bound as a finite sum of per-seed capped component radii at cap
`2*scale`. Infinite components retain their existing zero-potential and cap
conventions. Finite-sum Jensen gives

  `E |value|^(n+1) ≤ N_x^n * Σ_{i∈N_x} E cap_i^(n+1)`,

with literal centred-box and dyadic `(2^(j+2)-1)^2` cardinality forms. The
actual omitted-band increment is bounded by
`2^(n+1)*boxCard^(n+1)*M`, when its two-face per-seed moments are bounded by
the supplied `M`. This does not prove `M`, any radius tail, a common scale
moment, or the outer omitted-tail sum.

## 7. Ordinary and rescaled CZ packaging (m5/d7)

`Analysis/ZeroModelTwoSidedCZ.lean` preserves m5's reviewed bounded
cap-indexed adapter: the unscaled CZ construction is obtained from
`9*(32*C+32*pi)≤C_K 4`, which also implies the size cap. It proves precisely
that this numerical bound cannot be extracted from the currently supplied
`Classical.choose_spec` of transition majorants: arbitrarily large constants
also satisfy that specification. It is not a counterexample to CZ boundedness
or to the selected values being small, and it supplies no unconditional
unscaled instance. m4's independently accepted rescaling route is the
unconditional endpoint above.

## 8. Exact frozen residual on the two-torus (m3/d1)

`Components/TwoTorusFrozenExact.lean` uses the complete six-height equivalence
to enumerate the literal legal/frozen cylinder at non-origin even target
(1,1), with empty conditioning cylinder:

- legal plus = 2 and legal minus = 2;
- frozen plus = 2 and frozen minus = 0;
- legal cylinder = 4 and plus extension = 4;
- total plus set = 6.

Nonorigin, parity, periodic-neighbour and orbit-separation side conditions are
proved. Only this finite case gives the frozen comparison `0≤2` and residual
arithmetic `6+2 = 2*4+0`; no general `HasPlusBranching` or even-spin FKG
claim follows.

`Components/FourTorusEnumeration.lean` repairs the constructive 990-datum
foundation and proves search-tree soundness, completeness, and both
`height`/`dataOf` representation identities. The exploratory four-torus
class-cardinal values are **not** Lean theorems here and must not be promoted
as such. Raw-tree `decide` evaluation was not substituted for a kernel-sized
certificate, and `native_decide` was not used.

## Verification and remaining frontier

An interim full checkpoint completed **398 sources and 223 audits**
(`BUILD_398.log`, `verification/run-398.log`). The 400-source build and its
224-audit verification also completed, retained as `BUILD_400.log` and
`verification/run-400.log`; because follow-up integration occurred between
those stages, the latter scanned 409 sources rather than 400. All eight accepted
Wave 37 results were then integrated and covered in the subsequent coherent
**414-source, 233-audit** checkpoint in [WAVE38](WAVE38.md), with matching
retained totals. The frozen module's focused root build and all 35 reports in
`TwoTorusFrozenExactAudit.lean` passed.

`IntegratedAudit.lean` additionally checks the central actual low-model
endpoint, strong-band uninhabitability, moment bridge, frozen comparison and
finite adaptive/phase factorizations through the umbrella.

The next genuine problems are not more fragment bookkeeping:

1. a nonvacuous almost-everywhere cell/covariance realization and the original
   diagonal `celiso` covariance, with the source phase/law identifications;
2. actual DKKLM/sample radius tails and uniformly usable source moments, not
   the per-seed bridge already proved;
3. remaining strong-Lp/response/multiplier work from weak-(1,1) to `lem:mult`;
4. finite-cell comparison, contraction, `celall`, `thm:main`, and `qip`.

No accepted fragment above should be represented as solving one of these
frontier problems without its precise missing inputs being discharged.
