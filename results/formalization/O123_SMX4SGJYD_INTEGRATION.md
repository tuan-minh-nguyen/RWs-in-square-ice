# O1/O2/O3 accepted common-law and changing-cell packages (smx4sgjyd)

## Review and scope

Coordinator read each submitted source and proof, reran its reproduction, and
accepted with bounded scope. Inputs are the exact accepted sources from all four
members of smx4sgjyd. No O4–O6 files or suspended root changes were used.

Coordinator fetched GitHub `main` before installation:
`40e4e3e0a4864861c85c0e4225175f1f7300ded0`, `up_to_date`.

The build/import graph and registry were updated, not the manuscript. Pending
other development sources remain present.

## Local-dependence repair `(m1/d2)`

Installed `SquareIce/Components/O3LocalDependence.lean`, its literal client and
full environment client. The existing registered audit is unchanged and is not
re-registered. Source declarations remain the original 13.

The integer interval proof now derives the necessary natural-number upper
bound from the original absolute-value premise after the integer case split.
The existing `ComponentNormalized.normalizedValue_translate_of_isSeedSaturated`
is used under its proper namespace; no replacement translation theorem was
introduced. Two unused product-projection simp arguments were removed, with no
linter suppression.

This preserves `BoxArrowAgreement`, actual active masks, radius/scale bounds,
`x+z` and `translate z`, finite dyadic levels, normalized phase/anchor data,
and the final cumulative-cell data equality. The full client checks 25
public/generated declarations and five canonical-private declarations.
Independent original-mode replay confirms the four original errors, followed
by fresh repaired root/member builds and nine registered/30 full-client axiom
reports per form. A known shared-overlay replay race was diagnosed and is not
used as evidence; the final uncontended run passed.

## Common-intended-law realization `(m3/d4)`

Installed `SquareIce/TorusLimit/CommonLawNativeRealization.lean`, its client,
and the new registered `CommonLawNativeRealizationAudit.lean`.

Given `H : RectangularTorusLimitInput`, the maximal-entropy `U`, `A` on the
**model actually constructed by `commonLimitCertificate H U`**, and the exact
pointwise `A.K = actualJordanCutArmK`, the proof returns on that same law:

- convergence of even, balanced and both-zero-winding tori to the one law;
- bounded-component flip invariance and derived actual coherent E3 input;
- a shared finiteness field for all subsequent seed-saturated dyadic bands;
- an event of bounded planar complementary components, all finite components
  and GoodSeeds, one-copy height reconstruction, and masked band-gradient facts;
- the full unsigned dyadic covariance and distinct-band zero cross moment;
- the selected-geometry marked-sign event-integral law.

The first-defect/no-Jordan-circuit bridge retains inner radius four, the exact
factor `2`, the current fixed-angle arm and integer outer `R ≥ 8`; it does not
substitute the separate strict-annulus counter.

The positive-denominator client additionally uses the actual
`PositiveLogTorusDCHLRRInput`, a genuine fixed compatible stratum and positive
real probability of a selected event. It derives the conditional
`(2^n)⁻¹` marked-sign law and the existing logarithmic height estimate on the
same model.

**Not proved:** rectangle convergence/maximal-entropy uniqueness and the
same-law crossing-tail record themselves, unrestricted cyclic-order arm
statistics, external-boundary nesting, positive changing-sector probability,
or unconditional O1. The DCHLRR estimate remains cited input, not proved here.
No empty-band, alternative stationary law or unconditional main theorem is
invented.

## Fair phase/offset comparison `(m4/d3)`

Installed `SquareIce/Components/CumulativeChangingCellFairComparison.lean`, its
literal/actual client, and the registered
`CumulativeChangingCellFairComparisonAudit.lean`.

The module packages the complete interval as an actual finite-range map on
`Ω × GridOffset U`. It proves joint cell-event measurability, joint
integrability by finite-range pairing (not factorization or conditional
independence), and the exact Fubini/offset normalization

`(area U)⁻¹ * Σ_{r∈ZMod U.m} Σ_{s∈ZMod U.n} ∫σ ∫ω`.

On the literal `CumulativeCellConstantBetween`, it proves equality of the fair
new-minus-old coarse response with the quadratic-shear term, nonnegativity,
and the exact
`4 * ν⁻¹ * ‖fst P‖² * oddDF 1 * Cs * bandJ(2^M,2^N)` bound. Actual cutoffs,
cell anchors, phases, source-energy and crossing hypotheses are retained.
The area denominator is proved positive; grid offsets are area-uniform. This
is not a complete `celiso`/`celshort`/`celwide`/`celall` proof and excludes
exceptional cells and their probability, scalarity calibration and induction.

## Actual scalar massive occupation `(m2/d1)`

Installed `SquareIce/Analysis/O2ActualScalarOccupation.lean`, its literal
client under `SquareIce/Analysis`, and registered
`O2ActualScalarOccupationAudit.lean`.

The proof first obtains the exact bounded nonnegative annealed occupation
identity from the existing qfb/stationary theorems. A single cap
`min (Φ a) n`, used on the actual path *and* the stationary law, removes the
bounded-observable restriction by monotone convergence. No bounded
observability hypothesis remains; the statement includes infinite ENNReal
budgets where appropriate. This is not construction of a replacement field.

On the literal `(0,t]` occupation window, Jensen gives
`occupation(Φ)^8 ≤ t^7 * occupation(Φ^8)`. Positivity then upgrades all
`t ∈ [0,T]`, while the exact annealed identity supplies the `T^8` budget.
At the same `phaseRect`, `phaseScalarRep` is the real part of a measurable
representative of the actual input `Lp` phase corrector, transported by the
accepted `phaseStateOfOffset`. The final whole-horizon eighth-power bound
for the actual `T⁻¹` scalar has budget `∫ x, phaseScalarRep D w x ^ 8 ∂law D`, with the
ordinary `T^8 * (T⁻¹)^8 = 1` arithmetic exposed.

This is the scalar counterpart to the separate Dirichlet-current/full-horizon
result. It supplies no joint scalar-plus-divergence declaration. The remaining
work is to instantiate the low-frequency massive resolvent as `w`, combine
both components on the same representative, and prove the actual
`v_R,c_n` drift decomposition/tail, `qtnorm`, `qcur`, and the final logarithmic
eighth-power result. No qlow8/QIP/full O2 claim follows merely from this
component.

Its dynamic module audit classifies 31 index entries (11 public/generated,
20 canonical-private) and checks 30 declarations/axiom reports. One generated
`cap._redArg` index-only item has no `ConstantInfo` and is explicitly not
counted as an axiom-free declaration. The pre-existing four-module current
audit also passes its 229 permitted-axiom reports.

## Checks and outstanding gates

Independent member reproductions plus coordinator reruns passed:
`reproduce.sh all` for m1, both fresh passes for m3,
`reproduce.sh coordinator-resume root` for m4, and a coordinator-labelled
replay for m2 whose only harness changes are the invocation label and member
path. Installed bytes have **15** successful targeted compilations: the 11
initial targets, the new scalar source/client/audit, and again the current-moment
upstream audit. The original `CoherentBandAndShear` dependency and m1's
unchanged registered audit are included.

Axiom inventories:

- m1: 25 public/generated + 5 private = 30; nine reports at the existing audit.
- m3: two target declarations (one public/one private), one client declaration.
- m4: 24 declarations = 9 public/generated (including the two public theorems)
  + 15 private.

All reported axiom sets contain only `propext`, `Classical.choice` and
`Quot.sound`. Although the scalar component and both path-current components
are proved, full `qlow8`, `qtnorm`, `qcur`, `qip`, `MainMomentStatement` and
`thm:main` still require the omitted drift/current decomposition and their
remaining probabilistic and changing-cell inputs.

The three new registry entries are unique, producing **1186 registered audit
sources** at this checkpoint. No full HLFET or full registry is yet claimed;
the previous HLFET run at ec56a4b stopped at this local-dependence blocker
with 21 jobs unadmitted. The next complete HLFET and registry run is required.
Pending `development/` material is preserved and final completion is not
inferred from this bounded integration.
