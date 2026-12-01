# Bounded O3/O1 integrations from smx4q4xpc m2 and m3

## Review and freshness

Both submissions were read at source and proof level and independently rerun
by the coordinator at actual base
`0834ca974f1d031dc4548971f0b4f58a4d78fd04`.
GitHub main was fetched before integration:
`40e4e3e0a4864861c85c0e4225175f1f7300ded0`, `up_to_date`.
The unrelated dirty root worktree and O4–O6 were not touched.

Replay logs (outside this commit): root
`.scratch/review-smx4q4xpc/m2/coordinator-resume.log` and
`.scratch/review-smx4q4xpc/m3/coordinator-resume.log`.
Both scripts completed successfully. m2 has two fresh target/client passes;
m3 has two fresh copies of its one needed source-only dependency, new target,
client and exact-discovery audit. Every invocation is direct Lean with
`-DwarningAsError=true`, regular private source/output files, explicit library
paths and shared lock.

## m2 / O3 protected changing-cell bridge

Installed `SquareIce/Components/CumulativeChangingCellProtectedComparison.lean`
and imported it from `SquareIce.lean`.

For `M ≤ N`, on the literal `CumulativeCellConstantBetween` event, with one
stationary environment law, E3 physical-component sign input, all-seed AE
finiteness, fixed phase, cell, offset and anchor, the new theorem proves

- the integral of the indicator times `Q_N - Q_M` equals that of `indicator A`
  times `c² q_M`, where `Q_K` uses the literal cumulative normalized phase
  observable and `c` is the actual signed phase interval at the anchor;
- under the unchanged crossing and uniform source-energy inputs, this same
  integral is nonnegative and bounded by the explicit
  `cumulativeOldCellResponseBound` times `oddDF 1 * Cs * bandJ (2^M,2^N)`.

The argument uses the native gauge expansion, the actual E3 added-sign
cancellation, and the existing quadratic-shear moment estimate. Finite-range
pair integrability is genuinely established before `integral_add`; the proof
does not use product factorization, conditional sign independence, a different
band collection, or deletion of the mixed correction. Offset/anchor shifts
are exactly those of the imported protected estimate.

Explicitly excluded: exceptional-event/complement probability, fair
phase/offset integration, positive changing-sector probability, complement
rough-cell contribution, actual `celiso` matrices, `celshort/wide/all`, and
scale contraction/induction. This is not complete O3 or a physical response.

## m3 / O1 common-law coherent geometry

Installed `SquareIce/TorusLimit/CommonLawCoherentGeometry.lean` and its
literal positive-denominator client, both umbrella imports.

The package retains the following explicit inputs (it constructs none of
them):

1. an `E1.BalancedPlaneLimit E` and actual raw `evenTorusProbability`
   convergence to `E.law`;
2. one source/arrow map with law exactly `E.model.π`, with the existing AE
   `HeightRep` and even-origin height source premises;
3. `β > 0` and the literal all-odd-seed, every integer `R ≥ 8` alternating
   circuit-tail bound `(4/R)^β` on this source law, with the exact existing
   `JordanNestedAlternatingCircuits` definition.

It then returns on the same arrow law:

- native bounded-component flip invariance at every odd seed, with infinite
  components left fixed, and the derived actual `CoherentE3Input`;
- one common finiteness proof field for all subsequent dyadic bands;
- one AE event with all planar complementary components bounded, all native
  finite components/GoodSeeds, one-copy path reconstruction and the exact
  seed-saturated masked band-gradient identities;
- the complete unsigned dyadic covariance/kernel identity and distinct-band
  zero cross moment;
- selected-geometry marked-sign event-integral law.

The positive-denominator client preserves the selected event `B`, the fixed
actual compatible `n`-stratum, and `0 < E.model.π.real B`, deriving the exactly
conditional `(2^n)⁻¹` marked-sign probability rather than an unsigned
surrogate or unconditional zero/one conclusion.

The proof derives the common finiteness field from planar boundedness using
actual finite-complement geometry, not an asserted all-environment band.
It does not construct the raw limit, maximal-entropy uniqueness, DKKLM
circuit tail, positive random sectors, E4/external nesting, a full intended
model law, or `qip`/`MainMomentStatement`/`thm:main`.

## Registry and strengthened audits

`CumulativeChangingCellProtectedComparisonAudit.lean` and
`CommonLawCoherentGeometryAudit.lean` are newly registered, with unique
entries. The protected audit includes all three imported primitive
sign/gauge/shear checks and their axioms.

The staged canonical module/client sources then compiled freshly, including
the previously source-only `PositiveConditionalSignLaw`. Both audits compile.

The dynamic protected inventory found more generated declarations than the
member's initial list; rather than weaken the check, the coordinator added
them and preserved the failed inventory logs. Final list:

- 2 authored public theorems;
- 3 generated public helper/equation declarations;
- 2 authored private helpers;
- 4 generated private field-proofs/equation attached to the finite-range map;
- total **11**; all have full types and individual axiom guards.

The common-law audit checks exactly three target declarations (one public,
two canonical-private) and one client theorem. It prints full `@` signatures
and individual axiom guards, with no extra generated/private item. The two
packages therefore have **11 + 4** declarations checked in the staged audits.
Only `propext`, `Classical.choice` and `Quot.sound` occur throughout.

No full HLFET or full registered registry run after this checkpoint is
claimed. The latest preceding whole-tree run at 0834ca9 reached two unrelated
failures, `O3FiniteSetMaximum` and `NativeO3AdjointExtension`; these are being
repaired separately by `smx4qpiox`. `direct-build-summary.log` records the
initial generated-inventory failures and subsequent exact staged successes.
The failed inventory logs remain separately named.
