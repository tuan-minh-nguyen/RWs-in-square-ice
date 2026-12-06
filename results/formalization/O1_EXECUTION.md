# Current O1 execution and open gates

## Current scope

O1 is the intended full-plane square-ice law, its arrow/height dictionary and
its actual statistical inputs. It is not a collection of conditional aliases.
`qip`, `MainMomentStatement` and the paper's `thm:main` remain separate open
obligations. No intended DKKLM ensemble, `FullPlaneConditional.ConditionalInput`,
or faithful intended-law `SourceInput` has been constructed.

Lean is pinned to 4.33.1 and Mathlib to
`0df444a360eaa60ab8c11dca51a86af692955474`. The permitted logical axioms are
only `propext`, `Classical.choice` and `Quot.sound`. A compiled conditional
theorem is not proof of its hypotheses.

The reviewed inventory and detailed routing reports are preserved under
`.ultramath/smxbn3zb6/`. They are planning reports, not mathematical completion
claims. Superseded chronological programmes `O1_COMPLETION_PLAN.md` and
`O1_RETURN.md` remain in Git history; this document carries forward the live
constraints rather than claiming their historical checkpoints are current.

## Dependency order

1. Prove the raw even-square intended limit and maximal-entropy uniqueness on
   the actual square-ice law. The adapter
   `BalancedPlaneLimit.of_evenTorusLimit` is a proposed small transport, not a
   construction of either published input.
2. Realize the decorated DKKLM source with exact arrow map, AE height
   representation and both crossing orientations. Prove either the two genuine
   whole-space source estimates, or the stronger
   `FullPlaneConditional.ConditionalInput` plus a real global even-spin flip.
   `Set.univ` specializations do not establish exterior-conditional fields.
3. On that one law, use the source radius trap, exact ordered-crossing counter,
   first-defect bound, AE physical-component nesting and existing coherent
   signs. Common-source planar boundedness needs a genuine inner-support
   widening from 5 to 4; these events are not definitionally equal.
4. Finish coherent Parseval and nonperiodic finite-cutoff covariance without
   the legacy unrestricted sign premise. This does not provide the canonical
   real-radius cutoff, real nonperiodic `qadd`, or `qheight`.
5. Assemble changing-cell estimates from the actual source/first-defect
   packages. Initial `celstart` transports do not imply `celshort`, `celwide`,
   `celall`, `qrate`, tightness or `qip`.

## Live implementation targets

- `CoherentIncrementOrthogonality` proves cancellation of products of literal
  two-endpoint increments at distinct dyadic levels. The remaining chain is
  inner-product cancellation, dyadic summability, the cumulative Parseval
  identity, finite-base phase-tail comparison and removal of `SL` from genuine
  nonperiodic covariance clients. Preserve nonzero cutoffs and `ν {0} = 0`.
- The source native-realization adapters must use
  `O1FirstDefect.twoOrientation_widen_inner`, then
  `JordanNestedSignedCircuits.toLegacy` on the appropriate orientation. They
  must not require `actualContinuousK = actualJordanCutArmK`.
- The first-defect changing-cell adapter should replace only the final strict
  higher-arm probability call in
  `CumulativeChangingCellCircuitTransport`. Do not silently replace pointwise
  crossing assumptions by AE assumptions elsewhere.
- Source-conditional attacks must preserve real radii, the exact exterior
  sigma fields and positive conditioning masses. Useful existing geometric
  transports do not supply the missing probability estimates.

## Stale or invalid routes: do not resume

- Do not revive unrestricted `E3PhysicalComponentSignInput`. Its
  sign-inspecting coefficient counterexample remains in
  `Probability/ActualE3Obstruction.lean` and its concrete client. Use
  `CoherentE3Input` only for observables coherent in the selected geometry.
  The existing `RawNativeWitnessAssembly.commonLimit_coherentE3Input_raw H U`
  constructor should be reused; `CoherentPhysicalSignKernel` is not a missing
  declaration to recreate.
- Do not prove seed-indexed `DKKLMFullPlaneInterface`, its old `_hX` premises,
  or all-environment ordered-path conditions for physical count statistics.
  The physical-component route replaces these, and the old nesting premise can
  force duplicate-marked non-singleton components to collapse.
- Do not require `actualContinuousK = actualJordanCutArmK` as an O1 shortcut.
  Their fixed-angle repaired/angular and continuous cyclic-order meanings are
  distinct.
- Do not use a `β > 4`, `β > 10` or `β > 18` summability route. The source
  exponent is constrained by `cArm < 10⁻⁹`; use first-defect probability plus
  exponential count moments for the current increment core.
- Do not promote static close-pair/circuit geometry to RSW, a probability
  estimate, MN-infinity or local mixing. Older stopped-law
  `log (min a k)` interfaces differ from Proposition 4.1's
  `log (min (n / a) k)`; use the exact source form when that route is needed.
- Do not confuse a global gauge flip, arrow reversal or bounded-component flip.
  They have different even-spin actions.
- Do not call finite/integer-band `qhcomp` the real-radius `qheight`, or initial
  protected/rough-cell comparisons `celshort`. Do not call any such fragment
  `qip` or `MainMomentStatement`.

## Verification and publication

Every new declaration needs exact statement review, a meaningful client,
warnings-as-errors elaboration and a per-declaration axiom report. Reproduction
scripts must run under the existing two-slot coordinator. No `sorry`, `admit`,
custom axioms, `native_decide`, `unsafe`, `opaque`, `proof_wanted`, warning
suppression, heartbeat escalation or foreign OLEans are permissible.

New external sources require immutable repository/commit/path records and
license notices, local source re-elaboration under the fixed pins and recursive
axiom review. In `google-deepmind/formal-papers`, `megatheorem` declarations and
anything depending on their private axioms are excluded. A probability or D-space
API is not a realization of square-ice statistics.

The accepted `ExternalFiniteCoordinateClopen` fragment contains one verbatim
finite-coordinate clopen proof from formal-papers commit `91adefe6…`. Its local
client transfers an eventual real-mass bound on that box through an existing
probability-measure limit; the convergence and bound remain explicit premises.
Provenance is recorded in `SquareIce/THIRD_PARTY_NOTICES.md`. This supplies
weak-limit infrastructure only, not a full-plane realization or DKKLM tails.

The fresh-release verifier remains
`scripts/verify_square_ice_additions_batched.py`. The opt-in incremental driver
is `scripts/verify_square_ice_additions_incremental.py`; its v2 receipts may be
used only after exact source/artifact/environment and output validation. Raw
logs, large generated manifests and caches stay local, not in Git.
