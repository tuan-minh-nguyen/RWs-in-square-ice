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
claims. The reviewed implementation and reproduction packages are under
`.ultramath/smxbplp8h/`; coordinator scope-only axiom-name repairs and
audit-name qualification are documented there and in local review logs.
Superseded chronological programmes `O1_COMPLETION_PLAN.md` and
`O1_RETURN.md` remain in Git history; this document carries forward the live
constraints rather than claiming their historical checkpoints are current.

## Dependency order

1. Prove the raw even-square intended limit and maximal-entropy uniqueness on
   the actual square-ice law. `BalancedPlaneLimit.of_evenTorusLimit` is now a
   checked adapter retaining the supplied law; it constructs neither input.
2. Realize the decorated DKKLM source with exact arrow map, AE height
   representation and both crossing orientations.
   `SourceInput.ofWholeSpaceOrientedDKKLM` packages both explicitly supplied
   whole-space estimates. Those estimates themselves remain open; so does the
   stronger `FullPlaneConditional.ConditionalInput` with a real global
   even-spin flip. `Set.univ` specializations do not establish
   exterior-conditional fields.
3. `commonLimit_nativeRealization_of_source` and
   `commonLimit_physicalCoherentCommonPlaneStatistics_of_source` now derive the
   existing native/physical statistics from exactly `H`, `U`, and a genuine
   source `S` on the common law. The source radius trap, exact ordered
   counter, first-defect and AE physical nesting are used, not assumed afresh.
   The positive-orientation circuit witness is retained when widening inner
   support from 5 to 4; distinct orientation/radius events are never equated.
4. The coherent Parseval chain now supplies literal two-endpoint cancellation,
   summability, cumulative identities, the finite-base phase-tail comparison,
   and nonperiodic covariance clients with no legacy `SL`. It retains every
   translate-covariance identity and `ν {0} = 0`. This still does not provide
   the canonical real-radius cutoff, real nonperiodic `qadd`, or `qheight`.
5. The first-defect rough/fair `celstart` chain now avoids the strict higher-arm
   identification while retaining actual cells and all scale conditions.
   Its pointwise crossing premise is unchanged; an AE-moment port is still a
   separate task. `celstart` is not `celshort`, `celwide`, `celall`, `qrate`,
   tightness or `qip`.

## Next actual mathematical obligations

1. Instantiate the intended raw limit, maximal-entropy uniqueness, and
   decorated arrow/height source on one law. The conditional adapters above
   are useful only after these facts and the two source orientations are proved.
2. Extend `ConditionalOrderedFirstPair` beyond one finite pair. It proves a
   uniform first-pair decrement and exact finite conditional ratio, using the
   literal ordered event and the existing ratio-free branching premise. The
   client proves a proper exterior-sigma event with mass `4/6` on the genuine
   period-two zero-winding law, plus a separate nonempty charged-height
   crossing witness. Still required are the successive-pair recursion (paper
   (332)), small-width conditional finite energy (333), the large-width
   partial-circuit estimate, all directions/orientations, and cylinder transfer.
   A single decrement is not the DKKLM exponential-in-`m` rectangle theorem.
3. Replace the fair changing-cell pointwise crossing dependency by the genuine
   AE source interface without altering the protected/rough estimates. Then
   prove the actual short/wide/all changing-cell recursions rather than
   extending initial-response comparison statements.
4. Construct a compatible real-cutoff spectrum and prove genuine real-radius
   nonperiodic covariance additivity before claiming `qheight`. Later
   response, corrector, bracket, tightness and `qip` work remains governed by
   `DEPENDENCIES.md` and the current QIP documents.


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

## Current checked integration

The integrated root builds **2,521 modules**. The complete registry verifies
**1,514 audits**: 1,140 unchanged audits reused, 374 affected audits freshly
elaborated, and 21 fresh invocations in 1:46.50. All 1,513 prior audit logs
were byte-compared without a mismatch. Only the three permitted logical axioms
occur. This is a compilation/axiom checkpoint for bounded conditional
fragments, not discharge of `H`, `U`, `SourceInput`, `ConditionalInput`, the
pointwise changing-cell inputs, real-cutoff statistics or `qip`.

The fresh-release verifier remains
`scripts/verify_square_ice_additions_batched.py`. The opt-in incremental driver
is `scripts/verify_square_ice_additions_incremental.py`; its v2 receipts may be
used only after exact source/artifact/environment and output validation. Raw
logs, large generated manifests and caches stay local, not in Git.
