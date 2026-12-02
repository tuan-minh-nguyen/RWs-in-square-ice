# SMX6GXT9I m4 integration — finite-component sign records

Parent: `3aaa334474ad96da89b0cf65694ca0e65453ed4a`.
The fourth accepted package adds two canonical torus-limit modules and one
registered dynamic audit. It transports the exact finite component, selected
rightmost face and native sign jointly under the actual bounded-component
flip on the common full-plane limit. It does not assert unsigned-record
positivity, conditional independence or parent geometry.

## Mathematical scope

`selectedComponentSignRecord seed ω` is an optional
`Finset Lattice × Lattice × Bool`. On a finite component it contains exactly
that component as a `Finset`, the already-established measurable rightmost
face and `nativeOddSign`. On an infinite component it is `none`; no geometric
meaning is attached to that default and no all-component finiteness theorem
is invoked.

`measurable_selectedComponentSignRecord` proves arrow-cylinder measurability
of both optional branches and singleton fibres. Exact finite-set/component
fibres use the existing `UnpinnedComponentFiniteness` interface. The selected
face is shown to depend only on the actual selected geometry, not on a second
independent conditional choice.

The actual native bounded flip preserves the component and selector and
negates precisely the sign. Consequently, when that flip preserves a measure,
the joint pushforward law of the whole record is invariant under reversing
only the sign coordinate. Fixed `(component,rightmost face)` false/true masses
then agree. The conditional probability of false on their disjoint union is
exactly `1/2` **only when that union has explicit positive real mass**.

`commonLimit_map_reverseRecordedSign_selectedComponentSignRecord` instantiates
this at `commonLimitCertificate H U` using its native limiting flip theorem.
The same `H.law` is the full rectangular, balanced and both-zero-winding limit;
`H` and `U` remain inputs, with no second conditional geometry, DCHLRR premise
or DKKLMFullPlaneInterface/X/hcross/P disguised as a conclusion. The fixed
record mass and positive-denominator common-model clients follow.

The native four-point defect client computes the selected rightmost face
`(3,0)` exactly and gives false/true records with the same finite component
and selected face under the native flip. No sector positivity, separate
conditional-sign independence, ordered parent, Jordan nesting/sign reversal,
E4/E5, radius law or global finite-component event follows.

## Review and shared-lock correction

The coordinator read both mathematical modules, the audit and the original
reproducer. The first independent replay passed the source and 22-entry audit
but revealed that its reassigned package-root variable made the lock local
to `.reproduce`. It was rejected for that reproduction defect, not for a
mathematical hypothesis change. The corrected reproducer uses literal
`HERE/../compile.lock`, asserts it lies in the shared swarm parent and uses it
throughout `flock`; cleanup cannot delete that shared file.

The new independent `SMX6GXT9I_M4_COORDINATOR_REPLAY.log` passes the exact
BASE/pins/package checks, shared-lock elaboration, negative scanner/read oracles,
absolute-source overlay and before/after integrity of 6,039 tracked sources
and 2,106 cached OLEans. Mathematical scope is unchanged by this repair.

The complete compiler-attributed inventory is **22 entries = 20
public/generated + 2 private**, comprising 15 source and 7 client entries.
All 22 have full available `@` signatures and individual axiom reports, no
metadata-only or unavailable axiom entries, and only `propext`,
`Classical.choice` and `Quot.sound`. Sources and audit match the accepted
package byte-for-byte. The cached-file count is not a root-module count.

## Canonical targeted integration

`BUILD_SMX6GXT9I_M4_TARGETED.log` freshly elaborates both new modules and the
aggregate, giving **2,111 modules**.
`verification/run-SMX6GXT9I-m4-targeted.log` runs the four integrated
successor audits: **4 of 1,319 unique registered audits**, with all 2,111
local sources scanned and permitted axioms only. The dynamic report is
`verification/FiniteComponentSignRecordAudit.log`.

This is a targeted cache-assisted checkpoint, not the successor full gate or
a model-statistics completion claim. O1--O3, `qip`, `MainMomentStatement`
and `thm:main` remain open.
