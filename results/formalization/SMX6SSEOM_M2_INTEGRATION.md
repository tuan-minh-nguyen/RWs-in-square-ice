# SMX6SSEOM m2 integration — exterior enclosure and active nesting

Parent: `4b8617f2b0ce3fcf793ceb93c1cc6351ba9d5768` (right-anchor budget).
Adds two torus-limit modules and one registered dynamic audit.

## Mathematical content

All main statements require an actual finite component, a simple exhaustive
external dual cycle and its literal external edgewise iff identity, plus the
signed agreement circuit at the native component potential. An arbitrary
hole-enclosing cycle does not satisfy these hypotheses.

`mem_interior_of_mem_component` proves every face of that component belongs to
`boundedComplementInterior (agreementCircuitPolygon cc)`. A genuine external
root edge gives different winding on the component/exterior pair; actual
unbounded-exterior zero and connected component constancy force nonzero
winding at every component face.

`componentPotential_eq_zero_of_mem_support` computes zero at every walk vertex
from the actual component-form gradient and the selected native sign.
`mem_interior_of_componentPotential_ne_zero` extends enclosure to every
nonzero-potential face, including hole-active values `2c`. The proof uses the
potential cover, zero-form paths, gradient constancy and the zero-on-boundary
result, without pretending that every fill face belongs to the odd component.

Two active exhaustive exterior cycles with opposite native signs have
trace-disjoint paths. Since both share an enclosed active face, automatic
Jordan nesting gives one inclusion. `ssubset_of_exterior_subset_of_disjoint`
strengthens it to strict inclusion: if interiors were equal, an external-edge
midpoint would have outer winding zero, but a component-side half-open segment
has constant nonzero winding. Transverse midpoint uniqueness is the only
intersection used. The resulting `interiors_ssubset_of_active_of_opposite_sign`
retains one strict direction rather than claiming a chosen parent assignment.

The NestedTent client checks the actual outer component's hole-active `-2`,
nonmembership of that face in the outer odd component, zero potential on its
exterior circuit, and strict nesting of two independently obtained actual
exterior cycles. It does not use the finite-record nesting premise or old
radius comparison as its geometric proof.

## Exact remaining boundary

Same-sign or trace-intersecting nesting, total `NestingAlternationInputAt`,
parent-chain uniqueness, consecutive sign alternation and global measurable
selection remain open. So do radius/tail/protective laws and all parent
probability estimates, O1/O2/O3 as a whole, `qip`,
`MainMomentStatement` and `thm:main`.

## Verification

The coordinator read all 858 source/client lines, the potential cover, the
actual automatic disjoint-cycle nesting theorem and the strict half-open
midsegment proof. Independent
`SMX6SSEOM_M2_COORDINATOR_REPLAY.log` passed in 28.03 seconds with exact
pins/shared lock/scanner/read/UTF-8/link oracles, absolute overlay, real copied
state, fresh warning-fatal source/client/aggregate/audit elaboration,
regular OLEans and before/after integrity. All **81** entries have full `@`
signatures and individual axiom checks, retaining 66 private artifacts. Only
permitted foundational axioms occur.

Integrated files match the accepted package byte-for-byte.
`BUILD_SMX6SSEOM_M2_TARGETED.log` elaborates both modules and root at **2,165
modules** in 14.87 seconds.
`verification/run-SMX6SSEOM-m2-targeted.log` selects this audit among **1,345
registered audits**, scans all 2,165 sources and completes in 9.54 seconds.
Targeted cache-assisted results, not a successor full gate or proof of the
manuscript.
