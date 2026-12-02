# SMX65BSZ7 m3 integration — bounded-scale both-zero circuit law

Parent: `f8576fd1cddb031afeaff0be82f90f2df72c4727`.
The sixth accepted package adds four canonical `SquareIce.TorusLimit`
modules and one unified dynamic audit. It proves the bounded-scale half of
the literal both-zero circuit estimate and disjoint-circuit nesting, not the
full scale-uniform law.

## Mathematical scope

`inv_mul_pow_le_zeroWinding_negativeFullOpenCircuitConditionalProbability`
transports the fixed negative open-circuit lower bound to the literal
`zeroWindingPMF` conditional ratio through the exact homogeneous-window
Markov identity. The only mass premise is positivity of the positive reveal;
there is no extra `negativeSpinEvent` or supported-completion premise.
Spin lowering itself is not claimed to preserve zero winding.

For `M = 8*(N+1)+1`,
`smallScaleCircuitConstant c N = ((32*c^4)^M)⁻¹ * (c⁻¹)^(2*M*M)`
is strictly positive for `1 ≤ c`. Indexed circuit edges inject into ordered
or reversed pairs of circuit vertices on even tori of period at least four;
the period-two case has a four-square carrier. Hence the period-independent
`circuitSquareIndices_card_le_two_mul_length_sq` bound and the existing
negative-spin cardinality bound give the same positive envelope for every
centre/domain and every `4 ≤ r ≤ N` whenever the canonical circuit has
interior support and unrevealed edges. Inclusion in the literal existential
negative-circuit preimage and measure monotonicity preserve the ratio.

The period-32 native client `protectiveFiniteFibre_smallScaleCircuitConstant_le`
uses the actual radius-twelve positive contour and canonical radius-ten
diamond (`r=N=4`). It proves Jordan-interior containment, unused observation
edges, and positive reveal mass from the existing both-zero state, so that
application has no remaining probabilistic premise. A separate theorem
proves the concrete constant positive.

`boundedComplementInterior_nested_of_disjoint` proves that disjoint signed
circuits sharing a bounded-interior point nest in one direction. A maximal
second-coordinate vertex is outside the other circuit's bounded interior;
`Pick.winding_eq_zero_of_above` permits equality.
`IntermediateLevelCircuitFamily.nested` applies this to every pair of its
literal `Fin 44` levels without the old outer-vertex premise.

The large-scale high-height estimate and its combination with the bounded
small-scale law remain open. This does not prove positive winding
association, DKKLM Theorem 16.4/Corollary 16.6 or (330)/(331) in full,
global highest/protective paths, intended-model assembly, O1--O3, `qip`,
`MainMomentStatement`, or `thm:main`.

## Verification

`SMX65BSZ7_M3_COORDINATOR_REPLAY.log` is the independently passed native
replay against assigned BASE
`40159175b1c61a982b31393d022917124d200e8e`: exact base/package hashes and
pins, correct swarm lock, six fresh warning-fatal unrelated-cwd builds,
BASE aggregate compatibility, protected-base checks, and the complete
44-entry dynamic inventory. It includes 43 available full `@` signatures,
44 axiom reports, two canonical-private entries, and one retained
`smallScaleLengthBudget._boxed` metadata entry with no unavailable axiom
report. Only `propext`, `Classical.choice` and `Quot.sound` occur.

All five mathematical/audit files are byte-identical to that reviewed
package; no statement changed at integration. All four sources and the
aggregate passed the first canonical targeted build. The final-byte
`BUILD_SMX65BSZ7_M3_TARGETED.log` adds the explicit aggregate import of the
main law (already an import of its client), freshly elaborates the aggregate,
and independently reruns the complete unified audit with the same inventory
and permitted axioms. The checkpoint has **2,067 modules** and **1,297 unique
registered audits**. This is targeted cache-assisted verification, not a
cold/full-registry campaign gate.
