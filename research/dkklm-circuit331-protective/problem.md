# DKKLM (331) and protective adaptive decrement in Lean

Base: `ecf997f1b0e888c75312db906a6d72cbed311d7c`.

Reuse `zeroWindingPMF_positiveBoundary_partialNegativeCircuit_fibre_comparison`
for (329)–(330) and `zeroWindingPMF_one_exteriorFibre_planar_probability` for
the exact square-ice planar law. Prove DKKLM (331) uniformly over all
admissible annulus scales and domains on that law, retaining the literal
both-zero-winding event in transport.

Identify the prescribed edges and exterior observation for the geometrically
highest crossing; verify edge-support hypotheses, prove protective-event
inclusion and disjointness, derive `δ * κω(O ∩ E) ≤ κω(B)` with uniform `δ > 0`,
and pass it to `AdaptiveOrderedPairDecrement`. Do not replace this with a
hypothesis, toy law, agreement-only event, or failed lexicographic/four-point/
frozen-history/empty-fibre shortcut.

Register `E8GeometricCircuitComparisonAudit.lean` and
`E8PlanarHeightFibreAudit.lean`, build all project modules incrementally under
the pinned toolchain, and run the full serial registry. Any further new
mathematical declarations require the same source and individual axiom checks.

Success requires kernel-checked, source-faithful Lean results with only
`propext`, `Classical.choice`, and `Quot.sound`, and an exact report of remaining
inputs rather than a hidden new assumption. `qip` and `thm:main` are not part of
the claimed result.
