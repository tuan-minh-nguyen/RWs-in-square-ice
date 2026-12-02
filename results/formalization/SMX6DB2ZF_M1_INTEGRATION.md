# SMX6DB2ZF m1 integration — exterior side exhaustion/reverse inclusion

Parent: `9a52f275a685f3bbd82b5068f2aed5ac1884f0da`.
The fifth accepted successor package adds two canonical torus-limit modules
and one registered dynamic audit. It characterizes every exact planar external
edge by component/unbounded-exterior sides, in all orientations and both
directions, without turning those data into an ordered parent circuit.

## Mathematical scope

`planarExteriorSideCut h r v w` has two alternatives: `v` is in the finite
component and `w` has an actually unbounded outside representative, or the
same statements with `v,w` exchanged.

If both odd diamonds of an exact external edge were filled off the agreement
graph, the other filled component and its neighbourhood would make a whole
neighbourhood of the edge midpoint filled. The proof uses finitely many nearby
segments and diamonds, including alternative equalities for edge midpoints.
That contradicts membership of the midpoint in the exterior closure and proves
the genuine unbounded-versus-bounded-hole dichotomy. Other bounded components
remain filled; they cannot masquerade as this exterior.

The NE theorem gives both directions, exactly retaining component finiteness.
The converse uses the closed convex diamonds' segment geometry to prove both
required closure memberships. Actual plane/lattice symmetries transport the
same result to NW/SE/SW and half-turn/reflections while preserving the
transported height, component, embedded component, and exterior complement.
`planarExternalBoundaryEdges_swap` handles edge orientation. Consequently
`mem_planarExternalBoundary_iff_planarExteriorSideData` characterizes all four
coordinate orientations and both endpoint orders, and
`planarExternalBoundaryEdges_eq_planarExteriorSideData` gives the exact set
identity. No arbitrary enclosing cycle or no-hole premise is used.

The concrete NestedTent radius-two client supplies all sixteen oriented edge
examples, and a nonvacuous northeast example with inside `(1,0)` and outside
`(2,1)`, proving exact external membership by the new reverse inclusion.

This is not degree-four face pairing or an ordered simple circuit, global
reachability by a single circuit, Jordan parent nesting/consecutive parent
sign reversal, whole-circuit potential reconstruction, or circuit-valued
measurable selection. O1--O3, `qip`, `MainMomentStatement` and `thm:main`
remain unproved.

## Verification

`SMX6DB2ZF_M1_COORDINATOR_REPLAY.log` independently reruns exact BASE/pin/package
hashes, correct lock, fail-closed scanner/read/UTF-8/relative/empty oracles,
absolute-source cp -as overlay and cache link checks, empty-log warning-fatal
native candidate and assigned-BASE aggregate builds from unrelated cwd, and
before/after tracked/cache/package integrity.

The complete inventory contains **68 entries = 54 available full `@`
signatures and 14 metadata-only artifacts**, with all 68 individual allowed
axiom reports and zero unavailable axiom information. There are no private
entries. Only `propext`, `Classical.choice` and `Quot.sound` occur.

The two modules and audit are byte-identical to that accepted package.
`BUILD_SMX6DB2ZF_M1_TARGETED.log` freshly elaborates both canonical modules and
the aggregate, then independently repeats the census. The local checkpoint
is **2,097 modules / 1,312 unique registered audits**, not a full gate.
