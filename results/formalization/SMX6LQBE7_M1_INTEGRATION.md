# SMX6LQBE7 m1 integration — local reduction to the four-ray cross

Parent: `81a85520a8c80b82f55c561ad72156fa9cff1019`.
The eighth and final accepted package adds two canonical torus-limit modules
(a local source and a native client) and one dynamic registered audit. It is a
local geometric reduction. **It does not prove general `IsCycles`, the ordered
parent or the complete exterior-interface package.**

## Filled-hole and midpoint compatibility

`oddInterfaceMidpoint` belongs to both odd diamonds of every
`DiagonalAdjacent v w`, and any odd diamond containing it is exactly one of the
two side diamonds. This is proved on all orientations, not only the northeast.
Along an actual finite rooted component, the finite diamond cover implies that
the midpoint between two noncomponent side cells cannot lie in the rooted
component closure.

Adjoining that midpoint to the two preconnected components in the grid-free
complement of the agreement graph shows that they are equal. Consequently
`connectedComponentIn_closure_compl_eq_of_sideMidpoint` gives exact
closure-complement components, and `mem_filledPlanarRegion_iff_of_sideMidpoint`
preserves precisely bounded-hole versus unbounded-exterior status. The proof
uses the actual finite cover and closure definitions rather than an arbitrary
enclosing cycle.

The four adjacency lemmas (`adj_northeast_iff`, `adj_northwest_iff`,
`adj_southwest_iff`, and `adj_southeast_iff`) identify literal external-graph
adjacency with the established `planarExteriorSideCut`, including both ordered
directions of each edge. A filtered finite four-candidate set exactly realizes
the native `neighborSet` of the external planar graph.

## Exact regularity dichotomy

Using the side-cut compatibility and finite Boolean geometry, every even
vertex's external neighbour count is zero, two or four. No odd count and no
count greater than four is possible independently of a fine path/rank
selector. A nonempty neighbour set therefore has exactly two or four members.

Cardinality four is equivalent to all four ordered diagonals having external
adjacency at the same vertex. Since graph `IsCycles` means every nonempty
neighbour set has cardinality two, the established local dichotomy proves the
exact equivalence

$$\text{(external planar graph).IsCycles}
  \Longleftrightarrow \text{no vertex has all four external diagonal rays}.$$

This is not a renamed path-reachability assumption: the side/filled-hole
geometry and finite cardinal calculation eliminate every other degree case.
The two native checks are deliberately local: NestedTent has no four-ray cross
from its established two-regularity, and its root has exactly two external
neighbours.

## Remaining geometric obstruction

For an arbitrary actual component, it is still necessary to prove the
alternating component/exterior noncrossing statement: why the relevant four
rays cannot coexist. Both component paths and two opposite unbounded exterior
approaches must be treated by a real planar separation argument; the finite
side truth table alone does not supply it. Thus general `IsCycles` is still
open, and the earlier IsCycles-only ordered circuit does not complete the
parent. Parent nesting, consecutive sign reversal, measurable selection,
radius/protective laws, O1--O3, `qip`, `MainMomentStatement` and `thm:main`
remain outside this package.

## Review and verification

The coordinator read both mathematical sources and reproducer and checked the
cardinality argument against pinned Mathlib's actual `IsCycles` definition.
Independent `SMX6LQBE7_M1_COORDINATOR_REPLAY.log` passed in approximately 60
seconds with exact BASE/pins, canonical shared lock, absolute-source overlay,
all scanner/read/UTF-8/empty oracles, warning-fatal main/client/audit/root
elaboration and BASE/source/cache/package integrity.

The complete census is **52 entries = 50 source + 2 client**, all
public/generated with full available `@` signatures and individual axiom
checks. No metadata, private or unavailable entry is omitted. Only `propext`,
`Classical.choice` and `Quot.sound` occur. Both modules and audit match the
accepted package byte-for-byte.

`BUILD_SMX6LQBE7_M1_TARGETED.log` freshly elaborates both modules and the
aggregate, giving **2,137 modules**.
`verification/run-SMX6LQBE7-m1-targeted.log` selects this local-regularity
audit and the previous global-reachability audit: **2 of 1,331 unique
registered audits**, scanning all 2,137 local sources with permitted axioms
only. Detailed reports are in
`verification/PlanarExternalLocalTwoRegularityAudit.log`.

This is a targeted cache-assisted checkpoint, not a full-registry gate or a
proof of the global degree-four noncrossing fact, O1--O3, `qip`,
`MainMomentStatement` or `thm:main`.
