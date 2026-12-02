# SMX6PXQZC m1 integration — general exterior noncrossing

Parent: `e7ab85b0409f04ea514dba493d815695f4607ac6` (m5, m4, m6).
The fourth accepted package adds `PlanarExternalNoncrossing.lean`, its native
NestedTent client, and one dynamic registered audit. It proves the literal
exterior graph's `IsCycles` property for every actual bounded odd component,
without its former local no-cross or reachability premises.

## Mathematical content

The main result is
`SquareIce.TorusLimit.PlanarExternalNoncrossing.planarExternalBoundaryGraph_isCycles`.
The proof has four linked stages.

1. **A cycle through a chosen edge.** For a finite even graph,
   `exists_isCycle_containing_edge_of_evenDegree` deletes the prescribed edge.
   Exactly its two endpoints acquire odd degree. Handshaking in the first
   endpoint's connected component supplies another odd-degree vertex; all
   other degrees are unchanged and even, so that vertex is the other endpoint.
   The resulting endpoint path, avoiding the deleted edge, closes to a simple
   cycle through the original edge.

2. **A dual cycle in the component closure.** The actual finite dual interface
   has even degree everywhere. Applying the graph theorem to a genuine planar
   external edge produces
   `exists_dualBoundary_cycle_containing_externalEdge`. For every dual edge,
   side-cell midpoint identities select an actual component-side odd face;
   both even endpoints belong to its closed odd diamond, and therefore the
   whole segment lies in the component closure, in all four orientations.
   This is `segment_subset_closure_planarComponent_of_dualBoundaryAdj`.

3. **External-edge exhaustion by winding.** For a simple dual cycle through
   one genuine external edge, `mem_cycle_edges_of_external_of_external_mem`
   proves that every planar external edge belongs to the cycle. Winding is
   zero specifically in the unbounded exterior of the filled planar region.
   The root edge's winding jump, together with preconnected constancy on the
   actual component, makes the winding nonzero on every component-side cell.
   If another external edge were omitted, its two odd side cells would be
   joined off the cycle but have unequal windings. Any intersection with the
   cycle forces transverse midpoint equality and identifies the candidate,
   up to orientation, with a cycle edge, contradicting omission.

Arbitrary internal or hole-adjacent dual edges are used only for agreement and
closure; they are never asserted to be external. Zero winding is obtained
only at genuinely unbounded-exterior cells, so a bounded complementary hole
is not incorrectly treated as unbounded. No enclosing-hole cycle is invoked.

At a proposed four-ray external cross, the chosen cycle through one ray would
contain all four distinct neighbours of the crossing vertex. Its
`toSubgraph.neighborSet` would have at least four members, contradicting the
simple-cycle cardinality of two. The accepted local reduction then yields the
literal external `IsCycles`, not merely a renamed no-cross assumption.

The immediate corollaries
`planarExternalBoundary_reachable` and
`exists_ordered_planarExternalBoundary` retain the actual exterior seed,
whole external-edge exhaustion, a simple dual cycle and the exact signed
agreement potential. The client constructs the NestedTent signed `-1`
circuit using the new general proof, not its old concrete two-regularity
computation or an added reachability input.

## Exact remaining boundary

This proves exterior `IsCycles` and its existing reachability/ordered-circuit
consequences. It does not prove genuine parent nesting, consecutive parent
sign reversal or measurable parent selection, highest/protective geometry or
probability, the 44-level count, the full-plane statistical inputs, other O1
objectives, O2, O3, `qip`, `MainMomentStatement` or `thm:main`.

## Review and verification

The coordinator read all 609 mathematical/client lines, the complete audit
and reproducer, and the actual graph, side-cut, diamond-closure,
external-edge and winding definitions. The review explicitly checked the
finite odd-degree argument, the component-closure step, use of the unbounded
filled-region exterior, transverse midpoint exhaustion and the genuine
simple-cycle degree-two argument. No no-cross, hole-enclosure, reachability
or example-only premise is hidden in the main theorem.

Independent `SMX6PXQZC_M1_COORDINATOR_REPLAY.log` exited 0 in 37.61 seconds,
checking exact BASE/pins, canonical shared lock, fail-closed scanner and
read/UTF-8/empty/link oracles, absolute-source overlay, real copied state,
fresh warning-fatal source/client/audit/assigned-BASE-root elaboration,
regular native OLEans and BASE/cache/package integrity. The dynamic census is
**70 entries = 56 public/generated + 14 canonical-private**, split 69/1
between source and client. Every entry has a full available `@` signature and
individual axiom collection; only `propext`, `Classical.choice` and
`Quot.sound` occur.

The integrated mathematical files and audit match the accepted package
byte-for-byte. `BUILD_SMX6PXQZC_M1_TARGETED.log` freshly elaborates both
modules and the umbrella, giving **2,145 modules** in 14.13 seconds.
`verification/run-SMX6PXQZC-m1-targeted.log` selects the new audit among
**1,335 registered audits**, scans all **2,145** local sources, and passes in
9.32 seconds with only permitted axioms. These are targeted cache-assisted
results, not a cold build, full-registry gate, publication or completion of
the manuscript.
