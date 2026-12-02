# SMX69KYCQ m1 integration — planar exterior interface seed

Parent: `1b4a7514047c5cbf04c2495c4ab1dcfcaa618e8c`.
The seventh accepted successor package adds two canonical torus-limit modules
and one registered dynamic audit. It realizes the external interface of every
bounded odd component in the genuine planar exterior. It does not construct
the whole exterior circuit.

## Mathematical scope

The exact planar component is its odd-diamond carrier. A finite discrete
component therefore has a bounded planar component and closed finite diamond
cover. Off-agreement closure points belong to that component; another planar
odd component misses the selected component's closure. The closed diamond of
an outside face lies in the closure of the outside filled-region complement,
when that face's representative lies genuinely in the unbounded component.

At a rightmost component face, an explicit horizontal ray is convex,
unbounded and disjoint from the closed planar cover. Coordinate and parity
arguments identify every possible ray-cover intersection as a contradictory
non-odd component face. Hence the northeast face actually belongs to the
outside filled-region complement.

`mem_planarExternalBoundary_of_exteriorInterfaceSeed` takes the existing
`S : ExteriorInterfaceSeed C` and the sole additional requirement `hwU` that
`S.w` actually lies in that complement. Convexity of the covered
L1-diamonds and the closure results place its even edge exactly in
`planarExternalBoundaryEdges`.

`exists_planarExternalInterfaceSeed_boundedOddComponent` constructs such an
interface for every bounded odd component, giving both the outside complement
and actual planar external-edge membership. There is also a direct edge
existence corollary. This is a rooted construction, not an arbitrary dual cycle,
hole-avoidance assumption or whole-parent assertion.

The finite-record theorem `rootedPlanarExternalInterfaceCertificate_iff_finite`
holds exactly on the literal finite-component event; its measurable set is the
corresponding arrow cylinder. The native potential clients return genuine
planar external-edge membership, exact dual adjacency, exterior potential
zeros and a nonzero inside potential value in the existing convention.

Not proved here are reverse inclusion, exhaustion or circuit order, degree-four
face pairing, Jordan nesting/consecutive parent sign reversal, whole-circuit
potential reconstruction, a circuit-valued measurable selection or common AE
assembly. O1--O3, `qip`, `MainMomentStatement` and `thm:main` remain open.

## Verification

`SMX69KYCQ_M1_COORDINATOR_REPLAY.log` independently reruns exact BASE/pin/package
and protected source/cache hashes, correct lock, absolute-source BASE-cache
overlay checks, forbidden/missing/directory scanner oracles, fresh empty-log
warning-fatal canonical candidate and assigned-BASE aggregate elaboration.
The dynamic inventory has **35 source + four client entries**, all with full
`@` signatures and individual collected-axiom checks. No private or
metadata-only entry occurs, and only `propext`, `Classical.choice` and
`Quot.sound` are used.

The client and audit match the accepted package byte-for-byte. The main file
undergoes only EOF-whitespace normalization at integration; its declarations
and proof steps are otherwise unchanged and freshly rechecked.
`BUILD_SMX69KYCQ_M1_TARGETED.log` freshly elaborates both canonical modules and
the aggregate, then independently repeats the inventory. The local targeted
checkpoint is **2,084 modules** and **1,306 unique registered audits**, not the
successor's complete registry/publication gate.
