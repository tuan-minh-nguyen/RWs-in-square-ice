# SMX6LQBE7 m2 integration — exterior reachability and IsCycles-only circuits

Parent: `c74942a2697c0e4a5578f63c2e595fc207e409f6`.
The seventh accepted package adds four canonical torus-limit modules (root
component, winding, reachability and native client) and one dynamic registered
audit. It **proves the former global `Reachable` premise** under the same
`IsCycles` hypothesis, rather than replacing it with a renamed assumption.
The local degree-four/two-regularity premise itself remains open to direction A.

## Mathematical content

`exists_root_ordered_planarExternalBoundary_of_isCycles` builds the simple cycle
through the selected actual exterior interface root. It identifies precisely
the external edges via the native graph component; no global reachability is
assumed. The dual-cycle root inherits the native ordered
`SignedAgreementCircuit` with its exact component-potential sign.

The winding module proves:
- every oriented circuit diagonal occurs as a native polygon edge;
- transverse even/odd unit diagonals intersect at their common real midpoint,
  with cross product nonzero;
- the two odd side cells of an actual circuit diagonal have different Jordan
  winding classes. This uses the pinned single-edge jump, transported through
  boundary-avoiding segments in both orientational directions.

On the unbounded side of the filled planar region, the root polygon's winding
is zero by coboundedness and preconnected constancy. The root polygon is
contained in the actual component closure, so the cobounded argument applies
there as well. The single-edge jump therefore makes winding nonzero on the
actual component side, and constant along every preconnected component-side
segment.

If another external edge is absent from the root walk, those two side cells
still give one nonzero and one zero winding. However a second external
component's transverse midpoint lies on an existing root edge. Unique
transverse midpoints identify that edge unordered with the new external edge,
so every candidate intersection puts the new external edge in the root
walk. This contradicts no edge being in the walk, hence all external
edge endpoints are reachable from the selected root. Nothing relies on a
hole-enclosing arbitrary dual cycle, a finite NestedTent special case as the
global model, or an assumed additional common event.

`planarExternalBoundary_reachable_of_isCycles` then produces that graph
reachability from the literal root walk.
`exists_ordered_planarExternalBoundary_of_isCycles` instantiates the earlier
complete reduction with it, eliminating `hreach` while preserving genuine
`Walk.IsCycle`, exact planar external-edge exhaustion and exact signed
self-avoiding agreement support.

The native client instantiates at the established radius-one NestedTent graph
with only its existing `IsCycles` computation. It returns the actual signed
circuit with potential `-1` and no additional reachability argument.

## Noncompletion boundary

`IsCycles` itself is still supplied as the local input. Its expected
degree-four/external-side proof remains necessary to close A; this global
reachability result does not establish it. Ordered parent nesting, consecutive
sign reversal, measurable circuit selection, protective/highest-path geometry,
E4/E5, radius laws, O1--O3, `qip`, `MainMomentStatement` and `thm:main` remain
unproved. This closes B's global reachability requirement only.

## Review and verification

The coordinator read all four full mathematical/client modules, the
component-side and single-edge winding definitions, and the reproducer.
Independent `SMX6LQBE7_M2_COORDINATOR_REPLAY.log` verifies all six fresh
elaborations and assigned-BASE aggregate compatibility at the exact published
BASE/pins. It includes canonical shared lock, 11 file hashes, absolute links,
negative scanner/overlay/read oracles, regular candidate OLEans with a real
copied state file, and BASE/package integrity.

The dynamic inventory is **74 entries = 24 public/generated + 50
canonical-private**, with all 74 full `@` signatures and individual axiom
collections retained, zero metadata-only or unavailable attributions, and only
`propext`, `Classical.choice` and `Quot.sound`. The client has its own
nonvacuity declaration. Sources and audit match the accepted package
byte-for-byte.

`BUILD_SMX6LQBE7_M2_TARGETED.log` freshly elaborates all four new modules and
the aggregate, giving **2,135 modules**.
`verification/run-SMX6LQBE7-m2-targeted.log` selects this reachability audit
and the previous native-coupling covariance audit: **2 of 1,330 unique
registered audits**, scanning all 2,135 local sources with permitted axioms
only. Its dynamic report is
`verification/PlanarExternalReachabilityAudit.log`.

This is a targeted cache-assisted checkpoint, not the full gate or an ordered
parent/statistics completion. One remaining geometric direction and the full
successor gate/publication review are still pending.
