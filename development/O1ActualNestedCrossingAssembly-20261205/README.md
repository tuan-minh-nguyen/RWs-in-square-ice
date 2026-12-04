# O1: actual same-scale nested crossing assembly

Developed from eb033e73e6c8f6ed5bea27dcc3e7f2bd3bf10983; integrated on 3c2337c439963476598f9fc267a367f8dbe38edd. Five new unelaborated Lean modules. The canonical library,
manuscript, dependency pins and registered audits are unchanged. O4 remains
suspended.

## Mathematical progress

1. The actual common rectangle does not require a new identity for the
diameter of a filled component. Reuse centeredExteriorGeometry with
an arbitrary centre x and dualFill_subset_exteriorGeometry. If the
innermost physical component C lies in Q_(2n)(x), where n=floor(t/8),
its whole actual dual fill lies there. The radius is at most 1+4n,
which is strictly smaller than t for t>=32. This contradicts
t<r(C). Thus one vertex z of C lies outside Q_(2n)(x). The existing
exterior enclosure and strict Jordan nesting put both x and z in
each enclosing circuit's interior. Their displacements choose one
of the four literal manuscript rectangles for every component in the
family. This also works in the north and west rectangles, whose
published traversal starts at the outer rather than the inner side.

2. For a component D active at x, every exterior circuit vertex a
has an adjacent odd vertex v of D. Both v and x belong to the
actual dual fill. Hence dist_inf(a,x)<=1+dist_inf(v,x)<=r(D)<=2t.
Using the proved t>=32 bound 2t<=24 floor(t/8), every vertex satisfies
the transverse strip restriction in the common rectangle. The
existing winding-zero-in-a-half-plane facts force circuit vertices
at or beyond the two progress levels from the two interior points.
No contact or transverse support premise remains in this common
rectangle construction.

3. O1CleanCircuitCrossing strengthens the verified canonical contact
extraction (ActualCircuitRectangleExtraction) to preserve its
actual extracted signed list, inclusion in the original circuit,
and strict progress inequalities at all internal vertices. It uses
the same first-end/last-start proof and explicitly checks the
interior inequalities using the minimality/maximality of the
contacts. Both traversal orders are covered by list reversal.

4. The maps (z2,z1) in the two horizontal rectangles and (-z1,-z2)
in the two vertical rectangles are involutive lattice isometries.
Their second component is the published progress function, and
their first component is the negative of the published start-order
function. No translation that could change even-face parity is
performed. The transformed polygon's boundary is the image of the
actual boundary, simplicity and the bounded complementary component
are preserved, and the signed path trace is mapped exactly. On a
clean inner crossing, use the segment from its first-edge midpoint
to its second vertex, followed by the tail trace. This set is
preconnected, lies strictly on the progress side of the start line,
and contains both the first-edge midpoint and far endpoint.

5. O1OuterCleanCrossing applies the preceding batch's integer winding
argument to this actual transformed outer polygon. The inner
crossing's start is in its bounded interior and the two opposite
signed agreement paths have disjoint traces. The high-to-low
return arc must reach the far side. Its vertices are mapped back to
the original lattice; diagonal adjacency, parity and the original
outer spin make the path genuinely signed. Clean contact extraction
retains its high start. Thus the new outer start strictly precedes
the inner start in the published order.

6. A simpler assembly avoids recursive choices: on each actual circuit
choose a clean crossing whose first vertex minimizes the transverse
order among its finite admissible start vertices. Such a crossing
exists by steps 1--3. If the outer circuit encloses the next inner
one, step 5 constructs a crossing with start strictly before the
chosen inner start. The minimum outer start precedes that start too.
The existing interval enumeration of the finite physical family
and consecutive sign alternation therefore give an actual ordered
alternating family of length card(s). Enumerate from outermost to
innermost, keeping the published traversal direction. Apply the
existing deletion-of-at-most-two bound and the four-rectangle sum.

7. O1NestedCrossingAssembly states the resulting inequality for the
actual saturated band, identifying its number of distinct physical
components with sourceSameScaleCount. The proof uses the previous
physical nesting/alternation candidates and is on the common
probability-one finite-component event. This is exactly the AE count
interface needed by O1AEPhysicalCountMoments. The last two declarations
connect the first-defect input record to the actual AE count interface
and the uniform original count moments. The earlier small-positive-
exponent summability clients can now use this interface without a
separate assumed ordered-path family. The actual first-defect and
rectangle probability estimates still need their cited source-law
applications. The literal continuum cyclic-arm K remains separate.

## Files and verification

- O1CommonRectangle.lean: actual box/radius, far vertex, exterior
  transverse support and one common rectangle.
- O1CleanCircuitCrossing.lean: stronger actual clean path extraction.
- O1CrossingRectification.lean: orientation maps and actual connected
  inner trace.
- O1OuterCleanCrossing.lean: winding extension and finite minimizer.
- O1NestedCrossingAssembly.lean: finite ordered family, AE actual count
  and first-defect client.

The mathematical route to the count inequality is now specified in
one chain, including the actual geometry and the probability interface.
These are Lean candidates, not elaborated proofs. Earlier development
modules are still unelaborated and must be checked first. The local
environment has no Lean or Lake; the remote CI run 47409622739 was
pending with no jobs. We cannot certify these declarations until the
pinned Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474
build and recursive axiom audit pass. The separate diagnostic inventory
is extended to 29 active modules, excluding the one superseded crossing
draft. No candidate is promoted automatically.

The concurrent SMX8QPAWY integration has 2,353 production modules and
1,429 registered successful audits, according to its full verification report.
Its MeasurableWholeExteriorCycle and MeasurableGlobalCircuitParent modules
should now be reused for measurable selection, rather than duplicating
their verified results. The new crossing proof accepts any exhaustive
actual NativeExteriorEnclosure, so it does not need equality of the least
coded circuit with an earlier classical choice. The strict physical
nesting, sign alternation and applicability must still be established.
No concurrent production files are replaced by this batch.

Remaining substantive tasks include elaborating and correcting the
entire chain (including the previous physical nesting proof), exact
source-law identification for DKKLM first defect, rectangle crossings
and common law, the literal cyclic real-scale arm comparison, coherent
sign and parent integration, and the actual Ray--Spinka quantitative
coupling. No completion of O1 or the main theorem is claimed.

References: canonical SquareIce/Components/ActualCircuitRectangleExtraction.lean,
ExternalBoundaryNesting.lean, DualFill.lean, SquareIce/TorusLimit/
WiredAlternatingArm.lean, PolarGeometry.lean, PicksTheorem/Winding.lean and
Jordan.lean, the earlier O1 development batches, and DKKLM
arXiv:2603.06268v1, Lemma 19.1 and Theorem 19.7.
