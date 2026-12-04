# O1: ordered crossings by integer winding
Base: aa34a3c60e764d4879f863ff504b54fc7264f3ad

## Scope and status
These two Lean source files are development candidates, not verified declarations.
They address the ordering of the crossings cut from nested exterior circuits,
rather than assume an ordered family. The canonical build and audit registry
are unchanged. No O4 work is included.

## Mathematical argument
Use transverse and progress coordinates (s,p), with the entry side p=l and
the opposite side p=b>l. Larger s means earlier start in the prescribed
order. The lattice transformation is (z2,z1) or (-z1,-z2), according to the
direction in OrderedRectangleCrossings; the entry level includes the
translation of the rectangle centre. These maps preserve even parity and
diagonal adjacency. In particular, translating the lattice by an odd centre
is unnecessary.

Let an inner clean signed crossing start at z=(y,l), end on p=b, and have
all internal vertices at l<p<b. Suppose its trace lies in the bounded
component of the complement of the outer signed circuit O. The outer circuit
has unit progress steps, and its winding around z is nonzero.

At the entry line, every edge from p<=l to p>l has endpoints at l and l+1.
Its contribution to the integer winding around z is 1 precisely when its
entry transverse coordinate exceeds y, and is zero otherwise. Reversing an
edge negates its contribution. Call the first type of entry high and the
second low. Since z is not on the outer circuit and both vertices are even,
a high entry has transverse coordinate >=y+2 and a low entry <=y-2.

Mark every index of O in p>l reachable by a cyclic boundary walk within
p>l from the upper endpoint of a high entry. If no upper endpoint of a low
entry is marked, every directed boundary edge contributes exactly the
difference of its terminal and initial mark indicators. The sum around
the cycle is zero, contradicting the winding around z. Consequently there
is an actual outer boundary walk from a high contact to a low contact on
p=l, whose other vertices lie in p>l. Repetition is harmless.

Close this walk by its straight endpoint segment on p=l, obtaining a
lattice polygon P. This closing segment is used only to calculate winding,
not as an agreement edge. Let z'=(y+d,l+1/2) be the midpoint of the first
inner crossing edge, where d=+1/2 or -1/2. The connected inner trace from z'
to its far-side endpoint q is disjoint from the boundary of P: it is
disjoint from O and lies strictly in p>l. At z', only the first and last
edges of the return walk can span the ray height. The high entry contributes
1 and the low exit contributes 0, by the gap of at least two. Thus the
winding of P around z' is one. If the walk never reaches p=b, every vertex
of P has progress at most b-1, and its winding around q is zero.
Constancy of winding along the connected inner trace gives a contradiction.
Neither simplicity of P nor a new crosscut theorem is required.

The return walk therefore reaches p=b. By unit steps it has an exact
far-side contact before returning to p=l. All its internal vertices before
that contact have progress >l. The existing single-path cutting theorem
then cuts a clean outer crossing starting at the original high contact,
provided the original outer circuit satisfies the transverse strip bound.
This start precedes the inner start strictly in the prescribed order.
The cut path is an actual signed agreement path of the outer circuit.

Starting with the innermost crossing and repeating the construction for
successive outer circuits constructs the ordered family. Consecutive signs
alternate by the physical-component nesting/sign theorem. Enumerating
from the outermost to the innermost gives the increasing start order.
The existing deletion-of-at-most-two theorem converts that family to
the actual alternating crossing count.

## Remaining actual instantiation
The above order argument requires the actual common rectangle, not an
arbitrary assumed family. For a finite physical component C, the bounding
rectangle of C contains its discrete fill F_C: from a vertex outside that
rectangle a straight outward nearest-neighbour path avoids the component
and reaches the exterior. Hence diam_inf F_C=diam_inf C. If x is active
and t<1+diam_inf F_C<=2t, then x belongs to F_C. Some vertex of C has
signed displacement from x greater than (t-1)/2. For t>=32 and
n=floor(t/8), this exceeds 2n. For an innermost component that vertex and
x lie in every enclosing circuit, so their extrema bracket the strip
in one direction. Exterior vertices are adjacent to their components;
their transverse displacement is at most 2t<24n. The verified single
circuit extraction and the above order argument apply in that direction.
The proof of the actual bounding rectangle, simultaneous physical family
and radius ordering must still be elaborated and connected to the previous
O1PhysicalBandAssembly drafts.

In Lean, still to be connected: preservation of polygon interiors under
the two lattice isometries; connected trace from the first edge midpoint
to the far endpoint of a clean crossing (union with the tail trace);
strict start order and repeated extraction for the actual finite physical
family. These are not claimed by the two new modules as finished.
The earlier almost-sure count interface is sufficient once these
instantiations are proved. The literal real-scale arm count, the common-law
identification and the Ray--Spinka finite-law applicability remain open.

## Source modules
- O1CrossingWinding: integer ray contribution, indicator telescoping on
  actual cyclic polygon indices, even-contact separation, and actual
  finite high-to-low walk.
- O1CrossingReturnArc: actual finite return walk, its closed polygon,
  midpoint winding calculation and far-side obstruction, signed path
  recovery and exact clean-end contact.

These use the existing PicksTheorem/Winding.lean and Jordan.lean,
SquareIce/Components/ActualCircuitRectangleExtraction.lean,
ActualCircuitAnnulusContactAssembly.lean, and the earlier physical geometry.
The probability application remains the cited DKKLM crossing estimate
(arXiv:2603.06268, Lemma 19.1), not a new external assumption about ordered
circuits. No source-law identification is asserted here.

## Verification
The diagnostic inventory now includes 24 active candidate modules, with
the superseded crossing-transfer draft excluded. Lean 4.33.1 and pinned
mathlib are unchanged. Local Lean and Lake are unavailable; the last
GitHub Actions run inspected was pending with no jobs. These sources have
not been elaborated or axiom-audited. The ordinary production gate remains
unchanged. Do not move these files into the canonical library until their
proofs and integration pass verification.
