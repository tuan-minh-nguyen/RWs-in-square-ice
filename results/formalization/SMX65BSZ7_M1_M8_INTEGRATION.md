# SMX65BSZ7 m1/m8 follow-up integration

Parent: `13292c850703118b388af1eac92dcc19d5cb620a`.
Two accepted packages add five modules and two dynamic audits. These are
substantial bounded dependencies, not O1/O2/O3 completion. This is a targeted
cache-assisted checkpoint.

## m1: arbitrary orientations of the external cut

`PlanarExternalBoundaryAllOrientations` packages lattice/plane symmetries
preserving open components, agreement edges, filled regions and exact planar
external boundaries, including exterior closure. X/Y reflections give NW/SE and
their half-turn gives SW. Case analysis of `DiagonalAdjacent` then proves
`mem_dualBoundaryGraph_of_mem_planarExternalBoundary`: every literal external
edge is an actual component dual-interface edge, with a BoundedOddComponent
specialization. All sixteen radius-one oriented edges and a numerical instance
are checked, but no chosen cycle is promoted to a parent.

Not proved here: reverse-inclusion/exhaustion/order of a whole exterior circuit,
Jordan parent nesting/sign reversal, whole-circuit potential or common-AE E4/E5.

## m8: canonical raw B1A2 rows and the four-row raw matrix

`B1A2MassZeroSpectralStrong` proves the pointwise B1A2 mass-zero symbol limit,
including vanishing at zero-denominator frequencies and ordinary division away
from them. Exact reflection/sign/shift dictionaries and the actual scalar
spectral measure give strong L2 row convergence on every observable with its
moments, retaining `2*faceScale` without mass-zero summability.

`B1A2MassZeroCanonical` builds bounded global east and diagonal operators,
proving checkerboard-augmented covariance, interleaved sequence independence and
canonical strong-apply/norm facts. The raw matrix module combines these with
accepted B2A2 operators: independent uniqueness identifies every row with
`massZeroFaceTwo`, the complete literal raw matrix converges strongly and has
the sqrt5 bound and whole-matrix covariance. Arbitrary balanced full-plane
nonconstant clients and the exact massless symbol value `2*I` are included.
This is not operator-norm convergence, general Lp/CCW, mass-zero scalar eq:mul2
or the other corrector's matrix.

## Verification

`SMX65BSZ7_M1_COORDINATOR_REPLAY.log` and
`SMX65BSZ7_M8_COORDINATOR_REPLAY.log` independently run protected hashes,
forbidden scans, fresh canonical warning-fatal builds and BASE aggregate
compatibility from `/`. m1 has **166 entries**: 133 available full signatures
and 33 explicitly retained metadata-only entries. m8 has **91 entries/full
signatures**, including five canonical-private declarations. Every axiom report
uses only `propext`, `Classical.choice` and `Quot.sound`.

`BUILD_SMX65BSZ7_M1_M8_TARGETED.log` freshly elaborates all five modules and
umbrella. The checkpoint has **2,059 modules** and **1,294 unique registered
audits**; both new audits pass independently. Full root verification remains
after the current campaign.
