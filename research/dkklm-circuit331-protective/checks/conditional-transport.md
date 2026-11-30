# Checked conditional planar transport

Scope: not a proof of (331), only its checked transport consumer.

Read the 640 lines of `SquareIce/TorusLimit/E8PlanarConditionalTransport.lean`
against DKKLM Lemma 19.4 and the supplied E8 modules. The new theorem
`le_zeroWindingPMF_one_positiveBoundary_partialNegativeCircuit_fibre_of_single_planar_fibre`
has the literal `ZeroWindingState`, `positiveBoundaryPreimage`, full exterior
fibre and partial negative-circuit definitions. It invokes the supplied
`zeroWindingPMF_positiveBoundary_partialNegativeCircuit_fibre_comparison`
at the conclusion and retains its required contour, edge support and positive
joint probability. It does not count arbitrary fibres twice or infer bounds
from an empty contour preimage.

Its `hplanar` is the remaining probability lower bound on the selected actual
reference planar fibre. DKKLM's real r >= 4, centre, domain uniformity and
signed intermediate circuits are not asserted by this transport.

Checks:
- Member focused warningAsError build and whole-module audit: 39 declarations;
- coordinator reran it at current HEAD after changing only the scratch
  reproducer's overly strict HEAD-equality guard to verified ancestry;
- canonical audit is registered in `scripts/verify_square_ice_additions.py`;
- final full serial registry: 1,719 sources and 1,091 audits, exit 0;
- log: `results/formalization/verification/E8PlanarConditionalTransportAudit.log`.
