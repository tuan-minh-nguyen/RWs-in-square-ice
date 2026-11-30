# Checked conditional protective disjointness

Scope: deterministic partial-circuit disjointness and conditional real-measure
transport, not a uniform positive delta or a completed adaptive decrement.

Read `SquareIce/TorusLimit/PartialCircuitProtectiveDisjointness.lean`. It uses
actual auxiliary open edges and a fixed circuit witness, not agreement-only
edges or a second independently chosen circuit. Uniform separation asks for
winding separation across every admissible circuit. The far-right constructor
is geometrically nonvacuous, and gauge conversion retains the true-gauge sign
reversal. The residual partition preserves unprotected states.

The public consumer
`zeroWindingPMF_uniformlySeparated_le_of_homogeneous_circuit_bound`
retains `hcircuit` (the open homogeneous circuit probability lower bound) and
`hNC` (identification and inclusion of the actual highest-crossing bad event).
It invokes the supplied full exterior fibre comparison, preserves both zero
windings, and transfers its ratio into a real-measure residual estimate.

Checks:
- Original member reproduce.sh rerun successfully at current HEAD;
- 26 declarations, warningAsError, permitted standard axioms only;
- canonical audit registered with fully qualified module import/name;
- final full serial registry: 1,719 sources and 1,091 audits, exit 0;
- log: `results/formalization/verification/PartialCircuitProtectiveDisjointnessAudit.log`.
