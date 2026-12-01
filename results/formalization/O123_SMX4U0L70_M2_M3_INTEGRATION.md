# O2/O3 accepted integration (smx4u0l70 m2 and m3)

## Bounded results

The coordinator independently replayed and accepted m2's common-representative
joint massive/half-Dirichlet whole-horizon eighth-moment estimate and m3's
actual cumulative-cell product integrability, exact centering and centered
`N⁻⁴` covariance expansion. These installations extend the accepted d9e6852
base, whose m1 repair was independently reviewed separately.

m2 exposes the pre-existing `potentialRep`, `phaseCurrentBudget` and
`phaseDirichletRep` definitions without changing their bodies. `phaseScalarRep`
is now definitionally the real part of the same representative. The new joint
module proves measurability of the path supremum through continuity and a
countable dense time set, combines the scalar/current estimates with the exact
constant `128*(C+1)` in its proof, identifies the massive-plus-half-Dirichlet
real representative almost everywhere, and packages the accepted actual
low-frequency right inverse and norm bounds with that estimate. The budgets
`B(w)` and `S(w)` remain explicit: this is not the final manuscript-logarithm
`qlow8`, `qtnorm`, `qcur` or physical-response conclusion.

m3 proves pairwise raw and centered finite-range product integrability on the
accepted common measure, raw-product-minus-own-mean-product covariance and the
exact centered finite-grid square expansion, retaining signed cross terms and
the exact normalization. Its client uses `actualOddFiniteField` and literal
`CelisoDuality.cellCoarse`. It supplies no near/far covariance decay,
checkerboard mean/discrepancy estimate, celav, changing-cell or O3 completion.

## Installation

Installed/updated:

- `SquareIce/Analysis/O2ActualPhaseCurrent.lean`;
- `SquareIce/Analysis/O2ActualScalarOccupation.lean`;
- `SquareIce/Analysis/O2ActualJointOccupation.lean` and literal client;
- `SquareIce/Analysis/O3ActualCellCentering.lean` and literal client;
- independent audits `O2ActualJointOccupationAudit.lean` and
  `O3ActualCellCenteringAudit.lean`, each registered once;
- umbrella imports for the two new modules and their literal clients.

Original member reports/source notes and coordinator replay logs are preserved
in this record's companion directory. The accepted source hashes are in
`O123_SMX4U0L70_M2_M3_ACCEPTED.sha256`.

## Verification status

m2's independent coordinator two-pass reproduction passed all 16 direct builds
(3 sources and 5 client/audits per pass), 69 new plus 229 current and 30 scalar
axiom reports, with only `propext`, `Classical.choice` and `Quot.sound`; one
compiler-index-only scalar entry remains excluded from declaration counts.

m3's independent coordinator root/member reproduction passed source, client
and full audit warning-fatally with 17+1 individually audited declarations and
only those permitted axioms. Its audit OLEans matched byte-for-byte.

The combined canonical installation then passed both full gates:

- `BUILD_O123_SMX4U0L70_M2_M3_HLFET.log`: HLFET build with two workers exited 0
  and covered 1,872 local modules, including the new clients and umbrella;
- `verification/run-SMX4U0L70-M2-M3-summary.log`: the compact summary of the
  full registry run records 1,188 passing audits and all 1,872 local Lean
  source files scanned. The four complete touched-module audit logs are also
  preserved. Only `propext`,
  `Classical.choice` and `Quot.sound` occurred. The registry independently
  elaborated 164 audits, batched the safe remainder, replayed all reference
  mismatches, and byte-compared 864 reference-covered recovered logs.

This is a completed local integration gate, not a completed O1/O2/O3 proof,
`qip`, `MainMomentStatement` or `thm:main`. The unrelated suspended root and
O4--O6 were untouched. Coordinator fetch before installation: GitHub main
`40e4e3e0a4864861c85c0e4225175f1f7300ded0`, `up_to_date`.
