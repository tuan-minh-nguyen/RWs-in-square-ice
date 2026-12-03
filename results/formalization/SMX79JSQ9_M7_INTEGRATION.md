# SMX79JSQ9 m7 integration — deterministic changed-cutoff comparison

Parent: public `main` `039170c3826ab0bd92f53119e2920b1aed868cdc`.
The active members' pinned base and O4 are unchanged.

## Exact bounded mathematics

`Analysis/CellChangedCutoffComparison` proves the deterministic `celnewup`
comparison and finite-cell dual/operator-norm sandwich on genuine aligned
finite-cell fields.

* `ChangedCellTileData` stores actual old/new streams and a shear centre on each
  contiguous tile. Finite suprema give the oscillation and cutoff constants.
* The normalized one-cell estimate keeps the microscopic oscillation and mixed
  shear terms. The universal constant 24 conservatively absorbs both the gauge
  and residual contributions. The residual is the exact area sum of
  `(δ/ν+δ²/ν²)(1+H²/s²)‖B_Q‖`.
* Positive-matrix norm≤trace gives the weighted estimate
  `∑tileMass‖B_Q‖≤tr(S_V)`. Actual tiled subadditivity then proves
  `S_V + (24(H/s+H²/s²)tr(S_V)+e_V)I − A(new)` positive semidefinite.
* Raw and normalized dual scale-factor identities and completion of the square
  give inverse lower Rayleigh bounds. The final defect
  `‖S_V−I‖+24(H/s+H²/s²)tr(S_V)+e_V` controls the actual normalized operator
  norm on both sides.

`Analysis/CellChangedCutoffComparisonClient` applies this to two
`actualCumulativeFineCell` cutoffs, using each contiguous tile's actual
base-face increment as its centre. The triadic corollary supplies a pointwise
squared operator-norm error at outer size `3^a`. No second-moment, good-event,
covariance, `herror` or `hAfine` conclusion is inserted.

This completes the deterministic changed-cutoff input. Integration of the
defect moments, `celnewl2`, `celnewgd`, `celdec`, `celshort`, wide recursion,
QIP and the main theorem remain open.

## Independent reproduction and integrated checks

`SMX79JSQ9_M7_COORDINATOR_REPLAY.log` exits 0 in 18.45 s. Fresh source, client
and audit elaboration is warning-fatal, and source scans are clean. The dynamic
inventory has **215 public/generated entries**, zero private omissions and
**36 separately recorded metadata-only artifacts**. Every available
declaration uses only `propext`, `Classical.choice` and `Quot.sound`.

`BUILD_SMX79JSQ9_M7_TARGETED.log` freshly elaborates both new modules and the
umbrella: **2,217 modules**, three fresh elaborations, exit 0 in 12.70 s and
7,527,196 KiB peak RSS with dependency-aware caches.

`verification/run-SMX79JSQ9-m7-targeted.log` passes **1 of 1,366 unique
registered audits**, scans all **2,217 sources**, and confirms only the three
permitted axioms. This is a targeted cache-assisted check, not a cold build,
new full registry or hosted CI.

This closes the targeted phase. A fresh complete build/registry is scheduled
on this checkpoint after all previous accepted packages and the bounded m6
geometry salvage are included.
