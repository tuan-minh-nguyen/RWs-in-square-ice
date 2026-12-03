# SMX7SCNX7 m4 — contiguous old-average matrix/covariance fragment

Base: `87b5244307a676f0bff6111a016cd084f6c8bf13` on `main`.
Toolchain and dependencies are unchanged. O4 is untouched.

## Proved scope

`Analysis/O3ContiguousCellMatrixMoment` uses literal contiguous odd cells and
each cell's own checkerboard mean, not a spurious common periodic mean. Exact
quadratic/mean identities, uniform local second moments, near-pair Cauchy–
Schwarz and separated-cell covariance feed the existing 16-entry matrix
polarization. The canonical checkerboard mean evaluation contributes the exact
`meanCellDefect/2 + K*s/N²` term; the two phase means are never equated.

`Analysis/O3ContiguousCellNativeCovariance` instantiates the accepted native
fourth moments on every such cell and transports them back through the exact
phase change. One whole supporting-colour disagreement event supplies the
covariance at `q=4`, with exponent `α*(1-2/4)` and the full `s²` normalization.
There is no per-arrow, per-coordinate or observation-cardinality probability
union.

`Analysis/O3ContiguousCellChangedMatrix` proves `tileMass=N⁻²`, literal old tile
and old-average/contiguous-operator identities, and finite-range integrability
of the operator square moment. The matrix/operator bound contributes factor
`16²`, while the earlier polarization contributes `256`; the resulting constant
in `coherent_native_cumulativeChangedCell_oldAverage_sub_one_sq` is exactly
`65536`. The actual triadic client identifies the same average on every aligned
triadic partition.

## Remaining boundary

This is the fixed-phase contiguous old-average (`S_V`) part, not complete
`celnewl2` or full `herror`. Its final theorem still requires the actual
native colouring marginal/exterior coupling and exact exterior-support/whole-
support rate `hsep`/`hrate`, in addition to existing D/E/radius/crossing/
coherent and measure-preserving interfaces and the displayed scale conditions.
The quantitative rate is not asserted by this package.

Phase integration, H/s and H²/s² gauge terms, residual oscillation/old-matrix
moments and the final absorption to `C[d+(log s)²/s]` remain. No `hAfine`,
good-event, complete `celdec`/`celshort`, covariance, QIP or main-theorem
closure is claimed.

## Reproduction and integration

The first reproduction exposed an incorrect canonical-private-name assumption
for the private integrability helper; it was rejected for that concrete gate
failure. The member then changed only the candidate layout to canonical
member-root paths and reran everything. The coordinator's independent repaired
run in `SMX7SCNX7_M4_COORDINATOR_REPLAY.log` exits 0 in 22.47 s. It checks all
41 declarations (40 public/generated and one private), full signatures,
`#print axioms` and `collectAxioms`, with no metadata-only entries and only
`propext`, `Classical.choice`, `Quot.sound`. The private helper is retained and
audited, not hidden.

The integrated dependency-aware build passes **2,266 local modules**. The
separate native triadic client is freshly compiled with the root library on
`LEAN_PATH`; the initial omitted-search-path attempt is retained in
`BUILD_SMX7SCNX7_M4_TESTS_SEARCHPATH_FAILED.log`. The corrected test build is
`BUILD_SMX7SCNX7_M4_TESTS_TARGETED.log`.

`verification/run-SMX7SCNX7-m4-targeted.log` freshly elaborates **2 of 1,389
registered audits**, including the triadic client, and scans all 2,266 sources.
No production imports required umbrella rewriting; all registry names are
unique. This is targeted cache-assisted verification, not a complete registry,
cold build or hosted CI.
