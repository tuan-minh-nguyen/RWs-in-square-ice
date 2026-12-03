# SMX6WFMBD m4/m5 integration — bounded celdec and spectral statistics

Parent: `7802f615374005b6d3383be265fa17a18d9457dc`, a locally verified
targeted checkpoint, not a new full gate or published revision.

## Actual mathematical stages

`O3TriadicCeldec` and its seven dependencies prove the normalized fixed-cutoff
contraction on the literal phase-augmented cumulative field. The nested sizes
are `3^(n-m)`, `3^(m-a)`, `3^a`. Fine-cell domination supplies the intermediate
coarse quadratic by exact subadditivity. Stationarity supplies local energy
means and predecessor monotonicity. The native finite-range hypotheses cover
integrability and centred potentials. `b0` is selected from scalar data;
positive denominator, `0<theta<1`, scale bounds and scalar absorption are
proved. The outer maximum is exactly the L2 norm of `cellFaceMaxSq`.

The remaining statistical inputs are deliberately explicit:
`hAfine` (fine-cell coarse domination on the good event) and `herror` (the
normalized coarse-matrix second moment on intermediate cells). The client
reduces the latter to each aligned cell's bound using tile masses summing to
one. No good-event probability, covariance or canonical mean defect is
assumed away. This is not unconditional `celnewl2`, `celnewgd`, `celshort`,
`celwide`, `celall` or `qrate`.

`O2NativeCelwideSpectral` now has a fresh source and axiom review, rather than
its previous abandoned harness status. `O2NativeCelwideVariance` adds an exact
nonperiodic density/covariance trace and additive physical-moment upper
budget, an unregularized initial-window circuit lower bound `q_N/2`, and
spectral/even-moment native clients. The other phase term is retained
nonnegatively, not dropped to obtain a sign. The lower Dirichlet integral is
explicitly retained in the transverse lower bound. These are not the
fixed-ratio two-circuit logarithmic lower estimate needed by
`lem:celwide.variance`, and do not prove that estimate or the wide recursion.

## Verification and compatibility repairs

The m4 member reproducer was independently run twice. All eight source/client
modules and the complete 63-entry signature/axiom audit passed. Its aggregate
then failed because the cache-linked umbrella had already advanced to include
`RaySpinkaWholeInteriorLimit`, while those two accepted upstream artifacts
were absent from the original BASE overlay. The original error is preserved
in `SMX6WFMBD_M4_INITIAL_REPLAY_FAILURE.log` and
`SMX6WFMBD_M4_CACHE_RETRY_FAILURE.log`. A fallback search path alone does not
repair this import. Supplying exactly those two already independently checked
upstream native artifacts inside the overlay made the full-path aggregate
pass. The overlay guard lists the eight candidates plus precisely those two
received artifacts, with no unexplained additions. BASE snapshots and package
hash manifests agree before and after; see
`SMX6WFMBD_M4_COORDINATOR_REPAIR.log`.

The m5 independent run used `SMX6WFMBD_M5_REPRODUCE_COORDINATOR.sh`, which
changes the original member reproducer only by inserting those same two
accepted upstream artifacts before the aggregate. It completed four
source/client elaborations, both-client BASE aggregate and audit, producing
seven native artifacts (in addition to the two explicitly supplied upstream
files). It checks 27 full non-ellipsis signatures and individual `AXIOMS`
records: exactly `[propext, Classical.choice, Quot.sound]`, with no private or
metadata-only omission. Environment/BASE/cache/LEAN_PATH states agree before
and after. The log is `SMX6WFMBD_M5_COORDINATOR_REPLAY.log`, and neither
original member reproducer was edited. These are compatibility reproductions,
not claims that the abandoned earlier script or an untouched current one
completed.

`BUILD_SMX6WFMBD_M4_M5_TARGETED.log` exits 0 in 1:18.24 and builds **2,191
modules**, with 7,581,328 KiB peak RSS, using dependency-aware caches.
`verification/run-SMX6WFMBD-m4-m5-targeted.log` selects **2 of 1,354** audits
and scans all 2,191 sources. The celdec census has 63 full signatures/axiom
checks (56 public/generated and seven private). The spectral census has 27
full signatures/axiom checks. Only the three permitted logical axioms occur.
Optional coordinator candidate scans were repaired and rerun after an
unrelated list-construction error; all final selected Lean checks pass.

The integrated `O3TriadicCeldec` removes only the two trailing spaces in lines
308 and 323 of the accepted source. All other module bytes and all declarations
are unchanged. No O4 work appears. Complete fine-cell statistics, quantitative
full-plane coupling, canonical mean defect, wide variance, `celshort`,
`celwide`, `celall`, qrate, `qip`, `MainMomentStatement` and `thm:main` remain
open. This is a cache-assisted targeted checkpoint, not a complete registry
replay, cold build, hosted CI run, or publication.
