# SMX6WFMBD m3 — independently reviewed cell-statistics salvage

Parent: `9c0ab9e1e20fc36872622327f5f20bed15140895`.

The cell-statistics worker ended without submitting a solution. The
coordinator read the three remaining mathematical modules, built a dynamic
axiom census for all of their compiler-attributed entries, independently
reproduced them, and then integrated them. These are **not** an additional
accepted member solution and not a resolution of the complete cell-mixing
direction.

## Bounded results

* `InfiniteVolume/NativeNormalizedCoarseFourth` squares the rough pointwise
  cell bound and applies Jensen to fourth/eighth face powers. Its native
  normalized unit-datum fourth moment is
  `(648 + 32768*C*L^4)*s^4`, using the actual finite-component moments and
  normalized datum/scale cancellation. A conversion to the real `L4` norm is
  provided for the covariance consumer.
* `Analysis/O3ContiguousCellCanonicalMean` transports scalar statistics across
  contiguous cell grids while retaining the lattice-parity increment of the
  checkerboard phase. Odd steps exchange phases; it does not assume equal
  phase means or an offset-only symmetry. The exact contiguous-grid average is
  the fair two-phase mean plus the signed `(m0-m1)/(2*N^2)` imbalance. The
  normalized error is bounded by the canonical two-scalar mean-cell defect
  plus that exact imbalance term. No `hmean` premise is introduced.
* `Probability/RaySpinkaWholeRegionCovariance` proves a general whole-event
  `q > 2` Hölder covariance estimate with failure exponent `1-2/q`, with no
  coordinate cardinality sum. Power form retains
  `(r₀/t₀)^(α*(1-2/q))`. Its actual normalized cumulative-field client uses
  the intended stationary arrow marginal, exact common native marginals and
  exterior/whole-second independence. Every arrow support outside colour
  remains explicit, and the failure event covers all colours supporting the
  cell observation box.

The finite quantitative disagreement rate, exact full-plane construction,
canonical mean-defect evaluation at the manuscript scale, final celnewl2/good
cell probability and induction remain open. These are usable native stages,
not full local mixing, `celnewl2`, `celshort`, `celwide`, `celall`, `qrate`,
`qip`, `MainMomentStatement` or `thm:main`.

## Native and integrated verification

`SMX6WFMBD_M3_SALVAGE_REPLAY.log` records the final successful independent
reproduction against `9c0ab9e`: all three source modules, dynamic audit, and
assigned BASE aggregate, with absolute links, real copied state and unchanged
BASE/cache state. The audit covers **78 compiler-attributed entries**, with
71 full signatures and seven explicitly reported metadata-only artifacts.
Only `propext`, `Classical.choice` and `Quot.sound` occur. The final guard
accepts exactly the three new native artifacts. Informational Lean `ring`
normalization diagnostics are retained rather than mistaken for warning or
error diagnostics; the affected module exits 0 without warnings-as-errors
failures.

The initial coordinator-only harness needed package-specific scanner and
aggregate bookkeeping fixes; the successful final script is retained as
`SMX6WFMBD_M3_REPRODUCE_SALVAGE.sh`. It is not presented as a submitted member
reproducer, and no member source was weakened.

Two integrated source files are byte-identical to the unsubmitted worker
files. `O3ContiguousCellCanonicalMean` only removes the extra blank line at
EOF; every declaration is unchanged. The refreshed targeted check exits 0 in
8.70 seconds, building **2,194 modules** with dependency-aware caches and
7,587,500 KiB peak RSS. `verification/run-SMX6WFMBD-m3-targeted.log` passes **1 of 1,355**
registered audits and scans all 2,194 sources. No full gate, hosted CI or
publication is claimed here.
