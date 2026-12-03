# SMX7SCNX7 m1 — empty-fibre return applicability and stopped source counts

Base: `eef54ff1e45fe482c1c5d8e61289fafb31e6edb7` on `main`.
Lean 4.33.1 and the frozen Mathlib revision are unchanged. O4 is untouched.

## Proved scope

`Probability/RaySpinkaUnconditionedReturnEmptyFibres` proves that an empty
corrected-return fibre has zero return-history mass under the complete interior
uniform law. It therefore removes the previous universal surviving-fibre
nonemptiness condition. Nonempty fibres still use the accepted exact uniform
reweighting/reflection theorem; the required `StoppedHistoryGeometry` is asked
only conditionally on nonemptiness of the same fibre. The global disjoint union
and exact-zero conversion retain the established `1/(4*sqrt(b+2))` bound.

`CompleteSourceLoopCountEvent` expresses the complete stopped source event as
`N = insideCount ≥ 2` and `N' = outsideCount ≤ b`. On a stopped nested trace it
is exactly the accepted `CompleteBoundedGoodCor43History`: the outside count is
the first-inside index, and `N≥2` excludes absence of an inside loop. The client
instantiates `DomainData` at `returnDepth` and transports the corresponding
source event and exact-zero conclusion to the alternating-boundary
`uniformHeight01Law`. The complete uniform interior law is never replaced by a
normalized surviving law.

## Remaining inputs and nonclaims

The statement still explicitly requires a global probability at least `1/2`
for that actual complete stopped event and reflection geometry on each nonempty
corrected return fibre, plus existing finite/nonempty carriers. It does not
prove the global loop-count estimate, equation (4.8), observation-box enclosure,
`ReturnDyadicGate`, `tau<zeta`, the conditional two-step/tail estimate or the
finite protected power. No full coupling, local mixing, QIP or `thm:main`
follows from this fragment.

## Reproduction and integration

The coordinator examined the source, clients and module-index audit and reran
`reproduce.sh`. `SMX7SCNX7_M1_COORDINATOR_REPLAY.log` records exit zero in
8.74 s, 14 audited declarations, 150 byte-identical dependency sources, zero
metadata-only declarations and only `propext`, `Classical.choice`, `Quot.sound`.

The two explicit production imports are in the umbrella and the audit appears
exactly once in `scripts/verify_square_ice_additions.py`.
`BUILD_SMX7SCNX7_M1_TARGETED.log` passes the dependency-aware build for **2,248
local modules**, including the umbrella. The targeted registered check in
`verification/run-SMX7SCNX7-m1-targeted.log` freshly elaborates the new audit,
scans all 2,248 sources and selects **1 of 1,381 registered audits** with only
the permitted axioms. This is a targeted increment after the full
2,246-module/1,380-audit `SMX7M124R` gate, not a new complete registry, clean
build or hosted CI run.
