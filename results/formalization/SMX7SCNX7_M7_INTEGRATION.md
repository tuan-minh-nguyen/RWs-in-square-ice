# SMX7SCNX7 m7 — native source and macro-boundary statistics

Base: `5ef4e415e1448961d77cfdb83a9aa7d2c4651680` on `main`.
The Lean/Mathlib pins are unchanged. O4 is untouched.

## Exact boundary support and moments

`Analysis/O3WideCorrectorBoundarySupport` proves the local-minus-global stream
discrepancy zero on every transverse interior edge. The transverse boundary
weight, including the two endpoint half-weights in each orientation, is exactly
`2r` for a side-`r` cell. The full weighed defect therefore equals the new
`boundaryWeightedEnergy` with no discarded edges.

Under coordinate caps `|g z|≤H` and `|F e|≤A`, the established endpoint/interior
formulas bound each local/global stream coordinate by `4HA`. The discrepancy is
thus at most `8HA`, and summation of the actual tile masses proves
`tileStreamBoundaryDefect ≤ 128*r⁻¹*H²*A²`. No smallness is inserted.

`Analysis/O3WideCorrectorBoundaryStatistics` proves full defect and global
energy integrability from one finite-range map. The exact expectation identity
therefore requires no separately assumed global/defect integrability. Joint
Cauchy–Schwarz supplies expectation `128*r⁻¹*sqrt(E H^4)*sqrt(E X^4)` without
assuming independence.

## Native client and source statistic

The actual full signed `(M,K]` fixed-phase interval client proves exact expected
macro/tile energy transport and the logarithmic comparison. Its remaining
`128*sqrt(S₄)*sqrt(A₄)≤L*s⁴` condition is explicit, rather than a generic
pathwise boundary-smallness premise.

`Analysis/O3WideCorrectorSourceMoments` identifies every cell-face interval
value with the original arbitrary-radius `(2^M,2^K]` field at the translated
face/environment. The finite set is exactly the cell's translated face image;
stationarity is used only under that phase translate. The original interval
maximum theorem therefore supplies a uniform source second-moment bound for
`cellFaceMaxSq²`, i.e. the source `S₄` input needed by the native boundary
client.

## Explicitly remaining

This is a bounded source/boundary fragment, not `lem:celwide.correctors`.
It does not construct the scalar macro trial fields or bound their
`cellEdgeMaxSq` second moment/`hscale`. Old-cell mixing/decay/pair averaging,
neighboring-cell differences, regularized `δ_Q`, slow macro moments and the
final `C*sbar⁻³⁰`/weighted energy comparison remain. The finite-set cap can
carry logarithmic losses larger than the paper's incident-boundary-edge/slow
macro allocation and is not promoted to the final sharp rate. No `celwide`,
`celall`, `qrate`, QIP or `thm:main` follows alone.

## Checks

The coordinator read all four production modules and reran their reproducer.
`SMX7SCNX7_M7_COORDINATOR_REPLAY.log` records exit 0 in 19.97 s and five fresh
warning-fatal invocations. The audit covers **88** entries: **83
public/generated and 5 private**, with only `propext`, `Classical.choice` and
`Quot.sound`. Eight compiler artifacts without constant signatures are
explicitly listed; all available signatures and axiom sets are checked.

`BUILD_SMX7SCNX7_M7_TARGETED.log` passes **2,256 local modules** with the four
new explicit production imports and umbrella. The new audit is registered once;
`verification/run-SMX7SCNX7-m7-targeted.log` selects **1 of 1,385 registered
audits**, freshly elaborates it and scans all 2,256 sources successfully.

These are targeted, cache-assisted increments after m6's 2,252/1,384 state and
the full 2,246/1,380 gate, not a new full registry, cold build or hosted CI.
