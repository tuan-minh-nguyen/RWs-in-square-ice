# SMX6GXT9I m6 integration — original backward endpoint channels

Parent: `c1523da4adcce2ce00bc80ac8b6a28c43620735d`.
The second accepted package adds two canonical probability modules and one
registered dynamic audit. It is a pathwise and measurable reduction to two
finite endpoint channels on each nonzero-count clock path. **It is not a
coefficient-eight estimate, a stopped-bracket bound, or QIP.**

## Mathematical scope

The original residual in a holding cell is a real affine function of its age,
`a - age*b`, with age between zero and the full cell duration. Convexity of
the square controls it by the two endpoint squares. The terminal clipped cell
is included as well as every completed arrival cell.

`qfbOriginalArrivalLeftMaxSqENN` retains the finite maximum of squared
residuals at full cell durations; `qfbOriginalArrivalRightMaxSqENN` separately
retains their age-zero values, including every completed jump and occupation.
`qfbOriginalBackwardResidualIntervalMaxSqENN_le_arrivalEndpoints` proves the
pointwise bound `H ≤ L_k + R_k` from good clock paths and the fixed positive
count, without a uniform-age triangle step.

Both channel functions have proved joint measurability. Their restricted
lintegrals are bounded independently on each `k+1` count stratum, and all
successor strata are summed before either statistic is estimated. The native
client specializes this to the actual `tiledArrowWeightedOriginCurrent`; it
introduces no alternate measure, conditional model, extra current bound or
bracket premise.

The age-zero right channel is not discarded, and no finite moment or stopped
bracket estimate is inferred for either channel. The zero-count stratum,
coefficient eight, quenched positive-count `hpositive`, original `hback`, and
the exact drift refinements are not established by this decomposition. Nor
does it prove FCLT/J1, O1--O3, `qip`, `MainMomentStatement` or `thm:main`.

## Review and verification

The coordinator read both mathematical modules, the source definitions used
for the horizon and residual, the dynamic audit and reproducer, and reran
`reproduce.sh` independently. It passed the exact BASE/pin/package checks,
literal shared swarm lock, fail-closed negative scanner/read/UTF-8 oracles,
absolute-source overlay, fresh warning-fatal elaboration, native aggregate
compatibility and before/after integrity of 6,039 tracked inputs and 2,106
cached OLean paths. The retained replay is
`SMX6GXT9I_M6_COORDINATOR_REPLAY.log`.

The complete compiler-attributed inventory is **13 entries**: 12 in the main
module (10 public/generated, including generated equations, and 2 private)
and 1 native-client theorem. All 13 have full available `@` signatures and
individual axiom reports; there are no metadata-only or unavailable-axiom
entries. Only `propext`, `Classical.choice` and `Quot.sound` occur. The two
modules and the audit match the accepted package byte-for-byte. The cached
file count is an integrity receipt, not a root-module count.

## Canonical targeted integration

`BUILD_SMX6GXT9I_M6_TARGETED.log` freshly elaborates both new mathematical
modules and the aggregate, giving **2,107 modules**.
`verification/run-SMX6GXT9I-m6-targeted.log` runs this package's audit and
the previously integrated changing-occupation audit: **2 selected of 1,317
unique registered audits**, scanning all 2,107 sources, with permitted axioms
only. Individual reports are in
`verification/OriginalBackwardEndpointChannelAudit.log` and
`verification/ChangingPhysicalOccupationAudit.log`.

This is a targeted cache-assisted checkpoint, not a full-registry gate or a
claim of sharper stopped-bracket statistics. The successor full gate remains
required before publication.
