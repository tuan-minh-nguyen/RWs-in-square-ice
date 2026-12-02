# SMX60WLFY m2/m8 follow-up integration

Parent: `8eacff16557bd1442234afd2e8fe9a79109833e2`.
Two further accepted packages contribute five Lean modules and two dynamic
audits. This is a targeted cache-assisted checkpoint, not a full registry gate
or an O1/O2/O3 completion claim.

## m2: full physical mass-zero `eq:mul3`

`O2MassZeroFaceEqMul3` constructs the full four-face response from the existing
orthogonal projection onto the closure of the forward-gradient range. Its two
forward components are reassembled with the exact native faceScale signs and
translations; this is definitionally `phaseFaceMap` at positive mass. Strong
nonperiodic L2 convergence, the `sqrt 5` bound, augmented-translation covariance
and translated-input-difference identities pass to the canonical projection.

`O2MassZeroFaceEqMul3Lp` uses Fatou on each scalar row, then assembles the same
representatives into the pointwise Euclidean face vector and proves its norm is
exactly `faceLength`. For every finite `1 < p` and one function with `hf2` and
`hfp`, `massZeroFaceEqMul3One/TwoPhysical` gives the physical Lp norm of every
literal four-face translated difference at most `4*C_p` times the manuscript's
summed nearest-neighbour input seminorm. No sequence, alternate law,
finite-covariance restriction or summable mass-zero-kernel premise is exposed.
Nonconstant lifted two-torus L4 clients consume both stream sources.

This does not identify a summable raw mass-zero kernel, prove mass-zero scalar
`eq:mul2`, operator-norm/CCW transfer or the remaining cell/response statistics.

## m8: reverse-filtration completed-arrival maximum

`OriginalBackwardReverseFiltrationMaximal` identifies common-prefix reversed
innovations and durations with the actual adjoint raw process. The main
lintegral bound first transports the literal original positive-count maximum
by the exact common-prefix law reversal, evaluates it on the full unchanged
adjoint fibre, and only then applies completed-jump Doob, yielding four times
the exact fixed-N backward cumulative bracket integral. The conditioned count
stratum is not asserted to be a martingale law.

The clock lemmas and age-zero reversed-cell identity preserve the
terminal-anchored original-arrival left limit. The direct consumer bounds the
original holding-cell-endpoint maximum by twice the terminal squared residual
plus twice the reversed completed maximum. A native
`tiledArrowWeightedOriginCurrent` client and nonconstant one-arrival evaluation
are included.

This is annealed control at completed arrivals, not quenched sharp hpositive,
original-law real-interval hback, the stopped firstArrivalAfter T bracket,
unfinished-age/interpolation control, positive/zero k recombination,
celwide/celall/celmass2 or O3 completion.

## Verification

`SMX60WLFY_M2_COORDINATOR_REPLAY.log` and
`SMX60WLFY_M8_COORDINATOR_REPLAY.log` independently rerun pin/hash/forbidden
checks, fresh warning-fatal elaboration and assigned-base root compatibility.
m2's `SMX60WLFY_M2_COORDINATOR_SCAN_ERROR_TEST.log` independently confirms an
injected rg status 2 aborts before elaboration. m8 resolves the correct shared
lock with the override unset.

m2's dynamic census has **104 entries**, 60 available signatures, 47
canonical-private entries and 44 explicitly retained metadata-only entries.
m8 has **24 entries/signatures**, including six generated equation entries.
Only `propext`, `Classical.choice` and `Quot.sound` occur in every report.

`BUILD_SMX60WLFY_M2_M8_TARGETED.log` freshly elaborates all five modules and
umbrella. The checkpoint has **2,041 modules** and **1,286 unique registered
audits**, with both new audits passing independently. Full root verification
remains after the current campaign.
