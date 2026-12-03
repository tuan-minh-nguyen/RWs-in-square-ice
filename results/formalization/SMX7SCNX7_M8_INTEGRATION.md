# SMX7SCNX7 m8 — bounded scalar trial realization and moments

Base: `7430355c2766aadcb424203dbe0f0bd0b637051a` on `main`.
Toolchain and pinned dependencies are unchanged. O4 is untouched.

## Proved scope

`Analysis/O3CelwideScalarTrial` realizes augmented `Lp` observables through the
literal checkerboard `augTranslate`, with corresponding `memLp`/norm and
`translateLp` identities. Its spatial differences are exactly realizations of
the accepted `differenceLp` resolvents. The standalone primal/curl potential,
gradient and second-difference estimates are transported to that spatial
realization, with exact zero-extension and cutoff product rules.

The weighted finite-cell summation-by-parts proof uses both coordinate
predecessors and zero extension at bottom/left, and explicitly removes far
half-weight top/right terms. With a two-edge-zero cutoff, its far-layer and
boundary-zero facts imply actual backward-curl orthogonality to every
potential gradient. The centered scaled trial gradient therefore lies in
`potZero`, and the trial backward curl lies in `solZero`.

`Analysis/O3CelwideScalarCutoffMoments` gives the explicit lattice plateau's
first-difference bound `1/a`, including outside-cell extension. The cutoff
gradient/curl estimates retain both `C_grad` and `C_potential/a`. It asserts no
uniform second-difference estimate for this kinked ramp.

The native client uses the real fields induced by the actual fourth-power
`regularizedCutoffLp`, proves their admissibility on every original
phase-augmented environment, and inserts the uniform `C*sqrt(I.card)` moment
bound into its spatial and cutoff gradient fourth-power estimates. No desired
energy inequality or local independence is introduced.

## Deliberate nonclaims

This is not `celref`, `lem:celwide.scalar` or `celwide`. The real resolvent
identification needed to replace `.re` by the manuscript's real-valued input,
a smooth second-difference bound, stationary/cutoff replacement and slow
moments, the mass residual and change-of-stream/conditional orthogonality
arguments, and the final `h²/sbar⁴+log(sbar)/sbar²` comparison remain open.
The existing `D,S,E,hcross,hfinite,μ,a` and native weight conditions remain.

## Verification

The earlier absolute-source-path layout generated workspace-qualified private
names and was rejected for that specific audit mismatch. The repaired
reproducer compiles canonically from the member root with relative module
paths and keeps all private/generated entries. Its independent rerun,
`SMX7SCNX7_M8_COORDINATOR_REPLAY.log`, exits 0 in 21.20 s, performing four
warning-fatal invocations and auditing 162 entries: 145 public/generated and
17 private, with 141 signatures and 21 explicitly reported no-signature
compiler artifacts. Every available signature and axiom report uses only
`propext`, `Classical.choice` and `Quot.sound`.

The root build passes **2,269 local modules**;
`verification/run-SMX7SCNX7-m8-targeted.log` freshly elaborates **1 of 1,390
registered audits** and scans all 2,269 sources with only permitted axioms.
These are targeted cache-assisted increments, not a full registry, cold build
or hosted CI.
