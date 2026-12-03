# SMX83RGLC m3 — native protected-process inputs

Base: `30e7450fe81136573151f7ed1c56c117bb3f8842` on `main`.
Lean 4.33.1 and the pinned dependencies are unchanged. O4 is untouched.

## Proved protected-process inputs

`Probability/RaySpinkaProtectedProcessInputs` proves
`protectedScaleExitEvent_subset_sum_stoppedDyadicLoss_nat` and its
real-threshold companion. The variable is exactly
`Equation47M5.stoppedDyadicLoss`, including the final `enclosedDyadicExponent+1`
payment on a transition to `none`.

At the first failed protected gate, the proof uses the accepted
`StoppedStepSpec`: if the current domain is `none`, the failure telescope is
bounded by its initial exponent plus one; if it exists, the failure and box
enclosure give `2^(s k)<C₀*r`, hence `s k<q₀`. The subtractive telescope and
nonnegative remaining losses finish both cases. The initial exponent bound
`q₀+L` is proved by `le_enclosedDyadicExponent` from the actual initial box,
not inserted as an extra assumption.

The native conditional-annulus MGF theorem uses the accepted stopped engine
with exact real `theta<c/4`, adaptedness and the two actual-history annulus
estimates. Finite-prefix forms of protected non-success prove measurability
from the actual success/gate events, without a separate `Nat.find` premise.
The raw two-attempt success bound supplies its complementary failure bound
via disjointness from time-`n` non-success; it does not impose a stronger
`tau<zeta` condition and keeps scale exits in the separate estimate.

`measureReal_protectedArrowSupportDisagreement_le_power_of_processInputs`
supplies these inputs to the integrated whole-arrow finite-power theorem
once. The exponent optimization, whole-arrow event and no-cardinality-loss
conclusion are unchanged, not re-proved or weakened.

## Retained inputs and boundary

Actual annulus probabilities and their constants, adaptedness and explicit
stopped-process identification, raw two-attempt success probability, initial
geometry, common-zero/proper-colour output and the larger adaptive/global loop
mass remain explicit. This package does not complete the full coupling,
local mixing, QIP or `thm:main`.

## Checks

The coordinator reran `reproduce.sh` independently:
`SMX83RGLC_M3_COORDINATOR_REPLAY.log` exits 0 in 10.56 s. The pinned source
and source/client/audit elaborations are warning-fatal, the private overlay
uses canonical member-root relative paths, and 23 namespace declarations
receive full signatures and `collectAxioms`. Only the three permitted axioms
occur; the frozen integration worktree is unchanged.

The explicit production imports are joined to the umbrella, and the audit is
registered exactly once. `BUILD_SMX83RGLC_M3_TARGETED.log` passes **2,271
local modules**. `verification/run-SMX83RGLC-m3-targeted.log` freshly
elaborates **1 of 1,391 registered audits** and scans all 2,271 sources,
again permitting only the three standard axioms.

This is a targeted increment after the full 2,266-module/1,389-audit checkpoint,
not a new complete registry, cold build or hosted CI.
