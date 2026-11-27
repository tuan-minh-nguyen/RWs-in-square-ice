# `smwzflib6`: literal B1A1 augmented weak-(1,1) rows

## Scope

`NewB1A1WeakOneTransference` proves the two missing B1A1 phase-gradient
weak-(1,1) rows of the first massive stream corrector, on every stationary
checkerboard-phase augmented model and for every positive mass. This is a
focused operator result, not a full vector weak-type theorem, strong-L1
estimate, physical massive response, or proof of QIP / `thm:main`.

## What is proved

For `D : StationaryModel` and `μ > 0`, the east row has face coefficient
`-faceScale` and raw displacement `rawStepZero = ![1,0]`; the diagonal row has
`+faceScale` and `rawStepZeroOne = ![1,1]`. Both use the genuine
`streamGradientKernelOne μ` lattice coefficients and their established
summability. The underlying raw kernel is `massiveB1A1Kernel μ`.

The raw B1A1 endpoint and generic untruncated sector transference yield both
pointwise `wnorm` estimates for arbitrary `MemLp f 1 (law D)` and all-input
`HasWeakType ... 1 1 (law D) (law D)` statements. Write

```text
Craw = 2 * (ENNReal.ofReal b2A2TightHighL1Bound + b2A2LowWeakConstant).
```

The east constant is `2*(‖-(faceScale : ℂ)‖ₑ * Craw)`, and the diagonal
constant is `2*(‖(faceScale : ℂ)‖ₑ * Craw)`. It is finite and independent of
μ, with no misplaced mass inverse. The auxiliary source does not supply the
other B1A2/B2A1 rows, a PiLp weak-vector estimate, or a new discrete-Mikhlin
proof.

The lifted two-torus client applies both lines at unit mass to the actual
checkerboard phase sign. It proves `MemLp phaseSign 1` and
`eLpNorm phaseSign 1 = 1`, hence nonzero seminorm, and exhibits two actual
valid environments/phases where the sign differs, hence nonconstancy before
forming the almost-everywhere quotient. These clients validate the analytic
action and constants; they are not finite-cell or physical response statistics.

## Verification and proof boundary

The fresh coordinator replay compiled library, client and a full-root-import
audit using Lean 4.33.1 with pinned Mathlib. All ten new declarations have
canonical signatures and `#print axioms` output: only `propext`,
`Classical.choice` and `Quot.sound`. Comment/string-stripped scans passed.
Replay produced no errors or warnings, and the root frozen-input fingerprint
was identical before and after.

The completed dependency-aware gate checked **1412 sources and 902
registered audits**, with **23,097 permitted axiom groups**
and **348 axiom-free declarations**. Both new
library/client modules and the root aggregate were compiled, with
1409 cached modules reused. Build plus audit took
1189 seconds and produced 0 build
warnings. The frozen proof-input fingerprint was unchanged:
`76ecfeab03e26921eaefa43d9387e984373297dde5196fd56eb9bb231c5584b4`. Evidence is in
`BUILD_1412_dependency_aware.log`, `verification/run-1412.log`,
`verification/final-1412-gate.json`, `verification/source-1412-scan.txt`
and `SMWZFLIB6_INTEGRATION.sha256`. The registry is incremental and
cache-assisted, not a from-empty rebuild.

Remaining gaps include the other missing singular/vector channels and their
physical norms, actual changing-cell statistical estimates, full massive
primal/residual-current comparison, non-reversible physical response,
the intended plane/Gibbs/winding inputs, actual FCLT and tightness,
quenched/annealed J1 covariance, and the exact main moment theorem. This
submission does not address those main assertions merely by solving one
specific row-level endpoint.
