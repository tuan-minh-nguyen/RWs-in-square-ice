# SMX6GXT9I m5 integration — sharp normalized periodic-grid mixing

Parent: `cf61fed23828c79723b99b5d92f9b3b56918c492`.
The eighth and final accepted package adds two canonical analysis modules (a
mathematical source and an example-only client) and one registered dynamic
audit. It improves a real near-cell covariance budget and gives a **conditional
scalar** optimized mixing bound. It does not prove the far-covariance decay,
mean defect or full changing-cell `celnewl2`.

## Mathematical scope

The earlier periodic-grid argument bounded a near pair through a budget summed
across all $N^2$ cells before dividing by $N^2$, destroying the useful inverse
grid factor. The new sharp theorem instead applies the translated base-cell
centered variance to every near pair. With $V_0$ the actual base-cell centered
second moment and $B$ the signed far covariance bound, it proves

$$V_0((2d+1)/N)^2+B.$$

For base variance at most $K$, genuine far signed covariance at most
$K(T/d)^p$, and $\sqrt{NT}\le d\le\sqrt{NT}+1$, the established near/far
optimization then gives

$$26K(T/N)^{\min(1,p/2)}.$$

The same $d,T,N,p$ pass through all premises and the rate. No independence or
scale-uniform covariance decay is asserted.

The coherent normalized theorem uses the actual odd finite field and
cumulative cells, the explicit cell-period grid, the literal
`normalizedCellCoarse`, a unit datum $Q$, $t^2=s^{-1}$, and corrected
`CoherentE3Input`. It reuses the rough normalized base budget
$K=(18+128CL^2)s^2$ and retains the radius/crossing, scale and cutoff inputs
of that earlier theorem. Its centered spatial average obeys the optimized
bound above under the actual far-covariance hypothesis.

The additional lemma converts this centered estimate to the scalar outer
error by subtracting one in each cell. Under the explicit mean-defect bound
$|E F_Q-1|\le\eta$, it proves the literal error bound

$$26K(T/N)^{\min(1,p/2)}+\eta^2.$$

The mean is not reset to zero or chosen for convenience. The normalized unit
quadratic identity preserves the exact `error + 1` term. A physical
datum-basis client verifies that identity, and the actual 4-by-4 periodic
cell client obtains near coefficient $9/16$ rather than the older
N²-losing budget.

## Exact noncompletion

The genuine far power-covariance and mean-defect estimates remain statistical
inputs, not model conclusions. The displayed factor is small only when those
inputs and scale conditions hold; the rough $K$ alone supplies no smallness.
Spatial covariance decay on square ice, full matrix polarization,
changed-cutoff gauge/good-event terms, `hρθ`, `hAfine/hA`,
manuscript-rate `celnewl2`, the scale ladder and full contraction are still
open. O1--O3, `qip`, `MainMomentStatement` and `thm:main` remain unproved.

## Review and verification

The coordinator read the mathematical source, the example client, its empty
dynamic inventory case, and the sharp covariance and optimization lemmas
used underneath. An initial source replay passed all 18 signature/axiom
entries, but lock resolution to a per-run scratch package violated the fixed
shared-lock requirement and was corrected before acceptance. No theorem
statement changed during that correction.

The final `SMX6GXT9I_M5_COORDINATOR_REPLAY.log` checks
`SCRIPT_DIR/../compile.lock` resolves literally to the shared swarm lock,
then reruns the exact BASE/pins/package checks, all scanner oracles,
absolute-source overlay, native warning-fatal main/client/audit/full-BASE
aggregate elaboration, canonical root naming, regular OLEans and bytewise
integrity of 6,039 tracked files and 2,299 cached objects. The cache total
includes nonmodule artifacts and is not a source-module claim.

The complete component inventory is **18 source entries = 17 public/generated
and one private**. Every available full `@` signature and individual axiom
report is retained: only `propext`, `Classical.choice` and `Quot.sound`.
The client contains two elaborated examples and **zero declarations**;
its zero-entry census appears explicitly, not as a filtered omission.
Sources and audit match the accepted package byte-for-byte.

## Canonical targeted integration

`BUILD_SMX6GXT9I_M5_TARGETED.log` freshly elaborates both modules and the
aggregate, giving **2,119 modules**.
`verification/run-SMX6GXT9I-m5-targeted.log` executes this package and the
previous backtracking audit: **2 of 1,323 unique registered audits**, with all
2,119 local sources scanned and permitted axioms only. The independent dynamic
report is `verification/O3ChangingCellSmallMixingAudit.log`.

This is a targeted cache-assisted checkpoint, not a full-registry gate,
unconditional model covariance result or completion of O1--O3. The full
successor gate now follows before any publication.
