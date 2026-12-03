# SMX7SCNX7 m3/m5 — protected finite power and quantitative good event

Base: `ad6a4926fc89e71a952e1b9716a77c377773e387` on `main`.
Lean 4.33.1 and pinned dependencies are unchanged. O4 is untouched.

## m3: whole-arrow protected finite-power client

The five `Probability/RaySpinkaProtected*` modules prove the following exact
mathematics.

* `DyadicScaleGate` treats `none` as scale exit and is equivalent to the actual
  `ReturnDyadicGate` at an existing return-index domain. The observation
  square and native colouring square are identified, and the biUnion of all
  supports of observed arrows is included in the radius-`r+1` colour cube.
* `firstWithin` has honest failure value `m+1`. The fixed-horizon
  `tau≤m ∧ tau<zeta` event is exactly a first success preceded by no scale
  exit. The common circuit at that same index encloses the complete
  observation box; the common-zero splice gives whole-box height/mod-three
  agreement and rules out the single whole-arrow-support disagreement event.
* A conditional bound at `F_{2j}` on the actual non-success history yields the
  nested geometric failure tail `(1-b)^(m/2)`. This uses conditional
  integration, not independent predecessors or independence of histories.
* With horizon `floor(epsilon*ell)`, the scale-exit and non-success tails are
  balanced explicitly. `epsilon*log M≤theta/2`, floor/parity losses and
  `-log(rho)/log2≤ell+K` give `C*(rObs/t)^alpha` with a proved positive alpha.
  No observation-cardinality factor enters. The earlier equation-(4.7)
  conditional-MGF stopped-loss theorem is reused unchanged for the separate
  scale-exit client.

The genuine remaining inputs are explicit: current conditional process
failure bounds/measurability, the scale-exit probability and its deterministic
loss-threshold inclusion, common-zero/proper-colour output realization,
initialization/scale relations and the global controlled-loop/reflection
statistics. The separate large-domain resample/exhaustion step still must be
fed this power. This is not an unconditional finite coupling, local mixing,
`celcoupl`, `celmix`, QIP or `thm:main`.

## m5: simultaneous good comparison and C*s^-12 tail assembly

`Analysis/O3CelnewGoodEvent` compares every old average to the genuine old mean
`diag((1+d/2)I₂,I₂)`, not to the identity. The event includes the entire global
regularized-height cap and every per-cell average/residual cap. The matrix
trace is bounded using `|tr(S-B)|≤4||S-B||`, yielding `tr(S)≤21/4`; the actual
H/s and H²/s² gauge terms then keep the changed-cell defect at most one before
the accepted two-sided cutoff comparison.

For the actual nested cumulative fields, the inverse datum scaling preserves
both `s` and `s⁻¹` and turns the normalized matrix bound into the exact
`C₀=4` `hAfine` quadratic-form premise. The simultaneous bound is not claimed
outside the defined good event.

The complementary event is expanded into the global-height and per-cell tails.
Fourth- and second-order Markov calculations give the finite-family union
`CH exp(-c log²s)+card*(256CA*s^-400+16CE*s^-198)`. The proof retains the cell
bound `card≤K*s⁴⁶`; it derives `exp(-c log²s)≤s⁻⁵⁸` from `58≤c log s` and
absorbs both moment terms into `C*s⁻¹²`. Its exact nested-field cardinality is
`(N*M)²`.

This is a bounded `celnewgd` assembly. It does not construct the final
regularized height or domination, `celsmall`, `e_V`/`celavp` moments, global
log-tail, final measurability/threshold, `celnewl2`, full `celdec`/`celshort`,
local mixing, QIP or `thm:main`. The fourth/second-moment bounds and
integrability remain direct hypotheses, not a new generic probability premise.

## Checks

Independent reproduction logs are `SMX7SCNX7_M3_COORDINATOR_REPLAY.log` and
`SMX7SCNX7_M5_COORDINATOR_REPLAY.log`. m3 exited 0 in 20.87 s, with five fresh
warning-fatal production builds and 97 full-signature/`collectAxioms` entries.
m5 exited 0 in 13.34 s, with fresh source/client/audit and 41 module-attributed
entries, no private omissions or metadata-only entries. Only the three
permitted axioms occur in either package.

The combined `BUILD_SMX7SCNX7_M3_M5_TARGETED.log` passes **2,263 local modules**
with all seven production modules and umbrella.
`verification/run-SMX7SCNX7-m3-m5-targeted.log` freshly elaborates **2 of 1,387
registered audits** and scans all 2,263 sources, with only the three permitted
axioms. Every new registry entry is unique.

This is a combined targeted increment after m7's 2,256/1,385 state and the full
2,246/1,380 checkpoint, not a new complete registry, cold build or hosted CI.
