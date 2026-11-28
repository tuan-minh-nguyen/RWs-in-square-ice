# Next proof work after the 1,598/1008 checkpoint

## Authoritative state

The predecessor is `c3408089c69425bde2a473bde004b7e1413928e2`. This
integration verifies **1,598 local Lean modules and 1,008 audits**, **26,007
permitted axiom groups** and **373 axiom-free declarations** in 2,540
seconds, cache-assisted and not from empty. Frozen input digest:
`41865b36b9e672f996c60acbe1aa43c008d5c17e18633b21d8372352c483a849`.
Records are `results/formalization/BUILD_1598_dependency_aware.log`,
`verification/run-1598.log`, `verification/final-1598-gate.json`, and
`verification/source-1598-scan.txt`. Mathematical scope is in
[SMX0S4RGD_INTEGRATION.md](SMX0S4RGD_INTEGRATION.md). Fetch/check actual HEAD
before another integration, including any later accepted submissions waiting in
`.ultramath/` and `.scratch/`; no board or declaration count proves completion.

The seven new packages are individually reproduced, then passed through the
root dependency-aware build and serial axiom registry. Each new declaration has
its own full-`@` signature and axiom report. Only `propext`, `Classical.choice`,
`Quot.sound` occur. Do not promote conditional declarations into a completed
paper.

## Exact missing links now

1. **Residual mismatch:** omitted-tail convergence is genuine but fixed-trial.
   It is not an identity of `fairActualMinusCutoffResidual` with
   `fairOmittedResidual`, and the changing trial needs uniform scale/corrector
   bounds. Common-scale `hw` must not be assumed away.
2. **Trial-skew and changing cells:** the response comparison retains the
   actual trial's skew energy and omitted residual. Global reversal cannot
   cancel the mixed `-2*c*old_qp` term. Protective-event signs, old/current
   geometry, normalization and moment/tail regimes must be distinguished.
3. **Current dynamics:** a persistent stationary occupation refutes generic
   linear-horizon bounds from bounded density or spatial covariance. The real
   forward/reversed compensated jump path and brackets must be used; terminal
   integrability alone is not qcur.
4. **Regular covariation:** AE completion makes literal regular covariation
   available under the original reconstruction. Its literal/projected defect
   and three projected `t,t,2t` limits remain separate in the admitted bridge.
   No all-time representative equality or normalized bracket limit is inferred.
5. **Coherent intended realization:** E3, parent/external geometry, radius/
   crossing inputs, phase/offset carriers and finite-component witness must
   live on the same nonperiodic law. Fixed finite orbit/Gaussian replacements
   do not discharge them.

The mathematical targets `qip`, `MainMomentStatement`, `thm:main`, physical
`SmallMassMassiveResponseLogBounds`, changing-cell statistics, genuine qcur
and normalized bracket limits remain **unproved**. Any later cancellation or
obstruction must still be checked against the actual intended definitions.

## Verification and publication discipline

Keep Lean **4.33.1**, compiler `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`,
and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Do not upgrade,
perform Lake root commands, or run competing builds/registries. Member work is
private under `.ultramath/<swarm>/<member>/`; coordinator alone integrates.
Reproduce each member source/audit afresh before judging it, including every
local/private instance's full-`@` signature and individual axiom report.
No `sorry`, `admit`, custom axiom, `native_decide`, `unsafe`, `opaque`,
`proof_wanted`, declaration-level `constant`, or bare unqualified `choice` is
allowed. Check import/name collisions rather than assuming an overlay proves
integration. Preserve unrelated untracked historical files and source/config
freeze manifests.

After installation run `python3 scripts/build_square_ice.py --incremental` then
`python3 scripts/verify_square_ice_additions.py --jobs 1`; compare frozen inputs,
logs and staged hashes before committing only the explicit intended file set.
Review `git diff --cached --check`, push, then fetch/readback. Never report a
cache-assisted gate as from-empty or use conditional results as proof of qip
or the main theorem.

Prior substantive constraints and named external inputs are in
[REMAINING_OBLIGATIONS.md](REMAINING_OBLIGATIONS.md),
[SMX0OQWBB_INTEGRATION.md](SMX0OQWBB_INTEGRATION.md), and
[HANDOFF_COMMON_TORUS_LIMIT.md](HANDOFF_COMMON_TORUS_LIMIT.md).
