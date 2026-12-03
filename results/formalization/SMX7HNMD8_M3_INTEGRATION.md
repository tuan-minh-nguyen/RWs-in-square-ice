# SMX7HNMD8 m3 integration — deterministic global weighted corrector gluing

Parent: `f45712daf2a7f0b2425c7912bf07ef3bea157257`. O4 is untouched.

## Exact bounded mathematics

`Analysis/O3WideCorrectorGluing` supplies the deterministic global insertion
and variational step.

* `tileWeightedGlue` uses actual local edge weights and tile masses. Its exact
  inner product identifies it with the local restriction pairing; restriction
  gives the original global field, and constant-one Jensen uses existing tile
  norm sums with no enlarged-cell multiplicity.
* The global stream operator is exactly the weighted glue of all local
  restrictions, including every boundary plaquette.
* Canonical local potentials are zero-extended globally. Restrictions recover
  the old one-cell inserted primal and prove global potential-zero
  admissibility.
* Inserted dual minus macro dual is old flux correction plus a genuinely
  solenoidal correction, so its global glue is in `solZero`. No false local
  `J-q_Q` admissibility assumption and no dropped projected defect occurs.
* The residual of the globally glued pair is the weighted glue of all local
  inserted residuals, preserving source/projection sign terms.

For each tile, the exact old/new expansion is
`E_new,comp = E_old + insertionPrimalCross + insertionDualCross +
insertionDefectEnergy`. Two Young inequalities retain only the explicit factor
two and prove `E_new,comp ≤ 2E_old + 2defect`. Global variational admissibility
and subadditivity then yield the actual new-cell coarse form bounded by twice
the local old energy plus twice the genuine defect.

The cumulative client uses the literal level-`K` `observableCoarse` with the
old cumulative field plus the entire nonconstant `(M,K]` interval field, with
`K=1` in the direct constant-macro client. `cutoffOne_constantMacro_tiled_client`
proves both macro admissibility identities exactly.

This completes the deterministic gluing/dual-energy fragment, not
`celwide.variance` or `celwide`. Remaining are old-cell expectation, insertion
moments, macro boundary comparison and the final spectral/probability
assembly, much less QIP or thm:main.

## Independent reproduction and root checks

`SMX7HNMD8_M3_COORDINATOR_REPLAY.log` exits 0 in 22.54 s: pinned base/toolchain,
fresh source/client/full base umbrella, production scans clean and a complete
**54-entry** audit, with 53 source plus one client entry, zero private and zero
metadata gaps. Only `propext`, `Classical.choice` and `Quot.sound` occur.

`BUILD_SMX7HNMD8_M3_TARGETED.log` freshly elaborates both new modules and
umbrella: **2,238 modules**, three fresh elaborations, exit 0 in 13.98 s and
7,537,852 KiB peak RSS with dependency-aware caches.

`verification/run-SMX7HNMD8-m3-targeted.log` passes **1 of 1,376 registered
audits**, scans all **2,238 sources**, and confirms the full signature/axiom
inventory with only the permitted axioms. This is targeted cache-assisted
checking, not a cold build, complete registry or hosted CI.
