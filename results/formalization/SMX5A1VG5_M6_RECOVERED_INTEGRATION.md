# Recovered flattened nested Poincare integration

## Origin and scope

The last `smx5a1vg5/m6` record posted this 321-line module before the member
stopped without submitting. No swarm verdict was issued; the coordinator
recovered and independently verified it rather than launching duplicate work.

`tileIndex_nest_val`, `tileIndex_surjective`, `restrictTileFace_nest` and the
cast/harmonicity lemmas prove the actual finite-index/restriction transport.
`flattened_adjointHarmonic_global_poincare_sq` then derives the global centered
estimate from the literal fine-cell coarse bound and the full-square scale
inequality. The polynomial and actual-dual-gradient corollaries remove the
nested version's outer coarse bound and outer scale inequality while retaining
the intermediate local scale inequality. They are not probabilistic celdec or
global O3 claims.

## Verification and audit repair

The canonical source compiled immediately. The first audit failed because it
required exactly ten expected public names and hidden generated declarations;
the repaired inventory requires those ten and audits every generated entry.
A second failure concerned eight internal `_boxed`/`_redArg` compiler entries
without `ConstantInfo`. Those are logged explicitly as compiler artifacts; all
inspectable declarations have full signatures and only
propext/Classical.choice/Quot.sound. Final counts: 30 inspectable declarations
(22 public/generated, 8 private, 0 compiler-index-only) plus the eight compiler
artifacts explicitly noted above.

Final canonical build: 1955 local modules and one new registered audit (1226
in total), with standard axioms only. `BUILD_SMX5A1VG5_M6_RECOVERED_AUDIT_REPAIR.log`
and `O123_SMX5A1VG5_M6_RECOVERED_AUDIT_REPAIR_TARGETED.log` record the passing
run; the earlier failing build/audit logs are retained beside them.

Source SHA-256: `748574e07695ea34b6fc52c9f7ada228ef9bdeb118c6922e2ab16982157253e1`.
Repaired audit SHA-256:
`29354ab9d3fa45a3eed821cac02d3594216f925b12c5b3fde7f3c5f1e46307e5`.
No member SOLUTION/reproduction claim is fabricated by this note.
