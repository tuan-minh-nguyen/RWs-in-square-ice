# O3 adjoint and finite-set repair (smx4qpiox)

## Reviewed bounded changes

Both submissions were read and independently reproduced before acceptance.
Their sources were then copied to the isolated `o3-formalisation-repairs`
worktree only. Coordinator fetched main before this round:
`40e4e3e0a4864861c85c0e4225175f1f7300ded0`, `up_to_date`.

### `NativeO3AdjointExtension`

`SquareIce/InfiniteVolume/NativeO3AdjointExtension.lean` is repaired without
changing any of its 24 source declaration names/statements. The real weighted
incidence, anchored field, augmented carrier, endpoint copies, and positive
predecessor steps are all retained. Dependent proposition conditions are
handled by `simp` rather than rewriting only the `Decidable` instance; the two
`ZMod.val_eq_zero` uses now supply their actual ZMod arguments. Boundary and
Fin.last copies still occur separately at every relevant sum. The final
base/divergence identity preserves its source normalization and residuals.

The unchanged registered audit remains `NativeO3AdjointExtensionAudit.lean`.
The literal full client is installed beside the module and umbrella-imported.
It contains 30 public/generated declaration/axiom pins and ten exact private
names, plus the exact private-count check. Source/client scans and the
root/member replay cover the target and unchanged audit.

### `O3FiniteSetMaximum`

`SquareIce/Components/O3FiniteSetMaximum.lean` is repaired without changing its
seven declarations, their quantifiers or any coefficients. The arithmetic
ceil/natural-rpow conversion, addition direction, eventwise absolute-even-power
rewrite, factorial normalization and final log-width proof are explicit.
`finiteSetMaxSq` remains the literal `V.sup' hV` of squares.

`O3FiniteSetMaximumClient.lean` is installed beside its module and imported.
The existing registered audit is unchanged. Its independent checks cover the
seven public declarations plus generated `finiteSetMaxSq.congr_simp`. No
private helper, independence or new physical/statistical hypothesis entered.

## Verification boundary

The commands used by the members were rerun. Harness refinements only supplied
literal absolute member paths and current accepted-registry snapshots; no
proof or inventory/axiom criterion was removed. The source-hash discrepancy
found during replay was solely the old registry hash after separately accepted
audit additions, not target-source drift. The check was updated to compare the
current accepted snapshot against itself, without relaxing it.

- Finite-set: fresh root/member builds, registered audit, literal client and
  generated inventory pass, with the exact seven pinned declarations.
- Adjoint: fresh target and unchanged audit/client pass. The original source
  inventory, private names and statement pins are checked. The registered
  audit has 15 reports; the full client has 40 unique reports.
- Installed canonical bytes: the two source repairs and two relocated clients
  plus the two registered audits were then compiled again, all six outputs
  regular artifacts. The same 15, 7 and 40 reports were checked from those
  canonical audits/client.

All axiom reports use only `propext`, `Classical.choice` and `Quot.sound`.
No `sorry`, `admit`, additional axiom, `native_decide`, unsafe/opaque shortcut,
heartbeat/depth increase or linter suppression is admitted.

Before this integration, full HLFET at `0c6cd5c` still failed only at
`NativeO3AdjointExtension`, with 23 downstream modules unadmitted. The other
finite-set gate was still pending behind it. The next complete HLFET and
registered-audit run are therefore required before claiming the tree green.
No completion of O1/O2/O3, `qip`, `MainMomentStatement`, `thm:main`, changing
cell statistics or the principal probability/response targets is inferred.
