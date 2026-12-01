# O1/O2/O3 synchronization and recovery inventory

Date: 2026-12-01 coordinator continuation. This is an inventory, not an O1--O3
completion certificate.

## Fresh GitHub reads

`github_fetch` was used before this integration batch:

- remote `main`: `40e4e3e0a4864861c85c0e4225175f1f7300ded0` (`up_to_date`);
- remote `o3-formalisation-repairs`:
  `dbaf4e798e0f6cfb4da4307843dfb51c5a751327` (fetched).

The O1--O3 branch is 22 commits ahead of remote main and has no commits
diverging from it. Local main `c6b690a7ab05367b744d1b2ad9e20ddd9f720b76`
is another 203 commits ahead of remote main and is an ancestor of `dbaf4e7`.
Thus integration can ultimately fast-forward remote main without ignoring the
203 already committed local-main commits. A fresh pre-push fetch remains
mandatory.

All locally recorded remote-tracking branches were attempted. The three old
`checkpoint/*` names returned `branch_not_found` on GitHub and survive only as
local refs. An unauthenticated public API branch listing returned 404, so this
inventory does not claim an independently authenticated enumeration beyond the
repository's recorded branches.

## Branches and workspaces inspected

| Location/ref | State relative to `dbaf4e7` | Preservation/integration decision |
|---|---|---|
| root `main` at `c6b690a7` | ancestor; 36 modified tracked files, 638 untracked files, 120 untracked Lean files | Preserve untouched. Its large uncommitted proof package is explicitly labelled O4 in `SMX4A3FZI_INTEGRATION.md`; none of it is resumed or promoted under the O1--O3-only directive. Several earlier O3 tracked repairs are byte-identical to the O1--O3 branch. |
| `.scratch/github-o1-o2-o3-b3663f2d` | `b3663f2d`, ancestor by 39 commits; no modified tracked files or untracked Lean files | No unique committed proof to recover. |
| `.scratch/o123-current` | `dbaf4e7`, green 1921-module/1205-audit baseline; one modified tracked verifier script, no untracked Lean files | Frozen for member reproductions. Its legacy-development build repair was copied and committed separately as `dbc66a168820612ab214322b0b76bf434d02acb3`. |
| `.scratch/o123-smx54ly3v-integration` | detached integration worktree | Coordinator-owned additions only. m3 and m7 targeted integrations are committed; full release gates remain. |
| `.scratch/wave69-integration` | `4a6c23a0`, ancestor by 563 commits; 8 modified tracked files and 2 untracked Lean files | The two O3-relevant untracked files and their audits are byte-identical to the O1--O3 branch. Older QIP/O4 documentation is not restored. |
| `.scratch/review-smwvqqtfn/m8-baseline` | `6d2ba8b3`, ancestor by 550 commits; clean, no untracked files | No unique proof to recover. |
| `.scratch/review-smwwnq029/baseline-2015` | `2015c5f5`, ancestor by 537 commits; 12 isolated review Lean files | Old isolated Wave 94 review content, not an unreviewed canonical O1--O3 source tree. No changes made. |
| local `checkpoint/smx0urjy2-staged` | ancestor by 446 commits | No unique committed proof to recover. |
| local `checkpoint/main6-ci` | one CI-only unique commit; no GitHub branch | The current workflow has evolved; no Lean source is unique to the checkpoint. |
| local `checkpoint/main6-with-ci-before-split` | one manuscript/CI unique commit; no GitHub branch | Manuscript, proof-blueprint and verification-log payloads are already identical in the O1--O3 branch where applicable. Later README, obligations and registry files supersede the checkpoint. No Lean source is unique to it. |

No stash entries or additional registered worktrees were found.

## Current integration checkpoints

- `e843951d91d70bb6bc37a0c31ca04b4fa507cbb9`: m3 canonical-mean covariance;
  1922-module build and targeted registered audit pass.
- `8e0eb6a15ad66977abdd45ac46ec8e727296fb43`: m7 covariance pairs;
  1924-module build and targeted registered audit pass.

The integration tree currently has 1924 module sources and 1207 unique
registered audits. These are targeted, cache-assisted integration checks, not
the final complete parallel build, full registry, cache-free release gate or
remote-main match.

## Development inventory

There are 49 files under `development/`: 45 Lean files, three Markdown notes
and one verifier. The raw inventory with sizes and initial counterpart status
is retained in the coordinator scratch inventory. Source inspection refined
that status as follows.

- 34 Lean files are byte-identical to their canonical counterparts.
- Seven O1/O2 source pairs differ textually but have no development-only
  declaration names. Canonical `O2ActualBandLowFrequency` additionally owns
  four instance/numerical helper declarations. Exact signature comparison for
  the rewritten declarations is still required; name equality alone is not a
  preservation certificate.
- `development/O1/CommonLawBatch.lean` has 16 declarations, all present in
  `SquareIce/TorusLimit/CommonLawBatch.lean`; the canonical module has three
  additional model/DLR declarations.
- `development/O1O3/EnclosingCircuitProtection.lean` has seven declarations,
  all present in `SquareIce/Components/EnclosingCircuitProbability.lean`, which
  also contains the subsequent enclosing-event probability mechanisms.
- The O2 verification gate and manuscript-multiplier audit are byte-identical
  to their counterparts under `tests/square_ice/`.

No development file is deleted yet. Exact signature preservation, downstream
consumer checks and the final complete gate must pass before removal. The 45
files must not be mistaken for 45 missing proof packages.

## Prior certificates and current mathematical boundary

`O123_FORMALISATION_REPAIRS.sha256` was checked literally: 46 of 49 entries
match. `CellLocalEnergyMoments.lean`, `NativeO3LocalMoments.lean` and
`NativeO3LocalMomentsAudit.lean` changed in later repair commits. Their old
hashes are not reused as current certificates; the later `dbaf4e7` full
1921-module/1205-audit checkpoint covers their current revisions, and targeted
replays remain part of integration verification.

The principal mathematical obligations remain open:

- O1: one simultaneous intended-model AE package for coherent signs,
  parent/external geometry, conditional protection and radius/crossing inputs;
  the actual planar external-circuit/parent construction and conditional
  changing-cell estimates are not closed by interfaces alone.
- O2: actual singular nonperiodic/physical-norm transference and its original,
  vector and matrix consumers; real-time corrector/current assembly, unfinished
  intervals, backward reversal, final scale/logarithm comparisons and literal
  `qlow8` remain open even though the pinned development verifier now passes.
- O3: changing-cell statistics and source/cutoff identification, protective
  probability and mixing, the final single-scale expectation/scalar absorption,
  short/wide/all scale assembly, `celiso/celdec/celshort/celwide/celall`,
  `qmom/qrate` and their manuscript-law clients remain open.

Successful elaboration and standard-axiom audits establish the listed bounded
fragments only. They do not discharge these manuscript obligations, O4, QIP,
`MainMomentStatement` or `thm:main`.
