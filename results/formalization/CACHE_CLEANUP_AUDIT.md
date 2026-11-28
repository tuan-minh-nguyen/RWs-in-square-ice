# Cleanup and obsolete-file audit

## Outcome

The cleanup was deliberately scoped. It removed only:

1. `results/formalization/verification/run-1470-pre-eof.log` — **18,032,952 bytes**,
   after a SHA-256 comparison showed it was byte-for-byte identical to the
   retained `results/formalization/verification/run-1470.log`.
2. `current-budget-recheck.out` — a **zero-byte** stray output file.
3. `TMPDIR=` — an empty malformed environment-path directory chain. Its
   contents were checked recursively (no files or symlinks), and all removal
   used `rmdir` only.

No Lean source, declaration, proof client, manuscript, substantive review,
current registry evidence or dependency cache was deleted by this scoped pass.
Earlier, a **zero-byte only** file produced by the coordinator's failed source
copy helper had been removed after a text-vs-byte mode error. No nonempty source
was discarded by that error handling.

The binary cleanup script's `--apply` switch was **not** run.
`SMWZRQHOG_FIRST_INTEGRATION.tail.tmp` was deliberately **not** deleted:
its contents were not found byte-for-byte inside an existing integration
report, so redundancy was not established.

## What the built-in dry run found

The command

```bash
python3 scripts/cleanup_obsolete_caches.py
```

examined only rebuildable `.olean`, `.olean.private`, `.olean.server` and
`.ilean` entries in selected private `.lake`, `.build` and `.scratch` trees,
plus the old release-check build. Sources, reports, transcripts, Git
repositories and the root `.lake` build are outside its scope.

The current dry run found:

| Quantity | Result |
|---|---:|
| Cache candidate entries | 86,810 |
| Symlinks among candidates | 86,569 |
| Regular files among candidates | 241 |
| Nominal bytes accounting for all entries | 83,263,069 |
| Regular-file bytes among candidates | 70,062,442 |

Most entries are small links rather than unique data. Removing them would not
reclaim the 66 GB of content under `.ultramath`, and would need an active-work
check: the script's hard-coded exclusion list itself is historical, while the
current work advanced through other named campaign, staging and review trees.
Hence this is an **audit queue**, not a licence to apply the queue wholesale.

Nominal byte counts include links/growth artifacts and must not be confused
with reliable physical-space reclaimed. Measure `du` before and after any
application, respecting hard links.

Evidence: `.scratch/cache-cleanup/dry-run.json`,
`.scratch/cache-cleanup/dry-run.stdout`, and
`.scratch/cache-cleanup/narrow-cleanup.json`.

## Historical Markdown and logs

The text inventory covered `results/`, `SquareIce/`, `Carleson/` and
`PicksTheorem/`:

- 138 Markdown files (no exact-duplicate groups);
- 1,214 log files, initially 739,587,403 bytes;
- five exact-duplicate log groups, including the 18 MB duplicate removed above;
- one small `.tmp` document fragment and four `.out` files.

The `.tail.tmp` fragment is not safe to discard merely because it looks like a
suffix. It was not found verbatim in an existing canonical report. Likewise,
substantive reviews such as `review-second-pass.md` contain mathematical
assessment rather than disposable campaign boilerplate.

After the targeted removal, the remaining exact duplicate log groups include:

- `verification/run-459.log` and `verification/run.log`. The latter is cited
  in current records, so the group was not deleted for tidiness.
- `verification/SelectedFieldE3Audit.log` and
  `verification/ActualE3ObstructionAudit.log`.
- `verification/EnvelopeMaxAudit.log` and
  `verification/ComponentExteriorAudit.log`.
- `verification/TorusSymmetryAudit.log` and
  `verification/TorusSymmetry-preintegration.log`.

The 346-byte symmetry duplicate is too small to justify an aggressive policy.
Some duplicate proof logs correspond to registered audits and would be
regenerated on the next validation run: deleting them is not a meaningful
space strategy. Full original records of failed or partial compilation were
also retained; they are useful when distinguishing a proof problem from an
integration/process failure.

## What was not done—a necessary clarification

The large private trees are **not** automatically obsolete. They include
original sources, independent review packages, old proof versions, reproducer
scripts and metadata. The main sizes at inspection were roughly:

- `.ultramath`: 66 GB;
- `.scratch`: 18 GB;
- root `.lake`: 1.5 GB;
- tracked/current results: 711 MB before the scoped duplicate removal.

Those totals contain far more material than the script's candidate cache
queue. They must not be erased with a wild-card, by age alone, or by calling a
complete campaign's source directory unnecessary. In particular, the root
`.lake` build is the verified active working cache and is intentionally outside
the built-in cleanup scope.

If further reduction is required, do it in two stages:

1. Build a directory-by-directory manifest of true regular-file cache payloads
   outside the current root `.lake` and accepted code-production/review paths.
2. Classify which old independent builds are genuinely rebuildable from named
   source+toolchain records, measure hard-link effects, and get an explicit
   scoped deletion decision for those paths. Keep the mathematical reports and
   source/provenance independently of rebuild artifacts.

A blanket historical-Markdown cleanup is not supported by the present audit:
there were no byte-identical candidates among those files checked, and age is
not a sound criterion for deprecating proof records.
