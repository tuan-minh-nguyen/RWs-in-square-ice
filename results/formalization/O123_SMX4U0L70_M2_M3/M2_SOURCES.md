# Sources, provenance and reproduction

## Accepted repository state

- Development began on the requested accepted O1/O2/O3 worktree
  `.scratch/o123-current` at
  `d7622cd71e367e37135160822be84f0f69cb03dd` (`o3-formalisation-repairs`).
- During proof development the coordinator accepted and integrated m1's
  separate O3 repair. The accepted worktree advanced to
  `d9e6852b194edea16496bb53fb7438e3687ebc40`, whose parent is `d7622cd`.
  The integration record is
  `.scratch/o123-current/results/formalization/O123_SMX4U0L70_M1_INTEGRATION.md`.
  Its recorded changes concern O3CellMixingAverage, its audit/client,
  integration records and the umbrella only.
- `canonical-d7622-inputs.sha256` contains 17 exact O2/config/manuscript hashes.
  Every line was checked successfully again at `d9e6852`; the named O2 diff
  between those two commits is empty. The final root and member reproductions
  both pin `d9e6852`.
- `canonical-d7622-inputs.sha256` pins the three existing O2 clients/components,
  `O2ActualBandLowFrequency`, `O2ActualCurrentMoments`, `O2QLowEight`, the
  phase-augmented/resolvent and path definitions, both registered upstream
  audits, the manuscript, toolchain/manifest/lakefile and registry script.
- m2 did not edit canonical/root files, `.scratch/o123-current`, Git, the
  registry, import aggregator, other members, or O4–O6. The registry remains
  untouched for coordinator installation. Unrelated shared status changes are
  preserved in full before/after snapshots rather than reverted.

## Remote freshness

- Launch supplied GitHub `main`
  `40e4e3e0a4864861c85c0e4225175f1f7300ded0`, `up_to_date`.
- The accepted m1 integration record independently repeats the same
  coordinator fetch before its integration: `40e4e3e0…`, `up_to_date`.
- m2 has no `github_fetch` capability. A coordinator fetch at this phase and
  before submission/integration was requested on the board (finding `f1`).
  Local HEAD/status is not represented as a remote freshness check. No newer
  remote commit is asserted.

## Toolchain and manuscript

- Lean: `4.33.1`, executable build commit
  `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` (`lean --version` in each run).
- Mathlib exact `lake-manifest.json` revision:
  `0df444a360eaa60ab8c11dca51a86af692955474`.
- Toolchain file: `leanprover/lean4:v4.33.1`.
- `paper/main.tex` SHA-256:
  `84b7ab36fa9f5f3a57cd8224d9e6e914bf9c80ec72ac6440dfc20361012dda63`.
- Manuscript comparison: qlow8 Step 1, especially the identity
  `v = T⁻¹w + ∇*(∇w/2)`, its scalar Jensen budget, `T⁴` current budget and the
  accepted `manuscriptEll` low-frequency norm bounds. The new proof stops at the
  joint checked component and does not infer the remaining paper steps.
- The repository and Mathlib sources use Apache License 2.0; the accepted
  repository's `LICENSE` was inspected. No code was downloaded from a new
  external source, no third-party proof was pasted, and no dependency or
  toolchain was installed or updated. There is therefore no additional external
  commit or license to introduce.

## Private files supplied by m2

Modified copies under `private/`:

1. `SquareIce/Analysis/O2ActualPhaseCurrent.lean`
2. `SquareIce/Analysis/O2ActualScalarOccupation.lean`
3. `SquareIce/Analysis/O2ActualJointOccupation.lean` (new)

The first two preserve accepted theorem statements. Three constitutive
representative/budget definitions become public for the joint statement;
`phaseScalarRep` unfolds to the same accepted `AEMeasurable.mk` construction
through `potentialRep`. Exact source diffs against accepted `d9e6852` are
`logs/source-phase-current.diff` and `logs/source-scalar-occupation.diff`.

Private checks under `audit/`:

- `O2ActualJointOccupationClient.lean`: literal joint statement, actual
  low-frequency statement, common observable identity and resolvent a.e. bridge;
- `O2ActualJointOccupationAudit.lean`: full-@ public/generated/private dynamic
  inventories and individual axiom checks for all three touched modules;
- exact accepted copies of `O2ActualPhaseCurrentAudit.lean`,
  `O2ActualScalarOccupationAudit.lean`, and
  `O2ActualScalarOccupationClient.lean` for regression checks.

No canonical declarations are overwritten by these private copies. Coordinator
must decide installation and registration, including the new module import and
new audit registry entry; no finished development-folder promotion is claimed.

## Reproduction

Environment is the supplied direct Lean/Mathlib artifact setup; no `lake` or
full-tree build is used. `compile.lock` remains the shared empty lock file.

From the repository root:

```bash
./.ultramath/smx4u0l70/m2/reproduce.sh root
```

From `.ultramath/smx4u0l70/m2/`:

```bash
./reproduce.sh member
# Optional non-overwriting reviewer form:
./reproduce.sh coordinator-review
```

The script intentionally refuses to overwrite an existing label. Each labelled
run makes two fresh source/config/artifact overlays with `cp -as --update=none`,
unlinks target paths before installing regular private source copies, builds
three proofs and five client/audit targets per pass with direct Lean, and checks
fresh regular oleans. `LEAN_PATH` is explicitly set to the private output overlay
plus the supplied existing path; every compile runs under the shared lock with
`-DwarningAsError=true`.

It rechecks:

- accepted HEAD, exact O2 input hashes and tracked statuses before/after;
- full canonical status before/after (without reverting concurrent work);
- private sources before/after and literal imports;
- stripped forbidden scans;
- 69 individual three-module axiom reports, one separately classified
  compiler-index-only entry;
- 229 current-upstream and 30 scalar-upstream axiom reports, with their
  separately classified compiler-index-only entries;
- deterministic olean equality across fresh passes.

Successful summaries are `logs/root/summary.txt` and
`logs/member/summary.txt`; full inventories are
`logs/{root,member}/pass{1,2}-O2ActualJointOccupationAudit.log`.
The three common olean SHA-256 values are:

- PhaseCurrent: `f028771a8771200378531ec0b629dfae38915f435a9194eeb528ed15cb8df49d`;
- ScalarOccupation: `82caf6b00cbcb7eb0ab763eee0f8b23ce910b8565461f71f40d9220a05b346f0`;
- JointOccupation: `e53adf6377b537418f0e6b67bf9d3173a1b1def8471a8ba28f654f4d155dd036`.

Root and member copies of each source olean are byte-identical. Original failed
elaborations and harness attempts are kept separately under `logs/failures/`
and `artifacts/failures/`. A successful targeted reproduction is not a whole
HLFET or registry run.
