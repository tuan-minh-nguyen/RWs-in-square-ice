# Sources and provenance

## Accepted base and freshness

* Initial working source/cache: `.scratch/o123-current`, commit
  `d7622cd71e367e37135160822be84f0f69cb03dd`, branch
  `o3-formalisation-repairs`.
* During verification the coordinator independently installed m1's accepted
  covariance repair, advancing that worktree to
  `d9e6852b194edea16496bb53fb7438e3687ebc40`. The final root/member harness
  was rerun on this current accepted commit. Its diff touches m1's
  covariance files, the umbrella import, and m1's records, not this module's
  dependencies or the manuscript.
* Last coordinator-confirmed GitHub `main` in the task:
  `40e4e3e0a4864861c85c0e4225175f1f7300ded0`, reported `up_to_date`.
  This is not conflated with the accepted local commit or suspended root HEAD.
* m3 has no `github_fetch` capability. A coordinator fetch before
  integration/submission was requested on board finding `f5`; no independent
  fresh-remote claim is made here.
* Suspended root HEAD observed after the work:
  `c6b690a7ab05367b744d1b2ad9e20ddd9f720b76`. Its modified/untracked work was
  not edited, reverted, staged, or used as a source base. O4–O6 was untouched.

## Toolchain and manuscript

* Lean: `4.33.1`, commit
  `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` (`lean --version`).
* Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`, read from the
  accepted `lake-manifest.json`.
* Manuscript: `paper/main.tex`, SHA-256
  `84b7ab36fa9f5f3a57cd8224d9e6e914bf9c80ec72ac6440dfc20361012dda63`.
* Manuscript interpretation was checked locally against `(celmix)` and the
  `(celav)` argument at lines 1503–1519 and 2310–2330 respectively. The new
  proof addresses only finite product integrability and exact scalar-entry
  centering; it does not cite either estimate as a proved Lean hypothesis.

## Accepted declarations used

* `SquareIce.Components.CumulativeFairResidual` supplies
  `phaseCellDataFixedMapOfFiniteRange`, `cumulativeNormalized_finiteRange`, and
  the actual cumulative/finite-range interfaces.
* The transitive accepted native-cell modules supply
  `cumulativeAugmentedFaceField`, `augmentedCellFaceData`, and
  `FiniteRangeMap.pair`/`integrable_comp`.
* The client additionally imports
  `SquareIce.Components.ActualFullPlaneComponentStatistics` and specializes to
  `actualOddFiniteField`.
* `SquareIce.Analysis.O3CellMixingAverage` is not imported or modified. The
  original `d7622cd` failures are preserved separately in
  `logs/accepted-original-O3CellMixingAverage-failure.log`; this submission
  neither depends on m1's repaired OLEans nor claims m1's repair.

## External material

No new external source, theorem, package, dependency, commit, or license was
introduced. All new proof text was developed against the local primary sources
and accepted compiled interfaces. The repository's existing license is Apache
2.0; no externally copied proof is included. No web result is used as evidence.

## Hashes and status

* `logs/accepted-status-before.txt` and `logs/accepted-status-after.txt` contain
  the original `d7622cd` commit/status plus SHA-256 hashes of the central
  accepted files. They are byte-identical. `logs/accepted-status-final.txt`
  records the subsequent coordinator-controlled transition to `d9e6852`; the
  only changed proof-source hash among those tracked inputs is m1's
  `O3CellMixingAverage`, which this module does not import. The fair residual,
  local-dependence and manuscript hashes are unchanged.
  `logs/accepted-current-status-before-final.txt` and
  `logs/accepted-current-status-after-final.txt` are the byte-identical `d9e6852`
  snapshots around the final reproduction; the coordinator's transition itself
  is not attributed to m3.
* `logs/provenance-after.txt` records the toolchain, locked Mathlib revision,
  original accepted branch, and after-only suspended-root status. A pre-run root
  status snapshot was not captured, so that file does not claim a before/after
  root comparison; the original accepted-tree comparison above is complete.
* New target SHA-256 hashes are also recorded in `logs/provenance-after.txt`.
* `logs/root-01.log` through `logs/root-03.log` preserve the original compile
  failures and successful correction; `logs/root-client-01.log`,
  `logs/root-audit.log`, and `logs/member-all.log` record the independent
  checks. `logs/reproduce-root.log` and `logs/reproduce-member.log` are the
  final clean reruns.
