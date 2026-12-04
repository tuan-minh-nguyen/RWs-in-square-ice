# SMX83RGLC — bounded O1/O2/O3 integrations, fully verified checkpoint

## State and trust boundary

Integration base: `cc5f9e2b330d2ec8f7bd4eab393a02a875023ad9` on `main`,
confirmed by `github_fetch main` on 2026-12-03. Lean 4.33.1 and the pinned
Mathlib and other dependencies are unchanged. O4 and the root working tree
were not edited.

**The complete 2,286-module build, all 1,398 registered audits and the
whole-source scan pass. This is a verified checkpoint for the explicitly
bounded statements below. It is not a proof of QIP, `thm:main`, O1–O3
completion, the full protected coupling, `celnewl2`, `celnewgd`, `celref`, or
`celwide`.**

The m3 protected-process package was already integrated in the base commit.
The independently reviewed m1, m2, m4, m5, m6, m7 and m8 packages add fifteen
production modules, seven audits and one test client. There are now 2,286 local
source modules by the build discovery convention, 1,398 unique registered
audits and 1,398 present audit files. All fifteen production additions occur
once in `SquareIce.lean`. There are no unresolved local `SquareIce` imports,
and the added files pass the forbidden-construct source scan.

`SMX83RGLC_ACCEPTED_SOURCES.sha256` records the staged source/audit and edit
hashes. `sha256sum -c` passes in this worktree. m2's independent audit was
moved from `tests/` to the registered `tests/square_ice/` directory, without
changing its contents. m6's private copy of
`O3ChangingCellOuterMoment.lean` is byte-identical to the existing production
file and was not installed as a second module.

## Accepted mathematical scopes

- **m1 / RaySpinkaEquation48GlobalMass:** two explicitly stated Ray–Spinka
  Proposition-4.1 tails on a genuine stopped native trace give the complete
  stopped global count mass at least 1/2 and feed the unconditioned-return
  client. The external `Proposition41OnStoppedLaw` instance must still be
  constructed and its applicability justified. Per-return
  `StoppedHistoryGeometry`, arbitrary-depth reflection, protected statistics
  and global coupling remain open.
- **m2 / RaySpinkaAdaptiveDeepHistory:** for each supplied complete
  raw-outermost reference-history tower, the deep fibre is finite/nonempty,
  its law is exactly the ambient conditional law, the terminal uniform
  interior factors against the deterministic retained exterior, and actual
  stopped trajectories retain the required height/domain views. The reference
  certificates, initial view equalities and positive paired survival are not
  constructed. Full-height/interior independence and arbitrary internal
  representative equality are not claimed.
- **m3 / RaySpinkaProtectedProcessInputs (already in base):** the protected
  scale-exit inclusion, native conditional-annulus MGF input, finite-prefix
  measurability and raw two-attempt complement feed the accepted finite-power
  theorem. Actual source probabilities/adaptive geometry/common-zero colour
  data remain inputs.
- **m4 / RaySpinkaWholeInteriorPower plus proper-interior clients:** genuinely
  proper finite padding transports the original protected estimate through
  second resampling and the whole-interior limit at exactly twice the power.
  General real `q > 2` covariance keeps exponent `1 - 2/q` with no cardinality
  loss. The normalized-cell theorem uses a centre-indexed coupling family;
  contiguous far-cell separation is proved from `R+Rext+2 ≤ d*Ncell`. Actual
  adaptive finite inputs, compatible centred coupling families and scale/rate
  allocation remain open.
- **m5 / O3ContiguousCellChangedL2:** one genuine same-sample old/new
  finite-range pair supplies arbitrary changed-cell-statistic integrability
  and exact fair-phase Fubini. Phase-wise native old-average estimates are
  integrated with a monotone common bound. The operator/matrix norm comparison
  gives the exact `768 = 256*3` coarse `herror` assembly, with no cardinality
  loss in residual or aligned-tile sums. The required native `hsep`/`hrate`,
  higher joint gauge moments, per-tile `celsmall`/`e_V` cap and final
  `C[d+(log s)^2/s]` absorption remain unproved.
- **m6 / O3CelnewRegularizedMaximum:** native factorial regularized moments,
  finite-region maxima at every even order, a `CT(1+log r)^3` cap with
  `exp(-c(log r)^2)` tail, fair-phase transport and exact nested cutoff
  domination. The final radius/cardinality and centre geometry, `celsmall`,
  `celavp`/`e_V`, numerical `hscale`, simultaneous `hgood` and literal
  `C*sbar^-12` `celnewgd` are not proved.
- **m7 / O3CelwideScalarRealInput:** native regularized cutoffs and corrected
  `manuscriptCore` are genuinely real, the massive Green resolvent preserves
  realness, spatial fields complexify back to their exact originals, and the
  full real massive equation retains its signs and four translations.
  `manuscriptCore_projection_errors` reindexes the accepted projection theorem
  to native `j+1`, retaining all radius/moment and interval-cardinality inputs.
  No smooth cutoff, second-difference bound, slow bracket, finite-cell
  replacement, `(1±t)` trial energy or final scale absorption is asserted.
- **m8 / O3WideCorrectorMacroMoments:** the actual native trial edge is the
  expected cutoff-gradient representative, has real `L4` moments and yields a
  concrete global `cellEdgeMaxSq` second-moment estimate. Sharp `hscale`, the
  finite-range boundary interface, old-cell/primal/dual mixing statistics,
  insertion `C*sbar^-30` and end-to-end energy comparison remain open.

## Independent reviews available at staging

| member | coordinator replay | dynamic attributed entries / result |
|---|---|---|
| m1 | `SMX83RGLC_M1_COORDINATOR_REPLAY.log` | 44, exit 0; permitted axioms only |
| m2 | `SMX83RGLC_M2_COORDINATOR_REPLAY.log` | 222 including 29 metadata-only, exit 0 |
| m4 | `SMX83RGLC_M4_COORDINATOR_REPLAY.log` | 33 including two metadata-only, exit 0 |
| m5 | `SMX83RGLC_M5_COORDINATOR_REPLAY.log` | 41, exit 0 in 37.85 s |
| m6 | `SMX83RGLC_M6_COORDINATOR_REPLAY.log` | 50 including five metadata-only, exit 0 |
| m7 | `SMX83RGLC_M7_COORDINATOR_CURRENT_REVIEW.log` | 69, exit 0 in 1:44.76 |
| m8 | `SMX83RGLC_M8_COORDINATOR_REPLAY.log` | 56 including nine metadata-only, exit 0 |

The m7 original whole-cache replay ceased to reproduce after 2,340 dangling
generated links were removed from the shared W cache. It was therefore
rechecked from an explicit 709-module import closure rather than accepted on
historical output alone: 599 current-W artifacts, 100 byte-identical-source
fallbacks, eight exact-W dependencies freshly elaborated, and both candidate
modules compiled warning-fatally from canonical relative paths. The current
69-signature/axiom report is `SMX83RGLC_M7_COORDINATOR_CURRENT_AUDIT.log`, and
its per-module provenance is in
`SMX83RGLC_M7_COORDINATOR_DEPENDENCY_MANIFEST.json`.
All these focused reviews use only `propext`, `Classical.choice` and
`Quot.sound`. They preceded, and are corroborated by, the complete gate below.

## Combined build and complete registry result

The independent W source-cache repair completed all **2,269** base modules in
2:16:06. Its artifacts were hard-linked into this isolated worktree without
changing shared output files. Every shared production source was checked
byte-for-byte, including the source-keyed cache metadata. The initial
integration then built **2,284** modules with sixteen fresh elaborations.
After m5's accepted package arrived, `BUILD_SMX83RGLC_HLFET.log` records the
successor **2,286**-module root build with three fresh elaborations in 33.45 s,
two HLFET workers and maximum RSS 7.87 GiB. No production import was missing;
`git diff --check` passes.

The m4 `tests/square_ice/RaySpinkaWholeInteriorPowerClient.lean` application
client is retained as a test client, not incorrectly converted to a production
module. Following the repository's existing imported-test-client pattern,
`BUILD_SMX83RGLC_TEST_CLIENTS.log` records its warning-fatal compilation into
the ordinary private test artifact path in 2.90 s. All seven newly registered
audits pass independently, with 44, 222, 33, 41, 50, 69 and 56 attributed
entries respectively (including their explicitly reported compiler metadata).

The final complete run, using
`verify_square_ice_additions_batched.py --jobs 2 --batch-size 32` and the base
reference logs, passed in **33:58.56** with maximum RSS 8.03 GiB and exit status
zero:

- **1,398 unique registered audits**, all **2,286** local sources scanned;
- **1,029** safe audits in **33** bundles, **369** audits independently; zero
  bundles needing fallback reconstruction;
- **407** Lean invocations including fallbacks/reference replays;
- **1,391** reference-covered logs byte-identical and **7** new audit logs
  freshly elaborated;
- **5** reference mismatches successfully repaired by independent replay;
- only `propext`, `Classical.choice` and `Quot.sound` in audited declarations.

`verification/run-SMX83RGLC-full.log.xz` is the complete 250,364,853-byte,
3,258,685-line output compressed to 2,611,900 bytes. XZ integrity and exact
recompression/decompression byte equality pass. Its raw SHA-256 is
`fa9a839596ccb0a75fb9447a0f0cd2c51c5470c421aa67d13d99b83e31dc0fe4`;
the archive SHA-256 is
`c2086c95e0e8ceec85b1e5be84fe45d2968f3386121cc6dfa4d8e3ed9f4e54ce`.
The compact summary and checks are
`verification/run-SMX83RGLC-full-summary.log`,
`SMX83RGLC_ARCHIVE.json`,
`SMX83RGLC_FULL_VERIFICATION.sha256` (exactly one entry per registered audit),
and `verification/SMX83RGLC-sha256-check.log` (all 1,398 hashes OK).
`SMX83RGLC_ACCEPTED_SOURCES.sha256` also verifies all source/client/audit and
umbrella/registry changes in this worktree.

## Development failures and reference correction

The first complete run stopped on `RaySpinkaProtectedFinitePowerAudit.lean`
because its reference predated m3. Two current standalone outputs were
byte-identical after removing their `/usr/bin/time` trailers. Every one of the
97 old declaration blocks was preserved; the 24 additions are the accepted m3
namespace exports plus its generated arrow-disagreement equation. No proof or
statement was edited. The particular reference output was refreshed only after
checking these facts. The attempted-run and declaration-comparison evidence is
retained in `.scratch/RaySpinkaProtectedFinitePowerAudit.reference-refresh.json`.
The full final run subsequently passed all comparisons.

The second complete run identified the missing m4 test-client artifact, which
was then built explicitly as described above before the final full run. The
raw unsuccessful and successful transcripts are retained privately in
`.scratch/audit-attempts/`; neither unsuccessful transcript is counted as a
passed gate.

All eight members of `smx83rglc` were independently accepted in bounded scope,
and the board is closed. Landing the fifteen production additions and their
registered independent audits does not complete the remaining mathematical
inputs named above, QIP or `thm:main`.
