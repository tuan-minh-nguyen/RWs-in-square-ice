# Five-wave cadence and source-reuse policy

This record captures the working rule requested by the person on the project: keep the formalisation organised, optimal and effective; always check for external Lean code to adapt or recycle; and after every five waves, synchronise verified integrations to the connected GitHub repository and report a percentage estimate plus an evidence-based remaining-time range.

## Operational rules

1. **Native critical path first.** Allocate independent directions to distinct blockers in `REMAINING_OBLIGATIONS.md`. Do not manufacture nearby helper theorems merely to increase board acceptance or module counts. A closed board is not a completed paper.
2. **Before each wave, review source reuse.** Read the existing immutable receipts and `ACCELERATION_PLAYBOOK.md`, then search narrowly for external Lean code matching each proposed mechanism. Inspect actual definitions/proof bodies, quantifiers, licences and upstream toolchain. Record the conclusion even if "no compatible implementation found at the inspected revision" rather than a theorem-name-only reuse claim. A negative search is not a global nonexistence theorem.
3. **Reuse where it fits, adapt otherwise.** For any consulted third-party material, record repository, exact 40-character revision, paths, licence and toolchain. Re-elaborate applicable proofs against this root's Lean 4.33.1/Mathlib pin; never import a foreign compiled OLean. Keep the small faithful result if it fits, rather than adding its stronger unproved hypotheses or dropping its conclusions.
4. **Do not repeat completed native fragments.** New packets consume accepted modules and named obstructions before offering new definitions. Prefix/reconstruction, the whole relative-path kernel, common-cluster integral transfer and grid/clock work in Wave 94 are not automatic next-wave targets. Do not repeat failed routes or rename assumptions.
5. **Keep builds controlled.** Candidate-local absolute-symlink cache overlays, sequential heavyweight compilation and coordinator-owned full gate. No modifying `/opt/mathlib`, no uncontrolled simultaneous root builds, and no shared writable hardlinked cache. Review and reproduce before integration; a proof's direct and aggregate declarations/axioms must both be checked.
6. **Make negative results useful.** Preserve explicit counterexamples, norm obstructions and inapplicability conditions. They rule out proposed proof routes and must remain in subsequent work orders and documentation.
7. **No degenerate completion estimate.** Counts of files, declarations or boards are build/audit evidence, not mathematical proof completion. User-facing percentage is a rough work-package/effort estimate and explicitly states uncertainty.

## Five-wave synchronization

At each completed integration period of five waves:

- ensure the complete root build and all registered audits have passed, including the newest declarations and the merged aggregate audit;
- commit only the explicit source/audit/receipt/documentation whitelist, preserving existing unrelated work and keeping local untracked historical artifacts out;
- inspect the remote with `github_fetch`, confirm a fast-forward integration or report any divergence, then use `github_push` with the exact verified local commit. No forced history rewriting as part of this routine;
- verify the remote commit with a fresh `github_fetch` rather than trusting a local `head_oid`/status display as remote readback;
- report accepted versus late-abandoned work, current honest estimate excluding cited external results, which principal blockers changed, and a broad remaining-time range. Do not translate declaration counts into a stable daily completion date;
- if there is no verified integrated checkpoint, do not label it synchronized.

## First reported interval: Waves 89–93 (Wave 88 → Wave 93)

The fetched connected repository was initially at `bb4ab6a94c84b912ec5fe712682d736f0e73669c` (Wave 88). The local verified Wave 93 tip is `2015c5f52e07f54fc569500fc677aaa25eee7c57`, with `0179b688b558c9de2504f32a9b93c02e4e9d3263` as its principal integration commit. The five integration/review intervals spanned approximately **10 hours 15 minutes** in commit timestamps (mean about **2h03 per wave**, with a median near **1h02**; Wave 92 was an outlier). The Wave 93 complete build/audit gate took about 13m20.

The synchronized checkpoint has **945 modules, 675 audits, 874 aggregate imports, 1,137 artifacts, 2,124 unique integrated probes, 12,821 permitted axiom groups and 45 unique axiom-free declarations**. The source/audit scope is `WAVE93.md` and `verification/wave93-targeted-pass.json`. `thm:main`, `MainMomentStatement`, conditional QIP and `qip` remain unproved. At that historical checkpoint, Wave 94 was in progress and did not count as completed integration merely because some member submissions were accepted.

The first five-wave report uses the previously itemised broad **approximately 40% native-proof effort** estimate, with an honest 30–50% range, excluding cited external results in DKKLM/DCHLRR, Ray–Spinka, Whitt and Mikhlin/CCW. It is not a module-count ratio and is not defeasible proof progress until downstream physical statistics/response/bracket/tightness gates are built. No tighter ETA is warranted yet. If the observed integration cadence persists, the next five-wave checkpoint takes about ten hours. A very rough planning range of **3–7 days of sustained similar campaign intensity** assumes that native solution mechanisms emerge along the main sequence; this is **not a firm forecast**, with substantially longer or unbounded research time possible if small-mass response, changing-cell statistics or continuous covariation remain blocked. The next checkpoint should revisit this with another five-wave throughput window rather than treating it as fixed.

## Additional external-source check during this checkpoint

A fresh public-code lookup gave no results. The immutable source receipts were then checked directly, initially using the shorter path in `ACCELERATION_PLAYBOOK.md` (404), followed by the full path already present in `PUBLIC_REUSE_RECEIPTS.md`. At `cgarryZA/LevyStochCalc` commit `59d2f3a8da3b6bb807e595b26721177099622dc3`, `LevyStochCalc/Martingale/SquareCompensator.lean` contains the set-integral square compensation proof `martingale_sq_sub_of_setIntegral`, along with its two martingale-increment helpers; the revision's `LICENSE` is Apache 2.0. The public source is:

- https://github.com/cgarryZA/LevyStochCalc/blob/59d2f3a8da3b6bb807e595b26721177099622dc3/LevyStochCalc/Martingale/SquareCompensator.lean
- https://github.com/cgarryZA/LevyStochCalc/blob/59d2f3a8da3b6bb807e595b26721177099622dc3/LICENSE

It proves conditional square compensation only from a **supplied** strongly adapted and integrable process `A`, pointwise `MemLp` conditions, and the full past-event integral identity. It does not construct that physical candidate, remove the projected current/unfinished correction, establish common conditional-expectation versions, or prove normalization/bracket convergence. Hence the source mechanism is a potentially recyclable adapter; it is not a substitute for Wave 94 direction B or the physical response. The shorter playbook path was corrected to the full path, but no source import was made from this inspection alone. A future port would need native re-elaboration against the pinned root and explicit non-duplication with the existing native compensation APIs.

## Source scout for the next finite-cell work order

At `nitromannitol/Percolation-Cluster-Homogenization`, immutable revision
`14d0d209af3261da9a24da0e3f41426c69237885`, the file
`PercolationClusterHomogenization/Proofs/Cluster/SobolevFold.lean` was re-read
as a complete public primary source. Its useful definitions/proofs are
`foldCoord`, `IntegerCube.triple`, `IntegerCube.fold`, `fold_of_mem`,
triple-vertex membership and neighbor preservation,
`card_fold_fiber_le` (at most `3^d` points), and `sum_fold_le` for any
nonnegative real function. The cutoff is one on the original cube, is in
`[0,1]` on the triple cube, vanishes when an edge leads outside, and changes by
at most `1/n` on a lattice edge. No compatibility theorem for the native weighted
boundary norms was inferred.

The same revision's `LICENSE` was read: Apache License 2.0. Its
`lean-toolchain` is `leanprover/lean4:v4.32.0`, whereas this project remains at
Lean 4.33.1. Any adaptation is new native code/re-elaboration here, with no
foreign OLean. The cubic geometric theorem gives at most `3²=9` in two
dimensions, but **does not itself** install the SquareIce joined-cell edge
weights, endpoint half-weights, solenoidal convention, offset datum or cell
inner products. A future proof must instantiate those explicitly, calculate
the weighted boundary conventions and then prove what sampling the folded
function, energy and waves does to the actual cell. In particular a free
Euclidean triple cube cannot be relabelled as a weighted physical joined cell
merely to manufacture the constant nine.

This is a candidate for one genuinely new downstream finite-cell mechanism.
It is not admission of Moser iteration, regularity at changing random scales,
nonperiodic small-mass response, normalized covariation or the QIP. If the
native weights do not support it, the exact obstruction must be recorded
rather than hiding them in a hypothesis. If adapted, provenance and full
attribution belong in the single `SquareIce/THIRD_PARTY_NOTICES.md` file.

Primary references:

- https://github.com/nitromannitol/Percolation-Cluster-Homogenization/blob/14d0d209af3261da9a24da0e3f41426c69237885/PercolationClusterHomogenization/Proofs/Cluster/SobolevFold.lean
- https://github.com/nitromannitol/Percolation-Cluster-Homogenization/blob/14d0d209af3261da9a24da0e3f41426c69237885/LICENSE
- https://github.com/nitromannitol/Percolation-Cluster-Homogenization/blob/14d0d209af3261da9a24da0e3f41426c69237885/lean-toolchain

## Completed Wave 94 review and checkpoint

Wave 94 was integrated after six accepted bounded submissions and two
coordinator-reviewed and freshly reproduced late artifacts. Gate result:
`BUILD_960.log` and `verification/run-960.log`, both completed successfully.
**960 modules / 683 audits / 889 aggregate imports / 1,152 artifacts**,
**2,260 unique integrated probes / 13,093 permitted axiom groups**, and
**45 unique axiom-free declarations**. All 136 new declarations have permitted
axiom reports exactly; none adds an axiom-free declaration beyond the earlier
count. This is incremental compilation/verification against baseline cache,
not an empty rebuild.

The signed projected-current cancellation is meaningful native diagonal
compensation, not physical residual negligibility. Explicit reconstruction
still has a single-axis counterexample, so newer work must use appropriate
observations or a completed interface. Off-diagonal residual and scaled
bracket convergence remain open. The reflected fold scout above is a
candidate for downstream weighted-cell work, not a completed licence/source
integration or Moser theorem. No new per-package licence file is needed:
the user's single-file `SquareIce/THIRD_PARTY_NOTICES.md` consolidation is
already in place and every exact original licence text remains there.

The previous rough native-effort estimate (about 40%, range 30–50%, excluding
cited external results) is deliberately retained until the first five-wave
period after Wave 98. It is not automatically incremented by declaration count.
The next checkpoint should compare genuine movement in small-mass response,
changing-field statistics and normalized covariation against actual elapsed
wave duration. There is no fixed remaining completion date on the strength of
this Wave 94 phase alone.

## Second reported interval: Waves 94–98 (Wave 93 → Wave 98)

The fetched connected repository before synchronization was
`2015c5f52e07f54fc569500fc677aaa25eee7c57`. The verified local Wave 98
mathematical integration was
`bbd517608f736706c73dd3ecd6b3dba69c2aac1a`. Local ancestry was checked with
`git merge-base --is-ancestor omm/main HEAD`; the exact fast-forward interval
was:

```text
2015c5f52e07f54fc569500fc677aaa25eee7c57  Wave 93 remote receipt
fe66702                                  Wave 94 integration
54f912b5fbf56facf1f8a5211ffe8054e6202902  Wave 95 integration
e0d4f459b7b3b514f9b3f06d26d9164d91f429f4  Wave 96 integration
58a2cd9d33a17e29ceafc8e70642c9c38f032f6a  Wave 97 integration
bbd517608f736706c73dd3ecd6b3dba69c2aac1a  Wave 98 integration
```

The unforced push of the exact Wave 98 commit succeeded. A subsequent fresh
`github_fetch` of `main` returned
`bbd517608f736706c73dd3ecd6b3dba69c2aac1a`, establishing the remote readback
rather than relying on the local status display.

The final cache-assisted complete gate, reported in `WAVE98.md`,
`BUILD_1018.log` and `verification/run-1018.log`, has **1018 modules, 715
registered audits, 947 aggregate imports, 1,210 artifacts, 2,928 unique
integrated probes, 14,421 permitted axiom groups and 49 unique axiom-free
declarations**. It completed in 945.320 seconds against verified local caches,
not from an empty rebuild. Only `propext`, `Classical.choice` and `Quot.sound`
occur in the audited declarations.

Wave 98 has **five accepted bounded directions**: H lag-sensitive corridor
control, F non-summable singular approximation, D exact flat-family radius
statistics, A polarized terminal covariance, and E periodic augmented spectra.
The three useful G/B/C directions ended abandoned; their stopped-covariation,
bounded-covariant full-field and prefix-collision artifacts were separately
reviewed and independently replayed by the coordinator, and are not counted as
board acceptances. Their exact scopes and non-claims are in `WAVE98.md`.

The principal blockers are unchanged: literal quenched `qip` and conditional
QIP; physical cutoff transverse-energy/original-height `qhcomp` identification;
cumulative nonperiodic spectra, corrected-mass comparison and physical
small-mass response; the corrected-moment and residual limits consumed by the
new covariance theorem; physical changing-process statistics including
small-$\nu$; a common normalized natural covariation; maximal-path/Aldous/$J_1$
tightness and corrector removal; and the final unconditional `thm:main` /
`MainMomentStatement`. `QipMainMomentAssembly` remains conditional on explicit
scale and covariance inputs.

The rough native-work estimate remains **approximately 40%, with a broad
30–50% range**, excluding the cited external inputs. This is subjective
work-package planning, not a measured fraction of a proof. The broad **3–7 days
of sustained similar campaign intensity** remains a conditional planning range
only if genuinely new native mechanisms appear along the critical sequence;
substantially longer or unbounded research time is possible, especially for the
small-mass/spectral/response step and changing-cell statistics. This checkpoint
does not justify tightening that range.
