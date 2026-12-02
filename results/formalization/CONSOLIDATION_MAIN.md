# Main consolidation gate and preservation record

## Revision and scope

The verified mathematical source revision is
`d7ad3aa6eab8669666f9667babdf1cb843af235c`, a descendant of the recovery
checkpoint `e129bc5bcec2819e90ce02930fb5efd32080e7e2` and of the pre-
consolidation remote `main` revision
`40e4e3e0a4864861c85c0e4225175f1f7300ded0`.

The commit containing this record adds verification receipts and documentation
only; it does not change the Lean sources, audit sources, verifier registry or
dependency pins that passed the gate below. The integrated bounded fragments
are described precisely in [SMX5L6VQN_INTEGRATION.md](SMX5L6VQN_INTEGRATION.md).
This is not a claim that the manuscript, O1--O3, QIP, `MainMomentStatement`,
or `thm:main` is complete.

## Dependency and manuscript pins

* Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
* Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
* `lean-toolchain` SHA-256
  `3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71`.
* `lake-manifest.json` SHA-256
  `13443a4f7f6cd5ff256ad0a3e064e3b153a0c55d7090777bba25d3c2de27cf56`.
* `paper/main.tex` SHA-256
  `84b7ab36fa9f5f3a57cd8224d9e6e914bf9c80ec72ac6440dfc20361012dda63`.

No dependency was upgraded or changed.

## Final gate

`BUILD_CONSOLIDATION_MAIN_HLFET.log` and
`verification/run-CONSOLIDATION-SMX5L6VQN-full.log` record the complete gate at
`d7ad3aa`, with no tracked source or evidence changes during the run:

* **1,986 modules** valid for the dependency-aware exact cache keys;
* **1,251 registered audits** executed and passed;
* all **1,986 local Lean source files** scanned;
* only `propext`, `Classical.choice` and `Quot.sound` in audited declarations;
* **263 Lean invocations**, including reference replays and any fallback;
* **1,026 safe audits in 33 bundles** and **225 independent audits**, with no
  suspect bundle replayed;
* **864 reference-covered logs** byte-identical after **five** required
  independent replays;
* **387 additional fresh audits** without independent reference logs;
* elapsed verification time **27m21.58s** with two workers.

The build used matching exact cache entries. The six new modules had each also
been freshly elaborated in coordinator reproduction and in canonical targeted
builds. This is **not a cold or cache-free release assertion**.

`CONSOLIDATION_MAIN_FULL_VERIFICATION.sha256` has one entry for every one of the
1,251 audit logs. `sha256sum -c` was run from the consolidation worktree and
all 1,251 entries passed.

### Final full-log archive

| Field | Value |
|---|---|
| Raw path | `verification/run-CONSOLIDATION-SMX5L6VQN-full.log` |
| Raw bytes / lines | 150,307,964 / 1,981,170 |
| Raw SHA-256 | `cda2421c41e4dae4f6759c03854d72044c410d5fa01c7f79c26630fc4cc6dc79` |
| Compressed path | `verification/run-CONSOLIDATION-SMX5L6VQN-full.log.xz` |
| Compressed bytes | 2,067,840 |
| Compressed SHA-256 | `a5b391b0a7ecced19aa16d670eaac0ad8060d9b3384969167603500e6e6aa040` |

`xz -t` and a fresh decompressed SHA-256 comparison passed. The raw and
compressed values are also in
`verification/run-CONSOLIDATION-SMX5L6VQN-full.sha256`, and the extracted
terminal receipt is
`verification/run-CONSOLIDATION-SMX5L6VQN-full-summary.log`.

## Baseline recovery gate

The earlier complete gate at `e129bc5` independently passed **1,980 modules**
and **1,245 audits** in **26m56.33s**, with 257 Lean invocations, 1,026 audits
in 33 bundles, 219 independent audits, 864 reference-covered logs after five
independent replays, and 381 additional fresh audits. Its raw log
`verification/run-CONSOLIDATION-full.log` has 149,548,142 bytes, 1,971,667
lines and SHA-256
`9c0f3c74b7c67ef811454b9688e4fa59f30c9dd9c2c863eaf738b0ea6bfa529d`.
It is archived as `verification/run-CONSOLIDATION-e129bc5-full.log.xz`
(2,056,352 bytes, SHA-256
`5fe39a42d3dd0ea7abc693f9642c492f17b6a260b59a4dc92ead783bd617863c`).
Decompression was hash-checked. See
`verification/run-CONSOLIDATION-e129bc5-full.sha256`.

The older manifests `SMX5EUSZ9_FULL_VERIFICATION.sha256` (1,234),
`SMX5EUSZ9_LATE_FULL_VERIFICATION.sha256` (1,237),
`SMX5H1PPM_FULL_VERIFICATION.sha256` (1,242), and
`RECOVERED_SMX5H1PPM_FULL_VERIFICATION.sha256` (1,245) also passed when checked
from their own worktree, not from the repository root.

## Development and workspace preservation

`development/` remains present with **45 Lean files**. The machine-readable
[CONSOLIDATION_PRESERVATION.json](CONSOLIDATION_PRESERVATION.json) records:

* 36 byte-identical canonical/test replacements;
* nine individually reviewed repathed variants;
* 229 named declarations in those variants, with every development-only name
  mapped;
* 19 substantive reviewed source differences;
* 22 additional canonical declarations rather than lost source results.

Seven stale development variants deliberately fail independent elaboration;
the preservation result is not a claim that those old drafts verify. Their
repaired canonical replacements are the verified sources. The development
verifier is canonical-first and is not a substitute for independent review.

The suspended root O4 workspace was not reverted, stashed, reset, edited or
integrated. At this gate it still has **36 tracked modifications**, **639
untracked files**, and **120 untracked Lean files**. Other uncommitted and
suspended worktrees were likewise not promoted wholesale. In particular older
`NormalizedGridRateOneReturn`, `ConstantStreamCommonScale` and verifier drafts
were not allowed to overwrite newer canonical counterparts.

The two non-ancestor local checkpoints `checkpoint/main6-ci` and
`checkpoint/main6-with-ci-before-split` have only unique automation commits.
They are not missing mathematical packages; the candidate already has newer
workflow replacements, so those stale commits were not cherry-picked. Every
named earlier `o123-*` integration head and the remote
`o2-multiplier-transference` revision
`d2aeae954642747e8768d7a18b5daafe5fee6597` are ancestors of the consolidated
source history.

`development/` is not removed: actual mathematical completion, not a green
fragment-consolidation gate, is the prerequisite for that removal.

## Remaining mathematical obligations

The accepted new packages are bounded algebra, probability, finite-geometry
and scale-interface results. Among the obligations still open are:

1. the full original backward maximal estimate and `hback`, including
   positive-count control/all-strata assembly and the sharp bracket/drift
   budgets;
2. native band-current majorants and the remaining physical second-moment,
   residual, qjump/tightness/corrector-removal and FCLT/J1 assembly;
3. the nonperiodic mass-zero action, general singular discrete Mikhlin and
   augmented-action transference;
4. canonical torus limits, DKKLM component/nested geometry/arm inputs and the
   DCHLRR both-zero-winding height-variance input and conversion;
5. scale-uniform changing-cell/corrector estimates, complete qrate, celstart,
   celiso/celshort/celwide/celall and actual Gibbs/stationary-law inputs;
6. arbitrary-component external-boundary/Jordan results beyond the proved
   concrete radius-one circuit;
7. full qmom/qcur, QIP, `MainMomentStatement` and `thm:main`.

A successful module or registry build establishes the checked Lean fragments;
it does not by itself establish those remaining mathematical inputs.
