# Incremental registry verification

## Scope

`verify_square_ice_additions_incremental.py` is an opt-in alternative to the
unchanged fresh-release verifier, `verify_square_ice_additions_batched.py`.
It does not prove the paper's main theorem or alter a theorem statement, axiom
policy, or audit-batching whitelist. Generated evidence stays under `.lake`
or `.scratch`, not in Git.

## Measured v2 result

On the 2,505-source, 1,508-audit integration with the two new coherent modules,
using pinned Lean 4.33.1/Mathlib and two existing Lean slots:

| Run | Fresh audits | Reused audits | Audit Lean invocations | Wall time |
|---|---:|---:|---:|---:|
| Fresh format-v2 baseline | 1,508 | 0 | 510 | 44:14.81 |
| Exact unchanged revalidation | 0 | 1,508 | 0 | 44.37 s |

Both runs covered 1,031 statically whitelisted audits in 33 bundles and 477
independent audits, with no fallback replay. All 1,508 per-audit outputs were
byte-identical between the two runs: 316,033,410 bytes in total. The full
source/output scan permitted only `propext`, `Classical.choice`, and
`Quot.sound`.

Required test-client and legacy-development libraries still build afresh on
each invocation and are reported separately from the audit invocation count.
The revalidation is not a second fresh elaboration, nor evidence that changed
proofs can be checked without running Lean. No extra concurrency, dynamic-meta
batch widening, heartbeat change or diagnostic suppression was used.

## Format-v2 reuse invariant

An execution group is reused only with exact ordered membership, source bytes,
transitive local imports (including test clients and development modules),
regular nonempty artifact hashes (including modular companions), compiler,
packages, tools, work paths and effective environment matching a complete
prior receipt. Immutable Git heads must be ancestor-related. Previous receipts
and every cached log blob are revalidated; missing/corrupt evidence disables
reuse. Changed groups and independent fallback run fresh. A final snapshot
rejects changes made during execution.

In format 2, only the literal `AUDITS` assignment is excluded from
`registry_append_only_policy_hash`. Registry membership and ordered group
membership remain part of each group key. Parser mechanics, source/output and
axiom scans, error handling, environment logic and execution code remain
hashed. Thus adding one audit does not by itself invalidate unrelated old
execution groups, but a new or changed group is freshly elaborated.

Cache is stored under `.lake/build/square-ice-audit-cache-v2`. Neither v1 nor
v2 receipts were assumed compatible across a format change: the v2 baseline
above was a fresh run. Earlier v1 timings remain measurements of their own
1,507-audit registry, not substitutes for this checkpoint.

## Commands

From the outer project root, with `W` the persistent integration worktree:

```bash
W=.scratch/o1-dkklm-close-pair-integration
cd "$W"
python3 scripts/build_square_ice.py --incremental
python3 ../coordinator_dual_lean_slots.py \
  python3 scripts/verify_square_ice_additions_incremental.py \
  --jobs 2 --batch-size 32
```

For a deliberate new full-fresh baseline, append `--no-reuse`. Targeted audit
selection uses repeated `--audit NAME` flags. Reuse the same worktree: paths
and environment are part of the cache identity.

Regression tests run without Lean:

```bash
python3 scripts/test_square_ice_incremental_driver.py
```

All 18 tests pass. They cover artifact mutation/deletion, empty/symlinked
companions, transitive/private dependencies, test-client changes, corrupt logs
or receipts, forbidden axioms, new/changed groups, fallback, environment/Git
identity, and append-only registry policy versus logic edits.

Local reproduction evidence for this exact v2 measurement is under
`.scratch/o1-integration-resumed/`: full and cached logs, both receipts, and
per-audit SHA-256 records. These are not Git release sources.

## Measured registry-append case

Integrating the accepted finite-coordinate clopen modules appended one audit
and expanded the umbrella import. The resulting 2,507-source / 1,509-audit run
freshly elaborated 369 audits (the new one plus 368 affected old aggregate
audits), reused 1,140 unchanged audits, and made 21 audit invocations in
1:45.69. All 1,508 prior per-audit logs remained byte-identical. This is a
dependency-closure measurement, not a claim that registry appends always
require only one fresh audit.

Further integration reached 2,521 sources and 1,514 audits. That full gate
reused 1,140 audits, freshly elaborated 374, used 21 invocations and took
1:46.50. All 1,513 preceding logs remained byte-identical. The first audit
attempt correctly failed because an extracted source-statistics audit used
unqualified member-local names; the accepted repaired audit fully qualifies
all 26 declarations and was independently replayed. No failure is hidden in
these counts.

## Publication policy

`.lake`, `.scratch`, `.ultramath`, raw audit logs, XZ transcripts and generated
verification manifests are not release sources. Commit compact reproducible
reports and checked source files, preserving large evidence locally for
independent reproduction.
