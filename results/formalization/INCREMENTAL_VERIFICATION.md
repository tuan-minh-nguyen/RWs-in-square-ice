# Incremental registry verification

## Scope

`verify_square_ice_additions_incremental.py` is an opt-in alternative to the
unchanged fresh-release verifier. It does not prove the paper's main theorem or
alter any Lean source, audit, statement, axiom policy, or batching whitelist.
Generated verification evidence is local under `.lake` or `.scratch`, not Git
content; this file records only the small reproducible summary.

## Measured A/B result

On the 2,503-module, 1,507-audit integration at `6e799668...`, using the pinned
Lean 4.33.1/Mathlib toolchain, two existing Lean slots, and identical sources:

| Run | Fresh audits | Reused audits | Audit Lean invocations | Wall time |
|---|---:|---:|---:|---:|
| Fresh baseline (`--no-reuse`) | 1,507 | 0 | 510 | 39:48.25 |
| Incremental revalidation | 0 | 1,507 | 0 | 35.51 s |

Both runs used 1,030 statically whitelisted audits in 33 bundles and 477
independent audits, with no bundle replay. Every run scans all 2,503 sources
and every output; only `propext`, `Classical.choice`, and `Quot.sound` occur.
The receipt records 510 execution groups and explicitly marks cached results
as not freshly elaborated. Two test-client builds and one legacy-development
build still run freshly on every invocation and are not hidden in the audit
process count. The unchanged full-release gate remains available separately.

There was no concurrency increase, dynamic-meta-command batch expansion,
heartbeat change, diagnostic suppression, or compacted-away declaration
coverage. Targeted A/B checks also covered a bundle, a dynamic pair, the
legacy overlay, and a test-client dependency, with byte-identical outputs to
the accepted preceding registry.

## Reuse invariant

An execution group is reused only when its ordered audits, source bytes,
transitive local import closure (including test clients and development),
regular nonempty artifact hashes (including modular companions), compiler,
packages, tools, work paths and effective environment match a complete prior
receipt. Accepted immutable Git heads must form an ancestry chain when they
differ. Missing or corrupted previous evidence disables reuse globally;
changed groups and any group needing independent fallback are freshly run.
The final hash snapshot rejects changes made during execution.

The historical release manifest did not include artifact hashes, so the first
run had to establish a fresh baseline. It was not retroactively presented as
an incremental hit. Reuse the existing integration workspace rather than
creating a new path for every wave: absolute work and environment paths are
part of the cache identity.

## Commands

From the project outer root, where `W` names the persistent integration
workspace:

```bash
W=.scratch/o1-dkklm-close-pair-integration
cd "$W"
python3 scripts/build_square_ice_parallel.py --root "$PWD" --jobs 2 --memory-mib 14336
python3 ../coordinator_dual_lean_slots.py \
  python3 scripts/verify_square_ice_additions_incremental.py --jobs 2 --batch-size 32
```

For a deliberate new full-fresh baseline, append `--no-reuse`. Targeted audit
selection uses repeated `--audit NAME` flags. Regression tests run without
Lean:

```bash
python3 scripts/test_square_ice_incremental_driver.py
```

Seventeen counterexample tests cover artifact mutation/deletion, empty or
symlinked modular companions, transitive and private-name changes, test-client
dependencies, corrupted logs and receipts, forbidden axioms, new/changed
execution groups, fallback, environment changes, Git provenance, and explicit
fresh/reused accounting.

## Publication policy

`.lake`, `.scratch`, `.ultramath`, raw audit logs, XZ transcripts, generated
verification manifests and archive JSON are not release sources. Keep compact
statements/reports in Git; reproduce or preserve large evidence locally and in
time-limited CI artifacts instead of committing it.
