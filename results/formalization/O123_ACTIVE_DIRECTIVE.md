# Active O1/O2/O3 directive

The user's current explicit instruction is:

> now stop working on O4 until I ask, your task is only work on O1, O2, O3. regularly sync/fetch with github in each swarm. Remember this.

Operational meaning:

1. Do not resume, extend, integrate, audit, or review O4 until the user explicitly asks. The stopped `smx4d7bqq` remains stopped and no O4 successor is running.
2. Work only on O1, O2 and O3. Preserve the suspended O4 working tree rather than deleting or reverting it; use an isolated current-main worktree for new proof work.
3. **Before every swarm, without exception**, including proof-repair,
   verification and small exploratory runs, fetch `main` with `github_fetch`
   first and record the returned 40-character commit. Do not launch first and
   fetch afterwards. Fetch again regularly during the run and before any
   synchronization or integration. Do not confuse `github_status`'s local HEAD
   with remote state.
4. Use `github_fetch`, not credentialed shell `git pull`. Fetching does not modify working files. Inspect overlaps before merging; never discard uncommitted work.
5. Every swarm task must repeat these synchronization requirements. If a member lacks `github_fetch`, it must report that fact and request a coordinator fetch rather than claiming a fresh remote check.

Initial O1/O2/O3 base for this directive: `ef55e3e522163906b1e2c8bc32e4d3d4c7529f5d`,
confirmed with `github_fetch main` before launch. Local project HEAD `c6b690a7…` and its uncommitted O4 work are not the remote base and are not being silently merged into the isolated O1/O2/O3 worktree.

## Build/verification throughput adopted for O1/O2/O3

Use the existing tested HLFET builder for coordinator-owned whole-tree builds:
`build_square_ice_parallel.py --jobs 2 --memory-mib 14336`, not competing
per-member serial whole-tree builds. Members use only targeted private builds.
Use `verify_square_ice_additions_batched.py --jobs 2 --batch-size 32` for the
full registered audit gate, with a read-only reference log directory when
available; reference comparisons and new-audit elaboration remain mandatory.
Use `verify_square_ice_additions_cached.py` only for subsequent development
runs on the exact same tree. See `O123_PERFORMANCE.md` for measurements and
limitations. Parallelism never changes statement, audit or axiom requirements.

## Final development-folder integration requirement

The user has additionally instructed: once O1, O2 and O3 are complete, remove
`development/`; the files in that folder must be integrated into the main
project.

Required completion sequence:

1. Inventory every O1/O2/O3 source, test/client and provenance file currently
   under `development/` on the then-current GitHub main, including pending O2
   modules, and map their declarations to permanent modules in the appropriate
   corresponding `SquareIce` subtrees (for example, analysis modules under
   `SquareIce/Analysis`) and registered independent audits under
   `tests/square_ice`. Do not place these modules indiscriminately in the
   repository root. Do not confuse a development-only compile with integration
   into the corresponding project folders or leave the only checked copy in a
   draft directory.
2. Integrate those results into the ordinary project tree and import graph.
   Preserve all names/statements, dependencies and proof coverage; avoid duplicate
   ownership or declaration-name collisions.
3. Fetch `main`, assess overlaps, then run the complete project build and full
   registered audit/source scan, including all newly promoted declarations.
4. Only after that gate passes, remove the `development/` directory whose contents
   have been promoted. Do not delete it while pending build work is in progress
   or while it contains the only source/proof copies. Record the integration
   manifest, exact fetch and final verification results.
