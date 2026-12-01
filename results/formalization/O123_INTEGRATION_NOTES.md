# O1/O2/O3 current proof-repair integration

Base: `ef55e3e522163906b1e2c8bc32e4d3d4c7529f5d`.

## Changes and checked evidence

This change carries statement-preserving repairs to the O3 finite-cell and
Neumann chain, plus previously reviewed O3/native repair merges. In particular:
`O3CellNeumann`, `O3CycleError`, `O3RectPartition`, `O3RectRestriction`,
`O3TileDualComparison`, `O3CellNeumannHessian`, `O3ContractionAssembly`, and
`O3TileFluxMoment`. The independent audits strengthen full-signature,
public/generated, canonical-private and axiom checks, with only
`propext`, `Classical.choice` and `Quot.sound` permitted.

Each reviewed source/audit package was freshly reproduced with warnings fatal in
private canonical-relative overlays, with unchanged canonical inputs and regular
private artifacts. Notable inventories: Neumann 25, CycleError 10,
RectPartition 104 (98 public/generated + 6 private), RectRestriction 18,
Hessian 44, TileDualComparison 17, ContractionAssembly 6 and TileFlux 3.
These are focused source/audit certificates, not a completed O1/O2/O3 release.

HLFET scheduling was used with two workers and memory-aware admission; the
executor's 18 tests passed. Its measured first segment used 241% CPU instead of
133% for the earlier serial schedule, with lower peak memory. Full-registry
safe batching and closure-cache support are documented but did not serve as a
passing green gate.

## Current boundaries

The isolated full HLFET baseline is **not green**. The latest checked failure
was `O3TileOscillation`. The build caches 1,119 valid modules out of 1,812,
and the registry contains 1,167 audits. A later normalizedCellCoarse definitional-
equality timeout remains open. The current O3TileOscillation and
O3NormalizedFluxExpectation repairs are still in progress and are not included
in this change as accepted source.

O1 and O2 have draft work but no accepted, complete native package yet. There
are 45 Lean files under `development/` to promote to corresponding SquareIce
subtrees after the genuine remaining proofs are complete. Do not remove that
directory before promotion and complete verification. No qip,
MainMomentStatement, thm:main or O1/O2/O3 completion is claimed.

Exact source/audit hashes are in `O123_FORMALISATION_REPAIRS.sha256`.
