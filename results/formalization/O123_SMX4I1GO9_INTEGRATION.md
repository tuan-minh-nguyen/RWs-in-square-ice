# O3 oscillation and normalized-flux installation checkpoint

## State preserved

- Remote `main` was fetched before installation: `40e4e3e0a4864861c85c0e4225175f1f7300ded0`, `up_to_date`.
- The ordinary project root remains at `c6b690a7ab05367b744d1b2ad9e20ddd9f720b76`; its uncommitted work was not changed, reverted, staged or committed by this O3 installation.
- The isolated branch/worktree `.scratch/o123-current` now has commit `2fe0d9c512408a14b114fcff22cc7bd3f134285c`, pushed to `o3-formalisation-repairs`. This is not a push to `main`.
- The accepted `O3TileOscillation` and `O3NormalizedFluxExpectation` repairs are both installed. The latter was pending at handoff and was copied byte-for-byte from the accepted `smx4i1go9/m2` candidate after asserting the old canonical hash and accepted candidate hash.

The commit contains the two source repairs, the registered tile-oscillation audit,
its downstream client and umbrella import, and the already-built namespace/import
repair in `CellLocalEnergyMoments`. Exact source/audit hashes are in
`O123_SMX4I1GO9_ACCEPTED.sha256`.

## Bounded checked evidence

The accepted submissions were reviewed and their private reproductions passed before
this checkpoint. Their scopes are not expanded here:

- Tile oscillation: all 14 original theorem signatures and `centeredEdge` unchanged;
  explicit normalized endpoint, product-sum and trapezoidal half/quarter identities;
  working downstream client; full generated audit, including private declarations.
- Normalized flux: application and operator norm unchanged via the specialized
  `Module.End.toContinuousLinearMap` conversion; exact measures, constants and the
  `2 * opNorm^2` factor retained; no heartbeat increase or statement weakening.

After installation, the exact installed source and registered public audit were rebuilt
from source with warnings fatal in a private artifact overlay. The accepted
`O3TileDualComparison` and `O3TileFluxMoment` dependencies were built first, as in the
accepted reproduction. All 11 registered declaration audits report only `propext`,
`Classical.choice` and `Quot.sound`. No `sorry`, `admit`, custom `axiom`,
`native_decide`, `unsafe` or `opaque` occurs in the installed source. The five accepted
source/audit hashes then passed `sha256sum --check`.

See `O123_SMX4I1GO9_INSTALL_CHECK_WITH_DEPS.log`. The initial direct installation check
is retained in `O123_SMX4I1GO9_INSTALL_CHECK.log`: it did not elaborate the module
because the baseline cache had no `O3TileFluxMoment.olean`. It is a missing-cache
record, not a proof failure.

## What is still open

The complete isolated build has **not** passed. The latest full HLFET result is
`BASE_BUILD_COMPLETE status=2`, with `O3ActualCellPoincare` the direct failure. A live
`smx4j8o0b/m1` candidate now reports focused two-pass success and preserves all four
original theorem signatures; it remains awaiting submission and independent acceptance
at this checkpoint. A coordinator replay attempted while that member was replaying the
same directory failed from an output-directory race and is not evidence about the proof.
Only a post-submission, nonoverlapping reproduction can close that review.

O1/O2, the remaining O3 single-scale/cutoff assembly, the common intended law, physical
response, `qip`, `MainMomentStatement` and `thm:main` remain unproved. Focused module
success is not completion of O3 or the paper. The 45 development Lean files still await
the directive's final promotion, full build and audit gate. O4 remains suspended and
untouched.
