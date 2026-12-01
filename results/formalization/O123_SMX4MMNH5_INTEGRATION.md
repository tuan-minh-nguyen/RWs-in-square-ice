# O3 cutoff energy and boundary-flux integration

## Installed results

- `O3CutoffEnergyComparison.lean` and strengthened audit, plus new literal
  `O3CutoffEnergyComparisonClient` (imported by `SquareIce.lean`).
- `O3BoundaryFlux.lean`, proof-only repaired `O3TelescopingPairing.lean`,
  strengthened `O3BoundaryFluxAudit.lean`, and new literal
  `O3BoundaryFluxClient` (imported by `SquareIce.lean`).

Both new audits were already registered by name; no duplicate registration was
added. Exact hashes are in `O123_SMX4MMNH5_ACCEPTED.sha256`.

## Replay and checked scope

Independent replay used current integrated base `3632a3104650bf9624577ae94d07adaff6e99a63`.
Only the expected-commit guard in private harness copies was advanced from
the member base to that current base; candidate source bytes and canonical
hashes/statuses before/after were unchanged. Initial harness placement/recursion
and missing-scanner failures were corrected and are not reported as Lean proof
errors. Both final passes completed with warnings fatal and no diagnostics.

For cutoff energy, the terminal equality now uses explicit per-tile congruence,
`Finset.sum_add_distrib`, scalar factoring for 2/8/E, and
`sum_tileLocalizedEdgeEnergy`. Exact 2/8/(32r/L) constants are unchanged. All
20 target declarations (11 public, eight generated, one canonical-private)
have allowed axiom checks. A 12-example client includes the actual dual-gap
application with exactly `T ≤ 2B + 8D + (32r/L)S`.

BoundaryFlux has explicit endpoint/support identities, correct horizontal and
vertical index and incident-face treatment, exact scalar distribution before
`sum_tileNormSq`, and the same global coefficient 16. Its 33 target
declarations and all six Telescoping declarations use only permitted axioms.
Seven literal downstream examples pass.

## Required fidelity boundaries

The polynomial cutoff remains limited to the alternative single-scale product
and energy route. It has zero boundary values, mean one, bounds and local
comparison estimates, but not the paper's `L/4`-distance support property at
lines 2097-2099. No hidden support premise was introduced here.

The boundary estimate is the **global weighted sum**, not a verbatim per-tile
`Q+` result. It is nevertheless a genuine summed consequence for `celbd`: the
accepted tile mass and exact edge ownership replace an explicit Q+ bounded
overlap proof, and multiplying by `s⁻¹` under `0<ν≤s` yields
`16*r⁻¹*ν*(1+H/ν)²*‖F‖²` using `s⁻¹H²≤ν(1+H/ν)²`.
The distinct local and global fields are not silently identified. Neither the
alternative single-scale route's avoidance of a flux-mean comparison nor the
literal per-tile Q+ estimate is claimed to originate here.

`O3SingleScaleLocalized` was separately diagnosed by the upstream member as
failing with parser/multiplier/linter errors; it is not part of this accepted
package. Full HLFET, subsequent localized/expectation/scalar assembly and full
O1/O2/O3/QIP/MainMomentStatement/thm:main remain open.
