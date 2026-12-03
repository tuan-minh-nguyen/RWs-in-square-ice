# SMX7BBGHI m1 bounded localization salvage — discrete bridge still open

Parent: `0e48ab67b154492c2314d1aeb46bcab9c0fcc2ba` (with fully verified
earlier mathematical inputs). The m1 worker ended without completing component
localization. This is a coordinator-reviewed bounded salvage, not an accepted
m1 solution or any `celwide.variance` claim.

## Reused and independently checked geometry

`Analysis/O2NativeCelwideTwoCircuitLocalization` defines the literal separated
inner `(A,4A)` and outer `(8A,32A)` circuit event and produces an actual
component with unequal endpoint potentials. It proves the exact even-face
alternative: inner `2*c`, outer zero, or inner zero, outer `2*c`, without
silently normalizing the seed sign to positive two.

The module constructs incident circuit diagonals and odd side cells, proves
exact Jordan separation of those cells, and packages exhaustive external
cycles with component/nonzero-potential membership and potential vanishing on
cycle support. It proves the outer `dualFill` inclusion in the circuit's face
box, `dualRadius≤1+2R`, and hence the `R=32A` bound `r≤128A` for positive `A`.
The native dual fill is deliberately not identified with the continuum filled
region.

These are real manuscript ingredients. Not proved are disambiguation of the
first alternative, nonzero centre/inner values, zero outer value from the
literal event alone, representative interior membership, the inner-box Fill
inclusion, or lower radius. The attempted route needs **discrete
nearest-neighbour face paths inside a Jordan circuit and from its exterior to
infinity**. Continuous winding separation and propagation along an already
supplied path do not prove that discrete connectivity result.

## Verification

`SMX7BBGHI_M1_COORDINATOR_REPLAY.log` independently reruns the member script:
exit 0 in 10.70 s, fresh source/client, forbidden scans clean, and a complete
**90-entry** dynamic audit with two explicitly recorded metadata-only
artifacts. Only `propext`, `Classical.choice` and `Quot.sound` occur.

At integration, `import SquareIce` was replaced by explicit dependencies to
avoid a cycle; no declaration was weakened. `BUILD_SMX7BBGHI_M1_SALVAGE_TARGETED.log`
freshly elaborates source, client and umbrella: **2,223 modules**, three fresh
elaborations, exit 0 in 8.90 s and 7,507,068 KiB peak RSS.

`verification/run-SMX7BBGHI-m1-salvage-targeted.log` passes **1 of 1,369
registered audits**, scans all **2,223 sources**, and confirms the same 90-entry
inventory with only the permitted axioms. This is targeted cache-assisted
verification, not a complete gate or hosted CI.

The source/crossing probability and logarithmic assembly in
[SMX7BBGHI_INTEGRATION.md](SMX7BBGHI_INTEGRATION.md) remain conditional on the
unproved discrete localization and its shell-moment conversion.
