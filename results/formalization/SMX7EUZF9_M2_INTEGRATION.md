# SMX7EUZF9 m2 integration — completed two-circuit localization

Parent: `40718424a579f5093d668d94194492a56138f3ee`. O4 is untouched.

## Exact bounded mathematics

`Analysis/O2NativeCelwideTwoCircuitLocalizationClosed` closes the geometric
localization step at main.tex 2720–2724.

`native_manuscript_shell_lower_certificate` upgrades a supplied component with
unequal endpoint potentials, and
`exists_native_manuscript_shell_lower_certificate` produces the component from
all-component finiteness and the literal `ManuscriptNestedSignedCircuits`.
Given opposite signs, inner/outer vertices and `16≤A`, it proves simultaneously:
inner value `2*c` (raw seed sign preserved), outer value zero, the same `2*c`
at seed, representative membership in the outer bounded Jordan interior,
`Q_{A-2}⊂dualFill`, and `A<dualRadius≤128A`.

The proof propagates potentials through signed diagonals, uses exhaustive
external circuits and odd side cells to force exterior Jordan nesting, and
proves enclosing circuits have zero potential. If the representative is
outside a signed circuit, winding/first-circuit-hit arguments give constancy on
its bounded interior without assuming any connectivity theorem. Explicit
Manhattan chains then put every smaller centred box inside the annular circuit.

No m1-connectivity, `radius_mem_shell`, probability, smallness or positive-two
sign normalization is assumed. This is a localization result, not the
un-averaged shell second moment, `celwide.variance`, QIP or main theorem.

## Reproduction and root integration

`SMX7EUZF9_M2_COORDINATOR_REPLAY.log` exits 0 in 13.19 s, with warning-fatal
fresh source/client/fullSquareIce client, forbidden scans clean and a complete
**67-entry** audit (16 public/generated, 51 private, no metadata gaps). Only
`propext`, `Classical.choice` and `Quot.sound` occur.

`BUILD_SMX7EUZF9_M2_TARGETED.log` freshly elaborates source, client and
umbrella: **2,232 modules**, three fresh elaborations, exit 0 in 9.89 s and
7,533,808 KiB peak RSS with dependency-aware caches.

`verification/run-SMX7EUZF9-m2-targeted.log` passes **1 of 1,373 unique
registered audits**, scans all **2,232 sources**, and confirms the complete
67-entry inventory with only those permitted axioms. This is a targeted
cache-assisted check, not a new full registry or hosted CI.
