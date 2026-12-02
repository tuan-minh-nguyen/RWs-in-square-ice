# SMX60WLFY m3 integration — exterior seeds and side-cell geometry

Parent: `7f96682574efc0a116174be2fec02332f76f2c8c`.
The eighth accepted package adds four Lean modules and one dynamic audit. It
resolves deterministic exterior dependencies, not the whole exterior-parent
package or O1.

## Mathematical scope

`ExteriorBoundarySeed` selects a rightmost actual bounded-component face and an
explicit northeast outside cell with a zero-form escape to the native exterior
anchor. The corresponding dual-interface graph edge is genuine. Both even
native potentials are zero; the inside odd face has potential equal to the
exterior sign and nonzero. `canonicalExteriorInterfaceSeed` and the direct
potential-reconstruction consumer preserve the native component formulation.

`ExteriorBoundarySeedMeasurability` shows a rooted exterior certificate exists
exactly when the rooted component is finite. The certificate persists on an
explicit arrow cylinder by zero-form induction and is measurable; its potential
identities retain the `componentPotential` conventions rather than relying on
component equality alone.

`PlanarOddComponent` tiles the plane with closed odd diamonds, classifies all
diagonal and axial contacts through actual open steps, proves closedness of the
embedded agreement graph, separates open carriers and obtains the exact
discrete/planar component equivalence at odd faces.

`PlanarExternalSideCells` forces one side from segment closure, uses the
exterior/filled-closure approximation to exclude both, and derives the exact
`oddCellCut`. The direct native consumer therefore proves that a literal
northeast planar external edge belongs to the component's actual dual-interface
graph, not merely its support. Independent component root/side-cell parameters
avoid the rejected tautological client.

Not proved: arbitrary-orientation transport, whole exterior/hole cycle ordering,
a general external Jordan circuit or parent tree, consecutive parent sign
reversal, common-law E4/E5/radius inputs, O1/O2/O3, QIP or thm:main.

## Verification

`SMX60WLFY_M3_COORDINATOR_REPLAY.log` independently reruns the entire package
from `/`: direct base/package hashes, forbidden and missing-input scans, all
four fresh canonical warning-fatal builds, assigned-base aggregate compatibility
and protected-base checks. The complete audit has **193 full signatures**
(67+11+62+53), with permitted axioms only and no omitted metadata/private entries.

`BUILD_SMX60WLFY_M3_TARGETED.log` freshly elaborates the four modules and
umbrella. The full campaign checkpoint now has **2,052 modules** and **1,291
unique registered audits**; the new audit passes independently. This is a
cache-assisted targeted checkpoint, not a cold or full registry gate.
