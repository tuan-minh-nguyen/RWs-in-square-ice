import SquareIce.TorusLimit.SeedIndexedPhysicalRepairNonvacuity
import SquareIce.TorusLimit.CanonicalSeedIndexedNestingObstructionClient

/-!
# Charged-orbit non-vacuity of the physical repair

The same stationary finite-orbit law on which every canonical seed-complete
`hX` fails supports the complete physical regression event, using the exact
same canonical external-boundary records. This tests the repaired interface;
it does not identify the orbit with the intended balanced full-plane limit.
-/

set_option warningAsError true
set_option autoImplicit false

open scoped ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Classical
open SquareIce SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.AEActualBandData
open SquareIce.TorusLimit SquareIce.TorusLimit.O1PhysicalNesting
open SquareIce.FiniteOrbitExample
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client

namespace SquareIce.TorusLimit.SeedIndexedPhysicalRepairNonvacuity.ChargedOrbitClient

open SquareIce.ComponentBandBridge.AEActualBandData.SeedIndexedObstructionClient

noncomputable section

/-- The repaired physical geometry and exact crossings hold almost surely for
the actual charged-orbit canonical external-boundary family. -/
theorem ae_chargedOrbit_physicalRepair :
    ∀ᵐ ω ∂FiniteOrbitExample.model.π,
      PhysicalCommonPlaneRegressionEvent FiniteOrbitExample.model orbitOddFiniteField
        (fun n => orbitCanonicalExternalBoundaries n) ω :=
  ae_physicalCommonPlaneRegressionEvent FiniteOrbitExample.model orbitOddFiniteField
    (fun n => orbitCanonicalExternalBoundaries n)

/-- The old seed-indexed canonical family remains impossible on precisely the
model supporting the repaired physical statement. -/
theorem no_chargedOrbit_seedIndexedFamily :
    ¬ ∀ n : ℕ, DKKLMFullPlaneInterface (orbitCanonicalExternalBoundaries n) :=
  no_orbit_DKKLMFullPlaneInterface_family
    (fun n => orbitCanonicalExternalBoundaries n)

/-- Joint non-vacuity: the repair is inhabited where the old premise fails. -/
theorem chargedOrbit_physical_repair_nonvacuous :
    (∀ᵐ ω ∂FiniteOrbitExample.model.π,
      PhysicalCommonPlaneRegressionEvent FiniteOrbitExample.model orbitOddFiniteField
        (fun n => orbitCanonicalExternalBoundaries n) ω) ∧
    ¬ ∀ n : ℕ, DKKLMFullPlaneInterface (orbitCanonicalExternalBoundaries n) :=
  ⟨ae_chargedOrbit_physicalRepair, no_chargedOrbit_seedIndexedFamily⟩

end
end SquareIce.TorusLimit.SeedIndexedPhysicalRepairNonvacuity.ChargedOrbitClient
