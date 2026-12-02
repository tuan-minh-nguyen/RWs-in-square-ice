import SquareIce.TorusLimit.AdaptivePolarFibreSupportRepair
import SquareIce.TorusLimit.AdaptivePolarFibreSupportObstruction

set_option warningAsError true

/-!
# Native finite client of the support-repair interface

On the accepted period-32 protective geometry, the canonical lift of the
universal environment event is precisely the square-ice support on the full
polar fibre.  Its measure therefore agrees with that of the raw fibre.  At the
same time, removing the support intersection makes the set identity false by
the explicit auxiliary-edge flip.  This is a client of the support transport,
not a highest-path or protective-decrement instance.
-/

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory Set
open SquareIce Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre.SupportRepair.FiniteApplicability

open SquareIce.TorusLimit
open SquareIce.TorusLimit.DKKLMAuxiliary
open InfiniteVolume ProjectedSignedLaw
open SquareIce.TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit
open SquareIce.TorusLimit.DKKLMAuxiliary.ProtectiveFiniteFibre
open SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre
open SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre.SupportBoundary

noncomputable section

/-- The universal canonical lift selects exactly the charged part of the actual
period-32 exterior fibre. -/
theorem finite_fibre_inter_lift_univ_eq_support :
    polarExteriorFibre outerDomain finiteState ∩
        lift (L := 32) false Set.univ =
      polarExteriorFibre outerDomain finiteState ∩
        (zeroWindingPMF 32 1 le_rfl).support := by
  let e := zeroWindingExteriorFiberEquiv outerDomain false finiteEnvironment
  ext b
  constructor
  · rintro ⟨hbF, η, hη, rfl⟩
    exact ⟨hbF, mem_support_of_mem_lift (show squareIceAuxiliaryState (η, false) ∈
      lift (L := 32) false Set.univ from ⟨η, hη, rfl⟩)⟩
  · rintro ⟨hbF, hbs⟩
    refine ⟨hbF, ?_⟩
    let η := e.symm ⟨b, hbF, hbs⟩
    have heq := e.apply_symm_apply ⟨b, hbF, hbs⟩
    refine ⟨η.1, Set.mem_univ _, ?_⟩
    exact congrArg Subtype.val heq

/-- The corrected support-restricted lift has exactly the raw fibre's actual
square-ice measure. -/
theorem finite_measureReal_fibre_inter_lift_univ :
    (zeroWindingPMF 32 1 le_rfl).toMeasure.real
        (polarExteriorFibre outerDomain finiteState ∩
          lift (L := 32) false Set.univ) =
      (zeroWindingPMF 32 1 le_rfl).toMeasure.real
        (polarExteriorFibre outerDomain finiteState) := by
  rw [finite_fibre_inter_lift_univ_eq_support]
  exact measureReal_inter_support_eq (zeroWindingPMF 32 1 le_rfl)
    (polarExteriorFibre outerDomain finiteState)

/-- The raw identity which would result from dropping the support restriction
is false even for the universal environment event. -/
theorem finite_raw_fibre_ne_lift_univ :
    polarExteriorFibre outerDomain finiteState ≠
      polarExteriorFibre outerDomain finiteState ∩
        lift (L := 32) false Set.univ :=
  finite_fibre_ne_fibre_inter_lift Set.univ

/-- A single actual configuration simultaneously certifies the support-aware
identity and the raw obstruction. -/
theorem finite_support_repair_client :
    (polarExteriorFibre outerDomain finiteState ∩
        lift (L := 32) false Set.univ =
      polarExteriorFibre outerDomain finiteState ∩
        (zeroWindingPMF 32 1 le_rfl).support) ∧
    polarExteriorFibre outerDomain finiteState ≠
      polarExteriorFibre outerDomain finiteState ∩
        lift (L := 32) false Set.univ :=
  ⟨finite_fibre_inter_lift_univ_eq_support, finite_raw_fibre_ne_lift_univ⟩

end

end SquareIce.TorusLimit.DKKLMAuxiliary.SquareIceAdaptivePolarFibre.SupportRepair.FiniteApplicability
