import SquareIce.Components.ActualCircuitRectangleArcs
import SquareIce.TorusLimit.ChargedFrozenFibre

/-!
# Concrete clients of the circuit-arc crossing constructor

The accepted charged frozen height has explicit positive and negative diagonal
crossings.  Besides replaying their ordered assembly, we obtain the literal
nonzero `actualOrderedCrossingZ` conclusion on its full-plane environment.
No nested-circuit or annulus tail is asserted here.
-/

namespace SquareIce.OrderedRectangleCrossings

open TorusLimit
open TorusLimit.ChargedFrozenFibre
open TorusLimit.DKKLMAuxiliary.WindingNonMeasurability

/-- The concrete accepted diagonal paths satisfy the new two-crossing assembly. -/
theorem chargedHeight_hasOrderedCrossings_two_via_arcAssembly :
    HasOrderedCrossings periodicHeight 0 1 0 1 2 := by
  apply hasOrderedCrossings_two (zPlus := (1, 3)) (zMinus := (1, 1))
  · norm_num [crossingOrder]
  · exact chargedPlusPath_crosses
  · exact chargedMinusPath_crosses

/-- The literal charged full-plane environment has at least two crossings in
its east width-one rectangle at `t = 8`. -/
theorem chargedState_two_le_actualOrderedCrossingZ :
    2 ≤ actualOrderedCrossingZ (periodicLift chargedState.1) 0 8 0 := by
  apply two_le_actualOrderedCrossingZ (zPlus := (1, 3)) (zMinus := (1, 1))
  · norm_num [crossingOrder]
  · simpa [normalizedHeight_chargedState, crossingN] using chargedPlusPath_crosses
  · simpa [normalizedHeight_chargedState, crossingN] using chargedMinusPath_crosses

/-- Contiguous-infix extraction also recovers the concrete paths' disjointness. -/
theorem chargedPaths_disjoint_via_infix :
    chargedPlusPath.Disjoint chargedMinusPath := by
  apply disjoint_signedAgreementPath_infix_one_neg_one
    chargedPlusPath_signed chargedMinusPath_signed
  · simp
  · simp

end SquareIce.OrderedRectangleCrossings
