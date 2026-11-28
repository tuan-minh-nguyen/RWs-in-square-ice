import SquareIce.Analysis.AxisInterchange

/-!
# Balanced-plane clients of actual square-axis interchange

Every theorem below uses the existing `BalancedPlaneLimit.transpose_invariant`
through `E.measurePreserving_transpose`. No additional measure or symmetry is
postulated, and no finite-volume orbit replaces the full-plane law.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory ComplexConjugate InnerProductSpace RCLike Filter

namespace SquareIce.Analysis.AxisInterchangeClient

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.TorusLimit.E1
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.Analysis.DissipativeSkewPair
open SquareIce.Analysis.AxisInterchange

noncomputable section

/-- The balanced transpose unitary is involutive on every `L²` observable. -/
theorem balanced_transposeUnitary_involution (E : BalancedPlaneLimit) (v : E.model.H) :
    transposeUnitary E.model E.measurePreserving_transpose
      (transposeUnitary E.model E.measurePreserving_transpose v) = v := by
  exact transposeL_transposeL E.model E.measurePreserving_transpose v

/-- The two raw drift components interchange literally: horizontal becomes
vertical, with no sign. -/
theorem balanced_transposeL_phi_zero (E : BalancedPlaneLimit) :
    transposeL E.model E.measurePreserving_transpose (E.model.phi 0) = E.model.phi 1 := by
  simpa only [show axisSwap 0 = 1 from rfl] using
    transposeL_phi E.model E.measurePreserving_transpose 0

/-- The reverse raw drift interchange is also literal and unsigned. -/
theorem balanced_transposeL_phi_one (E : BalancedPlaneLimit) :
    transposeL E.model E.measurePreserving_transpose (E.model.phi 1) = E.model.phi 0 := by
  simpa only [show axisSwap 1 = 0 from rfl] using
    transposeL_phi E.model E.measurePreserving_transpose 1

/-- The actual balanced-plane generator commutes with the transpose unitary. -/
theorem balanced_generator_transpose (E : BalancedPlaneLimit) (v : E.model.H) :
    E.model.G (transposeL E.model E.measurePreserving_transpose v) =
      transposeL E.model E.measurePreserving_transpose (E.model.G v) := by
  exact (transposeL_G E.model E.measurePreserving_transpose v).symm

/-- The actual balanced-plane symmetric part commutes with transposition. -/
theorem balanced_symmetricPart_transpose (E : BalancedPlaneLimit) (v : E.model.H) :
    E.model.symmetricPart (transposeL E.model E.measurePreserving_transpose v) =
      transposeL E.model E.measurePreserving_transpose (E.model.symmetricPart v) := by
  exact symmetricPart_transpose E.model E.measurePreserving_transpose v

/-- At each positive mass, the two original drifts have the same reversible
`hMinusEnergy` on the one balanced-plane model. -/
theorem balanced_hMinusEnergy_phi_zero_one (E : BalancedPlaneLimit)
    {lambda : ℝ} (hlambda : 0 < lambda) :
    E.model.dissipativeSkewPair.hMinusEnergy hlambda (E.model.phi 0) =
      E.model.dissipativeSkewPair.hMinusEnergy hlambda (E.model.phi 1) := by
  simpa only [show axisSwap 0 = 1 from rfl] using
    (hMinusEnergy_phi_axisSwap E.model E.measurePreserving_transpose hlambda 0).symm

/-- The same two-axis equality for `dualEnergyAtMass`. -/
theorem balanced_dualEnergyAtMass_phi_zero_one (E : BalancedPlaneLimit)
    {lambda : ℝ} (hlambda : 0 < lambda) :
    E.model.dissipativeSkewPair.dualEnergyAtMass (E.model.phi 0) lambda =
      E.model.dissipativeSkewPair.dualEnergyAtMass (E.model.phi 1) lambda := by
  simpa only [show axisSwap 0 = 1 from rfl] using
    (dualEnergyAtMass_phi_axisSwap E.model E.measurePreserving_transpose hlambda 0).symm

/-- Ideal reversible energies of the original horizontal and vertical drift
coincide at each fixed positive mass. -/
theorem balanced_reversibleEnergy_zero_one (E : BalancedPlaneLimit)
    {lambda : ℝ} (hlambda : 0 < lambda) :
    ReversibleHeightIdentity.reversibleEnergy E.model 0 lambda =
      ReversibleHeightIdentity.reversibleEnergy E.model 1 lambda := by
  simpa only [ReversibleHeightIdentity.reversibleEnergy] using
    balanced_dualEnergyAtMass_phi_zero_one E hlambda

/-- Separately, the fixed-positive-mass full nonreversible responses of the two
raw drifts coincide. This does not assert any small-mass limit. -/
theorem balanced_massiveResponse_phi_zero_one (E : BalancedPlaneLimit)
    {lambda : ℝ} (hlambda : 0 < lambda) :
    E.model.massiveResponse hlambda (E.model.phi 0) =
      E.model.massiveResponse hlambda (E.model.phi 1) := by
  simpa only [show axisSwap 0 = 1 from rfl] using
    (massiveResponse_phi_axisSwap E.model E.measurePreserving_transpose hlambda 0).symm

end

end SquareIce.Analysis.AxisInterchangeClient
