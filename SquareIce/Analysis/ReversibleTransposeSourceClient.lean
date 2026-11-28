import SquareIce.Analysis.ReversibleTransposeSource
import SquareIce.Analysis.ReversibleHeightSourceClient
import SquareIce.TorusLimit.BalancedPlaneE1

/-!
# Balanced-plane and numerical clients for transpose source transport

The only probabilistic input to the balanced results is an explicit
`E : BalancedPlaneLimit`; its existing `transpose_invariant` field supplies the
measure-preserving premise.  The diagonal calculation is a nonzero check that
raw drift and normalized-height increments really do have different signs.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory ComplexConjugate InnerProductSpace RCLike Filter

namespace SquareIce.Analysis.ReversibleTransposeSource.Client

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.TorusLimit.E1
open SquareIce.Analysis.ReversibleTransposeSource
open SquareIce.Analysis.ReversibleGeometricLog
open SquareIce.Analysis.ReversibleGeometricBridge
open SquareIce.Analysis.ReversibleHeightResolvent.SimpleWalk
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.ReversibleHeight

noncomputable section

/-- On the actual balanced-plane model, the normalized-height second moment is
invariant under the square-axis swap.  The symmetry is supplied by `E` itself. -/
theorem balancedPlane_V_transpose (E : BalancedPlaneLimit) (z : Lattice) :
    V E.model z = V E.model (swapPoint z) :=
  V_transposeSource E.model E.measurePreserving_transpose z

/-- Unit-step form of the balanced-plane height second-moment interchange. -/
theorem balancedPlane_V_step_zero_one (E : BalancedPlaneLimit) :
    V E.model (step 0) = V E.model (step 1) := by
  simpa using balancedPlane_V_transpose E (step 0)

/-- Every finite-time balanced-model height expectation has the same spatial
transpose covariance.  No logarithmic growth law is assumed. -/
theorem balancedPlane_integral_simpleWalkLaw_V_transpose
    (E : BalancedPlaneLimit) (n : ℕ) :
    (∫ z, V E.model (swapPoint z) ∂(simpleWalkLaw n).toMeasure) =
      ∫ z, V E.model z ∂(simpleWalkLaw n).toMeasure :=
  integral_simpleWalkLaw_V_swapPoint E.model n

/-- The balanced model's actual geometric stopped-walk height expectation is
invariant under the spatial transpose at each positive mass. -/
theorem balancedPlane_integral_geometricStoppedWalkMeasure_V_transpose
    (E : BalancedPlaneLimit) {lambda : ℝ} (hlambda : 0 < lambda) :
    (∫ z, V E.model (swapPoint z) ∂geometricStoppedWalkMeasure lambda) =
      ∫ z, V E.model z ∂geometricStoppedWalkMeasure lambda :=
  integral_geometricStoppedWalkMeasure_V_swapPoint E.model hlambda

/-- A nonzero orientation test on the existing actual diagonal ice environment:
transposition makes both backward increments `-1`, while the two original raw
drift components become `-1` and `+1`, respectively. -/
theorem diagonalClient_transpose_orientation :
    backwardHeightIncrement 1 (transposeEnvironment diagonalClientEnvironment) = -1 ∧
    backwardHeightIncrement 0 (transposeEnvironment diagonalClientEnvironment) = -1 ∧
    drift 0 (transposeEnvironment diagonalClientEnvironment) = -1 ∧
    drift 1 (transposeEnvironment diagonalClientEnvironment) = 1 := by
  have hsigns := diagonalClient_signs
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [backwardHeightIncrement_transposeSource]
    change -backwardHeightIncrement 0 diagonalClientEnvironment = -1
    rw [hsigns.2.1]
  · rw [backwardHeightIncrement_transposeSource]
    change -backwardHeightIncrement 1 diagonalClientEnvironment = -1
    rw [hsigns.1]
  · rw [drift_transposeSource]
    exact hsigns.2.2.2
  · rw [drift_transposeSource]
    exact hsigns.2.2.1

end

end SquareIce.Analysis.ReversibleTransposeSource.Client
