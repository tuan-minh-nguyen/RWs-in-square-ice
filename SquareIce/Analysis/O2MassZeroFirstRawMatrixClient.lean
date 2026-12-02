import SquareIce.Analysis.O2MassZeroFirstRawMatrix
import SquareIce.Analysis.B1A2MassZeroRawMatrixClient

set_option warningAsError true

/-!
# Intended-model client of both raw corrector matrices

The new first-corrector raw matrix and the accepted second-corrector raw
matrix are evaluated on the same nonconstant physical observable of one
balanced full-plane limit. Both statements use strong, not operator-norm,
convergence in the native product `L²` space.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Set Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFirstRawMatrix.Client

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFace
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFirstRawMatrix
open SquareIce.MassiveMultiplier.MassZeroB1A2Strong.Client
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.TorusLimit

noncomputable section

/-- The first literal raw matrix converges strongly on the actual nonconstant
checkerboard-augmented sign of an arbitrary balanced full-plane limit. -/
theorem balancedPlane_massZero_rawFirstCorrectorMatrix
    (E : TorusLimit.E1.BalancedPlaneLimit) (μ : ℕ → ℝ)
    (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    Tendsto (fun n => rawFirstCorrectorMatrix E.model (μ n) (phaseObservable E.model))
      atTop (𝓝 (massZeroFirstCorrectorMatrix E.model (phaseObservable E.model))) ∧
    massZeroFirstCorrectorMatrix E.model (phaseObservable E.model) =
      massZeroFaceOne E.model (phaseObservable E.model) ∧
    phaseObservable E.model ≠ 0 := by
  exact ⟨tendsto_massZeroFirstCorrectorMatrix E.model μ hμpos hμ _,
    massZeroFirstCorrectorMatrix_eq_face E.model _, phaseObservable_ne_zero E.model⟩

/-- Both complete raw corrector matrices have their canonical strong limits
on one and the same intended model and physical source. -/
theorem balancedPlane_massZero_bothRawCorrectorMatrices
    (E : TorusLimit.E1.BalancedPlaneLimit) (μ : ℕ → ℝ)
    (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    Tendsto (fun n => rawFirstCorrectorMatrix E.model (μ n) (phaseObservable E.model))
      atTop (𝓝 (massZeroFirstCorrectorMatrix E.model (phaseObservable E.model))) ∧
    Tendsto (fun n => rawSecondCorrectorMatrix E.model (μ n) (phaseObservable E.model))
      atTop (𝓝 (massZeroSecondCorrectorMatrix E.model (phaseObservable E.model))) ∧
    massZeroFirstCorrectorMatrix E.model (phaseObservable E.model) =
      massZeroFaceOne E.model (phaseObservable E.model) ∧
    massZeroSecondCorrectorMatrix E.model (phaseObservable E.model) =
      massZeroFaceTwo E.model (phaseObservable E.model) ∧
    phaseObservable E.model ≠ 0 := by
  exact ⟨tendsto_massZeroFirstCorrectorMatrix E.model μ hμpos hμ _,
    tendsto_massZeroSecondCorrectorMatrix E.model μ hμpos hμ _,
    massZeroFirstCorrectorMatrix_eq_face E.model _,
    massZeroSecondCorrectorMatrix_eq_face E.model _, phaseObservable_ne_zero E.model⟩

end

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFirstRawMatrix.Client
