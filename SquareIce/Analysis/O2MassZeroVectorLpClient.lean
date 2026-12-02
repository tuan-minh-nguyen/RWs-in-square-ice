import SquareIce.Analysis.O2MassZeroVectorLp
import SquareIce.Analysis.O2MassZeroFaceLengthLpClient

set_option warningAsError true
set_option maxHeartbeats 400000

/-!
# Balanced-plane client of both full vector matrix limits

Both raw corrector matrices are evaluated on the same nonzero checkerboard
observable of one balanced full-plane limit.  The explicit exponent-four
client supplies the required higher eighth moment on that same model.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Set Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroVectorLp.Client

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFaceLp
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFirstRawMatrix
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroVectorLp
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFaceLengthLp.Client
open SquareIce.MassiveMultiplier.MassZeroB1A2Strong.Client
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.TorusLimit

noncomputable section

/-- Both complete raw matrices converge in the physical vector `Lᵖ` norm on
one and the same intended model and source. -/
theorem balancedPlane_rawCorrectorMatrices_vector_eLpNorm
    (E : TorusLimit.E1.BalancedPlaneLimit) (p r : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (r : ℝ≥0∞))]
    (hp : 1 < p) (hpr : p < r)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      (physicalFaceVector E.model (rawFirstCorrectorMatrix E.model (μ n)
        (phaseObservable E.model)) -
        physicalFaceVector E.model (massZeroFirstCorrectorMatrix E.model
          (phaseObservable E.model))) p (law E.model)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm
      (physicalFaceVector E.model (rawSecondCorrectorMatrix E.model (μ n)
        (phaseObservable E.model)) -
        physicalFaceVector E.model (massZeroSecondCorrectorMatrix E.model
          (phaseObservable E.model))) p (law E.model)) atTop (𝓝 0) := by
  let D := E.model
  change Tendsto (fun n => eLpNorm
    (physicalFaceVector D (rawFirstCorrectorMatrix D (μ n)
      ((memLp_phaseSign D).toLp SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign)) -
      physicalFaceVector D (massZeroFirstCorrectorMatrix D
        ((memLp_phaseSign D).toLp SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign))) p (law D)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm
    (physicalFaceVector D (rawSecondCorrectorMatrix D (μ n)
      ((memLp_phaseSign D).toLp SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign)) -
      physicalFaceVector D (massZeroSecondCorrectorMatrix D
        ((memLp_phaseSign D).toLp SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign))) p (law D)) atTop (𝓝 0)
  exact ⟨
    tendsto_rawFirstCorrectorMatrix_vector_eLpNorm D p r hp hpr μ hμpos hμ
      SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign (memLp_phaseSign D) (memLp_phaseSign_any D r),
    tendsto_rawSecondCorrectorMatrix_vector_eLpNorm D p r hp hpr μ hμpos hμ
      SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign (memLp_phaseSign D) (memLp_phaseSign_any D r)⟩

/-- A nondegenerate exponent-four client of both full matrix limits. -/
theorem balancedPlane_rawCorrectorMatrices_vector_four
    (E : TorusLimit.E1.BalancedPlaneLimit)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      (physicalFaceVector E.model (rawFirstCorrectorMatrix E.model (μ n)
        (phaseObservable E.model)) -
        physicalFaceVector E.model (massZeroFirstCorrectorMatrix E.model
          (phaseObservable E.model))) 4 (law E.model)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm
      (physicalFaceVector E.model (rawSecondCorrectorMatrix E.model (μ n)
        (phaseObservable E.model)) -
        physicalFaceVector E.model (massZeroSecondCorrectorMatrix E.model
          (phaseObservable E.model))) 4 (law E.model)) atTop (𝓝 0) ∧
    phaseObservable E.model ≠ 0 := by
  let _ : Fact (1 ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : Fact (1 ≤ ((8 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨hfirst, hsecond⟩ := balancedPlane_rawCorrectorMatrices_vector_eLpNorm
    E 4 8 (by norm_num) (by norm_num) μ hμpos hμ
  exact ⟨hfirst, hsecond, phaseObservable_ne_zero E.model⟩

end

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroVectorLp.Client
