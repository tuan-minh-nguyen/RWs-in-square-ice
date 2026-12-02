import SquareIce.Analysis.O2MassZeroFaceLengthLp
import SquareIce.Analysis.O2MassZeroFirstRawMatrixClient

set_option warningAsError true
set_option maxHeartbeats 400000

/-!
# Balanced-plane client of the finite-exponent face-length limit

The physical checkerboard sign is pointwise unit norm, hence has every finite
moment on the actual augmented probability law.  We instantiate the general
higher-moment Vitali theorem on this same nonzero observable of one balanced
full-plane limit, including an explicit exponent-four client.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Set Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFaceLengthLp.Client

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFaceLengthLp
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFirstRawMatrix
open SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2PhysicalFaceLp
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.TorusLimit

noncomputable section

/-- The actual checkerboard sign has every extended finite moment because its
pointwise norm is exactly one. -/
theorem memLp_phaseSign_any (D : StationaryModel) (p : ℝ≥0∞) :
    MemLp (SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign : PhaseAugmented.Ω → ℂ) p
      (PhaseAugmented.law D) := by
  apply MemLp.of_bound SquareIce.Analysis.AugmentedCutoffSpectral.measurable_phaseSign.aestronglyMeasurable 1
  exact ae_of_all _ fun a => by rw [SquareIce.Analysis.AugmentedCutoffSpectral.norm_phaseSign]

/-- On one balanced full-plane limit, the raw first-corrector face length of
the actual nonzero checkerboard observable converges at every fixed finite
exponent supplied with a strictly higher finite moment. -/
theorem balancedPlane_rawFirstCorrectorMatrix_faceLength
    (E : TorusLimit.E1.BalancedPlaneLimit) (p r : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (r : ℝ≥0∞))]
    (hp : 1 < p) (hpr : p < r)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      (faceLength E.model 2 (rawFirstCorrectorMatrix E.model (μ n)
        (phaseObservable E.model)) -
        faceLength E.model 2 (massZeroFirstCorrectorMatrix E.model
          (phaseObservable E.model))) p (law E.model)) atTop (𝓝 0) := by
  let D := E.model
  change Tendsto (fun n => eLpNorm
    (faceLength D 2 (rawFirstCorrectorMatrix D (μ n)
      ((memLp_phaseSign D).toLp SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign)) -
      faceLength D 2 (massZeroFirstCorrectorMatrix D
        ((memLp_phaseSign D).toLp SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign))) p (law D))
      atTop (𝓝 0)
  exact tendsto_rawFirstCorrectorMatrix_faceLength D p r hp hpr μ hμpos hμ
    SquareIce.Analysis.AugmentedCutoffSpectral.phaseSign (memLp_phaseSign D) (memLp_phaseSign_any D r)

/-- A nondegenerate exponent-four native client on the same common model.
The source is proved nonzero, not replaced by a zero or constant observable. -/
theorem balancedPlane_rawFirstCorrectorMatrix_faceLength_four
    (E : TorusLimit.E1.BalancedPlaneLimit)
    (μ : ℕ → ℝ) (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      (faceLength E.model 2 (rawFirstCorrectorMatrix E.model (μ n)
        (phaseObservable E.model)) -
        faceLength E.model 2 (massZeroFirstCorrectorMatrix E.model
          (phaseObservable E.model))) 4 (law E.model)) atTop (𝓝 0) ∧
      phaseObservable E.model ≠ 0 := by
  let _ : Fact (1 ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  let _ : Fact (1 ≤ ((8 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  exact ⟨balancedPlane_rawFirstCorrectorMatrix_faceLength E 4 8
    (by norm_num) (by norm_num) μ hμpos hμ, phaseObservable_ne_zero E.model⟩

end

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroFaceLengthLp.Client
