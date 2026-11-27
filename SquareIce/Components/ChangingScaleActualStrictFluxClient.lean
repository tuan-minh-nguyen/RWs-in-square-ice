import SquareIce.Components.ChangingScaleActualStrictFlux

/-!
# Client of the actual finite-orbit strict changing-scale response
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.ChangingScaleActualStrictFlux.Client

open SquareIce.Environment SquareIce.Environment.Torus Components ComponentBandBridge
open SquareIce.ComponentTranslation InfiniteVolume SquareIce.TorusLimit
open SquareIce FiniteOrbitExample
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellDihedral.ChangingScaleDefect
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellDihedral.ChangingScaleDefect.TwoScaleEquator
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseFourierBridge.Client
open SquareIce.ChangingScaleActualStrictFlux

noncomputable section

/-- Nonconstant, nonzero client with the original `hfinite`, phase, cell sizes,
mass, offsets and normalized multiplicities retained. -/
theorem finiteOrbit_zero_one_two_one_response_client :
    let h2 : 0 < 2 := by norm_num
    let h1 : 0 < 1 := by norm_num
    let M₀ := cumulativeNormalizedMeanCellMatrix FiniteOrbitExample.model
      orbitOddFiniteField 0 0 h2 1 one_pos
    let M := cumulativeNormalizedMeanCellMatrix FiniteOrbitExample.model
      orbitOddFiniteField 1 0 h1 1 one_pos
    (∫ ω, (actualBand.value seed ω) ^ 2 ∂FiniteOrbitExample.model.π) = 3 / 4 ∧
    (∀ (σ : Phase) (z : Vertex 4) (x : Lattice),
      (cumulativeNormalizedPhaseField FiniteOrbitExample.model orbitOddFiniteField 1).toFun
        σ (sampleEnv z) x =
      (cumulativeNormalizedPhaseField FiniteOrbitExample.model orbitOddFiniteField 0).toFun
        σ (sampleEnv z) x) ∧
    meanCellQQ00 M₀ ≤ 3965 / 3968 ∧ meanCellQQ00 M = 1 ∧
    3968 / 3965 ≤ oldScaleFlux M₀ M ∧
    oldScaleCurrentResidual M₀ M = (1 - meanCellQQ00 M₀) / meanCellQQ00 M₀ ∧
    0 < oldScaleCurrentResidual M₀ M ∧
    ¬ oldScaleEquatorResidual M₀ M ≤ 0 := by
  dsimp only
  have h := actual_two_scale_flux_current_and_equator
    (by norm_num : 0 < 2) (by norm_num : 0 < 1)
  dsimp only at h
  rcases h with ⟨hnew, hqle, hflux, hb, hc, hclower, hepos⟩
  have hcpos := lt_of_lt_of_le (show (0 : ℝ) < 3 / 3965 by norm_num) hclower
  refine ⟨?_, ?_, hqle, hnew, hb, hc, hcpos, ?_⟩
  · rw [FiniteOrbitExample.integral_band_value_sq]
  · intro σ z x
    exact cumulativeOrbit_one_eq_zero σ z x
  · exact not_le_of_gt hepos

end
end SquareIce.ChangingScaleActualStrictFlux.Client
