import SquareIce.Components.ChangingScaleActualMixedObstruction

set_option maxHeartbeats 800000
set_option autoImplicit false

/-!
# Nonconstant client of the evaluated changing-cell obstruction

This client keeps the original finite-orbit source moment visible. It is not a
client on an auxiliary scalar matrix: every response coefficient below is the
actual inverse-multiplicity-normalized cumulative cell response with its
original `hfinite`, phase, offsets, boundary weights and unit mass.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory

namespace SquareIce.ChangingScaleActualMixedObstruction.Client

open SquareIce.Environment SquareIce.Environment.Torus Components ComponentBandBridge
open SquareIce.ComponentTranslation InfiniteVolume SquareIce.TorusLimit
open SquareIce FiniteOrbitExample
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellDihedral.ChangingScaleDefect
open SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.Client
open SquareIce.ChangingScaleActualMixedObstruction
open Classical

noncomputable section

/-- A nonconstant actual source can have an exactly defect-free new cell while
both mixed inputs and the weak-equator residual remain strictly nonzero. The
three displayed lower bounds are evaluated consequences of that same cell
pair, not assumptions on an interval response problem. -/
theorem finiteOrbit_nonconstant_zeroDefect_nonzero_mixed_client :
    let h2 : 0 < 2 := by norm_num
    let h1 : 0 < 1 := by norm_num
    let M₀ := oldTwoByTwoMatrix h2
    let M := newOneByOneMatrix h1
    let q := meanCellQQ00 M₀
    let c := oldScaleCurrentResidual M₀ M
    (∫ ω, (actualBand.value seed ω) ^ 2 ∂FiniteOrbitExample.model.π) = 3 / 4 ∧
    meanCellDefect M = 0 ∧
    3 / 3968 ≤ |q * (meanCellPP00 M - meanCellPP00 M₀)| ∧
    3 / 3965 ≤ |meanCellPP00 M - meanCellPP00 M₀| ∧
    3 / 3965 ≤ |c| ∧
    9 / (3968 * 3965 : ℝ) ≤ oldScaleEquatorResidual M₀ M ∧
    ¬ oldScaleEquatorResidual M₀ M ≤ 0 := by
  dsimp only
  let M₀ := oldTwoByTwoMatrix (by norm_num : 0 < 2)
  let M := newOneByOneMatrix (by norm_num : 0 < 1)
  let q := meanCellQQ00 M₀
  let c := oldScaleCurrentResidual M₀ M
  have h := actual_two_scale_evaluated_mixed_obstruction
    (by norm_num : 0 < 2) (by norm_num : 0 < 1)
  dsimp only at h
  rcases h with ⟨hp, hq, hd, hqc, he, hmixed, hmixupper, hmixabs,
    hgap, hgapabs, hclower, helower⟩
  have hcabs : 3 / 3965 ≤ |c| := by
    rw [abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 3 / 3965).trans hclower)]
    exact hclower
  have hepos : 0 < oldScaleEquatorResidual M₀ M :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 9 / (3968 * 3965)) helower
  exact ⟨FiniteOrbitExample.integral_band_value_sq, hd, hmixabs,
    hgapabs, hcabs, helower, not_le_of_gt hepos⟩

/-- The proposed zero-budget shortcut is false on both inputs independently:
neither the potential nor current response can be majorized by zero. -/
theorem finiteOrbit_no_zero_mixed_input :
    let h2 : 0 < 2 := by norm_num
    let h1 : 0 < 1 := by norm_num
    let M₀ := oldTwoByTwoMatrix h2
    let M := newOneByOneMatrix h1
    let c := oldScaleCurrentResidual M₀ M
    ¬ |meanCellPP00 M - meanCellPP00 M₀| ≤ 0 ∧ ¬ |c| ≤ 0 := by
  dsimp only
  let M₀ := oldTwoByTwoMatrix (by norm_num : 0 < 2)
  let M := newOneByOneMatrix (by norm_num : 0 < 1)
  let c := oldScaleCurrentResidual M₀ M
  have h := actual_two_scale_evaluated_mixed_obstruction
    (by norm_num : 0 < 2) (by norm_num : 0 < 1)
  dsimp only at h
  rcases h with ⟨_, _, _, _, _, _, _, _, _, hgapabs, hclower, _⟩
  constructor
  · intro hz
    have hpzero : |meanCellPP00 M - meanCellPP00 M₀| = 0 :=
      le_antisymm hz (abs_nonneg _)
    rw [hpzero] at hgapabs
    norm_num at hgapabs
  · intro hz
    have hczero : |c| = 0 := le_antisymm hz (abs_nonneg _)
    have hcpos : 0 < c := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 3965) hclower
    rw [abs_of_pos hcpos] at hczero
    linarith

end
end SquareIce.ChangingScaleActualMixedObstruction.Client
