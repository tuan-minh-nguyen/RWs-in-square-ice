import SquareIce.Analysis.ActualTiledAxisResidual

/-!
# Nonzero axis-trial gate client

At cell energy two and relative error one half, the optimized trial gate is
`2√(2δ)+δ ≤ 1`.  Its exact critical budget is `5-2√6`, strictly between zero
and one; one quarter is already too large.  The main client applies this sharp
calculation to the actual arrow-only tiled `D.H` vector and its literal
`h⁻¹` residual, not to a replacement response.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.InfiniteVolume.StationaryCellTrial.ActualAxisResidual.Client

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis
open SquareIce.InfiniteVolume
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.InfiniteVolume.StationaryCellTrial.ActualAxisResidual

noncomputable section

/-- The critical budget is strictly positive. -/
theorem halfGateCriticalBudget_pos : 0 < halfGateCriticalBudget := by
  have hr : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg _
  have hr_sq : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  unfold halfGateCriticalBudget
  nlinarith

/-- The critical budget is also strictly below one, so the cap is nontrivial. -/
theorem halfGateCriticalBudget_lt_one : halfGateCriticalBudget < 1 := by
  have hr : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg _
  have hr_sq : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  unfold halfGateCriticalBudget
  nlinarith

/-- A dual budget of one quarter already violates the half-error gate. -/
theorem quarter_dualBudget_obstructs_halfGate :
    1 < 2 * Real.sqrt (2 * (1 / 4 : ℝ)) + (1 / 4 : ℝ) := by
  let t := Real.sqrt (2 * (1 / 4 : ℝ))
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht_sq : t ^ 2 = 1 / 2 := by
    dsimp [t]
    convert Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 2 by norm_num) using 1
    all_goals norm_num
  have ht_large : 3 / 8 < t := by nlinarith [sq_nonneg (t - 3 / 8)]
  change 1 < 2 * t + 1 / 4
  linarith

/-- **Actual nonzero trial/full-residual client.**  The exact energy-two
comparison makes the tiled vector nonzero.  If its explicit residual budget
is positive and satisfies the half-error gate, then the literal dual residual
is bounded by the sharp critical budget and the actual massive response is
within one of two. The displayed hypotheses are precisely the remaining
quantitative cell comparisons; none is asserted for a square-ice model here. -/
theorem energyTwo_halfGate_axisTiledTrial_client
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (i : Axis) (s : ℝ) {lambda : ℝ} (hlambda : 0 < lambda)
    (hcell : |2 * D.dissipativeSkewPair.hEnergy lambda
      (axisTiledTrial D G U i s) - 2| ≤ 0)
    (hbudget : 0 < axisResidualBudget D G U i s lambda)
    (hgate : (0 : ℝ) + 2 * Real.sqrt (2 * axisResidualBudget D G U i s lambda) +
      axisResidualBudget D G U i s lambda ≤ (1 / 2 : ℝ) * 2) :
    axisTiledTrial D G U i s ≠ 0 ∧
      2 * D.dissipativeSkewPair.hEnergy lambda
        (axisTiledTrial D G U i s) = 2 ∧
      2 * D.dissipativeSkewPair.hMinusEnergy hlambda
        (D.dissipativeSkewPair.minus lambda (axisTiledTrial D G U i s) - D.phi i) ≤
        halfGateCriticalBudget ∧
      |D.massiveResponse hlambda (D.phi i) - 2| ≤ 1 := by
  have htrial := axisTiledTrial_ne_zero_of_energy_close D G U i s
    (lambda := lambda) (a := 2) (e := 0) (by norm_num) (by norm_num) hcell
  have henergy_abs : |2 * D.dissipativeSkewPair.hEnergy lambda
      (axisTiledTrial D G U i s) - 2| = 0 :=
    le_antisymm hcell (abs_nonneg _)
  have henergy_sub : 2 * D.dissipativeSkewPair.hEnergy lambda
      (axisTiledTrial D G U i s) - 2 = 0 := abs_eq_zero.mp henergy_abs
  have henergy : 2 * D.dissipativeSkewPair.hEnergy lambda
      (axisTiledTrial D G U i s) = 2 := sub_eq_zero.mp henergy_sub
  have hgate' : 2 * Real.sqrt (2 * axisResidualBudget D G U i s lambda) +
      axisResidualBudget D G U i s lambda ≤ 1 := by
    nlinarith [hgate]
  have hcap := dualBudget_le_halfGateCritical hbudget.le hgate'
  have hres := two_hMinusEnergy_actualResidual_axisTiledTrial_le_budget
    D G U i s hlambda
  have hresponse : |D.massiveResponse hlambda (D.phi i) - 2| ≤
      0 + 2 * Real.sqrt (2 * axisResidualBudget D G U i s lambda) +
        axisResidualBudget D G U i s lambda := by
    exact D.abs_massiveResponse_sub_cellResponse_le_sqrt hlambda (D.phi i)
      (axisTiledTrial D G U i s) (a := 2) (e := 0) (M := 2)
      (delta := axisResidualBudget D G U i s lambda)
      (by norm_num) hbudget hcell henergy.le hres
  exact ⟨htrial, henergy, hres.trans hcap,
    hresponse.trans (by simpa only [zero_add] using hgate')⟩

end

end SquareIce.InfiniteVolume.StationaryCellTrial.ActualAxisResidual.Client
