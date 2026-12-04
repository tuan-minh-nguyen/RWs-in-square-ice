/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3CelnewResidualScaleAbsorption

/-!
# Nested good-event client of the residual scale absorption

The residual second-moment input is discharged by the exact native root-moment
caps.  The independent old-average fourth moments and regularized-height tail
remain explicit, and their original constants are preserved.
-/

open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProduct ENNReal
open Finset MeasureTheory ProbabilityTheory
open SquareIce SquareIce.FiniteCell SquareIce.FiniteCell.Perturbation
open SquareIce.CellGrid SquareIce.CellGrid.Rect SquareIce.FiniteCell.Grid

namespace SquareIce.ComponentBandBridge.O3CelnewResidualScaleAbsorption.Client

open SquareIce.Components SquareIce.InfiniteVolume SquareIce.Environment
open SquareIce.TorusLimit SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.O3CelnewNestedNativeMoments
open SquareIce.ComponentBandBridge.O3CelnewNestedNativeMoments.Client
open SquareIce.ComponentBandBridge.O3CelnewCentreGoodEventClient
open SquareIce.ComponentBandBridge.O3CelnewResidualScaleAbsorption
open SquareIce.FiniteCell.ShortInterval
open SquareIce.FiniteCell.ShortInterval.CelnewGoodEvent
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.PhaseAugmented

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 3000000

/-- The simultaneous nested `C * sbar⁻¹ ^ 12` estimate with its residual input
proved from actual root-moment caps.  The other two statistical inputs—the
old-average `CA * sbar⁻¹ ^ 400` cap and the logarithmic height tail—are not
weakened or inferred. -/
theorem actualNestedAnchored_good_compl_le_const_inv_pow_twelve_of_residual_caps
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (I : Finset ℕ) (s : ℕ → Finset Lattice) (η : ℕ → Lattice → ℝ)
    (oldCut newCut N M a r : ℕ) (hN : 0 < N) (hM : 0 < M)
    (ha : 0 < a) (hr : 0 < r)
    {ν sbar : ℝ} (hν : 1 ≤ ν) (hs : 1 ≤ sbar) (t d : ℝ)
    {Hcap c CH CA K C8 C16 CHt CB : ℝ}
    (hCH : 0 ≤ CH) (hCA : 0 ≤ CA) (hK : 0 ≤ K)
    (hC8 : 0 ≤ C8) (hC16 : 0 ≤ C16) (hCHt : 0 ≤ CHt) (hCB : 0 ≤ CB)
    (hcard : (((N * M : ℕ) : ℝ)) ^ 2 ≤ K * sbar ^ 46)
    (hc : 58 ≤ c * Real.log sbar)
    (hlogscale : (Real.log sbar) ^ 8 ≤ sbar ^ 4)
    (hHtail : (law D).real {aω | Hcap < anchoredPhaseRegularizedHeight
      D hfinite I s η N M a r hN hM ha hr aω} ≤
      CH * Real.exp (-c * (Real.log sbar) ^ 2))
    (hAint : ∀ qj : (Fin N × Fin N) × (Fin M × Fin M),
      Integrable (fun aω => ‖(actualNestedAnchoredChangedCellFamily
        D hfinite I s η oldCut newCut N M a r hN hM ha hr qj aω).oldAverage
          ν (lt_of_lt_of_le (by norm_num : 0 < (1 : ℝ)) hν) t - celnewMeanMatrix d‖ ^ 4)
        (law D))
    (hAmom : ∀ qj : (Fin N × Fin N) × (Fin M × Fin M),
      (∫ aω, ‖(actualNestedAnchoredChangedCellFamily
        D hfinite I s η oldCut newCut N M a r hN hM ha hr qj aω).oldAverage
          ν (lt_of_lt_of_le (by norm_num : 0 < (1 : ℝ)) hν) t - celnewMeanMatrix d‖ ^ 4
        ∂law D) ≤ CA * sbar⁻¹ ^ 400)
    (hD8 : ∀ (qj : (Fin N × Fin N) × (Fin M × Fin M)) (q : Fin a × Fin a),
      Real.sqrt (Real.sqrt (∫ aω, (actualNestedAnchoredChangedCellFamily
        D hfinite I s η oldCut newCut N M a r hN hM ha hr qj aω).oscillation q ^ 8
          ∂law D)) ≤ C8 * sbar⁻¹ ^ 200)
    (hD16 : ∀ (qj : (Fin N × Fin N) × (Fin M × Fin M)) (q : Fin a × Fin a),
      Real.sqrt (Real.sqrt (∫ aω, (actualNestedAnchoredChangedCellFamily
        D hfinite I s η oldCut newCut N M a r hN hM ha hr qj aω).oscillation q ^ 16
          ∂law D)) ≤ C16 * sbar⁻¹ ^ 200)
    (hH16 : ∀ qj : (Fin N × Fin N) × (Fin M × Fin M),
      Real.sqrt (Real.sqrt (∫ aω, (actualNestedAnchoredChangedCellFamily
        D hfinite I s η oldCut newCut N M a r hN hM ha hr qj aω).cutoffHeight ^ 16
          ∂law D)) ≤ CHt * (Real.log sbar) ^ 8)
    (hB : ∀ (qj : (Fin N × Fin N) × (Fin M × Fin M)) (q : Fin a × Fin a),
      Real.sqrt (∫ aω, ‖(actualNestedAnchoredChangedCellFamily
        D hfinite I s η oldCut newCut N M a r hN hM ha hr qj aω).oldMatrix
          ν (lt_of_lt_of_le (by norm_num : 0 < (1 : ℝ)) hν) t q‖ ^ 4 ∂law D) ≤ CB) :
    (law D).real (actualNestedAnchoredCelnewGoodEvent D hfinite I s η oldCut newCut
      N M a r hN hM ha hr (sbar := sbar)
        ν (lt_of_lt_of_le (by norm_num : 0 < (1 : ℝ)) hν) t d Hcap)ᶜ ≤
      (CH + K * (256 * CA +
        16 * (2304 * CB * (C8 + C16) * (1 + CHt)))) * sbar⁻¹ ^ 12 := by
  let hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν
  let CE : ℝ := 2304 * CB * (C8 + C16) * (1 + CHt)
  change (law D).real (actualNestedAnchoredCelnewGoodEvent D hfinite I s η oldCut newCut
    N M a r hN hM ha hr (sbar := sbar) ν hν0 t d Hcap)ᶜ ≤
      (CH + K * (256 * CA + 16 * CE)) * sbar⁻¹ ^ 12
  have hEint : ∀ qj : (Fin N × Fin N) × (Fin M × Fin M),
      Integrable (fun aω => (actualNestedAnchoredChangedCellFamily
        D hfinite I s η oldCut newCut N M a r hN hM ha hr qj aω).residualError
          (s := sbar) hν0 t ^ 2) (law D) := by
    intro qj
    exact integrable_actualNestedAnchored_residualError_sq D hfinite I s η
      oldCut newCut N M a r hN hM ha hr qj hν0 t
  have hEmom : ∀ qj : (Fin N × Fin N) × (Fin M × Fin M),
      (∫ aω, (actualNestedAnchoredChangedCellFamily
        D hfinite I s η oldCut newCut N M a r hN hM ha hr qj aω).residualError
          (s := sbar) hν0 t ^ 2 ∂law D) ≤ CE * sbar⁻¹ ^ 198 := by
    intro qj
    exact integral_actualNestedAnchoredChangedCell_residualError_sq_le_const_inv_pow_198
      D hfinite I s η oldCut newCut N M a r hN hM ha hr qj hν hs
      hC8 hC16 hCHt hCB hlogscale t (hD8 qj) (hD16 qj) (hH16 qj) (hB qj)
  exact actualNestedAnchored_good_compl_le_const_inv_pow_twelve
    D hfinite I s η oldCut newCut N M a r hN hM ha hr hν0 hs t d
    hCH hCA (by dsimp [CE]; positivity) hK hcard hc hHtail hAint hAmom hEint hEmom

end
end SquareIce.ComponentBandBridge.O3CelnewResidualScaleAbsorption.Client
