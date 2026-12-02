/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ChangingCellRecursion
import SquareIce.Analysis.CellLocalEnergyMoments

/-!
# Nonconstant and native clients of changing-cell recursion

The deterministic client uses two nonconstant fields on a two-by-two cell.
The native example applies the exact protected residual identity between
cumulative cutoffs zero and one.  These are semantic checks, not claims of
uniform protective probability or of a completed O3 iteration.
-/

open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory

namespace SquareIce.ComponentBandBridge.O3ChangingCellRecursion.Client

open SquareIce Components InfiniteVolume
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge.O3ActualCellContractionClient
open SquareIce.ComponentBandBridge.O3ActualCellContractionStatistics
open SquareIce.ComponentBandBridge.O3ChangingCellRecursion
open SquareIce.ComponentBandBridge.CumulativeChangingCellGauge
open CumulativeFairResidual
open CellGrid FiniteCell FiniteCell.Grid
open CellGrid.Rect

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1600000

lemma clientTwo : 0 < 2 := by norm_num

/-- A genuine two-by-two cell for the nonconstant oscillation client. -/
noncomputable abbrev clientU : Rect := smallSquare 2 clientTwo

/-- The old field is nonconstant on the client's four faces. -/
def clientOldField : Face clientU → ℝ := fun x =>
  (x.1.val : ℝ) / 2 + (x.2.val : ℝ) / 2

/-- The masked field is also nonconstant and has oscillation at most 1/4. -/
def clientAddedField : Face clientU → ℝ := fun x => 1 + (x.1.val : ℝ) / 4

/-- The new field retains both variations. -/
def clientNewField : Face clientU → ℝ := fun x =>
  clientOldField x + clientAddedField x

def clientFace00 : Face clientU :=
  (⟨0, by exact clientTwo⟩, ⟨0, by exact clientTwo⟩)

def clientFace11 : Face clientU :=
  (⟨1, by norm_num [clientU, partitionSquare]⟩,
    ⟨1, by norm_num [clientU, partitionSquare]⟩)

lemma clientOldField_ne_constant :
    clientOldField clientFace00 ≠ clientOldField clientFace11 := by
  norm_num [clientOldField, clientFace00, clientFace11]

lemma clientAddedField_ne_constant :
    clientAddedField clientFace00 ≠ clientAddedField clientFace11 := by
  norm_num [clientAddedField, clientFace00, clientFace11]

/-- Explicit nonconstant client of the changing-cell coarse estimate. -/
theorem nonconstant_twoByTwo_oscillation_client :
    let C₀ := 2 + 8 * cellFaceMeanSq clientU clientOldField
    ∀ X : Datum2,
      inner ℝ X (CelisoDuality.cellCoarse clientU clientNewField 1 one_pos X) ≤
        propagatedCoarseConstant C₀ 1 1 (1 / 4) 1 * normalizedDatumWeight 1 X := by
  dsimp only
  let C₀ := 2 + 8 * cellFaceMeanSq clientU clientOldField
  have hm := cellFaceMeanSq_nonneg clientU clientOldField
  have hC₀ : 0 ≤ C₀ := by
    dsimp only [C₀]
    nlinarith
  have hδ : ∀ x, |(clientNewField x - clientOldField x) - 1| ≤ 1 / 4 := by
    rintro ⟨i, j⟩
    fin_cases i <;> norm_num [clientNewField, clientOldField, clientAddedField]
  have hOld : ∀ X : Datum2,
      inner ℝ X (CelisoDuality.cellCoarse clientU clientOldField 1 one_pos X) ≤
        C₀ * normalizedDatumWeight 1 X := by
    intro X
    have h := cellCoarse_le_faceMeanSq clientU clientOldField 1 one_pos X
    simp only [inv_one, mul_one] at h
    change inner ℝ X (CelisoDuality.cellCoarse clientU clientOldField 1 one_pos X) ≤
      (1 + 8 * cellFaceMeanSq clientU clientOldField) * ‖WithLp.fst X‖ ^ 2 +
        2 * ‖WithLp.snd X‖ ^ 2 at h
    unfold normalizedDatumWeight
    simp only [inv_one, one_mul]
    dsimp only [C₀]
    nlinarith [sq_nonneg ‖WithLp.fst X‖, sq_nonneg ‖WithLp.snd X‖,
      mul_nonneg hm (sq_nonneg ‖WithLp.fst X‖)]
  exact cellCoarse_change_weighted_le_of_cap clientU one_pos one_pos hC₀
    clientOldField clientNewField 1 (1 / 4) 1 hδ (by norm_num) hOld

/-- Literal protected native tile with two distinct cumulative cutoffs. -/
example
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N r : ℕ) (hN : 0 < N) (hr : 0 < r) (a : Ω)
    (ha : CumulativeCellConstantBetween D hfinite 0 1 a.2
      (largeSquare N r hN hr) 0 0 a.1)
    (q : Fin N × Fin N) (x : Face (smallSquare r hr)) :
    (restrictTileFace N r hN hr q
      (anchoredAugmentedCellFaceData
        (cumulativeAugmentedFaceField D hfinite 1) (largeSquare N r hN hr) a)) x -
    (restrictTileFace N r hN hr q
      (anchoredAugmentedCellFaceData
        (cumulativeAugmentedFaceField D hfinite 0) (largeSquare N r hN hr) a)) x =
      cumulativeOuterIntervalCenter D hfinite 0 1 (largeSquare N r hN hr) a := by
  exact restrictTileFace_cumulative_twoCutoffs_of_outerConstant
    D hfinite (by norm_num) N r hN hr a ha q x

end
end SquareIce.ComponentBandBridge.O3ChangingCellRecursion.Client
