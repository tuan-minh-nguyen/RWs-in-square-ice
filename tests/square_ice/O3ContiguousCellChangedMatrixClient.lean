/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ContiguousCellChangedMatrix

/-! Native triadic client of the contiguous `S_V` identification. -/

open scoped BigOperators InnerProductSpace ENNReal Matrix Matrix.Norms.L2Operator
open MeasureTheory ProbabilityTheory

namespace SquareIce.ComponentBandBridge.O3ContiguousCellChangedMatrixClient

open SquareIce Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge.O3ContiguousCellCanonicalMean
open SquareIce.ComponentBandBridge.O3ContiguousCellMatrixMoment
open SquareIce.ComponentBandBridge.O3ContiguousCellChangedMatrix
open SquareIce.FiniteCell.ShortInterval
open SquareIce.FiniteCell.ShortInterval.ChangedCellTileData.Client
open CellGrid FiniteCell FiniteCell.Grid CellGrid.Rect

noncomputable section
set_option warningAsError true
set_option autoImplicit false

/-- On every triadic aligned partition, the actual old average is the matrix
of the contiguous operator average.  This is the native identity needed by the
triadic changed-cell client; no new law or replacement cell is introduced. -/
theorem triadic_oldAverage_eq_contiguousAverage
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (oldCut newCut a r : ℕ) (hr : 0 < r)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) (σ : Phase) (ω : Environment) :
    (cumulativeChangedCellTileData D hfinite oldCut newCut (3 ^ a) r
      (pow_pos (by norm_num : 0 < 3) a) hr (ω, σ)).oldAverage ν hν t =
    datum2OperatorMatrix4 (normalizedCellCoarse_contiguousGridAverage
      D hfinite oldCut σ (smallSquare (1 * r) (Nat.mul_pos (by norm_num : 0 < 1) hr))
      0 (N := 3 ^ a) 0 ν hν t ω) := by
  exact cumulativeChangedCell_oldAverage_eq_contiguousAverage
    D hfinite oldCut newCut (3 ^ a) r (pow_pos (by norm_num : 0 < 3) a) hr
      ν hν t σ ω

end
end SquareIce.ComponentBandBridge.O3ContiguousCellChangedMatrixClient

#check @SquareIce.ComponentBandBridge.O3ContiguousCellChangedMatrix.coherent_native_cumulativeChangedCell_oldAverage_sub_one_sq
#print axioms SquareIce.ComponentBandBridge.O3ContiguousCellChangedMatrix.coherent_native_cumulativeChangedCell_oldAverage_sub_one_sq
#print axioms SquareIce.ComponentBandBridge.O3ContiguousCellChangedMatrixClient.triadic_oldAverage_eq_contiguousAverage
