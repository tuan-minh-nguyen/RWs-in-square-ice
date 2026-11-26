/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ActualCutoffPositiveMassCellStatistics
import SquareIce.Analysis.CellJoinedGraph

/-!
# A nonconstant physical stream-perturbation client

The east-arrow square-ice stream is evaluated on the native diagonal
configuration and its reversal.  Its fourth cell moment is then bounded at
mass `1/4` on the genuine two-by-two cell and the genuine finite-orbit model.
The integral is over that model's exact independent environment/offset joint
law, not over an abstract or renamed measure.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace

namespace SquareIce.ComponentBandBridge

open Components ComponentTranslation InfiniteVolume
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open FullPlaneWalk
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient

noncomputable section

/-- The east physical stream is one at the origin of the native diagonal
square-ice environment. -/
theorem eastArrowStreamPerturbation_diagonal :
    eastArrowStreamPerturbation.toFun exitVisibilityDiagonalEnvironment 0 = 1 := by
  norm_num [eastArrowStreamPerturbation, exitVisibilityDiagonalEnvironment,
    InfiniteVolume.arrow, SquareIce.arrowOfHeight, SquareIce.diagonalHeight]

/-- Reversing every arrow negates the same physical stream coordinate. -/
theorem eastArrowStreamPerturbation_reverse_diagonal :
    eastArrowStreamPerturbation.toFun
      (SquareIce.reverse exitVisibilityDiagonalEnvironment) 0 = -1 := by
  norm_num [eastArrowStreamPerturbation, exitVisibilityDiagonalEnvironment,
    InfiniteVolume.arrow, SquareIce.reverse, SquareIce.arrowOfHeight,
    SquareIce.diagonalHeight]

/-- The perturbation is nonzero and nonconstant on actual square-ice
environments; no zero-observable or finite-cell constant-source client is used. -/
theorem eastArrowStreamPerturbation_nonconstant :
    eastArrowStreamPerturbation.toFun exitVisibilityDiagonalEnvironment 0 ≠
      eastArrowStreamPerturbation.toFun
        (SquareIce.reverse exitVisibilityDiagonalEnvironment) 0 := by
  rw [eastArrowStreamPerturbation_diagonal,
    eastArrowStreamPerturbation_reverse_diagonal]
  norm_num

/-- Exact positive-mass cell-moment bound for the nonconstant physical stream
perturbation on `rect22`, under the finite orbit's literal joint law. -/
theorem eastArrowStreamPerturbation_finiteOrbit_quarterMass_cellMoment_le :
    ComponentNormalized.boundedCovariantCoordinateFourthCellMoment
      FiniteOrbitExample.model eastArrowStreamPerturbation CellGrid.Rect.rect22
      (1 / 4 : ℝ) (by norm_num) 0
      ((4 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) ≤
        50 * (2 : ℝ) ^ 2 * 4 ^ 8 := by
  have h := ComponentNormalized.boundedCovariantCoordinateFourthCellMoment_canonicalAmplitude_le
    FiniteOrbitExample.model eastArrowStreamPerturbation CellGrid.Rect.rect22
    (1 / 4 : ℝ) (by norm_num) 0
  norm_num [ComponentNormalized.positiveMassCellAmplitude,
    eastArrowStreamPerturbation, Rect.area, CellGrid.Rect.rect22] at h ⊢
  exact h

end

end SquareIce.ComponentBandBridge
