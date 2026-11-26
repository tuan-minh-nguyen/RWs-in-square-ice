/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.SmallMassFullFieldQjump

/-!
# A genuine small-mass full-process client

The nonconstant nearest-neighbour east-arrow square-ice stream is used on the
finite-orbit stationary model and a square cell of side two.  At mass `1/4`
and amplitude `2`, the old inverse-mass/amplitude premise would require `4≤2`.
The new theorem nevertheless controls the actual full corrected fourth-jump
moment on the original rate-two clock.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace

namespace SquareIce.FullPlaneWalk

open InfiniteVolume InfiniteVolume.StationaryModel InfiniteVolume.StationaryCellTrial
open ComponentBandBridge ComponentBandBridge.ComponentNormalized
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.Response.Grid
open CorrectedNaturalRawExitVisibilityClient
open CelisoReflection.GridTranspose

noncomputable section

/-- The client's amplitude is strictly below the threshold required by the
Wave 98 positive-mass full-process wrapper. -/
theorem smallMassClient_amplitude_below_old_threshold :
    (2 : ℝ) < (1 / 4 : ℝ)⁻¹ := by norm_num

/-- A nonconstant physical source together with the exact small-mass
full-process estimate.  The right side is
`800*|U|*ν⁻⁴*s⁴ = 800*4*4⁴*2⁴` at time one. -/
theorem eastArrowStreamPerturbation_smallMass_fullProcess_client :
    eastArrowStreamPerturbation.toFun exitVisibilityDiagonalEnvironment 0 ≠
      eastArrowStreamPerturbation.toFun
        (SquareIce.reverse exitVisibilityDiagonalEnvironment) 0 ∧
    fullPlaneAnnealedCorrectedFourthJumpMoment FiniteOrbitExample.model
      (boundedCovariantTiledTrialVector FiniteOrbitExample.model
        eastArrowStreamPerturbation (squareRect 2 (by norm_num))
        (1 / 4 : ℝ) (by norm_num)
        (coordinateDatum 0 ((2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)))
        (coordinateDatum 1 ((2 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)))) 0 1 ≤
      13107200 := by
  have hdiag : eastArrowStreamPerturbation.toFun exitVisibilityDiagonalEnvironment 0 = 1 := by
    norm_num [eastArrowStreamPerturbation, exitVisibilityDiagonalEnvironment,
      InfiniteVolume.arrow, SquareIce.arrowOfHeight, SquareIce.diagonalHeight]
  have hrev : eastArrowStreamPerturbation.toFun
      (SquareIce.reverse exitVisibilityDiagonalEnvironment) 0 = -1 := by
    norm_num [eastArrowStreamPerturbation, exitVisibilityDiagonalEnvironment,
      InfiniteVolume.arrow, SquareIce.reverse, SquareIce.arrowOfHeight,
      SquareIce.diagonalHeight]
  constructor
  · rw [hdiag, hrev]
    norm_num
  · have h := fullPlaneAnnealedCorrectedFourthJumpMoment_boundedCovariant_smallMass_le
      FiniteOrbitExample.model eastArrowStreamPerturbation (squareRect 2 (by norm_num))
      (1 / 4 : ℝ) (by norm_num) (by norm_num) (2 : ℝ) (by norm_num)
      (by norm_num [eastArrowStreamPerturbation]) 0 1
    rw [TorusWalk.timeCut_of_nonneg (by norm_num), area_squareRect] at h
    norm_num at h
    exact h

end
end SquareIce.FullPlaneWalk
