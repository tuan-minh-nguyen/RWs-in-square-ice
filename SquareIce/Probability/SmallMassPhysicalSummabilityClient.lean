/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.SmallMassPhysicalSummability
import SquareIce.Probability.SmallMassFullFieldQjumpClient

/-!
# East-arrow client for reciprocal-mass dyadic summability

The existing nonconstant nearest-neighbour east-arrow field is kept unchanged.
The new conclusion concerns the entire normalized fourth-jump series on the
reciprocal mass ladder.  The expanded process expression is retained in the
client statement so that the result is visibly not merely a scalar cell-moment
or a restatement of the tail estimate.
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

/-- The nonconstant physical east-arrow source and nonconstant mass ladder give
an unconditionally summable full corrected fourth-jump series on the genuine
finite-orbit law.  At every index, `2 < ν_n⁻¹`, so the old amplitude/mass
compatibility route is unavailable. -/
theorem eastArrowStreamPerturbation_reciprocalMass_fullDyadicSummability :
    eastArrowStreamPerturbation.toFun exitVisibilityDiagonalEnvironment 0 ≠
      eastArrowStreamPerturbation.toFun
        (SquareIce.reverse exitVisibilityDiagonalEnvironment) 0 ∧
    physicalReciprocalMass 0 ≠ physicalReciprocalMass 1 ∧
    (∀ n : ℕ, (2 : ℝ) < (physicalReciprocalMass n)⁻¹) ∧
    Summable (fun n : ℕ =>
      fullPlaneAnnealedCorrectedFourthJumpMoment FiniteOrbitExample.model
        (boundedCovariantTiledTrialVector FiniteOrbitExample.model
          eastArrowStreamPerturbation (squareRect 1 (by norm_num))
          (physicalReciprocalMass n) (physicalReciprocalMass_pos n)
          (coordinateDatum 0 ((2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)))
          (coordinateDatum 1 ((2 : ℝ) • EuclideanSpace.single 1 (1 : ℝ))))
        0 ((2 : ℝ) ^ n * 1) / qpaperNormalization ((2 : ℝ) ^ n) 2 ^ 4) := by
  refine ⟨eastArrowStreamPerturbation_smallMass_fullProcess_client.1,
    physicalReciprocalMass_zero_ne_one, two_lt_physicalReciprocalMass_inv, ?_⟩
  exact summable_physicalReciprocalMassUnitCellFourthJumpError
    FiniteOrbitExample.model eastArrowStreamPerturbation
    (by norm_num [eastArrowStreamPerturbation]) 0 (m := 1) (by norm_num)

end
end SquareIce.FullPlaneWalk
