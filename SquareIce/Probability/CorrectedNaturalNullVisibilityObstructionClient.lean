/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.CorrectedNaturalNullVisibilityObstruction

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# Exact numeric mass of the non-null lost-prefix cylinder

This client instantiates the general product formula at the same first-gap
interval used by the AE-obstruction proof.  The positive exponential mass and
outgoing probability `1/2` are retained symbolically; no positivity is hidden
in an unexpanded numerical placeholder.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalNullVisibilityObstructionClient

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalPrefixLossClient
open SquareIce.FullPlaneWalk.CorrectedNaturalRawExitVisibilityClient
open SquareIce.FullPlaneWalk.CorrectedNaturalNullVisibilityObstruction

/-- Exact native quenched mass on the concrete `(2/3,3/4]` cylinder. -/
theorem measure_lostFirstGapCylinder_twoThirds_threeQuarters (start : Lattice) :
    independentQuenchedLaw exitVisibilityDiagonalEnvironment start
        (lostFirstGapCylinder (2 / 3 : ℝ) (3 / 4 : ℝ)) =
      ENNReal.ofReal (Real.exp (-(4 / 3 : ℝ)) - Real.exp (-(3 / 2 : ℝ))) *
        ENNReal.ofReal (Real.exp (-2)) * (1 / 2 : ℝ≥0∞) := by
  convert measure_lostFirstGapCylinder_diagonal start
    (l := (2 / 3 : ℝ)) (u := (3 / 4 : ℝ)) (by norm_num) (by norm_num) using 1;
    norm_num

/-- A compact positivity form for direct use in non-null-visibility arguments. -/
theorem measure_lostFirstGapCylinder_twoThirds_threeQuarters_pos (start : Lattice) :
    0 < independentQuenchedLaw exitVisibilityDiagonalEnvironment start
      (lostFirstGapCylinder (2 / 3 : ℝ) (3 / 4 : ℝ)) := by
  exact bot_lt_iff_ne_bot.mpr
    (measure_lostFirstGapCylinder_diagonal_ne_zero start (by norm_num) (by norm_num))

end

end SquareIce.FullPlaneWalk.CorrectedNaturalNullVisibilityObstructionClient
