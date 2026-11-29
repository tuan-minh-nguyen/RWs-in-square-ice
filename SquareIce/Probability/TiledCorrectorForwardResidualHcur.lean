/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.TiledCorrectorForwardResidualAnnealed

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-!
# Dyadic `hcur` after the forward residual/bracket identity

The forward comparison is discharged by the accepted forward completed-bracket
and real-time defect modules plus the occupation theorem in the parent module.
The changing-square theorem therefore retains only the genuine backward
residual/bracket comparison. Its radius, horizon, arbitrary starting point,
coordinate datum and normalization are unchanged.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection.GridTranspose

/-- Changing-square-cell `hcur` with the forward comparison proved. Only the
backward residual/bracket comparison remains an input. -/
theorem dyadic_tiledDivergenceCurrent_hcur_coordinateDatum_of_backwardResidualBracket
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (i : Axis) (sCell : ℕ → ℝ) (C : ℝ)
    (hC : ∀ n (ω : Environment) (x : Lattice), |(G n).data.toFun ω x| ≤ C)
    (hsMass : ∀ n, max 1 (ν n)⁻¹ ≤ sCell n)
    (hsC : ∀ n, 2 * C ≤ sCell n) (start : Lattice) {m : ℝ} (hm : 0 ≤ m)
    (hB : ∀ n, (∫ q :
      (Environment × GridOffset (squareRect (N n) (hN n))) × QuenchedSpace,
      (qfbBackwardResidual (squareRect (N n) (hN n))
        (tiledArrowWeightedOriginCurrent (G n) (squareRect (N n) (hN n)) (ν n) (hν n)
          (coordinateDatum i (sCell n • EuclideanSpace.single i (1 : ℝ))))
        q.1 start ((2 : ℝ) ^ n * m) q.2) ^ 2
      ∂tiledAugmentedQuenchedLaw D (squareRect (N n) (hN n)) start) ≤
      (tiledAnnealedOccupation D (squareRect (N n) (hN n)) (fun a =>
        (qfbBackwardBracketDensity (squareRect (N n) (hN n))
          (tiledArrowWeightedOriginCurrent (G n) (squareRect (N n) (hN n)) (ν n) (hν n)
            (coordinateDatum i (sCell n • EuclideanSpace.single i (1 : ℝ)))) a : ℂ))
        start ((2 : ℝ) ^ n * m)).re) :
    ∀ n, (∫ q : (Environment × GridOffset (squareRect (N n) (hN n))) × QuenchedSpace,
      (tiledQuenchedDivergenceCurrentIntegral (G n) (squareRect (N n) (hN n))
        (ν n) (hν n) (coordinateDatum i (sCell n • EuclideanSpace.single i (1 : ℝ)))
        q.1 start ((2 : ℝ) ^ n * m) q.2) ^ 2
      ∂tiledAugmentedQuenchedLaw D (squareRect (N n) (hN n)) start) ≤
        400 * ((2 : ℝ) ^ n * m) * (N n : ℝ) ^ 2 * sCell n ^ 8 := by
  have hTn (n : ℕ) : 0 ≤ (2 : ℝ) ^ n * m := mul_nonneg (by positivity) hm
  exact dyadic_tiledDivergenceCurrent_hcur_coordinateDatum_of_residualBracket
    D G N hN ν hν i sCell C hC hsMass hsC start hm
    (fun n => (integral_qfbForwardResidual_sq_tiled_eq_bracketOccupation
      D (G n) (squareRect (N n) (hN n)) (ν n) (hν n)
      (coordinateDatum i (sCell n • EuclideanSpace.single i (1 : ℝ))) start (hTn n)).le)
    hB

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
