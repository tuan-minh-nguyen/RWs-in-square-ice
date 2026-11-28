/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.TiledCorrectorForwardBackwardCurrent
import SquareIce.Probability.TiledCorrectorQjumpPositiveMassStatistics
import SquareIce.Probability.TiledCorrectorQbrsumDivergenceTerminalIntegrability

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Terminal current second moment from the forward/backward residuals

The arrow in the squared-field current has absolute value one. Consequently
the stationary squared norm of the literal `qfb` current is exactly the fourth
cell moment of the full minimizing field, not its second moment. We identify
this moment and combine it with the terminal `qfb` decomposition.

At the terminal time the decomposition is `I = M + Mhat`. Young's inequality
and the two residual-to-bracket comparisons give `E I² ≤ 8*T*E |V|²`.
The two square-integrability hypotheses and the two comparisons are the exact
remaining terminal consequences of the forward/reversed martingale argument;
they are not proved here. For coordinate data under the existing positive-mass
hypotheses, the sharp cell estimate then yields the concrete constant `400`.

No martingale construction, reversed filtration, supremum estimate, `qgood`
concentration, `qbrsum`, QIP, or physical response conclusion is asserted.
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

/-- Squaring the arrow-weighted squared-field current gives the fourth power
of the full minimizing field. The arrow sign disappears exactly. -/
theorem qfbCurrentSquaredNorm_tiledArrowWeightedOriginCurrent
    (G : FiniteRangeFaceField) (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) (a : Environment × GridOffset U) :
    qfbCurrentSquaredNorm (tiledArrowWeightedOriginCurrent G U ν hν P) a =
      ∑ i : Axis, (tiledMinimizingValue G U ν hν P i a 0) ^ 4 := by
  unfold qfbCurrentSquaredNorm tiledArrowWeightedOriginCurrent tiledArrowWeightedSquare
  apply Finset.sum_congr rfl
  intro i _hi
  rcases arrow_pm i a.1 0 with h | h <;> simp [h] <;> ring

/-- The stationary current norm is precisely the full-field fourth cell moment. -/
theorem integral_qfbCurrentSquaredNorm_tiledArrowWeightedOriginCurrent
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (∫ a, qfbCurrentSquaredNorm (tiledArrowWeightedOriginCurrent G U ν hν P) a
      ∂jointLaw D U) = localMinimizingFourthCellMoment D G U ν hν P := by
  unfold localMinimizingFourthCellMoment
  rw [integral_localMinimizing_fourthEnergy]
  simp_rw [qfbCurrentSquaredNorm_tiledArrowWeightedOriginCurrent]
  rw [integral_finsetSum Finset.univ]
  · simp only [Fin.sum_univ_two]
  · intro i _hi
    simpa only [tiledMinimizingJointField_toFun] using
      (tiledMinimizingJointField G U ν hν P i).integrable_fourth_atZero
        (μ := jointLaw D U)

/-- Coordinate-datum form of the exact current/fourth-cell-moment identity. -/
theorem integral_qfbCurrentSquaredNorm_coordinateDatum
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (i : Axis) (q : EuclideanSpace ℝ (Fin 2)) :
    (∫ a, qfbCurrentSquaredNorm (tiledArrowWeightedOriginCurrent G U ν hν
      (coordinateDatum i q)) a ∂jointLaw D U) =
        coordinateFourthCellMoment D G U ν hν i q := by
  exact integral_qfbCurrentSquaredNorm_tiledArrowWeightedOriginCurrent
    D G U ν hν (coordinateDatum i q)

/-- Terminal reduction of the literal divergence-current second moment to the
forward and backward residual/bracket comparisons. These comparisons are the
terminal `L²` content of the still-external martingale argument. -/
theorem integral_tiledDivergenceCurrent_sq_le_eight_of_residualControl
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (start : Lattice) {T : ℝ} (hT : 0 ≤ T)
    (hFint : Integrable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      (qfbForwardResidual U (tiledArrowWeightedOriginCurrent G U ν hν P)
        q.1 start T q.2) ^ 2) (tiledAugmentedQuenchedLaw D U start))
    (hBint : Integrable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      (qfbBackwardResidual U (tiledArrowWeightedOriginCurrent G U ν hν P)
        q.1 start T q.2) ^ 2) (tiledAugmentedQuenchedLaw D U start))
    (hF : (∫ q : (Environment × GridOffset U) × QuenchedSpace,
      (qfbForwardResidual U (tiledArrowWeightedOriginCurrent G U ν hν P)
        q.1 start T q.2) ^ 2 ∂tiledAugmentedQuenchedLaw D U start) ≤
      (tiledAnnealedOccupation D U (fun a =>
        (qfbForwardBracketDensity U
          (tiledArrowWeightedOriginCurrent G U ν hν P) a : ℂ)) start T).re)
    (hB : (∫ q : (Environment × GridOffset U) × QuenchedSpace,
      (qfbBackwardResidual U (tiledArrowWeightedOriginCurrent G U ν hν P)
        q.1 start T q.2) ^ 2 ∂tiledAugmentedQuenchedLaw D U start) ≤
      (tiledAnnealedOccupation D U (fun a =>
        (qfbBackwardBracketDensity U
          (tiledArrowWeightedOriginCurrent G U ν hν P) a : ℂ)) start T).re) :
    (∫ q : (Environment × GridOffset U) × QuenchedSpace,
      (tiledQuenchedDivergenceCurrentIntegral G U ν hν P q.1 start T q.2) ^ 2
      ∂tiledAugmentedQuenchedLaw D U start) ≤
        8 * T * ∫ a, qfbCurrentSquaredNorm
          (tiledArrowWeightedOriginCurrent G U ν hν P) a ∂jointLaw D U := by
  let μ := tiledAugmentedQuenchedLaw D U start
  let F : ((Environment × GridOffset U) × QuenchedSpace) → ℝ := fun q =>
    qfbForwardResidual U (tiledArrowWeightedOriginCurrent G U ν hν P)
      q.1 start T q.2
  let B : ((Environment × GridOffset U) × QuenchedSpace) → ℝ := fun q =>
    qfbBackwardResidual U (tiledArrowWeightedOriginCurrent G U ν hν P)
      q.1 start T q.2
  let I : ((Environment × GridOffset U) × QuenchedSpace) → ℝ := fun q =>
    tiledQuenchedDivergenceCurrentIntegral G U ν hν P q.1 start T q.2
  have hIint : Integrable (fun q => I q ^ 2) μ :=
    integrable_tiledQuenchedDivergenceCurrentIntegral_sq G U ν hν P start T
  have hsumInt : Integrable (fun q => 2 * F q ^ 2 + 2 * B q ^ 2) μ :=
    (hFint.const_mul 2).add (hBint.const_mul 2)
  have hpoint (q : (Environment × GridOffset U) × QuenchedSpace) :
      I q ^ 2 ≤ 2 * F q ^ 2 + 2 * B q ^ 2 := by
    have hdecomp := qfb_residuals_add_tiledQuenchedDivergenceCurrent
      G U ν hν P q.1 start T q.2
    change F q + B q = I q at hdecomp
    rw [← hdecomp]
    nlinarith [sq_nonneg (F q - B q)]
  have hfOcc := re_tiledAnnealedOccupation_qfbForwardBracket_tiled_le
    D G U ν hν P start hT
  have hbOcc := re_tiledAnnealedOccupation_qfbBackwardBracket_tiled_le
    D G U ν hν P start hT
  calc
    (∫ q, I q ^ 2 ∂μ) ≤ ∫ q, (2 * F q ^ 2 + 2 * B q ^ 2) ∂μ :=
      integral_mono hIint hsumInt hpoint
    _ = 2 * (∫ q, F q ^ 2 ∂μ) + 2 * (∫ q, B q ^ 2 ∂μ) := by
      rw [integral_add (hFint.const_mul 2) (hBint.const_mul 2),
        integral_const_mul, integral_const_mul]
    _ ≤ 2 * (tiledAnnealedOccupation D U (fun a =>
          (qfbForwardBracketDensity U
            (tiledArrowWeightedOriginCurrent G U ν hν P) a : ℂ)) start T).re +
        2 * (tiledAnnealedOccupation D U (fun a =>
          (qfbBackwardBracketDensity U
            (tiledArrowWeightedOriginCurrent G U ν hν P) a : ℂ)) start T).re := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hF (by norm_num))
        (mul_le_mul_of_nonneg_left hB (by norm_num))
    _ ≤ 2 * (2 * T * ∫ a, qfbCurrentSquaredNorm
          (tiledArrowWeightedOriginCurrent G U ν hν P) a ∂jointLaw D U) +
        2 * (2 * T * ∫ a, qfbCurrentSquaredNorm
          (tiledArrowWeightedOriginCurrent G U ν hν P) a ∂jointLaw D U) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hfOcc (by norm_num))
        (mul_le_mul_of_nonneg_left hbOcc (by norm_num))
    _ = 8 * T * ∫ a, qfbCurrentSquaredNorm
        (tiledArrowWeightedOriginCurrent G U ν hν P) a ∂jointLaw D U := by ring

/-- Positive-mass coordinate estimate for the actual terminal divergence current. -/
theorem integral_tiledDivergenceCurrent_sq_coordinateDatum_le_four_hundred
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (i : Axis) (s C : ℝ)
    (hC : ∀ (ω : Environment) (x : Lattice), |G.data.toFun ω x| ≤ C)
    (hs : max 1 ν⁻¹ ≤ s) (hsC : 2 * C ≤ s)
    (start : Lattice) {T : ℝ} (hT : 0 ≤ T)
    (hFint : Integrable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      (qfbForwardResidual U (tiledArrowWeightedOriginCurrent G U ν hν
        (coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ))))
        q.1 start T q.2) ^ 2) (tiledAugmentedQuenchedLaw D U start))
    (hBint : Integrable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      (qfbBackwardResidual U (tiledArrowWeightedOriginCurrent G U ν hν
        (coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ))))
        q.1 start T q.2) ^ 2) (tiledAugmentedQuenchedLaw D U start))
    (hF : (∫ q : (Environment × GridOffset U) × QuenchedSpace,
      (qfbForwardResidual U (tiledArrowWeightedOriginCurrent G U ν hν
        (coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ))))
        q.1 start T q.2) ^ 2 ∂tiledAugmentedQuenchedLaw D U start) ≤
      (tiledAnnealedOccupation D U (fun a =>
        (qfbForwardBracketDensity U (tiledArrowWeightedOriginCurrent G U ν hν
          (coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ)))) a : ℂ)) start T).re)
    (hB : (∫ q : (Environment × GridOffset U) × QuenchedSpace,
      (qfbBackwardResidual U (tiledArrowWeightedOriginCurrent G U ν hν
        (coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ))))
        q.1 start T q.2) ^ 2 ∂tiledAugmentedQuenchedLaw D U start) ≤
      (tiledAnnealedOccupation D U (fun a =>
        (qfbBackwardBracketDensity U (tiledArrowWeightedOriginCurrent G U ν hν
          (coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ)))) a : ℂ)) start T).re) :
    (∫ q : (Environment × GridOffset U) × QuenchedSpace,
      (tiledQuenchedDivergenceCurrentIntegral G U ν hν
        (coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ)))
        q.1 start T q.2) ^ 2 ∂tiledAugmentedQuenchedLaw D U start) ≤
        400 * T * Rect.area U * s ^ 8 := by
  have hbase := integral_tiledDivergenceCurrent_sq_le_eight_of_residualControl
    D G U ν hν (coordinateDatum i (s • EuclideanSpace.single i (1 : ℝ)))
    start hT hFint hBint hF hB
  rw [integral_qfbCurrentSquaredNorm_coordinateDatum] at hbase
  have hcell := coordinateFourthCellMoment_le_fifty_of_inv_le
    D G U ν hν i s C hC hs hsC
  calc
    _ ≤ 8 * T * coordinateFourthCellMoment D G U ν hν i
        (s • EuclideanSpace.single i (1 : ℝ)) := hbase
    _ ≤ 8 * T * (50 * Rect.area U * s ^ 8) :=
      mul_le_mul_of_nonneg_left hcell (mul_nonneg (by norm_num) hT)
    _ = 400 * T * Rect.area U * s ^ 8 := by ring

/-- Literal dyadic `hcur` assembly for coordinate data on changing square cells.
The radius is `N n`, the horizon is `2^n*m`, and the datum is
`(e_i, sCell n • e_i)`. Only the four terminal residual `L²` inputs remain. -/
theorem dyadic_tiledDivergenceCurrent_hcur_coordinateDatum_of_residualControl
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (i : Axis) (sCell : ℕ → ℝ) (C : ℝ)
    (hC : ∀ n (ω : Environment) (x : Lattice), |(G n).data.toFun ω x| ≤ C)
    (hsMass : ∀ n, max 1 (ν n)⁻¹ ≤ sCell n)
    (hsC : ∀ n, 2 * C ≤ sCell n) (start : Lattice) {m : ℝ} (hm : 0 ≤ m)
    (hFint : ∀ n, Integrable (fun q :
      (Environment × GridOffset (squareRect (N n) (hN n))) × QuenchedSpace =>
      (qfbForwardResidual (squareRect (N n) (hN n))
        (tiledArrowWeightedOriginCurrent (G n) (squareRect (N n) (hN n)) (ν n) (hν n)
          (coordinateDatum i (sCell n • EuclideanSpace.single i (1 : ℝ))))
        q.1 start ((2 : ℝ) ^ n * m) q.2) ^ 2)
      (tiledAugmentedQuenchedLaw D (squareRect (N n) (hN n)) start))
    (hBint : ∀ n, Integrable (fun q :
      (Environment × GridOffset (squareRect (N n) (hN n))) × QuenchedSpace =>
      (qfbBackwardResidual (squareRect (N n) (hN n))
        (tiledArrowWeightedOriginCurrent (G n) (squareRect (N n) (hN n)) (ν n) (hν n)
          (coordinateDatum i (sCell n • EuclideanSpace.single i (1 : ℝ))))
        q.1 start ((2 : ℝ) ^ n * m) q.2) ^ 2)
      (tiledAugmentedQuenchedLaw D (squareRect (N n) (hN n)) start))
    (hF : ∀ n, (∫ q :
      (Environment × GridOffset (squareRect (N n) (hN n))) × QuenchedSpace,
      (qfbForwardResidual (squareRect (N n) (hN n))
        (tiledArrowWeightedOriginCurrent (G n) (squareRect (N n) (hN n)) (ν n) (hν n)
          (coordinateDatum i (sCell n • EuclideanSpace.single i (1 : ℝ))))
        q.1 start ((2 : ℝ) ^ n * m) q.2) ^ 2
      ∂tiledAugmentedQuenchedLaw D (squareRect (N n) (hN n)) start) ≤
      (tiledAnnealedOccupation D (squareRect (N n) (hN n)) (fun a =>
        (qfbForwardBracketDensity (squareRect (N n) (hN n))
          (tiledArrowWeightedOriginCurrent (G n) (squareRect (N n) (hN n)) (ν n) (hν n)
            (coordinateDatum i (sCell n • EuclideanSpace.single i (1 : ℝ)))) a : ℂ))
        start ((2 : ℝ) ^ n * m)).re)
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
  intro n
  have hTn : 0 ≤ (2 : ℝ) ^ n * m := mul_nonneg (by positivity) hm
  have hbase := integral_tiledDivergenceCurrent_sq_coordinateDatum_le_four_hundred
    D (G n) (squareRect (N n) (hN n)) (ν n) (hν n) i (sCell n) C
    (hC n) (hsMass n) (hsC n) start hTn (hFint n) (hBint n) (hF n) (hB n)
  simpa only [area_squareRect] using hbase

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
