/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Original-law fixed-interval `qcur` assembly

Only the literal original backward interval estimate remains a premise.  The
adjoint estimate is not used as its substitute.  Both completed brackets and
both unfinished-drift budgets `2 * (4*B*T)^2` remain visible.  `ENNReal`
lintegrals avoid any additional real-maximum integrability premise.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.Analysis.O2OriginalQcurFixedInterval

noncomputable section

open SquareIce SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis.O2ForwardRealIntervalMaximal
open SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal

/-- Squared original-backward residual maximum over every real time in `[0,T]`. -/
def qfbOriginalBackwardResidualIntervalMaxSqENN {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0)
    (z : QuenchedSpace) : ℝ≥0∞ :=
  ⨆ t ≤ T, ENNReal.ofReal ‖qfbBackwardResidual U V a start (t : ℝ) z‖ ^ 2

/-- Squared original divergence-current maximum over every real time in `[0,T]`. -/
def qfbOriginalDivergenceCurrentIntervalMaxSqENN {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0)
    (z : QuenchedSpace) : ℝ≥0∞ :=
  ⨆ t ≤ T, ENNReal.ofReal
    ‖qfbCurrentOccupation U (qfbCurrentDivergence U V) a start (t : ℝ) z‖ ^ 2

/-- Pointwise comparison using only the original algebraic residual identity. -/
theorem qfbOriginalDivergenceCurrentIntervalMaxSqENN_le {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0)
    (z : QuenchedSpace) :
    qfbOriginalDivergenceCurrentIntervalMaxSqENN V a start T z ≤
      2 * qfbForwardResidualIntervalMaxSqENN V a start T z +
        2 * qfbOriginalBackwardResidualIntervalMaxSqENN V a start T z := by
  let F : ℝ≥0 → ℝ≥0∞ := fun t =>
    ENNReal.ofReal ‖qfbForwardResidual U V a start (t : ℝ) z‖ ^ 2
  let H : ℝ≥0 → ℝ≥0∞ := fun t =>
    ENNReal.ofReal ‖qfbBackwardResidual U V a start (t : ℝ) z‖ ^ 2
  let I : ℝ≥0 → ℝ≥0∞ := fun t =>
    ENNReal.ofReal
      ‖qfbCurrentOccupation U (qfbCurrentDivergence U V) a start (t : ℝ) z‖ ^ 2
  have hpoint (t : ℝ≥0) : I t ≤ 2 * F t + 2 * H t := by
    have hsq :
        ‖qfbCurrentOccupation U (qfbCurrentDivergence U V) a start (t : ℝ) z‖ ^ 2 ≤
          2 * ‖qfbForwardResidual U V a start (t : ℝ) z‖ ^ 2 +
            2 * ‖qfbBackwardResidual U V a start (t : ℝ) z‖ ^ 2 := by
      rw [← qfb_residuals_add U V a start (t : ℝ) z]
      have htriangle := norm_add_le
        (qfbForwardResidual U V a start (t : ℝ) z)
        (qfbBackwardResidual U V a start (t : ℝ) z)
      have hsquare := (sq_le_sq₀ (norm_nonneg _)
        (add_nonneg (norm_nonneg _) (norm_nonneg _))).2 htriangle
      nlinarith [sq_nonneg (‖qfbForwardResidual U V a start (t : ℝ) z‖ -
        ‖qfbBackwardResidual U V a start (t : ℝ) z‖)]
    dsimp only [I, F, H]
    calc
      ENNReal.ofReal
          ‖qfbCurrentOccupation U (qfbCurrentDivergence U V) a start (t : ℝ) z‖ ^ 2 =
        ENNReal.ofReal
          (‖qfbCurrentOccupation U (qfbCurrentDivergence U V) a start (t : ℝ) z‖ ^ 2) :=
        (ENNReal.ofReal_pow (norm_nonneg _) 2).symm
      _ ≤
        ENNReal.ofReal (2 * ‖qfbForwardResidual U V a start (t : ℝ) z‖ ^ 2 +
          2 * ‖qfbBackwardResidual U V a start (t : ℝ) z‖ ^ 2) :=
        ENNReal.ofReal_le_ofReal hsq
      _ = (2 : ℝ≥0∞) * ENNReal.ofReal
            ‖qfbForwardResidual U V a start (t : ℝ) z‖ ^ 2 +
          (2 : ℝ≥0∞) * ENNReal.ofReal
            ‖qfbBackwardResidual U V a start (t : ℝ) z‖ ^ 2 := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_pow (norm_nonneg _),
          ENNReal.ofReal_pow (norm_nonneg _)]
        norm_num
  change (⨆ t ≤ T, I t) ≤ 2 * (⨆ t ≤ T, F t) + 2 * (⨆ t ≤ T, H t)
  refine iSup_le fun t => iSup_le fun ht => (hpoint t).trans ?_
  have hFt : F t ≤ ⨆ t ≤ T, F t := le_iSup₂_of_le t ht le_rfl
  have hHt : H t ≤ ⨆ t ≤ T, H t := le_iSup₂_of_le t ht le_rfl
  exact add_le_add
    (mul_le_mul_right hFt (2 : ℝ≥0∞))
    (mul_le_mul_right hHt (2 : ℝ≥0∞))

/-- Original-law fixed-interval completed-bracket `L²` assembly.

The sole additional premise is the original backward interval estimate under
the original Dynkin law; no adjoint result is identified with that premise. -/
theorem O2OriginalQcurFixedIntervalCompletedBracketL2 {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0)
    (hback :
      (∫⁻ z, qfbOriginalBackwardResidualIntervalMaxSqENN V a start T z
        ∂dynkinQuenchedClockSkeletonLaw a.1 start) ≤
      ENNReal.ofReal (
        8 * (∫ z, qfbBackwardTerminalBracket U V a start
          (firstArrivalAfter (T : ℝ)) z ∂dynkinQuenchedClockSkeletonLaw a.1 start) +
        2 * (4 * B * (T : ℝ)) ^ 2)) :
    (∫⁻ z, qfbOriginalDivergenceCurrentIntervalMaxSqENN V a start T z
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) ≤
    2 * ENNReal.ofReal (
        8 * (∫ z, qfbTerminalBracket V a start (firstArrivalAfter (T : ℝ)) z
          ∂dynkinQuenchedClockSkeletonLaw a.1 start) +
        2 * (4 * B * (T : ℝ)) ^ 2) +
    2 * ENNReal.ofReal (
        8 * (∫ z, qfbBackwardTerminalBracket U V a start
          (firstArrivalAfter (T : ℝ)) z ∂dynkinQuenchedClockSkeletonLaw a.1 start) +
        2 * (4 * B * (T : ℝ)) ^ 2) := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  let F : QuenchedSpace → ℝ≥0∞ := qfbForwardResidualIntervalMaxSqENN V a start T
  let H : QuenchedSpace → ℝ≥0∞ := qfbOriginalBackwardResidualIntervalMaxSqENN V a start T
  have hFm : Measurable F := measurable_qfbForwardResidualIntervalMaxSqENN V hV a start T
  have hforward := lintegral_qfbForwardResidualIntervalMaxSq_le V hV hB a start T
  calc
    (∫⁻ z, qfbOriginalDivergenceCurrentIntervalMaxSqENN V a start T z ∂P) ≤
        ∫⁻ z, (2 * F z + 2 * H z) ∂P :=
      lintegral_mono fun z => qfbOriginalDivergenceCurrentIntervalMaxSqENN_le V a start T z
    _ = 2 * (∫⁻ z, F z ∂P) + 2 * (∫⁻ z, H z ∂P) := by
      rw [lintegral_add_left (hFm.const_mul 2), lintegral_const_mul _ hFm,
        lintegral_const_mul' 2 H (by simp)]
    _ ≤ _ := add_le_add (mul_le_mul_right hforward 2) (mul_le_mul_right hback 2)

end

end SquareIce.Analysis.O2OriginalQcurFixedInterval
