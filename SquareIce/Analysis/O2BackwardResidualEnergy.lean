/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.TiledCorrectorBackwardGlobalAssembly

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# Fixed-time backward residual energy normalization

The completed-arrival and real-time reversal work identifies the second moment
of the literal backward residual with its backward bracket occupation.  This
module writes that occupation as `T` times the stationary bracket expectation
and then bounds it by the stationary unweighted current second moment.  The
underlying residual is unchanged, so the unfinished holding-interval drift is
included.  No real-interval maximal inequality is asserted.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.O2BackwardResidualEnergy

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

/-- The second moment of the literal backward residual is exactly the horizon
times the stationary expectation of its adjoint bracket density.  The
hypotheses are exactly those of the accepted real-time backward comparison. -/
theorem integral_qfbBackwardResidual_sq_eq_time_integral_backwardBracket
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B E : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (hE : ∀ a, ‖qfbBackwardBracketDensity U V a‖ ≤ E)
    (start : Lattice) {T : ℝ} (hT : 0 ≤ T) :
    (∫ q : (Environment × GridOffset U) × QuenchedSpace,
      (qfbBackwardResidual U V q.1 start T q.2) ^ 2
      ∂tiledAugmentedQuenchedLaw D U start) =
    T * ∫ a, qfbBackwardBracketDensity U V a ∂jointLaw D U := by
  rw [integral_qfbBackwardResidual_sq_eq_annealedOccupation D U V hV hB hE start hT]
  have hm : Measurable (fun a => (qfbBackwardBracketDensity U V a : ℂ)) :=
    Complex.measurable_ofReal.comp (measurable_qfbBackwardBracketDensity V hV)
  have hEc : ∀ a, ‖(qfbBackwardBracketDensity U V a : ℂ)‖ ≤ E := by
    intro a
    simpa only [Complex.norm_real] using hE a
  rw [tiledAnnealedOccupation_eq D U _ hm hEc start T]
  simp [RCLike.real_smul_eq_coe_mul, integral_complex_ofReal, Complex.mul_re]

/-- Fixed-time backward residual `L²` energy estimate.  The current bound also
supplies square integrability on the stationary probability law; no separate
moment hypothesis or finished-drift approximation is introduced. -/
theorem integral_qfbBackwardResidual_sq_le_two_mul_time_energy
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B E : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (hE : ∀ a, ‖qfbBackwardBracketDensity U V a‖ ≤ E)
    (start : Lattice) {T : ℝ} (hT : 0 ≤ T) :
    (∫ q : (Environment × GridOffset U) × QuenchedSpace,
      (qfbBackwardResidual U V q.1 start T q.2) ^ 2
      ∂tiledAugmentedQuenchedLaw D U start) ≤
    2 * T * ∫ a, qfbCurrentSquaredNorm V a ∂jointLaw D U := by
  have hsquare {y C : ℝ} (hy : ‖y‖ ≤ C) : y ^ 2 ≤ C ^ 2 := by
    have hC : 0 ≤ C := (norm_nonneg y).trans hy
    have hya : |y| ≤ C := by simpa only [Real.norm_eq_abs] using hy
    have hs := (sq_le_sq₀ (abs_nonneg y) hC).2 hya
    simpa only [sq_abs] using hs
  have hVsq : ∀ i, Integrable (fun a => (V i a) ^ 2) (jointLaw D U) := by
    intro i
    apply Integrable.of_bound ((hV i).pow_const 2).aestronglyMeasurable (B ^ 2)
    filter_upwards [] with a
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (V i a))]
    exact hsquare (hB i a)
  rw [integral_qfbBackwardResidual_sq_eq_time_integral_backwardBracket
    D U V hV hB hE start hT]
  calc
    T * (∫ a, qfbBackwardBracketDensity U V a ∂jointLaw D U) ≤
        T * (2 * ∫ a, qfbCurrentSquaredNorm V a ∂jointLaw D U) :=
      mul_le_mul_of_nonneg_left (integral_qfbBackwardBracketDensity_le D U V hVsq) hT
    _ = 2 * T * ∫ a, qfbCurrentSquaredNorm V a ∂jointLaw D U := by ring

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.O2BackwardResidualEnergy
