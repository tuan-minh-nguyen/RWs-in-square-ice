/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.TiledCorrectorBackwardAdjointKernel
import SquareIce.Probability.CompletedJumpSecondMoment

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Completed backward-current innovation

For a fixed augmented state `a`, put `d = qfbBackwardCompensator U V a`.
Under the adjoint outgoing law and an independent rate-two holding time `r`,
the completed innovation is

`J - d/2 + (1/2-r)*d = J-r*d`.

Its mean is zero. Its second moment is exactly
`qfbBackwardBracketDensity U V a / 2`: the holding variance supplies `d²/4`,
which cancels the square of the discrete mean subtraction. The mixed term is
integrated and vanishes by the centred exponential mean.

This file is a completed-one-jump statement. It does not sample at a random
count, identify a deterministic-time reversed path, or assert the terminal
`hcur` estimate.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival.SecondMoment
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

/-- The real centered holding coordinate at rate two. -/
def qfbCenteredHolding (r : ℝ) : ℝ := (1 / 2 : ℝ) - r

/-- The centered holding coordinate is integrable. -/
theorem integrable_qfbCenteredHolding :
    Integrable qfbCenteredHolding (expMeasure (2 : ℝ)) := by
  exact (integrable_const (1 / 2 : ℝ)).sub
    SquareIce.Probability.integrable_id_expMeasure_two

/-- The centered rate-two holding coordinate has mean zero. -/
theorem integral_qfbCenteredHolding :
    (∫ r, qfbCenteredHolding r ∂expMeasure (2 : ℝ)) = 0 := by
  have hid : Integrable (fun r : ℝ => r) (expMeasure (2 : ℝ)) := by
    change Integrable id (expMeasure (2 : ℝ))
    exact SquareIce.Probability.integrable_id_expMeasure_two
  unfold qfbCenteredHolding
  rw [integral_sub (integrable_const _) hid,
    integral_const, probReal_univ, one_smul,
    SquareIce.Probability.integral_id_expMeasure_two]
  norm_num

/-- The square of the centered holding coordinate is integrable. -/
theorem integrable_qfbCenteredHolding_sq :
    Integrable (fun r => (qfbCenteredHolding r) ^ 2) (expMeasure (2 : ℝ)) := by
  have h0 : Integrable (fun _r : ℝ => (1 / 4 : ℝ)) (expMeasure (2 : ℝ)) :=
    integrable_const _
  have h1 : Integrable (fun r : ℝ => r) (expMeasure (2 : ℝ)) :=
    SquareIce.Probability.integrable_id_expMeasure_two
  have h2 : Integrable (fun r : ℝ => r ^ 2) (expMeasure (2 : ℝ)) :=
    SquareIce.Probability.integrable_pow_expMeasure_of_pos (by norm_num) 2
  apply ((h0.sub h1).add h2).congr
  filter_upwards with r
  simp only [Pi.add_apply, Pi.sub_apply, qfbCenteredHolding]
  ring

/-- The rate-two holding variance is one quarter. -/
theorem integral_qfbCenteredHolding_sq :
    (∫ r, (qfbCenteredHolding r) ^ 2 ∂expMeasure (2 : ℝ)) = 1 / 4 := by
  have h0 : Integrable (fun _r : ℝ => (1 / 4 : ℝ)) (expMeasure (2 : ℝ)) :=
    integrable_const _
  have h1 : Integrable (fun r : ℝ => r) (expMeasure (2 : ℝ)) :=
    SquareIce.Probability.integrable_id_expMeasure_two
  have h2 : Integrable (fun r : ℝ => r ^ 2) (expMeasure (2 : ℝ)) :=
    SquareIce.Probability.integrable_pow_expMeasure_of_pos (by norm_num) 2
  calc
    (∫ r, (qfbCenteredHolding r) ^ 2 ∂expMeasure (2 : ℝ)) =
        ∫ r, ((1 / 4 : ℝ) - r + r ^ 2) ∂expMeasure (2 : ℝ) := by
      apply integral_congr_ae
      filter_upwards with r
      simp only [qfbCenteredHolding]
      ring
    _ = (∫ r, ((1 / 4 : ℝ) - r) ∂expMeasure (2 : ℝ)) +
          ∫ r : ℝ, r ^ 2 ∂expMeasure (2 : ℝ) :=
      integral_add (h0.sub h1) h2
    _ = (∫ _r : ℝ, (1 / 4 : ℝ) ∂expMeasure (2 : ℝ)) -
          (∫ r : ℝ, r ∂expMeasure (2 : ℝ)) +
          ∫ r : ℝ, r ^ 2 ∂expMeasure (2 : ℝ) := by
      rw [integral_sub h0 h1]
    _ = 1 / 4 := by
      rw [integral_const, probReal_univ, one_smul,
        SquareIce.Probability.integral_id_expMeasure_two,
        SquareIce.Probability.integral_pow_expMeasure_of_pos (by norm_num) 2]
      norm_num [Nat.factorial]

/-- One completed backward innovation at a fixed augmented pre-jump state.
It combines the uncentered signed current jump, the predictable discrete mean,
and the centered holding-time correction. -/
def qfbBackwardCompletedInnovation (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (y : ℝ × Choice) : ℝ :=
  qfbSignedJump V a y.2 - qfbBackwardCompensator U V a / 2 +
    qfbCenteredHolding y.1 * qfbBackwardCompensator U V a

/-- The completed innovation is literally the jump minus its holding-time
multiple of the backward compensator. -/
theorem qfbBackwardCompletedInnovation_eq_jump_sub (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (y : ℝ × Choice) :
    qfbBackwardCompletedInnovation U V a y =
      qfbSignedJump V a y.2 - y.1 * qfbBackwardCompensator U V a := by
  unfold qfbBackwardCompletedInnovation qfbCenteredHolding
  ring

/-- Conditional on a completed prefix (represented here by its fixed augmented
pre-jump state), the next completed backward innovation has mean zero. -/
theorem integral_qfbBackwardCompletedInnovation (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) :
    (∫ y, qfbBackwardCompletedInnovation U V a y ∂
      (expMeasure (2 : ℝ)).prod (qfbAdjointChoicePMF U a).toMeasure) = 0 := by
  let d : ℝ := qfbBackwardCompensator U V a
  let J : Choice → ℝ := qfbSignedJump V a
  let μ : Measure ℝ := expMeasure (2 : ℝ)
  let ν : Measure Choice := (qfbAdjointChoicePMF U a).toMeasure
  have hJ : Integrable (fun y : ℝ × Choice => J y.2 - d / 2) (μ.prod ν) :=
    (Integrable.of_finite : Integrable (fun c => J c - d / 2) ν).comp_snd μ
  have hH : Integrable (fun y : ℝ × Choice => qfbCenteredHolding y.1 * d)
      (μ.prod ν) := integrable_qfbCenteredHolding.mul_const d |>.comp_fst ν
  change (∫ y, (J y.2 - d / 2) + qfbCenteredHolding y.1 * d ∂μ.prod ν) = 0
  rw [integral_add hJ hH]
  have hchoice : (∫ y : ℝ × Choice, (J y.2 - d / 2) ∂μ.prod ν) = 0 := by
    rw [integral_fun_snd (fun c => J c - d / 2), probReal_univ, one_smul]
    have hJν : Integrable J ν := Integrable.of_finite
    rw [integral_sub hJν (integrable_const _), integral_const, probReal_univ,
      one_smul]
    change (∫ c, qfbSignedJump V a c ∂(qfbAdjointChoicePMF U a).toMeasure) -
      qfbBackwardCompensator U V a / 2 = 0
    rw [integral_qfbSignedJump_adjoint]
    ring
  rw [hchoice, zero_add, integral_prod_mul qfbCenteredHolding (fun _ => d),
    integral_qfbCenteredHolding, integral_const, probReal_univ, one_smul, zero_mul]

/-- The completed one-jump second moment is exactly half the literal backward
bracket density. No boundedness or independence of the outgoing choices from
their past is needed beyond the fixed-prefix product kernel. -/
theorem integral_qfbBackwardCompletedInnovation_sq (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) :
    (∫ y, (qfbBackwardCompletedInnovation U V a y) ^ 2 ∂
      (expMeasure (2 : ℝ)).prod (qfbAdjointChoicePMF U a).toMeasure) =
      qfbBackwardBracketDensity U V a / 2 := by
  let d : ℝ := qfbBackwardCompensator U V a
  let J : Choice → ℝ := qfbSignedJump V a
  let μ : Measure ℝ := expMeasure (2 : ℝ)
  let ν : Measure Choice := (qfbAdjointChoicePMF U a).toMeasure
  have hAν : Integrable (fun c => (J c - d / 2) ^ 2) ν := Integrable.of_finite
  have hA : Integrable (fun y : ℝ × Choice => (J y.2 - d / 2) ^ 2) (μ.prod ν) :=
    hAν.comp_snd μ
  have hBμ : Integrable (fun r => (qfbCenteredHolding r * d) ^ 2) μ := by
    have heq : (fun r => (qfbCenteredHolding r * d) ^ 2) =
        fun r => (qfbCenteredHolding r) ^ 2 * d ^ 2 := by
      funext r
      ring
    rw [heq]
    exact integrable_qfbCenteredHolding_sq.mul_const _
  have hB : Integrable (fun y : ℝ × Choice => (qfbCenteredHolding y.1 * d) ^ 2)
      (μ.prod ν) := hBμ.comp_fst ν
  have hCchoice : Integrable (fun c => 2 * (J c - d / 2) * d) ν :=
    Integrable.of_finite
  have hC : Integrable (fun y : ℝ × Choice =>
      2 * (J y.2 - d / 2) * (qfbCenteredHolding y.1 * d)) (μ.prod ν) := by
    have hp := integrable_qfbCenteredHolding.mul_prod hCchoice (μ := μ) (ν := ν)
    apply hp.congr
    filter_upwards with y
    ring
  change (∫ y, ((J y.2 - d / 2) + qfbCenteredHolding y.1 * d) ^ 2 ∂μ.prod ν) = _
  have hpoint (y : ℝ × Choice) :
      ((J y.2 - d / 2) + qfbCenteredHolding y.1 * d) ^ 2 =
        (J y.2 - d / 2) ^ 2 + (qfbCenteredHolding y.1 * d) ^ 2 +
          2 * (J y.2 - d / 2) * (qfbCenteredHolding y.1 * d) := by ring
  simp_rw [hpoint]
  have hsplit : (∫ y : ℝ × Choice,
      (J y.2 - d / 2) ^ 2 + (qfbCenteredHolding y.1 * d) ^ 2 +
        2 * (J y.2 - d / 2) * (qfbCenteredHolding y.1 * d) ∂μ.prod ν) =
      (∫ y : ℝ × Choice, (J y.2 - d / 2) ^ 2 +
        (qfbCenteredHolding y.1 * d) ^ 2 ∂μ.prod ν) +
      ∫ y : ℝ × Choice,
        2 * (J y.2 - d / 2) * (qfbCenteredHolding y.1 * d) ∂μ.prod ν :=
    integral_add (hA.add hB) hC
  rw [hsplit]
  have hsum : (∫ y : ℝ × Choice, (J y.2 - d / 2) ^ 2 +
      (qfbCenteredHolding y.1 * d) ^ 2 ∂μ.prod ν) =
      (∫ y : ℝ × Choice, (J y.2 - d / 2) ^ 2 ∂μ.prod ν) +
      ∫ y : ℝ × Choice, (qfbCenteredHolding y.1 * d) ^ 2 ∂μ.prod ν :=
    integral_add hA hB
  rw [hsum]
  have hcross : (∫ y : ℝ × Choice,
      2 * (J y.2 - d / 2) * (qfbCenteredHolding y.1 * d) ∂μ.prod ν) = 0 := by
    have hprod : (∫ y : ℝ × Choice, qfbCenteredHolding y.1 *
        (2 * (J y.2 - d / 2) * d) ∂μ.prod ν) = 0 := by
      rw [integral_prod_mul qfbCenteredHolding
        (fun c => 2 * (J c - d / 2) * d), integral_qfbCenteredHolding, zero_mul]
    calc
      _ = ∫ y : ℝ × Choice, qfbCenteredHolding y.1 *
          (2 * (J y.2 - d / 2) * d) ∂μ.prod ν := by
        apply integral_congr_ae
        filter_upwards with y
        ring
      _ = 0 := hprod
  rw [hcross, add_zero]
  have hchoiceMean : (∫ c, J c ∂ν) = d / 2 := by
    exact integral_qfbSignedJump_adjoint U V a
  have hchoiceSq : (∫ c, (J c) ^ 2 ∂ν) =
      qfbBackwardBracketDensity U V a / 2 := by
    exact integral_qfbSignedJump_sq_adjoint U V a
  have hfirst : (∫ y : ℝ × Choice, (J y.2 - d / 2) ^ 2 ∂μ.prod ν) =
      qfbBackwardBracketDensity U V a / 2 - d ^ 2 / 4 := by
    rw [integral_fun_snd (fun c => (J c - d / 2) ^ 2), probReal_univ, one_smul]
    simp_rw [sub_sq]
    rw [integral_add (Integrable.of_finite) (integrable_const _),
      integral_sub (Integrable.of_finite) (Integrable.of_finite),
      integral_const, probReal_univ, one_smul, integral_mul_const,
      integral_const_mul, hchoiceMean, hchoiceSq]
    ring
  rw [hfirst]
  have hsecond : (∫ y : ℝ × Choice, (qfbCenteredHolding y.1 * d) ^ 2 ∂μ.prod ν) =
      d ^ 2 / 4 := by
    rw [integral_fun_fst (fun r => (qfbCenteredHolding r * d) ^ 2),
      probReal_univ, one_smul]
    have heq : (fun r => (qfbCenteredHolding r * d) ^ 2) =
        fun r => (qfbCenteredHolding r) ^ 2 * d ^ 2 := by
      funext r
      ring
    rw [heq, integral_mul_const, integral_qfbCenteredHolding_sq]
    ring
  rw [hsecond]
  ring

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
