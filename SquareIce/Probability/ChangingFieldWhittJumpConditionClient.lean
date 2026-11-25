/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ChangingFieldWhittJumpCondition

/-!
# Nonzero raw-walk client for the all-horizon Whitt jump condition

With zero corrector, the original unit raw-walk jumps remain.  At raw time
`t ≥ 0` and literal normalization `qpaperNormalization 1 s`, the annealed
expected maximal squared jump is at most `sqrt (16*t) / s`.  The dyadic scale
therefore supplies the integer-horizon hypothesis at every integer.  The
resulting client uses dyadic acceleration `2^n` and proves the literal
all-real-horizon process and real-path Whitt jump conditions with zero
continuous compensator.  It proves no bracket or tightness property.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.ChangingFieldWhittJumpCondition

open InfiniteVolume
open InfiniteVolume.StationaryModel
open RealizedTrajectory RealizedTrajectory.Canonical
open SquareIce.FullPlaneWalk.CorrectedMaximalSquaredJump
open SquareIce.FullPlaneWalk.WhittCorrectedContinuousJump
open SquareIce.FullPlaneWalk.WhittCoordinateJump
open SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication
open SquareIce.FullPlaneWalk.ChangingFieldMaximalJump
open SquareIce.FullPlaneWalk.ChangingFieldRealPathMaxJump

noncomputable section

/-- Fixed-time zero-corrector budget.  The `16*t` term is the original raw
unit-jump contribution; the corrector fourth moment alone vanishes. -/
theorem annealedNormalizedMaxSquaredJump_zero_corrector_scaled_le_of_nonneg_time
    (D : StationaryModel) (start : Lattice) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s) :
    annealedNormalizedMaxSquaredJump D (fun _ => (0 : WithLp 2 (ℝ × ℝ)))
      start t (qpaperNormalization 1 s) ≤ Real.sqrt (16 * t) / s := by
  let u : Environment → WithLp 2 (ℝ × ℝ) := fun _ => 0
  have hu : Measurable u := measurable_const
  have hbound : ∀ ω, ‖u ω‖ ≤ (0 : ℝ) := by intro ω; simp [u]
  have hmax := (integrable_and_annealedNormalizedMaxSquaredJump_le_sqrt
    D hu (le_refl 0) hbound start t (qpaperNormalization 1 s) ht).2
  have hmoment := fullPlaneAnnealedCorrectedFourthJumpMoment_le
    D hu (le_refl 0) hbound start t
  have hzero : environmentFourthMoment D u = 0 := by simp [environmentFourthMoment, u]
  simp only [hzero, mul_zero, add_zero, TorusWalk.timeCut_of_nonneg ht] at hmoment
  rw [qpaperNormalization_pow_four zero_le_one hs.le, one_mul] at hmax
  change annealedNormalizedMaxSquaredJump D u start t (qpaperNormalization 1 s) ≤
    Real.sqrt (16 * t) / s
  calc
    _ ≤ Real.sqrt (fullPlaneAnnealedCorrectedFourthJumpMoment D u start t / s ^ 2) := hmax
    _ ≤ Real.sqrt (16 * t / s ^ 2) := Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right hmoment (sq_nonneg s))
    _ = Real.sqrt (16 * t) / s := by
      rw [Real.sqrt_div (mul_nonneg (by norm_num) ht), Real.sqrt_sq hs.le]

private lemma sqrt_two_pow_div_two_pow (n : ℕ) :
    Real.sqrt ((2 : ℝ) ^ n) / (2 : ℝ) ^ n = (1 / Real.sqrt 2) ^ n := by
  have hsqrt : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hpos := Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)
    field_simp [ne_of_gt hpos]
    nlinarith
  induction n with
  | zero => norm_num
  | succ n ih =>
      simp only [pow_succ]
      rw [Real.sqrt_mul (pow_nonneg (by norm_num) n)]
      calc
        Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt 2 / ((2 : ℝ) ^ n * 2) =
            (Real.sqrt ((2 : ℝ) ^ n) / (2 : ℝ) ^ n) * (Real.sqrt 2 / 2) := by ring
        _ = (1 / Real.sqrt 2) ^ n * (Real.sqrt 2 / 2) := by rw [ih]
        _ = (1 / Real.sqrt 2) ^ n * (1 / Real.sqrt 2) := by rw [hsqrt]

/-- Dyadic acceleration and normalization give a summable annealed budget at
every integer horizon.  The raw time `2^n*q` grows, but the normalized
majorant is exactly `sqrt (16*q) * (1/sqrt 2)^n`. -/
theorem summable_annealedNormalizedMaxSquaredJump_zero_corrector_dyadicTime_dyadicScale
    (D : StationaryModel) (start : Lattice) (q : ℕ) :
    Summable (fun n : ℕ => annealedNormalizedMaxSquaredJump D
      (fun _ => (0 : WithLp 2 (ℝ × ℝ))) start ((2 : ℝ) ^ n * (q : ℝ))
      (qpaperNormalization 1 ((2 : ℝ) ^ n))) := by
  have hpos : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hlt : 1 < Real.sqrt (2 : ℝ) := by
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have hnorm : ‖1 / Real.sqrt (2 : ℝ)‖ < 1 := by
    simp only [norm_div, norm_one, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg (2 : ℝ))]
    exact (div_lt_one hpos).2 hlt
  have hmajor : Summable (fun n : ℕ =>
      Real.sqrt (16 * (q : ℝ)) * (1 / Real.sqrt 2) ^ n) :=
    (summable_geometric_of_norm_lt_one hnorm).mul_left _
  apply hmajor.of_nonneg_of_le
  · intro n
    exact annealedNormalizedMaxSquaredJump_nonneg _ _ _ _ _
  · intro n
    calc
      _ ≤ Real.sqrt (16 * ((2 : ℝ) ^ n * (q : ℝ))) / (2 : ℝ) ^ n :=
        annealedNormalizedMaxSquaredJump_zero_corrector_scaled_le_of_nonneg_time
          D start (mul_nonneg (pow_nonneg (by norm_num) n) (Nat.cast_nonneg q))
            (pow_pos (by norm_num) n)
      _ = Real.sqrt (16 * (q : ℝ)) *
          (Real.sqrt ((2 : ℝ) ^ n) / (2 : ℝ) ^ n) := by
        rw [show 16 * ((2 : ℝ) ^ n * (q : ℝ)) = 16 * (q : ℝ) * (2 : ℝ) ^ n by ring,
          Real.sqrt_mul (mul_nonneg (by norm_num) (Nat.cast_nonneg q))]
        ring
      _ = Real.sqrt (16 * (q : ℝ)) * (1 / Real.sqrt 2) ^ n := by
        rw [sqrt_two_pow_div_two_pow]

/-- **Literal Whitt process-jump client at dyadic acceleration.**  For almost
every environment the zero-corrector, nonzero raw walk with raw horizon
`2^n*q` and normalization `sqrt (2^n)` satisfies the complete existing
`CorrectedProcessJumpCondition`, including every real first-conjunct time and
every positive real limit horizon. -/
theorem ae_correctedProcessJumpCondition_zero_corrector_dyadicTime_dyadicScale
    (D : StationaryModel) (start : Lattice) :
    ∀ᵐ ω ∂D.π, CorrectedProcessJumpCondition
      (fun _ _ => (0 : WithLp 2 (ℝ × ℝ))) (fun n => (2 : ℝ) ^ n)
      (fun n => qpaperNormalization 1 ((2 : ℝ) ^ n)) ω start := by
  apply ae_correctedProcessJumpCondition_of_annealed_integer_horizons
    D (fun _ _ => (0 : WithLp 2 (ℝ × ℝ))) (fun _ => 0) (fun n => (2 : ℝ) ^ n)
    (fun n => qpaperNormalization 1 ((2 : ℝ) ^ n))
    (fun _ => measurable_const) (fun _ => le_refl 0) (fun _ ω => by simp)
    (fun n => pow_pos (by norm_num) n) start
  exact summable_annealedNormalizedMaxSquaredJump_zero_corrector_dyadicTime_dyadicScale
    D start

/-- The dyadic-time nonzero raw-walk client in the literal strict-left
real-path formulation, with zero continuous compensator. -/
theorem ae_correctedRealPathJumpCondition_zero_corrector_dyadicTime_dyadicScale
    (D : StationaryModel) (start : Lattice) :
    ∀ᵐ ω ∂D.π, CorrectedRealPathJumpCondition
      (fun _ _ => (0 : WithLp 2 (ℝ × ℝ))) (fun _ _ => 0) (fun n => (2 : ℝ) ^ n)
      (fun n => qpaperNormalization 1 ((2 : ℝ) ^ n)) ω start := by
  apply ae_correctedRealPathJumpCondition_of_annealed_integer_horizons
    D (fun _ _ => (0 : WithLp 2 (ℝ × ℝ))) (fun _ => 0) (fun _ _ => 0)
    (fun n => (2 : ℝ) ^ n) (fun n => qpaperNormalization 1 ((2 : ℝ) ^ n))
    (fun _ => measurable_const) (fun _ => le_refl 0) (fun _ ω => by simp)
    (fun n => pow_pos (by norm_num) n) (fun _ => continuous_const) start
  exact summable_annealedNormalizedMaxSquaredJump_zero_corrector_dyadicTime_dyadicScale
    D start

/-- Arbitrary positive real-horizon path client.  The common-event theorem
used here is stronger: it also supplies every shifted squared tail on one
event simultaneously for all horizons and both coordinates. -/
theorem ae_quenchedRealPathMaxJump_zero_corrector_arbitrary_horizon_dyadicScale
    (D : StationaryModel) (start : Lattice) (i : Axis) {s : ℝ≥0} (hs : 0 < s) :
    ∀ᵐ ω ∂D.π, ∀ᵐ z ∂independentQuenchedLaw ω start,
      Tendsto (fun n => realPathMaxJump (normalizedAcceleratedCorrectedRealPath
        (fun _ => (0 : WithLp 2 (ℝ × ℝ))) (fun _ => 0) ((2 : ℝ) ^ n)
        (qpaperNormalization 1 ((2 : ℝ) ^ n)) ω start z i) s) atTop (𝓝 0) ∧
      Tendsto (fun n => (realPathMaxJump (normalizedAcceleratedCorrectedRealPath
        (fun _ => (0 : WithLp 2 (ℝ × ℝ))) (fun _ => 0) ((2 : ℝ) ^ n)
        (qpaperNormalization 1 ((2 : ℝ) ^ n)) ω start z i) s) ^ 2) atTop (𝓝 0) := by
  have h := ae_quenchedRealPathMaxJump_all_horizons_of_annealed
    D (fun _ _ => (0 : WithLp 2 (ℝ × ℝ))) (fun _ => 0) (fun _ _ => 0)
    (fun n => (2 : ℝ) ^ n) (fun n => qpaperNormalization 1 ((2 : ℝ) ^ n))
    (fun _ => measurable_const) (fun _ => le_refl 0) (fun _ ω => by simp)
    (fun n => pow_pos (by norm_num) n) (fun _ => continuous_const) start
    (summable_annealedNormalizedMaxSquaredJump_zero_corrector_dyadicTime_dyadicScale
      D start)
  filter_upwards [h] with ω hω
  filter_upwards [hω] with z hz
  exact (hz i s hs).2

end

end SquareIce.FullPlaneWalk.ChangingFieldWhittJumpCondition
