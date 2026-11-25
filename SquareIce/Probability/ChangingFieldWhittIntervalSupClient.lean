/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ChangingFieldWhittIntervalSup
import SquareIce.Probability.ChangingFieldWhittBoundedHorizonClient

/-!
# Nonzero-corrector clients for expected Whitt interval suprema

At raw dyadic acceleration `2^n` and paper normalization at scale `2^n`, the
annealed expectation of the squared path-jump supremum over `(0,q]` has the
explicit geometric majorant

`Real.sqrt ((16 + 256 * environmentFourthMoment D u) * q) *
  (1 / Real.sqrt 2)^n`.

The raw-walk term `16` and the corrector fourth moment are both retained.
Consequently the expected interval suprema are summable and tend to zero.
The concrete application uses Wave 89's nonconstant horizontal-arrow
observable, not a zero or constant corrector.  It remains a fixed-arrow client
and makes no changing-cell, tightness or corrector-removal claim.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

set_option maxHeartbeats 1000000

namespace SquareIce.FullPlaneWalk.ChangingFieldWhittIntervalSup

open InfiniteVolume
open InfiniteVolume.StationaryModel
open RealizedTrajectory RealizedTrajectory.Canonical
open SquareIce.FullPlaneWalk.CorrectedMaximalSquaredJump
open SquareIce.FullPlaneWalk.WhittCorrectedContinuousJump
open SquareIce.FullPlaneWalk.WhittCoordinateJump
open SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication
open SquareIce.FullPlaneWalk.ChangingFieldMaximalJump
open SquareIce.FullPlaneWalk.ChangingFieldRealPathMaxJump
open SquareIce.FullPlaneWalk.ChangingFieldWhittBoundedHorizon

noncomputable section

private lemma sqrt_two_pow_div_two_pow_intervalSup (n : ℕ) :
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

/-- **Explicit expected-supremum geometric bound.**  For every positive
integer `q`, the supremum is over all real accelerated horizons in `(0,q]`,
and the raw-time endpoint in the budget is exactly `2^n*q`. -/
theorem annealedRealPathSquaredJumpIntervalSup_bounded_corrector_dyadic_le
    (D : StationaryModel) (u : Environment → WithLp 2 (ℝ × ℝ)) {B : ℝ}
    (hu : Measurable u) (hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B)
    {H : ℝ → WithLp 2 (ℝ × ℝ)} (hH : Continuous H) (start : Lattice)
    {q : ℕ} (hq : 0 < q) (i : Axis) (n : ℕ) :
    annealedRealPathSquaredJumpIntervalSup D u H ((2 : ℝ) ^ n)
      (qpaperNormalization 1 ((2 : ℝ) ^ n)) start (q : ℝ≥0) i ≤
    Real.sqrt ((16 + 256 * environmentFourthMoment D u) * (q : ℝ)) *
      (1 / Real.sqrt 2) ^ n := by
  let C : ℝ := 16 + 256 * environmentFourthMoment D u
  have hE : 0 ≤ environmentFourthMoment D u := environmentFourthMoment_nonneg D u
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hqnn : (0 : ℝ≥0) < (q : ℝ≥0) := by exact_mod_cast hq
  calc
    annealedRealPathSquaredJumpIntervalSup D u H ((2 : ℝ) ^ n)
        (qpaperNormalization 1 ((2 : ℝ) ^ n)) start (q : ℝ≥0) i ≤
      annealedNormalizedMaxSquaredJump D u start ((2 : ℝ) ^ n * (q : ℝ))
        (qpaperNormalization 1 ((2 : ℝ) ^ n)) :=
      (integrable_and_annealedRealPathSquaredJumpIntervalSup_le
        D hu hB hbound hH (pow_pos (by norm_num) n)
        (qpaperNormalization 1 ((2 : ℝ) ^ n)) start hqnn i).2
    _ ≤ Real.sqrt (C * ((2 : ℝ) ^ n * (q : ℝ))) / (2 : ℝ) ^ n :=
      annealedNormalizedMaxSquaredJump_bounded_corrector_scaled_le_of_nonneg_time
        D u hu hB hbound start
        (mul_nonneg (pow_nonneg (by norm_num) n) (Nat.cast_nonneg q))
        (pow_pos (by norm_num) n)
    _ = Real.sqrt (C * (q : ℝ)) *
        (Real.sqrt ((2 : ℝ) ^ n) / (2 : ℝ) ^ n) := by
      rw [show C * ((2 : ℝ) ^ n * (q : ℝ)) = C * (q : ℝ) * (2 : ℝ) ^ n by ring,
        Real.sqrt_mul (mul_nonneg hC (Nat.cast_nonneg q))]
      ring
    _ = Real.sqrt (C * (q : ℝ)) * (1 / Real.sqrt 2) ^ n := by
      rw [sqrt_two_pow_div_two_pow_intervalSup]

/-- **Summable expected interval suprema.**  Summability is proved for the
integrated pathwise suprema themselves, rather than inferred from a supremum
of endpoint expectations. -/
theorem summable_annealedRealPathSquaredJumpIntervalSup_bounded_corrector_dyadic
    (D : StationaryModel) (u : Environment → WithLp 2 (ℝ × ℝ)) {B : ℝ}
    (hu : Measurable u) (hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B)
    {H : ℝ → WithLp 2 (ℝ × ℝ)} (hH : Continuous H) (start : Lattice)
    {q : ℕ} (hq : 0 < q) (i : Axis) :
    Summable (fun n : ℕ => annealedRealPathSquaredJumpIntervalSup D u H
      ((2 : ℝ) ^ n) (qpaperNormalization 1 ((2 : ℝ) ^ n))
      start (q : ℝ≥0) i) := by
  let C : ℝ := 16 + 256 * environmentFourthMoment D u
  have hE : 0 ≤ environmentFourthMoment D u := environmentFourthMoment_nonneg D u
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hpos : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hlt : 1 < Real.sqrt (2 : ℝ) := by
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have hnorm : ‖1 / Real.sqrt (2 : ℝ)‖ < 1 := by
    simp only [norm_div, norm_one, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg (2 : ℝ))]
    exact (div_lt_one hpos).2 hlt
  have hmajor : Summable (fun n : ℕ =>
      Real.sqrt (C * (q : ℝ)) * (1 / Real.sqrt 2) ^ n) :=
    (summable_geometric_of_norm_lt_one hnorm).mul_left _
  apply hmajor.of_nonneg_of_le
  · intro n
    exact integral_nonneg fun ω => integral_nonneg fun z => by
      have hqnn : (0 : ℝ≥0) < (q : ℝ≥0) := by exact_mod_cast hq
      rw [realPathSquaredJumpIntervalSup_normalizedAcceleratedCorrectedRealPath_eq
        u hH (pow_pos (by norm_num) n) (qpaperNormalization 1 ((2 : ℝ) ^ n))
        ω start z i hqnn]
      exact canonicalNormalizedContinuousMaxSquaredCoordinateJump_nonneg
        u ω start ((2 : ℝ) ^ n * (q : ℝ))
        (qpaperNormalization 1 ((2 : ℝ) ^ n)) z i
  · intro n
    exact annealedRealPathSquaredJumpIntervalSup_bounded_corrector_dyadic_le
      D u hu hB hbound hH start hq i n

/-- The expected positive-interval squared-jump suprema vanish at dyadic
scale.  Positive raw time `2^n*q` is retained at every index. -/
theorem tendsto_annealedRealPathSquaredJumpIntervalSup_bounded_corrector_dyadic
    (D : StationaryModel) (u : Environment → WithLp 2 (ℝ × ℝ)) {B : ℝ}
    (hu : Measurable u) (hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B)
    {H : ℝ → WithLp 2 (ℝ × ℝ)} (hH : Continuous H) (start : Lattice)
    {q : ℕ} (hq : 0 < q) (i : Axis) :
    Tendsto (fun n : ℕ => annealedRealPathSquaredJumpIntervalSup D u H
      ((2 : ℝ) ^ n) (qpaperNormalization 1 ((2 : ℝ) ^ n))
      start (q : ℝ≥0) i) atTop (𝓝 0) := by
  exact (summable_annealedRealPathSquaredJumpIntervalSup_bounded_corrector_dyadic
    D u hu hB hbound hH start hq i).tendsto_atTop_zero

/-- **Nonconstant-arrow expected-supremum client.**  The observable is exactly
Wave 89's unit-norm horizontal-arrow corrector, whose value changes under
`reverse`; the compensator is zero and continuous.  The conclusion includes
both summability and convergence of the annealed expected interval suprema. -/
theorem summable_and_tendsto_annealedRealPathSquaredJumpIntervalSup_arrow_corrector
    (D : StationaryModel) (start : Lattice) {q : ℕ} (hq : 0 < q) (i : Axis) :
    Summable (fun n : ℕ => annealedRealPathSquaredJumpIntervalSup D
      (wave89ArrowCorrector (0, 0)) (fun _ => 0) ((2 : ℝ) ^ n)
      (qpaperNormalization 1 ((2 : ℝ) ^ n)) start (q : ℝ≥0) i) ∧
    Tendsto (fun n : ℕ => annealedRealPathSquaredJumpIntervalSup D
      (wave89ArrowCorrector (0, 0)) (fun _ => 0) ((2 : ℝ) ^ n)
      (qpaperNormalization 1 ((2 : ℝ) ^ n)) start (q : ℝ≥0) i) atTop (𝓝 0) := by
  have h := summable_annealedRealPathSquaredJumpIntervalSup_bounded_corrector_dyadic
    D (wave89ArrowCorrector (0, 0)) (measurable_wave89ArrowCorrector (0, 0))
    zero_le_one (fun ω => (norm_wave89ArrowCorrector (0, 0) ω).le)
    (H := fun _ : ℝ => (0 : WithLp 2 (ℝ × ℝ))) continuous_const start hq i
  exact ⟨h, h.tendsto_atTop_zero⟩

end

end SquareIce.FullPlaneWalk.ChangingFieldWhittIntervalSup
