/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ChangingFieldWhittPlanarIntervalSup
import SquareIce.Probability.ChangingFieldWhittBoundedHorizonClient

/-!
# Nonzero sharpness client for the planar interval-supremum estimate

Two successive orthogonal unit jumps make the separate coordinate maxima both
strictly positive and give equality in the pointwise factor-two bound.  This
is exactly the configuration that adding the two older vector-majorant bounds
would overestimate.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

set_option maxHeartbeats 1000000

namespace SquareIce.FullPlaneWalk.ChangingFieldWhittPlanarIntervalSup

open InfiniteVolume
open InfiniteVolume.StationaryModel
open RealizedTrajectory RealizedTrajectory.Canonical
open SquareIce.FullPlaneWalk.CorrectedMaximalSquaredJump
open SquareIce.FullPlaneWalk.WhittCorrectedContinuousJump
open SquareIce.FullPlaneWalk.WhittCoordinateJump
open SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication
open SquareIce.FullPlaneWalk.ChangingFieldMaximalJump
open SquareIce.FullPlaneWalk.ChangingFieldRealPathMaxJump
open SquareIce.FullPlaneWalk.ChangingFieldWhittIntervalSup
open SquareIce.FullPlaneWalk.ChangingFieldWhittBoundedHorizon
open SquareIce.FullPlaneWalk.QuenchedChangingField
open SquareIce.FullPlaneWalk.QuenchedJ1

noncomputable section

/-- Horizontal unit jump at index zero, vertical unit jump at index one. -/
def planarTwoUnitJumps (k : ℕ) : WithLp 2 (ℝ × ℝ) :=
  if k = 0 then WithLp.toLp 2 (1, 0)
  else if k = 1 then WithLp.toLp 2 (0, 1)
  else 0

/-- Both separate finite coordinate outputs are exactly one, hence positive. -/
theorem planarTwoUnitJumps_coordinate_max_eq_one (i : Axis) :
    ((Finset.range 2).sup fun k =>
      ‖planarCoordinate i (planarTwoUnitJumps k)‖₊ ^ 2 : ℝ≥0) = 1 := by
  fin_cases i <;>
    norm_num [planarTwoUnitJumps, planarCoordinate, Finset.range_add_one,
      Finset.sup_insert]

/-- The summed separate maxima are exactly two and therefore strictly positive. -/
theorem planarTwoUnitJumps_maxSquaredPlanar_eq_two :
    planarFiniteMaxSquaredJump planarTwoUnitJumps 2 = 2 := by
  unfold planarFiniteMaxSquaredJump
  rw [Fin.sum_univ_two, planarTwoUnitJumps_coordinate_max_eq_one,
    planarTwoUnitJumps_coordinate_max_eq_one]
  norm_num

/-- The actual Euclidean fourth-jump energy is two, not four. -/
theorem planarTwoUnitJumps_fourthEnergy_eq_two :
    planarFiniteFourthJumpEnergy planarTwoUnitJumps 2 = 2 := by
  norm_num [planarFiniteFourthJumpEnergy, planarTwoUnitJumps,
    Finset.sum_range_succ, WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]

/-- **Sharpness client:** separate horizontal and vertical maxima at distinct
jumps attain equality in `(M₀+M₁)² ≤ 2E`. -/
theorem planarTwoUnitJumps_sharp_equality :
    (planarFiniteMaxSquaredJump planarTwoUnitJumps 2) ^ 2 =
      2 * planarFiniteFourthJumpEnergy planarTwoUnitJumps 2 := by
  rw [planarTwoUnitJumps_maxSquaredPlanar_eq_two,
    planarTwoUnitJumps_fourthEnergy_eq_two]
  norm_num

/-- Both summed output and energy are nonzero; the client does not use a zero
or constant planar observable. -/
theorem planarTwoUnitJumps_positive :
    0 < planarFiniteMaxSquaredJump planarTwoUnitJumps 2 ∧
    0 < planarFiniteFourthJumpEnergy planarTwoUnitJumps 2 := by
  rw [planarTwoUnitJumps_maxSquaredPlanar_eq_two,
    planarTwoUnitJumps_fourthEnergy_eq_two]
  norm_num

private lemma sqrt_two_pow_div_two_pow_planar (n : ℕ) :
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

/-- **Explicit dyadic planar bound.**  The summed two-axis expectation has an
additional `sqrt 2`, rather than the factor `2` obtained by adding the two
one-axis estimates.  Raw time `2^n*q`, terminal arrivals and both physical
inverse-square normalizations are unchanged. -/
theorem annealedRealPathPlanarSquaredJumpIntervalSup_bounded_corrector_dyadic_le
    (D : StationaryModel) (u : Environment → WithLp 2 (ℝ × ℝ)) {B : ℝ}
    (hu : Measurable u) (hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B)
    {H : ℝ → WithLp 2 (ℝ × ℝ)} (hH : Continuous H) (start : Lattice)
    {q : ℕ} (hq : 0 < q) (n : ℕ) :
    annealedRealPathPlanarSquaredJumpIntervalSup D u H ((2 : ℝ) ^ n)
      (qpaperNormalization 1 ((2 : ℝ) ^ n)) start (q : ℝ≥0) ≤
    Real.sqrt (2 * ((16 + 256 * environmentFourthMoment D u) * (q : ℝ))) *
      (1 / Real.sqrt 2) ^ n := by
  let C : ℝ := 16 + 256 * environmentFourthMoment D u
  let K : ℝ := 2 * (C * (q : ℝ))
  have hE : 0 ≤ environmentFourthMoment D u := environmentFourthMoment_nonneg D u
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hqnn : (0 : ℝ≥0) < (q : ℝ≥0) := by exact_mod_cast hq
  have ht : 0 ≤ (2 : ℝ) ^ n * (q : ℝ) := by positivity
  have hmax := (integrable_and_annealedRealPathPlanarSquaredJumpIntervalSup_le_sqrt
    D hu hB hbound hH (pow_pos (by norm_num : (0 : ℝ) < 2) n)
    (qpaperNormalization 1 ((2 : ℝ) ^ n)) start hqnn).2
  rw [qpaperNormalization_pow_four zero_le_one (pow_nonneg (by norm_num) n), one_mul] at hmax
  have hmoment : fullPlaneAnnealedCorrectedFourthJumpMoment D u start
      ((2 : ℝ) ^ n * (q : ℝ)) ≤ C * ((2 : ℝ) ^ n * (q : ℝ)) := by
    have h := fullPlaneAnnealedCorrectedFourthJumpMoment_le
      D hu hB hbound start ((2 : ℝ) ^ n * (q : ℝ))
    rw [TorusWalk.timeCut_of_nonneg ht] at h
    calc
      _ ≤ 16 * ((2 : ℝ) ^ n * (q : ℝ)) +
          256 * ((2 : ℝ) ^ n * (q : ℝ)) * environmentFourthMoment D u := h
      _ = C * ((2 : ℝ) ^ n * (q : ℝ)) := by dsimp [C]; ring
  calc
    annealedRealPathPlanarSquaredJumpIntervalSup D u H ((2 : ℝ) ^ n)
        (qpaperNormalization 1 ((2 : ℝ) ^ n)) start (q : ℝ≥0) ≤
      Real.sqrt (2 * (fullPlaneAnnealedCorrectedFourthJumpMoment D u start
        ((2 : ℝ) ^ n * (q : ℝ)) / ((2 : ℝ) ^ n) ^ 2)) := hmax
    _ ≤ Real.sqrt (2 * ((C * ((2 : ℝ) ^ n * (q : ℝ))) / ((2 : ℝ) ^ n) ^ 2)) := by
      apply Real.sqrt_le_sqrt
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hmoment (sq_nonneg ((2 : ℝ) ^ n))) (by norm_num)
    _ = Real.sqrt K * (Real.sqrt ((2 : ℝ) ^ n) / (2 : ℝ) ^ n) := by
      rw [show 2 * ((C * ((2 : ℝ) ^ n * (q : ℝ))) / ((2 : ℝ) ^ n) ^ 2) =
          (K * (2 : ℝ) ^ n) / ((2 : ℝ) ^ n) ^ 2 by dsimp [K]; ring,
        Real.sqrt_div (mul_nonneg hK (pow_nonneg (by norm_num) n)),
        Real.sqrt_sq (pow_nonneg (by norm_num) n), Real.sqrt_mul hK]
      ring
    _ = Real.sqrt (2 * ((16 + 256 * environmentFourthMoment D u) * (q : ℝ))) *
        (1 / Real.sqrt 2) ^ n := by
      rw [sqrt_two_pow_div_two_pow_planar]

/-- Summability of the actual two-axis expected interval suprema under the
explicit geometric majorant. -/
theorem summable_annealedRealPathPlanarSquaredJumpIntervalSup_bounded_corrector_dyadic
    (D : StationaryModel) (u : Environment → WithLp 2 (ℝ × ℝ)) {B : ℝ}
    (hu : Measurable u) (hB : 0 ≤ B) (hbound : ∀ ω, ‖u ω‖ ≤ B)
    {H : ℝ → WithLp 2 (ℝ × ℝ)} (hH : Continuous H) (start : Lattice)
    {q : ℕ} (hq : 0 < q) :
    Summable (fun n : ℕ => annealedRealPathPlanarSquaredJumpIntervalSup D u H
      ((2 : ℝ) ^ n) (qpaperNormalization 1 ((2 : ℝ) ^ n)) start (q : ℝ≥0)) := by
  let K : ℝ := 2 * ((16 + 256 * environmentFourthMoment D u) * (q : ℝ))
  have hE : 0 ≤ environmentFourthMoment D u := environmentFourthMoment_nonneg D u
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hpos : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hlt : 1 < Real.sqrt (2 : ℝ) := by
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  have hnorm : ‖1 / Real.sqrt (2 : ℝ)‖ < 1 := by
    simp only [norm_div, norm_one, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg (2 : ℝ))]
    exact (div_lt_one hpos).2 hlt
  have hmajor : Summable (fun n : ℕ =>
      Real.sqrt K * (1 / Real.sqrt 2) ^ n) :=
    (summable_geometric_of_norm_lt_one hnorm).mul_left _
  apply hmajor.of_nonneg_of_le
  · intro n
    exact annealedRealPathPlanarSquaredJumpIntervalSup_nonneg
      D hH (pow_pos (by norm_num) n) _ start (by exact_mod_cast hq)
  · intro n
    exact annealedRealPathPlanarSquaredJumpIntervalSup_bounded_corrector_dyadic_le
      D u hu hB hbound hH start hq n

/-- The nonconstant horizontal-arrow client inherits the sharp planar
geometric bound and convergence.  Its observable is measurable, norm one and
changes under `reverse`; no changing-cell corrector is inferred. -/
theorem summable_and_tendsto_annealedRealPathPlanarSquaredJumpIntervalSup_arrow_corrector
    (D : StationaryModel) (start : Lattice) {q : ℕ} (hq : 0 < q) :
    Summable (fun n : ℕ => annealedRealPathPlanarSquaredJumpIntervalSup D
      (wave89ArrowCorrector (0, 0)) (fun _ => 0) ((2 : ℝ) ^ n)
      (qpaperNormalization 1 ((2 : ℝ) ^ n)) start (q : ℝ≥0)) ∧
    Tendsto (fun n : ℕ => annealedRealPathPlanarSquaredJumpIntervalSup D
      (wave89ArrowCorrector (0, 0)) (fun _ => 0) ((2 : ℝ) ^ n)
      (qpaperNormalization 1 ((2 : ℝ) ^ n)) start (q : ℝ≥0)) atTop (𝓝 0) := by
  have h := summable_annealedRealPathPlanarSquaredJumpIntervalSup_bounded_corrector_dyadic
    D (wave89ArrowCorrector (0, 0)) (measurable_wave89ArrowCorrector (0, 0))
    zero_le_one (fun ω => (norm_wave89ArrowCorrector (0, 0) ω).le)
    (H := fun _ : ℝ => (0 : WithLp 2 (ℝ × ℝ))) continuous_const start hq
  exact ⟨h, h.tendsto_atTop_zero⟩

end

end SquareIce.FullPlaneWalk.ChangingFieldWhittPlanarIntervalSup
