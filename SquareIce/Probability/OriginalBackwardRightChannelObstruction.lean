/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.OriginalBackwardStoppedRange

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

/-!
# Native one-jump obstruction to identifying right and left endpoint channels

On the all-plus square-ice environment with the constant unit current, a
constant-gap one-jump horizon has left oscillation square one but right
absolute maximum square `(2*r-1)^2`.  Thus no finite multiplier turns the
arrival-left oscillation theorem into the separate age-zero/right-channel
absolute estimate.  This is a deterministic point of the original path space;
no probability estimate for `hpositive` or `hback` is asserted.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.Probability.OriginalBackwardRightChannelObstruction

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Probability.OriginalBackwardEndpointChannel
open SquareIce.Probability.OriginalBackwardStoppedRange
open SquareIce.PoissonRestart

/-- A genuine square-ice environment with every arrow oriented positively. -/
def allPlusEnvironment : Environment where
  omega1 _ := 1
  omega2 _ := 1
  omega1_pm _ := Or.inl rfl
  omega2_pm _ := Or.inl rfl
  ice _ := by norm_num

/-- The constant real unit current on any augmented cell. -/
def unitCurrent {U : Rect} : Axis → (Environment × GridOffset U) → ℝ :=
  fun _ _ => 1

/-- Constant positive gaps and repeated forward `e₀` choices. -/
def forwardPath (r : ℝ) : QuenchedSpace :=
  ((fun _ => r), (fun _ => (0, true)))

lemma qfbBackwardCompensator_allPlus_unitCurrent {U : Rect}
    (θ : GridOffset U) (start : Lattice) (C : ℕ → Choice) (n : ℕ) :
    qfbBackwardCompensator U unitCurrent
      (tiledSkeletonState U (allPlusEnvironment, θ) start C n) = -2 := by
  simp [qfbBackwardCompensator, qfbAdjointForwardRate, qfbAdjointBackwardRate,
    unitCurrent, qfbCurrentTranslate, currentForwardRate, currentBackwardRate,
    tiledSkeletonState, jointTranslate, translate, allPlusEnvironment,
    InfiniteVolume.arrow, Fin.sum_univ_two]
  norm_num

lemma qfbSignedJump_allPlus_unitCurrent {U : Rect}
    (θ : GridOffset U) (start : Lattice) (C : ℕ → Choice)
    {i : Axis} (hi : C 0 = (i, true)) :
    qfbSignedJump unitCurrent
      (tiledSkeletonState U (allPlusEnvironment, θ) start C 0) (C 0) = 1 := by
  rw [hi]
  rfl

lemma qfbSignedJumpSum_forwardPath_allPlus_unitCurrent {U : Rect}
    (θ : GridOffset U) (start : Lattice) (r : ℝ) :
    qfbSignedJumpSum U unitCurrent (allPlusEnvironment, θ) start 1
      (forwardPath r).2 = 1 := by
  simp [qfbSignedJumpSum, forwardPath, qfbSignedJump, unitCurrent]

lemma horizonDuration_forwardPath_zero (r : ℝ) :
    qfbOriginalHorizonDuration (r + 1) (forwardPath r).1 0 0 = r := by
  rw [qfbOriginalHorizonDuration_of_lt (r + 1) (forwardPath r).1 (by omega)]
  rfl

lemma horizonDuration_forwardPath_one (r : ℝ) :
    qfbOriginalHorizonDuration (r + 1) (forwardPath r).1 0 1 = 1 := by
  rw [qfbOriginalHorizonDuration_last]
  simp [rateTwoClockPrefix, forwardPath]

lemma cellResidual_forwardPath_left_zero {U : Rect}
    (θ : GridOffset U) (start : Lattice) (r : ℝ) :
    qfbFiniteBackwardCellResidual unitCurrent (allPlusEnvironment, θ) start
      (forwardPath r).2 (qfbOriginalHorizonDuration (r + 1) (forwardPath r).1 0) 0
        (qfbOriginalHorizonDuration (r + 1) (forwardPath r).1 0 0) = 2 * r := by
  rw [horizonDuration_forwardPath_zero]
  simp [qfbFiniteBackwardCellResidual, qfbSignedJumpSum,
    qfbBackwardCompensator_allPlus_unitCurrent]
  ring

lemma cellResidual_forwardPath_left_one {U : Rect}
    (θ : GridOffset U) (start : Lattice) (r : ℝ) :
    qfbFiniteBackwardCellResidual unitCurrent (allPlusEnvironment, θ) start
      (forwardPath r).2 (qfbOriginalHorizonDuration (r + 1) (forwardPath r).1 0) 1
        (qfbOriginalHorizonDuration (r + 1) (forwardPath r).1 0 1) = 2 * r + 1 := by
  unfold qfbFiniteBackwardCellResidual
  simp only [Finset.sum_range_one]
  rw [horizonDuration_forwardPath_zero, horizonDuration_forwardPath_one]
  simp [qfbSignedJumpSum_forwardPath_allPlus_unitCurrent,
    qfbBackwardCompensator_allPlus_unitCurrent]
  ring

lemma cellResidual_forwardPath_right_zero {U : Rect}
    (θ : GridOffset U) (start : Lattice) (r : ℝ) :
    qfbFiniteBackwardCellResidual unitCurrent (allPlusEnvironment, θ) start
      (forwardPath r).2 (qfbOriginalHorizonDuration (r + 1) (forwardPath r).1 0) 0 0 = 0 := by
  simp [qfbFiniteBackwardCellResidual, qfbSignedJumpSum]

lemma cellResidual_forwardPath_right_one {U : Rect}
    (θ : GridOffset U) (start : Lattice) (r : ℝ) :
    qfbFiniteBackwardCellResidual unitCurrent (allPlusEnvironment, θ) start
      (forwardPath r).2 (qfbOriginalHorizonDuration (r + 1) (forwardPath r).1 0) 1 0 =
        2 * r - 1 := by
  unfold qfbFiniteBackwardCellResidual
  simp only [Finset.sum_range_one]
  rw [horizonDuration_forwardPath_zero]
  simp only [qfbSignedJumpSum_forwardPath_allPlus_unitCurrent,
    qfbBackwardCompensator_allPlus_unitCurrent]
  simp only [zero_mul, sub_zero]
  ring

lemma arrivalLeftOscillation_forwardPath {U : Rect}
    (θ : GridOffset U) (start : Lattice) (r : ℝ≥0) :
    qfbOriginalArrivalLeftOscillationSqENN unitCurrent (allPlusEnvironment, θ)
      start (r + 1) 0 (forwardPath (r : ℝ)) = 1 := by
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun m => ?_
    fin_cases n <;> fin_cases m <;>
      simp [cellResidual_forwardPath_left_zero,
        cellResidual_forwardPath_left_one]
  · refine le_iSup_of_le 0 (le_iSup_of_le 1 ?_)
    simp [cellResidual_forwardPath_left_zero,
      cellResidual_forwardPath_left_one]

lemma arrivalRightMax_forwardPath {U : Rect}
    (θ : GridOffset U) (start : Lattice) (r : ℝ≥0) :
    qfbOriginalArrivalRightMaxSqENN unitCurrent (allPlusEnvironment, θ)
      start (r + 1) 0 (forwardPath (r : ℝ)) =
        ENNReal.ofReal ‖(2 * (r : ℝ) - 1)‖ ^ 2 := by
  apply le_antisymm
  · apply partialSups_le
    intro j hj
    interval_cases j
    · simp [cellResidual_forwardPath_right_zero]
    · simp [cellResidual_forwardPath_right_one]
  · rw [← cellResidual_forwardPath_right_one (θ := θ) (start := start) (r := (r : ℝ))]
    exact le_partialSups_of_le
      (fun n => ENNReal.ofReal ‖qfbFiniteBackwardCellResidual unitCurrent
        (allPlusEnvironment, θ) start (forwardPath (r : ℝ)).2
        (qfbOriginalHorizonDuration ((r + 1 : ℝ≥0) : ℝ) (forwardPath (r : ℝ)).1 0) n 0‖ ^ 2)
      (by omega : 1 ≤ 0 + 1)

/-- No finite constant dominates the separate age-zero/right absolute channel
by the arrival-left pair oscillation on the original path space. -/
theorem no_finite_rightMax_multiplier_of_arrivalLeftOscillation {U : Rect}
    (θ : GridOffset U) (start : Lattice) :
    ¬ ∃ C : ℝ≥0, ∀ r : ℝ≥0,
      qfbOriginalArrivalRightMaxSqENN unitCurrent (allPlusEnvironment, θ)
        start (r + 1) 0 (forwardPath (r : ℝ)) ≤
      (C : ℝ≥0∞) * qfbOriginalArrivalLeftOscillationSqENN unitCurrent
        (allPlusEnvironment, θ) start (r + 1) 0 (forwardPath (r : ℝ)) := by
  rintro ⟨C, hC⟩
  have h := hC (C + 2)
  rw [arrivalRightMax_forwardPath, arrivalLeftOscillation_forwardPath, mul_one] at h
  have hreal := ENNReal.toReal_mono (by simp : (C : ℝ≥0∞) ≠ ∞) h
  have hCreal : 0 ≤ (C : ℝ) := C.2
  have hnonneg : 0 ≤ 2 * ((C : ℝ) + 2) - 1 := by linarith
  simp only [ENNReal.toReal_pow, ENNReal.coe_toReal, NNReal.coe_add,
    NNReal.coe_ofNat] at hreal
  rw [Real.norm_of_nonneg hnonneg, ENNReal.toReal_ofReal hnonneg] at hreal
  nlinarith [sq_nonneg ((C : ℝ) + 1)]

lemma goodRateTwoGaps_forwardPath {r : ℝ} (hr : 0 < r) :
    GoodRateTwoGaps (forwardPath r).1 where
  positive _ := hr
  unbounded t := by
    obtain ⟨n, hn⟩ := exists_nat_gt (t / r)
    have hnr : t < (n : ℝ) * r := (div_lt_iff₀ hr).mp hn
    refine ⟨n, ?_⟩
    change t < arrivalTime (fun _ : ℕ => r) n
    simp only [arrivalTime, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    nlinarith

lemma forwardPath_mem_quenchedStraddle_one (r : ℝ≥0) (hr : 1 < (r : ℝ)) :
    forwardPath (r : ℝ) ∈ quenchedStraddle ((r + 1 : ℝ≥0) : ℝ) 1 := by
  change arrival quenchedGap 1 (forwardPath (r : ℝ)) ≤ ((r + 1 : ℝ≥0) : ℝ) ∧
    ((r + 1 : ℝ≥0) : ℝ) < arrival quenchedGap 2 (forwardPath (r : ℝ))
  change arrivalTime (forwardPath (r : ℝ)).1 0 ≤ ((r + 1 : ℝ≥0) : ℝ) ∧
    ((r + 1 : ℝ≥0) : ℝ) < arrivalTime (forwardPath (r : ℝ)).1 1
  simp only [arrivalTime, Finset.sum_range_succ, Finset.sum_range_zero,
    forwardPath, zero_add, NNReal.coe_add, NNReal.coe_one]
  constructor <;> nlinarith

lemma realizedCount_forwardPath_one (r : ℝ≥0) (hr : 1 < (r : ℝ)) :
    (realizedJumpClock (forwardPath (r : ℝ)).1).count ((r + 1 : ℝ≥0) : ℝ) = 1 := by
  have hg := goodRateTwoGaps_forwardPath (r := (r : ℝ)) (by positivity)
  rw [realizedJumpClock_of_good _ hg]
  exact goodJumpClock_count_eq_of_quenchedStraddle _ hg
    (forwardPath_mem_quenchedStraddle_one r hr)

end
end SquareIce.Probability.OriginalBackwardRightChannelObstruction
