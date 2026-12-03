/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.OriginalBackwardEndpointChannel

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

/-!
# The original backward right endpoint has an absolute zero anchor

Within the original holding cells, write `L n` for the arrival-left value and
`R n` for the age-zero/right value.  The exact recurrences are `R 0 = 0` and
`R (n+1) = L n - j n`, where `j n` is the original signed jump at index `n`.
Consequently the right absolute maximum is controlled by the absolute-left
maximum and one finite signed-jump maximum.  This uses no pair-oscillation
multiplier and drops no completed occupation or current-cell drift.

The remaining probabilistic absolute-left and signed-jump estimates are kept
separate.  In particular this module does not assert the quenched positive
count premise or the original `hback` estimate.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.Probability.OriginalBackwardRightAnchorBudget

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.PoissonRestart
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis.O2OriginalQcurFixedInterval
open SquareIce.Probability.OriginalBackwardEndpointChannel
open SquareIce.Probability.OriginalBackwardRealInterval

/-- The original age-zero residual in the initial cell is exactly zero. -/
theorem qfbFiniteBackwardCellResidual_right_zero {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (C : ℕ → Choice) (d : ℕ → ℝ) :
    qfbFiniteBackwardCellResidual V a start C d 0 0 = 0 := by
  simp [qfbFiniteBackwardCellResidual, qfbSignedJumpSum]

/-- Original right/left successor recurrence.  The jump has index `n`, not
`n+1`: it is precisely the newly completed original choice.  The full
occupation of cell `n` is already present in the left endpoint. -/
theorem qfbFiniteBackwardCellResidual_right_succ_eq_left_sub_jump {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (C : ℕ → Choice) (d : ℕ → ℝ) (n : ℕ) :
    qfbFiniteBackwardCellResidual V a start C d (n + 1) 0 =
      qfbFiniteBackwardCellResidual V a start C d n (d n) -
        qfbSignedJump V (tiledSkeletonState U a start C n) (C n) := by
  unfold qfbFiniteBackwardCellResidual qfbSignedJumpSum
  simp only [Finset.sum_range_succ, zero_mul, sub_zero]
  ring

/-- The finite family of squared signed jumps used by the original right
successor recurrence through `k+1` completed arrivals.  Indices beyond `k`
are not needed: the last right value uses the jump at index `k`. -/
def qfbOriginalArrivalJumpMaxSqENN {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (k : ℕ) (z : QuenchedSpace) : ℝ≥0∞ :=
  partialSups (fun n => ENNReal.ofReal ‖qfbSignedJump V
    (tiledSkeletonState U a start z.2 n) (z.2 n)‖ ^ 2) k

/-- The exact real-interval reduction can retain the maximum of the two
endpoint families instead of their sum.  This is the direct ENNReal form of
`qfbBackwardResidual_eq_finiteBackwardCellResidual` and
`sq_affine_le_endpoints`. -/
theorem qfbOriginalBackwardResidualIntervalMaxSqENN_le_max_arrivalEndpoints
    {U : Rect} (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (T : ℝ≥0) (k : ℕ) (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1)
    (hcountT : (realizedJumpClock z.1).count (T : ℝ) = k + 1) :
    qfbOriginalBackwardResidualIntervalMaxSqENN V a start T z ≤
      max (qfbOriginalArrivalLeftMaxSqENN V a start T k z)
        (qfbOriginalArrivalRightMaxSqENN V a start T k z) := by
  unfold qfbOriginalBackwardResidualIntervalMaxSqENN
  refine iSup_le fun t => iSup_le fun ht => ?_
  let N := k + 1
  let n := (realizedJumpClock z.1).count (t : ℝ)
  let d := qfbOriginalHorizonDuration (T : ℝ) z.1 k
  let age := (t : ℝ) - (realizedJumpClock z.1).holdingStart n
  have hn : n ≤ N := by
    dsimp only [n, N]
    rw [← hcountT]
    exact (realizedJumpClock z.1).monotone_count (by exact_mod_cast ht)
  have hage0 : 0 ≤ age :=
    sub_nonneg.mpr (RealizedClockRandomCountOccupation.holdingStart_count_le
      (realizedJumpClock z.1) t.coe_nonneg)
  have hrev := qfbOriginalReversedAge_nonneg_and_le T k t ht z hg hcountT
  have haged : age ≤ d n := by
    dsimp only [d, age] at *
    linarith [hrev.1]
  have hcell : qfbBackwardResidual U V a start (t : ℝ) z =
      qfbFiniteBackwardCellResidual V a start z.2 d n age := by
    exact qfbBackwardResidual_eq_finiteBackwardCellResidual V a start z hg
      t.coe_nonneg (by exact_mod_cast ht) hcountT rfl
  let base := -qfbSignedJumpSum U V a start n z.2 -
    (∑ j ∈ Finset.range n, d j * qfbBackwardCompensator U V
      (tiledSkeletonState U a start z.2 j))
  let b := qfbBackwardCompensator U V (tiledSkeletonState U a start z.2 n)
  have hs : ‖qfbFiniteBackwardCellResidual V a start z.2 d n age‖ ^ 2 ≤
      max (‖qfbFiniteBackwardCellResidual V a start z.2 d n (d n)‖ ^ 2)
        (‖qfbFiniteBackwardCellResidual V a start z.2 d n 0‖ ^ 2) := by
    simpa only [qfbFiniteBackwardCellResidual, Real.norm_eq_abs, sq_abs,
      show (-qfbSignedJumpSum U V a start n z.2 -
        (∑ j ∈ Finset.range n, d j * qfbBackwardCompensator U V
          (tiledSkeletonState U a start z.2 j))) = base from rfl,
      show qfbBackwardCompensator U V (tiledSkeletonState U a start z.2 n) = b from rfl,
      zero_mul, sub_zero]
      using (sq_affine_le_endpoints (a := base) (b := b) hage0 haged)
  rw [hcell]
  calc
    ENNReal.ofReal ‖qfbFiniteBackwardCellResidual V a start z.2 d n age‖ ^ 2 =
        ENNReal.ofReal (‖qfbFiniteBackwardCellResidual V a start z.2 d n age‖ ^ 2) :=
      (ENNReal.ofReal_pow (norm_nonneg _) 2).symm
    _ ≤ ENNReal.ofReal (max
        (‖qfbFiniteBackwardCellResidual V a start z.2 d n (d n)‖ ^ 2)
        (‖qfbFiniteBackwardCellResidual V a start z.2 d n 0‖ ^ 2)) :=
      ENNReal.ofReal_le_ofReal hs
    _ = max (ENNReal.ofReal
        ‖qfbFiniteBackwardCellResidual V a start z.2 d n (d n)‖ ^ 2)
        (ENNReal.ofReal ‖qfbFiniteBackwardCellResidual V a start z.2 d n 0‖ ^ 2) := by
      rw [ENNReal.ofReal_max, ENNReal.ofReal_pow (norm_nonneg _),
        ENNReal.ofReal_pow (norm_nonneg _)]
    _ ≤ max (qfbOriginalArrivalLeftMaxSqENN V a start T k z)
        (qfbOriginalArrivalRightMaxSqENN V a start T k z) := by
      apply max_le_max
      · exact le_partialSups_of_le (fun n => ENNReal.ofReal
          ‖qfbFiniteBackwardCellResidual V a start z.2
            (qfbOriginalHorizonDuration (T : ℝ) z.1 k) n
              (qfbOriginalHorizonDuration (T : ℝ) z.1 k n)‖ ^ 2) hn
      · exact le_partialSups_of_le (fun n => ENNReal.ofReal
          ‖qfbFiniteBackwardCellResidual V a start z.2
            (qfbOriginalHorizonDuration (T : ℝ) z.1 k) n 0‖ ^ 2) hn

/-- Absolute right-channel budget.  The zero case uses the exact initial
anchor; each successor costs one absolute-left value and one signed jump.
No comparison with the left pair oscillation is made. -/
theorem qfbOriginalArrivalRightMaxSqENN_le_absoluteLeft_add_jump {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (T : ℝ≥0) (k : ℕ) (z : QuenchedSpace) :
    qfbOriginalArrivalRightMaxSqENN V a start T k z ≤
      2 * qfbOriginalArrivalLeftMaxSqENN V a start T k z +
        2 * qfbOriginalArrivalJumpMaxSqENN V a start k z := by
  unfold qfbOriginalArrivalRightMaxSqENN
  apply partialSups_le
  intro n hn
  cases n with
  | zero =>
      rw [qfbFiniteBackwardCellResidual_right_zero]
      simp
  | succ m =>
      have hm : m ≤ k := by omega
      have hmleft : m ≤ k + 1 := by omega
      rw [qfbFiniteBackwardCellResidual_right_succ_eq_left_sub_jump]
      let L := qfbFiniteBackwardCellResidual V a start z.2
        (qfbOriginalHorizonDuration (T : ℝ) z.1 k) m
          (qfbOriginalHorizonDuration (T : ℝ) z.1 k m)
      let j := qfbSignedJump V (tiledSkeletonState U a start z.2 m) (z.2 m)
      have hsquare : ‖L - j‖ ^ 2 ≤ 2 * ‖L‖ ^ 2 + 2 * ‖j‖ ^ 2 := by
        have htriangle := norm_sub_le L j
        have hsq := (sq_le_sq₀ (norm_nonneg (L - j))
          (add_nonneg (norm_nonneg L) (norm_nonneg j))).2 htriangle
        nlinarith [sq_nonneg (‖L‖ - ‖j‖)]
      calc
        ENNReal.ofReal ‖L - j‖ ^ 2 = ENNReal.ofReal (‖L - j‖ ^ 2) :=
          (ENNReal.ofReal_pow (norm_nonneg _) 2).symm
        _ ≤ ENNReal.ofReal (2 * ‖L‖ ^ 2 + 2 * ‖j‖ ^ 2) :=
          ENNReal.ofReal_le_ofReal hsquare
        _ = 2 * ENNReal.ofReal ‖L‖ ^ 2 + 2 * ENNReal.ofReal ‖j‖ ^ 2 := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
            ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _)]
          norm_num
        _ ≤ 2 * qfbOriginalArrivalLeftMaxSqENN V a start T k z +
            2 * qfbOriginalArrivalJumpMaxSqENN V a start k z := by
          apply add_le_add
          · exact mul_le_mul_right (le_partialSups_of_le (fun n => ENNReal.ofReal
              ‖qfbFiniteBackwardCellResidual V a start z.2
                (qfbOriginalHorizonDuration (T : ℝ) z.1 k) n
                  (qfbOriginalHorizonDuration (T : ℝ) z.1 k n)‖ ^ 2) hmleft) 2
          · exact mul_le_mul_right (le_partialSups_of_le (fun n => ENNReal.ofReal
              ‖qfbSignedJump V (tiledSkeletonState U a start z.2 n) (z.2 n)‖ ^ 2) hm) 2

/-- Substitution of the right-channel budget into the exact maximum-endpoint
reduction.  Keeping the maximum, rather than replacing it by a sum, leaves
just one absolute-left/jump budget of coefficient two. -/
theorem qfbOriginalBackwardResidualIntervalMaxSqENN_le_absoluteLeft_add_jump
    {U : Rect} (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice)
    (T : ℝ≥0) (k : ℕ) (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1)
    (hcountT : (realizedJumpClock z.1).count (T : ℝ) = k + 1) :
    qfbOriginalBackwardResidualIntervalMaxSqENN V a start T z ≤
      2 * qfbOriginalArrivalLeftMaxSqENN V a start T k z +
        2 * qfbOriginalArrivalJumpMaxSqENN V a start k z := by
  have hleft : qfbOriginalArrivalLeftMaxSqENN V a start T k z ≤
      2 * qfbOriginalArrivalLeftMaxSqENN V a start T k z +
        2 * qfbOriginalArrivalJumpMaxSqENN V a start k z := by
    calc
      qfbOriginalArrivalLeftMaxSqENN V a start T k z =
          1 * qfbOriginalArrivalLeftMaxSqENN V a start T k z + 0 := by simp
      _ ≤ 2 * qfbOriginalArrivalLeftMaxSqENN V a start T k z +
          2 * qfbOriginalArrivalJumpMaxSqENN V a start k z :=
        add_le_add (by
          have hmul := mul_le_mul_right (by norm_num : (1 : ℝ≥0∞) ≤ 2)
            (qfbOriginalArrivalLeftMaxSqENN V a start T k z)
          simpa [mul_comm] using hmul) bot_le
  exact (qfbOriginalBackwardResidualIntervalMaxSqENN_le_max_arrivalEndpoints
    V a start T k z hg hcountT).trans
      (max_le hleft (qfbOriginalArrivalRightMaxSqENN_le_absoluteLeft_add_jump
        V a start T k z))

/-- Joint measurability of the finite signed-jump channel on the unchanged
augmented original path. -/
theorem measurable_qfbOriginalArrivalJumpMaxSqENN {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) (start : Lattice) (k : ℕ) :
    Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      qfbOriginalArrivalJumpMaxSqENN V q.1 start k q.2) := by
  unfold qfbOriginalArrivalJumpMaxSqENN
  simp_rw [partialSups_eq_sup'_range]
  apply Finset.measurable_range_sup''
  intro n _hn
  have hpair : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      (q.1, q.2.2)) := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hstate : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      tiledSkeletonState U q.1 start q.2.2 n) :=
    (measurable_tiledSkeletonState_uncurry U start n).comp hpair
  have hchoice : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      q.2.2 n) := (measurable_pi_apply n).comp (measurable_snd.comp measurable_snd)
  exact ((measurable_qfbSignedJump_uncurried V hV).comp
    (hstate.prodMk hchoice)).norm.ennreal_ofReal.pow_const 2

/-- Fixed-count original Dynkin-law assembly of the absolute-left/jump
budget.  The complement count strata are not conditioned into martingales;
only the pathwise bound and measurability are integrated. -/
theorem lintegral_originalBackwardResidualIntervalMaxSqENN_count_succ_le_absoluteLeft_add_jump
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) (start : Lattice) (T : ℝ≥0) (k : ℕ) :
    (∫⁻ q in {q | (realizedJumpClock q.2.1).count (T : ℝ) = k + 1},
      qfbOriginalBackwardResidualIntervalMaxSqENN V q.1 start T q.2
      ∂tiledAugmentedQuenchedLaw D U start) ≤
    2 * (∫⁻ q in {q | (realizedJumpClock q.2.1).count (T : ℝ) = k + 1},
      qfbOriginalArrivalLeftMaxSqENN V q.1 start T k q.2
      ∂tiledAugmentedQuenchedLaw D U start) +
    2 * (∫⁻ q in {q | (realizedJumpClock q.2.1).count (T : ℝ) = k + 1},
      qfbOriginalArrivalJumpMaxSqENN V q.1 start k q.2
      ∂tiledAugmentedQuenchedLaw D U start) := by
  let P := tiledAugmentedQuenchedLaw D U start
  let S : Set ((Environment × GridOffset U) × QuenchedSpace) :=
    {q | (realizedJumpClock q.2.1).count (T : ℝ) = k + 1}
  let H : ((Environment × GridOffset U) × QuenchedSpace) → ℝ≥0∞ := fun q =>
    qfbOriginalBackwardResidualIntervalMaxSqENN V q.1 start T q.2
  let L : ((Environment × GridOffset U) × QuenchedSpace) → ℝ≥0∞ := fun q =>
    qfbOriginalArrivalLeftMaxSqENN V q.1 start T k q.2
  let J : ((Environment × GridOffset U) × QuenchedSpace) → ℝ≥0∞ := fun q =>
    qfbOriginalArrivalJumpMaxSqENN V q.1 start k q.2
  have hS : MeasurableSet S :=
    measurable_augmented_realizedCount U (T : ℝ) (measurableSet_singleton (k + 1))
  have hL : Measurable L := measurable_qfbOriginalArrivalLeftMaxSqENN V hV start T k
  have hJ : Measurable J := measurable_qfbOriginalArrivalJumpMaxSqENN V hV start k
  change (∫⁻ q in S, H q ∂P) ≤ 2 * (∫⁻ q in S, L q ∂P) + 2 * (∫⁻ q in S, J q ∂P)
  calc
    (∫⁻ q in S, H q ∂P) ≤ ∫⁻ q in S, (2 * L q + 2 * J q) ∂P := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae (ae_goodRateTwoGaps_tiledAugmentedQuenchedLaw D U start),
        ae_restrict_mem hS] with q hg hq
      exact qfbOriginalBackwardResidualIntervalMaxSqENN_le_absoluteLeft_add_jump
        V q.1 start T k q.2 hg hq
    _ = (∫⁻ q in S, 2 * L q ∂P) + ∫⁻ q in S, 2 * J q ∂P :=
      lintegral_add_left (hL.const_mul 2) _
    _ = 2 * (∫⁻ q in S, L q ∂P) + 2 * (∫⁻ q in S, J q ∂P) := by
      rw [lintegral_const_mul _ hL, lintegral_const_mul _ hJ]

/-- Positive-count original-law budget.  Every successor stratum is summed
before either remaining channel is estimated.  In particular, this theorem
leaves the absolute-left and signed-jump moments visible instead of replacing
them by the desired coefficient-eight estimate. -/
theorem lintegral_originalBackwardResidualIntervalMaxSqENN_positive_le_absoluteLeft_add_jump
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) (start : Lattice) (T : ℝ≥0) :
    (∫⁻ q in {q | (realizedJumpClock q.2.1).count (T : ℝ) = 0}ᶜ,
      qfbOriginalBackwardResidualIntervalMaxSqENN V q.1 start T q.2
      ∂tiledAugmentedQuenchedLaw D U start) ≤
    2 * (∑' k : ℕ, ∫⁻ q in {q | (realizedJumpClock q.2.1).count (T : ℝ) = k + 1},
      qfbOriginalArrivalLeftMaxSqENN V q.1 start T k q.2
      ∂tiledAugmentedQuenchedLaw D U start) +
    2 * (∑' k : ℕ, ∫⁻ q in {q | (realizedJumpClock q.2.1).count (T : ℝ) = k + 1},
      qfbOriginalArrivalJumpMaxSqENN V q.1 start k q.2
      ∂tiledAugmentedQuenchedLaw D U start) := by
  let P := tiledAugmentedQuenchedLaw D U start
  let N : ((Environment × GridOffset U) × QuenchedSpace) → ℕ := fun q =>
    (realizedJumpClock q.2.1).count (T : ℝ)
  let S : ℕ → Set ((Environment × GridOffset U) × QuenchedSpace) := fun k =>
    {q | N q = k + 1}
  let S0 : Set ((Environment × GridOffset U) × QuenchedSpace) := {q | N q = 0}ᶜ
  let H : ((Environment × GridOffset U) × QuenchedSpace) → ℝ≥0∞ := fun q =>
    qfbOriginalBackwardResidualIntervalMaxSqENN V q.1 start T q.2
  let L : ℕ → ((Environment × GridOffset U) × QuenchedSpace) → ℝ≥0∞ := fun k q =>
    qfbOriginalArrivalLeftMaxSqENN V q.1 start T k q.2
  let J : ℕ → ((Environment × GridOffset U) × QuenchedSpace) → ℝ≥0∞ := fun k q =>
    qfbOriginalArrivalJumpMaxSqENN V q.1 start k q.2
  have hN : Measurable N := measurable_augmented_realizedCount U (T : ℝ)
  have hk (k : ℕ) : (∫⁻ q in S k, H q ∂P) ≤
      2 * (∫⁻ q in S k, L k q ∂P) + 2 * (∫⁻ q in S k, J k q ∂P) := by
    exact lintegral_originalBackwardResidualIntervalMaxSqENN_count_succ_le_absoluteLeft_add_jump
      D U V hV start T k
  change (∫⁻ q in S0, H q ∂P) ≤
    2 * (∑' k : ℕ, ∫⁻ q in S k, L k q ∂P) + 2 * (∑' k : ℕ, ∫⁻ q in S k, J k q ∂P)
  calc
    (∫⁻ q in S0, H q ∂P) = ∑' k : ℕ, ∫⁻ q in S k, H q ∂P :=
      OriginalBackwardPositiveCountMoment.lintegral_restrict_count_ne_zero_eq_tsum_succCount
        P N hN H
    _ ≤ ∑' k : ℕ, (2 * (∫⁻ q in S k, L k q ∂P) + 2 * (∫⁻ q in S k, J k q ∂P)) :=
      ENNReal.tsum_le_tsum hk
    _ = 2 * (∑' k : ℕ, ∫⁻ q in S k, L k q ∂P) +
        2 * (∑' k : ℕ, ∫⁻ q in S k, J k q ∂P) := by
      rw [ENNReal.summable.tsum_add ENNReal.summable,
        ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]

end

end SquareIce.Probability.OriginalBackwardRightAnchorBudget
