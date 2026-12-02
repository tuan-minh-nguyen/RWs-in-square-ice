/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.OriginalBackwardExactPositiveMass

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# A sharper three-term channel for the original backward interval

The original residual is terminal value minus completed-arrival value plus
unfinished drift.  The three-term Jensen weights `4,2,4` improve the old
nested pair of two-term estimates.  The physical count masses, the stopped
bracket and the original/adjoint reversal are unchanged.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.Probability.OriginalBackwardRealInterval

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.O2ActualCurrentMoments
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.PoissonRestart
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis.O2OriginalQcurFixedInterval
open SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal
open SquareIce.Probability.OriginalBackwardReverseFiltrationMaximal

/-- Sharper pointwise three-terminal channel.  The coefficient `4,2,4` is the
Jensen split with weights `1/4,1/2,1/4`. -/
theorem qfbOriginalBackwardResidualIntervalMaxSqENN_le_twelve_channel {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0) (k : ℕ)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1)
    (hcountT : (realizedJumpClock z.1).count (T : ℝ) = k + 1) :
    qfbOriginalBackwardResidualIntervalMaxSqENN V a start T z ≤
      4 * ENNReal.ofReal ‖qfbBackwardResidual U V a start (T : ℝ) z‖ ^ 2 +
      2 * qfbOriginalReversedCompletedMaxSqENN V start k (T : ℝ) (a, z) +
      4 * ENNReal.ofReal ((4 * B * (T : ℝ)) ^ 2) := by
  have hBabs : ∀ i b, |V i b| ≤ B := by
    simpa only [Real.norm_eq_abs] using hB
  have hB0 : 0 ≤ B := (norm_nonneg (V 0 a)).trans (hB 0 a)
  unfold qfbOriginalBackwardResidualIntervalMaxSqENN
  refine iSup_le fun t => iSup_le fun ht => ?_
  let N := k + 1
  let n := (realizedJumpClock z.1).count (t : ℝ)
  let r := N - n
  let w : ClockPrefix k × ((Fin (k + 2) → Environment × GridOffset U) ×
      (Fin (k + 1) → Choice)) :=
    (reverseClockPrefix (T : ℝ) (rateTwoClockPrefix k z.1),
      ((qfbFiniteStatePath U a start z.2 N) ∘ Fin.rev,
        fun j => qfbReverseChoices N z.2 j.1))
  let S := partialSups (fun j => ‖qfbFiniteCompletedResidualOnPrefix V w j‖) N
  let age := qfbOriginalHorizonDuration (T : ℝ) z.1 k n -
    ((t : ℝ) - (realizedJumpClock z.1).holdingStart n)
  let d := qfbBackwardCompensator U V
    (tiledSkeletonState U (tiledSkeletonState U a start z.2 N) 0
      (qfbReverseChoices N z.2) r)
  have hn : n ≤ N := by
    dsimp only [n, N]
    rw [← hcountT]
    exact (realizedJumpClock z.1).monotone_count (by exact_mod_cast ht)
  have hr : r ≤ N := Nat.sub_le _ _
  have hAge : 0 ≤ age ∧ age ≤ (T : ℝ) :=
    qfbOriginalReversedAge_nonneg_and_le T k t ht z hg hcountT
  have hd : ‖d‖ ≤ 4 * B := norm_qfbBackwardCompensator_le U V hBabs _
  have hcompleted : qfbFiniteCompletedResidualOnPrefix V w r =
      qfbFiniteAdjointCellResidualOnReverse V a start z.2
        (qfbOriginalHorizonDuration (T : ℝ) z.1 k) N r 0 := by
    exact qfbFiniteCompletedResidualOnPrefix_eq_reverseCell
      V a start z.2 (T : ℝ) z.1 k r hr
  have hzero : ‖qfbFiniteAdjointCellResidualOnReverse V a start z.2
      (qfbOriginalHorizonDuration (T : ℝ) z.1 k) N r 0‖ ≤ S := by
    rw [← hcompleted]
    exact le_partialSups_of_le (fun j => ‖qfbFiniteCompletedResidualOnPrefix V w j‖) hr
  have hS : 0 ≤ S := (norm_nonneg _).trans
    (le_partialSups_of_le (fun j => ‖qfbFiniteCompletedResidualOnPrefix V w j‖)
      (Nat.zero_le N))
  have hprod : ‖age * d‖ ≤ (4 * B * (T : ℝ)) := by
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hAge.1]
    exact (mul_le_mul hAge.2 hd (norm_nonneg _) T.coe_nonneg).trans_eq (by ring)
  have hcell : qfbOriginalAdjointClockCellResidual V a start T k t z =
      qfbFiniteAdjointCellResidualOnReverse V a start z.2
        (qfbOriginalHorizonDuration (T : ℝ) z.1 k) N r 0 - age * d := by
    exact qfbOriginalAdjointClockCellResidual_eq_ageZero_sub V a start T k t z
  have hid : qfbBackwardResidual U V a start (t : ℝ) z =
      qfbBackwardResidual U V a start (T : ℝ) z -
        qfbOriginalAdjointClockCellResidual V a start T k t z := by
    exact qfbBackwardResidual_eq_terminal_sub_adjointCell_of_counts V a start z hg
      T.coe_nonneg t.coe_nonneg (by exact_mod_cast ht) hcountT rfl
  have hnorm : ‖qfbBackwardResidual U V a start (t : ℝ) z‖ ≤
      ‖qfbBackwardResidual U V a start (T : ℝ) z‖ + S + (4 * B * (T : ℝ)) := by
    rw [hid, hcell, show qfbBackwardResidual U V a start (T : ℝ) z -
      (qfbFiniteAdjointCellResidualOnReverse V a start z.2
        (qfbOriginalHorizonDuration (T : ℝ) z.1 k) N r 0 - age * d) =
      qfbBackwardResidual U V a start (T : ℝ) z -
        qfbFiniteAdjointCellResidualOnReverse V a start z.2
          (qfbOriginalHorizonDuration (T : ℝ) z.1 k) N r 0 + age * d from
      by ring]
    calc
      _ ≤ (‖qfbBackwardResidual U V a start (T : ℝ) z‖ +
          ‖qfbFiniteAdjointCellResidualOnReverse V a start z.2
            (qfbOriginalHorizonDuration (T : ℝ) z.1 k) N r 0‖) + ‖age * d‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ _ := add_le_add (add_le_add le_rfl hzero) hprod
  have hright : 0 ≤ ‖qfbBackwardResidual U V a start (T : ℝ) z‖ +
      S + (4 * B * (T : ℝ)) := by positivity
  have hsquare : ‖qfbBackwardResidual U V a start (t : ℝ) z‖ ^ 2 ≤
      4 * ‖qfbBackwardResidual U V a start (T : ℝ) z‖ ^ 2 +
      2 * S ^ 2 + 4 * (4 * B * (T : ℝ)) ^ 2 := by
    have hsq := (sq_le_sq₀ (norm_nonneg _) hright).2 hnorm
    nlinarith [sq_nonneg (2 * ‖qfbBackwardResidual U V a start (T : ℝ) z‖ - S),
      sq_nonneg (‖qfbBackwardResidual U V a start (T : ℝ) z‖ - 4 * B * (T : ℝ)),
      sq_nonneg (S - 2 * (4 * B * (T : ℝ)))]
  calc
    ENNReal.ofReal ‖qfbBackwardResidual U V a start (t : ℝ) z‖ ^ 2 =
        ENNReal.ofReal (‖qfbBackwardResidual U V a start (t : ℝ) z‖ ^ 2) :=
      (ENNReal.ofReal_pow (norm_nonneg _) 2).symm
    _ ≤ ENNReal.ofReal (4 * ‖qfbBackwardResidual U V a start (T : ℝ) z‖ ^ 2 +
        2 * S ^ 2 + 4 * (4 * B * (T : ℝ)) ^ 2) :=
      ENNReal.ofReal_le_ofReal hsquare
    _ = 4 * ENNReal.ofReal ‖qfbBackwardResidual U V a start (T : ℝ) z‖ ^ 2 +
        2 * ENNReal.ofReal (S ^ 2) +
        4 * ENNReal.ofReal ((4 * B * (T : ℝ)) ^ 2) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
        ENNReal.ofReal_pow (norm_nonneg _) 2]
      norm_num
    _ = _ := rfl

end

end SquareIce.Probability.OriginalBackwardRealInterval


namespace SquareIce.Probability.OriginalBackwardAnnealedInterval

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.O2ActualCurrentMoments
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.PoissonRestart
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis.O2OriginalQcurFixedInterval
open SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal
open SquareIce.Probability.OriginalBackwardReverseFiltrationMaximal
open SquareIce.Probability.OriginalBackwardStoppedLaw
open SquareIce.Probability.OriginalBackwardRealInterval
open SquareIce.Probability.OriginalBackwardTerminalBudget

/-- Positive-count estimate with bracket coefficient twelve.  Countwise exact
reversal and the common stopped-bracket budget are the accepted ones above. -/
theorem lintegral_originalBackwardResidualIntervalMaxSqENN_positive_le_twelve
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (start : Lattice) (T : ℝ≥0) :
    (∫⁻ q in {q | (realizedJumpClock q.2.1).count (T : ℝ) = 0}ᶜ,
      qfbOriginalBackwardResidualIntervalMaxSqENN V q.1 start T q.2
      ∂tiledAugmentedQuenchedLaw D U start) ≤
    12 * (∫⁻ a, ENNReal.ofReal (∫ z, qfbBackwardTerminalBracket U V a 0
        (firstArrivalAfter (T : ℝ)) z ∂qfbAdjointClockSkeletonLaw U a 0)
      ∂jointLaw D U) +
    4 * ENNReal.ofReal ((4 * B * (T : ℝ)) ^ 2) *
      (tiledAugmentedQuenchedLaw D U start
        {q | (realizedJumpClock q.2.1).count (T : ℝ) = 0}ᶜ) := by
  let P := tiledAugmentedQuenchedLaw D U start
  let N : ((Environment × GridOffset U) × QuenchedSpace) → ℕ := fun q =>
    (realizedJumpClock q.2.1).count (T : ℝ)
  let S : ℕ → Set ((Environment × GridOffset U) × QuenchedSpace) := fun k =>
    {q | N q = k + 1}
  let S0 : Set ((Environment × GridOffset U) × QuenchedSpace) := {q | N q = 0}ᶜ
  let C := ENNReal.ofReal ((4 * B * (T : ℝ)) ^ 2)
  let H : ((Environment × GridOffset U) × QuenchedSpace) → ℝ≥0∞ := fun q =>
    qfbOriginalBackwardResidualIntervalMaxSqENN V q.1 start T q.2
  let Q : ((Environment × GridOffset U) × QuenchedSpace) → ℝ≥0∞ := fun q =>
    ENNReal.ofReal ‖qfbBackwardResidual U V q.1 start (T : ℝ) q.2‖ ^ 2
  let R : ℕ → ((Environment × GridOffset U) × QuenchedSpace) → ℝ≥0∞ := fun k q =>
    qfbOriginalReversedCompletedMaxSqENN V start k (T : ℝ) q
  let A := ∫⁻ a, ENNReal.ofReal (∫ z, qfbBackwardTerminalBracket U V a 0
      (firstArrivalAfter (T : ℝ)) z ∂qfbAdjointClockSkeletonLaw U a 0)
    ∂jointLaw D U
  have hN : Measurable N := measurable_augmented_realizedCount U (T : ℝ)
  have hQ : Measurable Q := by
    have hres : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
        qfbBackwardResidual U V q.1 start (T : ℝ) q.2) :=
      (measurable_qfbSignedJumpSum V hV start (T : ℝ)).neg.sub
        (measurable_qfbCurrentOccupation (qfbBackwardCompensator U V)
          (measurable_qfbBackwardCompensator V hV) start T.coe_nonneg)
    exact hres.norm.ennreal_ofReal.pow_const 2
  have hR (k : ℕ) : Measurable (R k) := by
    have hdata : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
        (reverseClockPrefix (T : ℝ) (rateTwoClockPrefix k q.2.1),
          ((qfbFiniteStatePath U q.1 start q.2.2 (k + 1)) ∘ Fin.rev,
            fun (j : Fin (k + 1)) => qfbReverseChoices (k + 1) q.2.2 j.val))) := by
      exact ((continuous_reverseClockPrefix (T : ℝ)).measurable.comp
        ((measurable_rateTwoClockPrefix k).comp
          (measurable_fst.comp measurable_snd))).prodMk
        (((measurable_qfbReverseFiniteStatePath U (k + 1)).comp
          ((measurable_qfbFiniteStatePath_joint U start (k + 1)).comp
            (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).prodMk
          (measurable_pi_lambda _ fun j => (measurable_pi_apply j.val).comp
            ((measurable_qfbReverseChoices (k + 1)).comp
              (measurable_snd.comp measurable_snd))))
    exact (measurable_qfbFiniteCompletedMaxSqENN V hV).comp hdata
  have hk (k : ℕ) :
      (∫⁻ q in S k, H q ∂P) ≤
      4 * (∫⁻ q in S k, Q q ∂P) + 2 * (∫⁻ q in S k, R k q ∂P) +
        4 * C * P (S k) := by
    have hS : MeasurableSet (S k) := hN (measurableSet_singleton (k + 1))
    have hpoint : (∫⁻ q in S k, H q ∂P) ≤
        ∫⁻ q in S k, (4 * Q q + 2 * R k q + 4 * C) ∂P := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae (ae_goodRateTwoGaps_tiledAugmentedQuenchedLaw D U start),
        ae_restrict_mem hS] with q hg hq
      exact qfbOriginalBackwardResidualIntervalMaxSqENN_le_twelve_channel
        V hB q.1 start T k q.2 hg hq
    calc
      _ ≤ ∫⁻ q in S k, (4 * Q q + 2 * R k q + 4 * C) ∂P := hpoint
      _ = (∫⁻ q in S k, (4 * Q q + 2 * R k q) ∂P) + ∫⁻ _q in S k, 4 * C ∂P :=
        lintegral_add_left ((hQ.const_mul 4).add ((hR k).const_mul 2)) _
      _ = ((∫⁻ q in S k, 4 * Q q ∂P) + ∫⁻ q in S k, 2 * R k q ∂P) +
          4 * C * P (S k) := by
        rw [lintegral_add_left (hQ.const_mul 4), setLIntegral_const]
      _ = 4 * (∫⁻ q in S k, Q q ∂P) + 2 * (∫⁻ q in S k, R k q ∂P) +
          4 * C * P (S k) := by
        rw [lintegral_const_mul _ hQ, lintegral_const_mul _ (hR k)]
  have hPsum : (∑' k : ℕ, P (S k)) = P S0 := by
    have hdecomp := OriginalBackwardPositiveCountMoment.lintegral_restrict_count_ne_zero_eq_tsum_succCount
      P N hN (fun _q => (1 : ℝ≥0∞))
    calc
      _ = ∑' k : ℕ, ∫⁻ _q in S k, (1 : ℝ≥0∞) ∂P := by
        apply tsum_congr
        intro k
        symm
        simp
      _ = ∫⁻ _q in S0, (1 : ℝ≥0∞) ∂P := hdecomp.symm
      _ = P S0 := by simp
  have hterminal : (∑' k : ℕ, ∫⁻ q in S k, Q q ∂P) ≤ A := by
    exact lintegral_originalTerminal_positive_le_stoppedBracket D U V hV hB start T
  have hBabs : ∀ i b, |V i b| ≤ B := by simpa only [Real.norm_eq_abs] using hB
  have hcompleted : (∑' k : ℕ, ∫⁻ q in S k, R k q ∂P) ≤ 4 * A := by
    calc
      _ ≤ ∫⁻ a, ENNReal.ofReal (4 * ∫ z, qfbBackwardTerminalBracket U V a 0
          (firstArrivalAfter (T : ℝ)) z ∂qfbAdjointClockSkeletonLaw U a 0)
          ∂jointLaw D U :=
        lintegral_originalReversedCompletedMaxSqENN_positive_le_stoppedBracket
          D U V hV hBabs start T
      _ = 4 * A := by
        dsimp only [A]
        calc
          _ = ∫⁻ a, 4 * ENNReal.ofReal (∫ z, qfbBackwardTerminalBracket U V a 0
              (firstArrivalAfter (T : ℝ)) z ∂qfbAdjointClockSkeletonLaw U a 0)
              ∂jointLaw D U := by
            apply lintegral_congr
            intro a
            rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
            norm_num
          _ = _ := lintegral_const_mul' 4 _ (by simp)
  change (∫⁻ q in S0, H q ∂P) ≤ 12 * A + 4 * C * P S0
  calc
    _ = ∑' k : ℕ, ∫⁻ q in S k, H q ∂P :=
      OriginalBackwardPositiveCountMoment.lintegral_restrict_count_ne_zero_eq_tsum_succCount
        P N hN H
    _ ≤ ∑' k : ℕ, (4 * (∫⁻ q in S k, Q q ∂P) + 2 * (∫⁻ q in S k, R k q ∂P) +
        4 * C * P (S k)) := ENNReal.tsum_le_tsum hk
    _ = (∑' k : ℕ, 4 * (∫⁻ q in S k, Q q ∂P)) +
          (∑' k : ℕ, 2 * (∫⁻ q in S k, R k q ∂P)) +
        ∑' k : ℕ, 4 * C * P (S k) := by
      rw [ENNReal.summable.tsum_add ENNReal.summable,
        ENNReal.summable.tsum_add ENNReal.summable]
    _ = 4 * (∑' k : ℕ, ∫⁻ q in S k, Q q ∂P) +
          2 * (∑' k : ℕ, ∫⁻ q in S k, R k q ∂P) +
        4 * C * P S0 := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      have hthird : (∑' k : ℕ, 4 * C * P (S k)) = 4 * C * P S0 := by
        calc
          _ = ∑' k : ℕ, 4 * (C * P (S k)) := tsum_congr fun k => by rw [mul_assoc]
          _ = 4 * (∑' k : ℕ, C * P (S k)) := ENNReal.tsum_mul_left
          _ = 4 * C * P S0 := by rw [ENNReal.tsum_mul_left, hPsum]; ring
      rw [hthird]
    _ ≤ 4 * A + 2 * (4 * A) + 4 * C * P S0 := by
      exact add_le_add (add_le_add (mul_le_mul_right hterminal 4)
        (mul_le_mul_right hcompleted 2)) le_rfl
    _ = 12 * A + 4 * C * P S0 := by ring

end

end SquareIce.Probability.OriginalBackwardAnnealedInterval


namespace SquareIce.Probability.OriginalBackwardExactPositiveMass

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent.O2ActualCurrentMoments
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis.O2OriginalQcurFixedInterval
open SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal
open SquareIce.Probability.OriginalBackwardAnnealedInterval

theorem lintegral_originalBackwardResidualIntervalMaxSqENN_positive_le_exactMass_twelve
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (start : Lattice) (T : ℝ≥0) :
    (∫⁻ q in {q | (realizedJumpClock q.2.1).count (T : ℝ) = 0}ᶜ,
      qfbOriginalBackwardResidualIntervalMaxSqENN V q.1 start T q.2
      ∂tiledAugmentedQuenchedLaw D U start) ≤
    12 * (∫⁻ a, ENNReal.ofReal (∫ z, qfbBackwardTerminalBracket U V a 0
        (firstArrivalAfter (T : ℝ)) z ∂qfbAdjointClockSkeletonLaw U a 0)
      ∂jointLaw D U) +
    4 * ENNReal.ofReal ((4 * B * (T : ℝ)) ^ 2) *
      ENNReal.ofReal (1 - Real.exp (-(2 * (T : ℝ)))) := by
  rw [← measure_tiledAugmentedQuenched_realizedCount_ne_zero D U start T]
  exact lintegral_originalBackwardResidualIntervalMaxSqENN_positive_le_twelve
    D U V hV hB start T

/-- Complete original annealed backward real-interval estimate retaining the
exact zero and positive count masses.  Its drift coefficient is
`4 - 3 * exp (-2T)`, strictly below the accepted coarse coefficient `4`
whenever `T > 0`.  The stopped-bracket coefficient is improved to `12`; this
is still not the sharp `8I + (2 - exp (-2T))D` premise or `hback`. -/
theorem lintegral_originalBackwardResidualIntervalMaxSqENN_le_exactCountMass_twelve
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (start : Lattice) (T : ℝ≥0) :
    (∫⁻ q, qfbOriginalBackwardResidualIntervalMaxSqENN V q.1 start T q.2
      ∂tiledAugmentedQuenchedLaw D U start) ≤
    12 * (∫⁻ a, ENNReal.ofReal (∫ z, qfbBackwardTerminalBracket U V a 0
        (firstArrivalAfter (T : ℝ)) z ∂qfbAdjointClockSkeletonLaw U a 0)
      ∂jointLaw D U) +
    ENNReal.ofReal ((4 - 3 * Real.exp (-(2 * (T : ℝ)))) *
      (4 * B * (T : ℝ)) ^ 2) := by
  let P := tiledAugmentedQuenchedLaw D U start
  let Z : Set ((Environment × GridOffset U) × QuenchedSpace) :=
    {q | (realizedJumpClock q.2.1).count (T : ℝ) = 0}
  let H : ((Environment × GridOffset U) × QuenchedSpace) → ℝ≥0∞ := fun q =>
    qfbOriginalBackwardResidualIntervalMaxSqENN V q.1 start T q.2
  let d : ℝ := (4 * B * (T : ℝ)) ^ 2
  let e : ℝ := Real.exp (-(2 * (T : ℝ)))
  let C : ℝ≥0∞ := ENNReal.ofReal d
  let E : ℝ≥0∞ := ENNReal.ofReal e
  let F : ℝ≥0∞ := ENNReal.ofReal (1 - e)
  let A := ∫⁻ a, ENNReal.ofReal (∫ z, qfbBackwardTerminalBracket U V a 0
      (firstArrivalAfter (T : ℝ)) z ∂qfbAdjointClockSkeletonLaw U a 0)
    ∂jointLaw D U
  have hZ : MeasurableSet Z := measurable_augmented_realizedCount U (T : ℝ)
    (measurableSet_singleton 0)
  have hZmass : P Z = E := by
    simpa only [P, Z, E, e] using
      measure_tiledAugmentedQuenched_realizedCount_eq_zero D U start T
  have hZcmass : P Zᶜ = F := by
    simpa only [P, Z, F, e] using
      measure_tiledAugmentedQuenched_realizedCount_ne_zero D U start T
  have hzero : (∫⁻ q in Z, H q ∂P) ≤ C * P Z := by
    exact lintegral_originalBackwardResidualIntervalMaxSqENN_zeroCount_le
      D U V hB start T
  have hpos : (∫⁻ q in Zᶜ, H q ∂P) ≤ 12 * A + 4 * C * P Zᶜ := by
    exact lintegral_originalBackwardResidualIntervalMaxSqENN_positive_le_twelve
      D U V hV hB start T
  have he : 0 ≤ e := (Real.exp_pos _).le
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (by norm_num) T.2))
  have hd : 0 ≤ d := sq_nonneg _
  have hzdrift : C * E = ENNReal.ofReal (d * e) := by
    exact (ENNReal.ofReal_mul hd).symm
  have hpdrift : 4 * C * F = ENNReal.ofReal (4 * (d * (1 - e))) := by
    calc
      4 * C * F = 4 * (C * F) := by ring
      _ = 4 * ENNReal.ofReal (d * (1 - e)) := by
        rw [show C * F = ENNReal.ofReal (d * (1 - e)) from
          (ENNReal.ofReal_mul hd).symm]
      _ = ENNReal.ofReal 4 * ENNReal.ofReal (d * (1 - e)) := by norm_num
      _ = ENNReal.ofReal (4 * (d * (1 - e))) :=
        (ENNReal.ofReal_mul (by norm_num)).symm
  have hdrift : C * E + 4 * C * F =
      ENNReal.ofReal ((4 - 3 * e) * d) := by
    rw [hzdrift, hpdrift, ← ENNReal.ofReal_add
      (mul_nonneg hd he)
      (mul_nonneg (by norm_num) (mul_nonneg hd (sub_nonneg.mpr he1)))]
    congr 1
    ring
  change (∫⁻ q, H q ∂P) ≤ 12 * A + ENNReal.ofReal ((4 - 3 * e) * d)
  calc
    _ = (∫⁻ q in Z, H q ∂P) + ∫⁻ q in Zᶜ, H q ∂P :=
      (lintegral_add_compl H hZ).symm
    _ ≤ C * P Z + (12 * A + 4 * C * P Zᶜ) := add_le_add hzero hpos
    _ = 12 * A + (C * E + 4 * C * F) := by rw [hZmass, hZcmass]; ring
    _ = 12 * A + ENNReal.ofReal ((4 - 3 * e) * d) := by rw [hdrift]

end

end SquareIce.Probability.OriginalBackwardExactPositiveMass
