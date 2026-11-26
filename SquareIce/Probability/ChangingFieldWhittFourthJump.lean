/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ChangingFieldWhittJumpCondition

/-!
# Whitt jump control directly from fourth-jump moments

The paper's `(qjump)` estimate is a summable annealed fourth-jump budget.
Tonelli turns it into a summable quenched budget, and the quenched
Cauchy--Schwarz maximal-jump estimate then gives the expected-jump limit.
This module keeps that argument in that order. In particular, it does not
assume summability of the annealed expected maximal jumps, whose natural
square-root majorant need not be summable.

Integer raw horizons suffice for every positive real accelerated horizon:
the next integer dominates the realized-arrival maximum. The statement is a
process-jump input for Whitt, not a tightness, corrector-removal, bracket or
QIP theorem.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

set_option maxHeartbeats 1000000

namespace SquareIce.FullPlaneWalk.ChangingFieldWhittFourthJump

open InfiniteVolume
open InfiniteVolume.StationaryModel
open RealizedTrajectory RealizedTrajectory.Canonical
open SquareIce.FullPlaneWalk.CorrectedMaximalSquaredJump
open SquareIce.FullPlaneWalk.WhittCorrectedContinuousJump
open SquareIce.FullPlaneWalk.WhittCoordinateJump
open SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication
open SquareIce.FullPlaneWalk.ChangingFieldMaximalJump
open SquareIce.FullPlaneWalk.QuenchedChangingField

noncomputable section

/-- Realized-arrival coordinate maxima are monotone in the raw horizon. -/
private lemma continuousCoordinate_max_mono
    (u : Environment → WithLp 2 (ℝ × ℝ)) (clock : JumpClock)
    (ω : Environment) (start : Lattice) (C : ℕ → Choice) (i : Axis)
    {s t : ℝ} (hst : s ≤ t) :
    continuousMaxSquaredCoordinateJump u clock ω start C s i ≤
      continuousMaxSquaredCoordinateJump u clock ω start C t i := by
  unfold continuousMaxSquaredCoordinateJump
  norm_cast
  apply Finset.sup_le
  intro k hk
  exact Finset.le_sup
    (f := fun k => ‖planarCoordinate i (continuousCorrectedVectorJump u ω start C k)‖₊ ^ 2)
    (Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le (clock.monotone_count hst)))

/-- Normalization preserves raw-horizon monotonicity, including `a = 0`. -/
private lemma normalizedContinuousCoordinate_max_mono
    (u : Environment → WithLp 2 (ℝ × ℝ)) (ω : Environment) (start : Lattice)
    {s t a : ℝ} (hst : s ≤ t) (z : RateTwoClockSpace × (ℕ → Choice)) (i : Axis) :
    canonicalNormalizedContinuousMaxSquaredCoordinateJump u ω start s a z i ≤
      canonicalNormalizedContinuousMaxSquaredCoordinateJump u ω start t a z i := by
  unfold canonicalNormalizedContinuousMaxSquaredCoordinateJump
  exact div_le_div_of_nonneg_right
    (continuousCoordinate_max_mono u (realizedJumpClock z.1) ω start z.2 i hst) (sq_nonneg a)

/-- Before the first arrival the normalized coordinate maximum is zero. -/
private lemma normalizedContinuousCoordinate_max_of_nonpos
    (u : Environment → WithLp 2 (ℝ × ℝ)) (ω : Environment) (start : Lattice)
    {t : ℝ} (ht : t ≤ 0) (a : ℝ) (z : RateTwoClockSpace × (ℕ → Choice)) (i : Axis) :
    canonicalNormalizedContinuousMaxSquaredCoordinateJump u ω start t a z i = 0 := by
  have hcount : (realizedJumpClock z.1).count t = 0 :=
    ((realizedJumpClock z.1).count_eq_zero_iff t).2
      (lt_of_le_of_lt ht (realizedJumpClock z.1).first_pos)
  simp [canonicalNormalizedContinuousMaxSquaredCoordinateJump,
    continuousMaxSquaredCoordinateJump, hcount]

/-- **The literal `(qjump)`-to-Whitt bridge.** Summability of the annealed
normalized fourth-jump moments at every integer raw horizon gives, on one
common environment event, the expected maximal-squared-jump condition for both
actual continuous corrected coordinates at every positive real horizon.

The proof uses only the fourth-moment budget. It does not insert the stronger
and generally unavailable assumption that the annealed expected maxima (or the
square roots of the annealed fourth moments) are summable. -/
theorem ae_correctedProcessJumpCondition_of_annealed_fourthMoment_integer_horizons
    (D : StationaryModel) (U : ℕ → Environment → WithLp 2 (ℝ × ℝ)) (B : ℕ → ℝ)
    (T a : ℕ → ℝ) (hu : ∀ n, Measurable (U n)) (hB : ∀ n, 0 ≤ B n)
    (hbound : ∀ n ω, ‖U n ω‖ ≤ B n) (hT : ∀ n, 0 < T n)
    (start : Lattice)
    (hsum : ∀ q : ℕ, Summable (fun n =>
      fullPlaneAnnealedCorrectedFourthJumpMoment D (U n) start (T n * (q : ℝ)) /
        a n ^ 4)) :
    ∀ᵐ ω ∂D.π, CorrectedProcessJumpCondition U T a ω start := by
  have htransfer (q : ℕ) :=
    ae_tendsto_integral_canonicalNormalizedMaxSquaredJump_of_annealed
      D U B hu hB hbound start (fun n => T n * (q : ℝ)) a
      (fun n => mul_nonneg (hT n).le (Nat.cast_nonneg q)) (hsum q)
  filter_upwards [ae_all_iff.2 htransfer] with ω hω
  have hInt (n : ℕ) (i : Axis) (s : ℝ≥0) :
      Integrable (fun z => canonicalNormalizedContinuousMaxSquaredCoordinateJump
        (U n) ω start (T n * (s : ℝ)) (a n) z i)
        (independentQuenchedLaw ω start) := by
    exact (integrable_and_integral_canonicalNormalizedContinuousMaxSquaredCoordinateJump_le
      (hu n) ω start (T n * (s : ℝ)) (a n)
      (mul_nonneg (hT n).le s.2)
      (integrable_correctorFourthJumpEnergy_of_bounded
        (hu n) (hB n) (hbound n) ω start (T n * (s : ℝ))) i).1
  constructor
  · intro n i s _hs
    by_cases hs : 0 < s
    · exact hInt n i ⟨s, hs.le⟩
    · have hs0 : s ≤ 0 := le_of_not_gt hs
      have hraw : T n * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hT n).le hs0
      rw [show (fun z => canonicalNormalizedContinuousMaxSquaredCoordinateJump
          (U n) ω start (T n * s) (a n) z i) = (fun _ => 0) from by
        funext z
        exact normalizedContinuousCoordinate_max_of_nonpos
          (U n) ω start hraw (a n) z i]
      exact integrable_const 0
  · intro i s hs
    obtain ⟨q, hq⟩ := exists_nat_gt (s : ℝ)
    have hvec : Tendsto (fun n => ∫ z, canonicalNormalizedContinuousMaxSquaredJump
        (U n) ω start (T n * (q : ℝ)) (a n) z
        ∂independentQuenchedLaw ω start) atTop (𝓝 0) := by
      rw [show (fun n => ∫ z, canonicalNormalizedContinuousMaxSquaredJump
          (U n) ω start (T n * (q : ℝ)) (a n) z
          ∂independentQuenchedLaw ω start) = (fun n => ∫ z,
          canonicalNormalizedMaxSquaredJump (U n) ω start (T n * (q : ℝ)) (a n) z
          ∂independentQuenchedLaw ω start) from by
        funext n
        exact integral_congr_ae
          (ae_canonicalNormalizedContinuousMaxSquaredJump_eq_skeleton
            (U n) ω start (T n * (q : ℝ)) (a n))]
      exact hω q
    apply squeeze_zero (fun n => integral_nonneg fun z =>
      canonicalNormalizedContinuousMaxSquaredCoordinateJump_nonneg
        (U n) ω start (T n * (s : ℝ)) (a n) z i) (fun n => ?_) hvec
    calc
      (∫ z, canonicalNormalizedContinuousMaxSquaredCoordinateJump
          (U n) ω start (T n * (s : ℝ)) (a n) z i
          ∂independentQuenchedLaw ω start) ≤
          ∫ z, canonicalNormalizedContinuousMaxSquaredCoordinateJump
            (U n) ω start (T n * (q : ℝ)) (a n) z i
            ∂independentQuenchedLaw ω start := by
        apply integral_mono (hInt n i s) (hInt n i q)
        intro z
        apply normalizedContinuousCoordinate_max_mono
        exact mul_le_mul_of_nonneg_left hq.le (hT n).le
      _ ≤ ∫ z, canonicalNormalizedContinuousMaxSquaredJump
          (U n) ω start (T n * (q : ℝ)) (a n) z
          ∂independentQuenchedLaw ω start := by
        exact (integrable_and_integral_canonicalNormalizedContinuousMaxSquaredCoordinateJump_le
          (hu n) ω start (T n * (q : ℝ)) (a n)
          (mul_nonneg (hT n).le (Nat.cast_nonneg q))
          (integrable_correctorFourthJumpEnergy_of_bounded
            (hu n) (hB n) (hbound n) ω start (T n * (q : ℝ))) i).2

end

end SquareIce.FullPlaneWalk.ChangingFieldWhittFourthJump
