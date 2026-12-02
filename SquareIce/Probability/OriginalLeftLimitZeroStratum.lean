/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.OriginalLeftLimitReflectedPath
import SquareIce.Probability.TiledCorrectorBackwardZeroCountAssembly
import SquareIce.Analysis.O2OriginalQcurFixedInterval

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# The zero-count original left-limit stratum

On the event that the original clock has no arrival by `T`, every earlier
count also vanishes.  The literal terminal-anchored left-limit path is hence
fixed on `[0,T]`, and the original backward residual is the unfinished
initial-state drift `-t * d`.  We evaluate its full real-interval maximal
square and its restricted quenched second moment.  The zero-count mass remains
an explicit factor; no positive-count, all-time, or nonexplosive probability
statement is inferred.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.Probability.OriginalLeftLimitZeroStratum

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.PoissonRestart
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis.O2OriginalQcurFixedInterval
open SquareIce.FixedTimePoisson

/-- The terminal-anchored original left limit is constant on the whole
zero-count interval.  Both endpoints are included. -/
theorem originalBackward_zeroCount_eq_terminal {E : Type*} [TopologicalSpace E]
    [T2Space E] (c : JumpClock) (A : ℕ → E) {T : ℝ}
    (hcount : c.count T = 0) :
    Set.EqOn (originalLeftLimitReflectedPath c A T) (fun _ => A 0) (Set.Icc 0 T) := by
  intro s hs
  have hEarlier : c.count (T - s) = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact (c.monotone_count (sub_le_self T hs.1)).trans_eq hcount
  unfold originalLeftLimitReflectedPath
  exact leftLim_subordinatedPath_of_le_first c A ((c.count_eq_zero_iff _).1 hEarlier).le

/-- Terminal count zero makes every earlier original backward residual equal
to the unfinished drift at the initial state. -/
theorem qfbBackwardResidual_zeroCount_path {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0)
    (z : QuenchedSpace) (hcount : (realizedJumpClock z.1).count (T : ℝ) = 0)
    {t : ℝ≥0} (ht : t ≤ T) :
    qfbBackwardResidual U V a start (t : ℝ) z =
      -((t : ℝ) * qfbBackwardCompensator U V (jointTranslate U start a)) := by
  apply qfbBackwardResidual_count_zero U V a start z t.2
  apply Nat.eq_zero_of_le_zero
  exact ((realizedJumpClock z.1).monotone_count (by exact_mod_cast ht)).trans_eq hcount

/-- The original backward interval maximal square is exactly the square of the
terminal unfinished drift on the zero-count stratum. -/
theorem qfbOriginalBackwardResidualIntervalMaxSqENN_of_count_zero {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0)
    (z : QuenchedSpace) (hcount : (realizedJumpClock z.1).count (T : ℝ) = 0) :
    qfbOriginalBackwardResidualIntervalMaxSqENN V a start T z =
      ENNReal.ofReal (((T : ℝ) *
        qfbBackwardCompensator U V (jointTranslate U start a)) ^ 2) := by
  let d := qfbBackwardCompensator U V (jointTranslate U start a)
  have hpoint (t : ℝ≥0) (ht : t ≤ T) :
      ENNReal.ofReal ‖qfbBackwardResidual U V a start (t : ℝ) z‖ ^ 2 =
        ENNReal.ofReal (((t : ℝ) * d) ^ 2) := by
    rw [qfbBackwardResidual_zeroCount_path V a start T z hcount ht]
    rw [← ENNReal.ofReal_pow (norm_nonneg _) 2]
    simp only [norm_neg, Real.norm_eq_abs, sq_abs, d]
  unfold qfbOriginalBackwardResidualIntervalMaxSqENN
  apply le_antisymm
  · refine iSup_le fun t => iSup_le fun ht => ?_
    rw [hpoint t ht]
    apply ENNReal.ofReal_le_ofReal
    have htR : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht
    have ht0 : 0 ≤ (t : ℝ) := t.2
    have htsq : (t : ℝ) ^ 2 ≤ (T : ℝ) ^ 2 := by nlinarith
    calc
      ((t : ℝ) * d) ^ 2 = (t : ℝ) ^ 2 * d ^ 2 := by ring
      _ ≤ (T : ℝ) ^ 2 * d ^ 2 := mul_le_mul_of_nonneg_right htsq (sq_nonneg d)
      _ = ((T : ℝ) * d) ^ 2 := by ring
  · rw [← hpoint T le_rfl]
    exact le_iSup₂_of_le T le_rfl le_rfl

/-- Restricted original-Dynkin second moment on the zero-count stratum.  The
clock/choice product contributes the literal bare-clock zero-count mass. -/
theorem lintegral_qfbOriginalBackwardResidualIntervalMaxSqENN_restrict_count_zero
    {U : Rect} (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0) :
    (∫⁻ z in {z | (realizedJumpClock z.1).count (T : ℝ) = 0},
      qfbOriginalBackwardResidualIntervalMaxSqENN V a start T z
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) =
    ENNReal.ofReal (((T : ℝ) *
      qfbBackwardCompensator U V (jointTranslate U start a)) ^ 2) *
      (rateTwoGapLaw.restrict {g : RateTwoClockSpace |
        (realizedJumpClock g).count (T : ℝ) = 0}) Set.univ := by
  rw [← DeterministicTime.independentQuenchedLaw_eq_dynkin]
  let c := ENNReal.ofReal (((T : ℝ) *
    qfbBackwardCompensator U V (jointTranslate U start a)) ^ 2)
  have hA : MeasurableSet {z : QuenchedSpace |
      (realizedJumpClock z.1).count (T : ℝ) = 0} :=
    zeroAssembly_measurableSet_quenched_realizedCount_eq (T : ℝ) 0
  calc
    (∫⁻ z in {z | (realizedJumpClock z.1).count (T : ℝ) = 0},
        qfbOriginalBackwardResidualIntervalMaxSqENN V a start T z
        ∂independentQuenchedLaw a.1 start) =
      ∫⁻ _z in {z | (realizedJumpClock z.1).count (T : ℝ) = 0}, c
        ∂independentQuenchedLaw a.1 start := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hA] with z hz
      exact qfbOriginalBackwardResidualIntervalMaxSqENN_of_count_zero V a start T z hz
    _ = c * (rateTwoGapLaw.restrict {g : RateTwoClockSpace |
        (realizedJumpClock g).count (T : ℝ) = 0}) Set.univ :=
      zeroAssembly_lintegral_independentQuenchedLaw_count_const a.1 start (T : ℝ) 0 c

/-- The fixed-time mass of the actual realized zero-count event.  The proof
uses the canonical fixed-time Poisson marginal only on the AE good-clock
fibre. -/
theorem measure_rateTwo_realizedCount_zero (T : ℝ≥0) :
    rateTwoGapLaw {g : RateTwoClockSpace |
      (realizedJumpClock g).count (T : ℝ) = 0} =
      ENNReal.ofReal (Real.exp (-(2 * (T : ℝ)))) := by
  have hset : {g : RateTwoClockSpace |
      (realizedJumpClock g).count (T : ℝ) = 0} =ᵐ[rateTwoGapLaw]
      {g | count canonicalGap T g = 0} := by
    filter_upwards [ClockBridge.ae_canonicalCount_eq_realizedCount] with g hg
    apply propext
    change (realizedJumpClock g).count (T : ℝ) = 0 ↔ count canonicalGap T g = 0
    rw [hg T]
    rfl
  calc
    _ = canonicalGapMeasure {g | count canonicalGap T g = 0} := measure_congr hset
    _ = _ := by
      rw [canonicalCount_singleton]
      simp [SquareIce.rateTwoPoissonWeight]

/-- Evaluated form of the restricted original backward interval moment, with
its exact zero-count exponential mass. -/
theorem lintegral_qfbOriginalBackwardResidualIntervalMaxSqENN_restrict_count_zero_exp
    {U : Rect} (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0) :
    (∫⁻ z in {z | (realizedJumpClock z.1).count (T : ℝ) = 0},
      qfbOriginalBackwardResidualIntervalMaxSqENN V a start T z
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) =
    ENNReal.ofReal (((T : ℝ) *
      qfbBackwardCompensator U V (jointTranslate U start a)) ^ 2) *
      ENNReal.ofReal (Real.exp (-(2 * (T : ℝ)))) := by
  rw [lintegral_qfbOriginalBackwardResidualIntervalMaxSqENN_restrict_count_zero]
  rw [Measure.restrict_apply_univ, measure_rateTwo_realizedCount_zero]

end

end SquareIce.Probability.OriginalLeftLimitZeroStratum
