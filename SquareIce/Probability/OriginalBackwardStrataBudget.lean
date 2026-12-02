/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.OriginalBackwardTerminalIncrement
import SquareIce.Probability.OriginalLeftLimitZeroStratum

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# Original backward interval maximum: exact zero/positive strata

The zero-count interval maximal second moment, already identified on the
literal original Dynkin law, is inserted into the exact unfinished-drift
budget. The exponential zero-count mass is retained. We also separate the
full interval maximal lintegral into its zero-count and positive-count parts.
No adjoint-law substitution, positive-count maximal estimate, or discharge of
the original `hback` premise is asserted.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.Probability.OriginalBackwardStrataBudget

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
open SquareIce.PoissonRestart
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis.O2OriginalQcurFixedInterval
open SquareIce.Analysis.O2BackwardAdjointRealIntervalMaximal
open SquareIce.Probability.OriginalLeftLimitZeroStratum

/-- The exact zero-count interval maximal second moment is bounded by the
square drift amplitude, weighted by the exact exponential probability of the
zero-count stratum. -/
theorem lintegral_qfbOriginalBackwardResidualIntervalMaxSqENN_zeroCount_le_exp
    {U : Rect} (V : Axis → (Environment × GridOffset U) → ℝ)
    {B : ℝ} (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0) :
    (∫⁻ z in {z | (realizedJumpClock z.1).count (T : ℝ) = 0},
      qfbOriginalBackwardResidualIntervalMaxSqENN V a start T z
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) ≤
    ENNReal.ofReal (((4 * B * (T : ℝ)) ^ 2) *
      Real.exp (-(2 * (T : ℝ)))) := by
  have hBabs : ∀ i b, |V i b| ≤ B := by
    intro i b
    simpa only [Real.norm_eq_abs] using hB i b
  let d := qfbBackwardCompensator U V (jointTranslate U start a)
  have hd : ‖d‖ ≤ 4 * B :=
    norm_qfbBackwardCompensator_le U V hBabs (jointTranslate U start a)
  have h4B : 0 ≤ 4 * B := (norm_nonneg d).trans hd
  have hdsq : d ^ 2 ≤ (4 * B) ^ 2 := by
    have h := (sq_le_sq₀ (norm_nonneg d) h4B).2 hd
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have hexp : 0 ≤ Real.exp (-(2 * (T : ℝ))) := (Real.exp_pos _).le
  have hreal :
      (((T : ℝ) * d) ^ 2) * Real.exp (-(2 * (T : ℝ))) ≤
        ((4 * B * (T : ℝ)) ^ 2) * Real.exp (-(2 * (T : ℝ))) := by
    calc
      (((T : ℝ) * d) ^ 2) * Real.exp (-(2 * (T : ℝ))) =
          ((T : ℝ) ^ 2 * d ^ 2) * Real.exp (-(2 * (T : ℝ))) := by ring
      _ ≤ ((T : ℝ) ^ 2 * (4 * B) ^ 2) * Real.exp (-(2 * (T : ℝ))) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdsq (sq_nonneg (T : ℝ))) hexp
      _ = ((4 * B * (T : ℝ)) ^ 2) * Real.exp (-(2 * (T : ℝ))) := by ring
  rw [lintegral_qfbOriginalBackwardResidualIntervalMaxSqENN_restrict_count_zero_exp]
  change ENNReal.ofReal (((T : ℝ) * d) ^ 2) *
      ENNReal.ofReal (Real.exp (-(2 * (T : ℝ)))) ≤ _
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- A coarser form convenient for the drift part of `hback`: the whole
zero-count contribution costs at most `(4*B*T)^2`, before the factor two in
the target's completed-bracket-plus-unfinished-drift budget. -/
theorem lintegral_qfbOriginalBackwardResidualIntervalMaxSqENN_zeroCount_le_drift
    {U : Rect} (V : Axis → (Environment × GridOffset U) → ℝ)
    {B : ℝ} (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0) :
    (∫⁻ z in {z | (realizedJumpClock z.1).count (T : ℝ) = 0},
      qfbOriginalBackwardResidualIntervalMaxSqENN V a start T z
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) ≤
    ENNReal.ofReal ((4 * B * (T : ℝ)) ^ 2) := by
  refine (lintegral_qfbOriginalBackwardResidualIntervalMaxSqENN_zeroCount_le_exp
    V hB a start T).trans (ENNReal.ofReal_le_ofReal ?_)
  have hexp : Real.exp (-(2 * (T : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by norm_num) T.2))
  exact mul_le_of_le_one_right (sq_nonneg _) hexp

/-- Exact decomposition of the original real-interval maximal lintegral into
its zero-count and positive-count contributions. The first summand is fully
evaluated, including the original initial-state unfinished drift and the
exponential zero-count mass; the second remains on the literal original law. -/
theorem lintegral_qfbOriginalBackwardResidualIntervalMaxSqENN_eq_zeroCount_add_positive
    {U : Rect} (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0) :
    (∫⁻ z, qfbOriginalBackwardResidualIntervalMaxSqENN V a start T z
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) =
    ENNReal.ofReal (((T : ℝ) *
      qfbBackwardCompensator U V (jointTranslate U start a)) ^ 2) *
      ENNReal.ofReal (Real.exp (-(2 * (T : ℝ)))) +
    (∫⁻ z in {z | (realizedJumpClock z.1).count (T : ℝ) = 0}ᶜ,
      qfbOriginalBackwardResidualIntervalMaxSqENN V a start T z
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) := by
  have hA : MeasurableSet {z : QuenchedSpace |
      (realizedJumpClock z.1).count (T : ℝ) = 0} :=
    zeroAssembly_measurableSet_quenched_realizedCount_eq (T : ℝ) 0
  have hdecomp := lintegral_add_compl
    (μ := dynkinQuenchedClockSkeletonLaw a.1 start)
    (qfbOriginalBackwardResidualIntervalMaxSqENN V a start T) hA
  rw [lintegral_qfbOriginalBackwardResidualIntervalMaxSqENN_restrict_count_zero_exp]
    at hdecomp
  exact hdecomp.symm

/-- Conditional positive/zero assembly with the exact `hback` constants.
The zero stratum consumes the budget `(4BT)^2 exp(-2T)`, leaving
`(2-exp(-2T))*(4BT)^2` for the positive stratum.  Thus the two unfinished
drift contributions sum to the original `2*(4BT)^2`, while the sharp bracket
coefficient remains eight.  The displayed positive-count estimate is an
explicit remaining statistical input, not a theorem proved here and not the
full original backward premise under another name. -/
theorem lintegral_qfbOriginalBackwardResidualIntervalMaxSqENN_le_of_positiveCount
    {U : Rect} (V : Axis → (Environment × GridOffset U) → ℝ)
    {B : ℝ} (hB : ∀ i b, ‖V i b‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ≥0)
    (hpositive :
      (∫⁻ z in {z | (realizedJumpClock z.1).count (T : ℝ) = 0}ᶜ,
        qfbOriginalBackwardResidualIntervalMaxSqENN V a start T z
        ∂dynkinQuenchedClockSkeletonLaw a.1 start) ≤
      ENNReal.ofReal (8 * (∫ z, qfbBackwardTerminalBracket U V a start
        (firstArrivalAfter (T : ℝ)) z ∂dynkinQuenchedClockSkeletonLaw a.1 start)) +
      ENNReal.ofReal ((2 - Real.exp (-(2 * (T : ℝ)))) *
        (4 * B * (T : ℝ)) ^ 2)) :
    (∫⁻ z, qfbOriginalBackwardResidualIntervalMaxSqENN V a start T z
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) ≤
    ENNReal.ofReal (
      8 * (∫ z, qfbBackwardTerminalBracket U V a start
        (firstArrivalAfter (T : ℝ)) z ∂dynkinQuenchedClockSkeletonLaw a.1 start) +
      2 * (4 * B * (T : ℝ)) ^ 2) := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  let I := ∫ z, qfbBackwardTerminalBracket U V a start
    (firstArrivalAfter (T : ℝ)) z ∂P
  let D := (4 * B * (T : ℝ)) ^ 2
  let e := Real.exp (-(2 * (T : ℝ)))
  have hI : 0 ≤ I := by
    apply integral_nonneg
    intro z
    rw [qfbBackwardTerminalBracket_eq_reverse]
    exact qfbTerminalBracket_nonneg _ _ _ _ _
  have hD : 0 ≤ D := sq_nonneg _
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have he1 : e ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by norm_num) T.2))
  have hzero :
      (∫⁻ z in {z | (realizedJumpClock z.1).count (T : ℝ) = 0},
        qfbOriginalBackwardResidualIntervalMaxSqENN V a start T z ∂P) ≤
      ENNReal.ofReal (D * e) := by
    simpa only [P, D, e, mul_comm] using
      (lintegral_qfbOriginalBackwardResidualIntervalMaxSqENN_zeroCount_le_exp
        V hB a start T)
  change (∫⁻ z in {z | (realizedJumpClock z.1).count (T : ℝ) = 0}ᶜ,
      qfbOriginalBackwardResidualIntervalMaxSqENN V a start T z ∂P) ≤
    ENNReal.ofReal (8 * I) + ENNReal.ofReal ((2 - e) * D) at hpositive
  change (∫⁻ z, qfbOriginalBackwardResidualIntervalMaxSqENN V a start T z ∂P) ≤
    ENNReal.ofReal (8 * I + 2 * D)
  have hdrift : ENNReal.ofReal (D * e) + ENNReal.ofReal ((2 - e) * D) =
      ENNReal.ofReal (2 * D) := by
    have he2 : e ≤ 2 := he1.trans (by norm_num)
    rw [← ENNReal.ofReal_add (mul_nonneg hD he0)
      (mul_nonneg (sub_nonneg.mpr he2) hD)]
    congr 1
    ring
  calc
    (∫⁻ z, qfbOriginalBackwardResidualIntervalMaxSqENN V a start T z ∂P) =
        ENNReal.ofReal (((T : ℝ) *
          qfbBackwardCompensator U V (jointTranslate U start a)) ^ 2) *
          ENNReal.ofReal e +
        (∫⁻ z in {z | (realizedJumpClock z.1).count (T : ℝ) = 0}ᶜ,
          qfbOriginalBackwardResidualIntervalMaxSqENN V a start T z ∂P) := by
      simpa only [P, e] using
        (lintegral_qfbOriginalBackwardResidualIntervalMaxSqENN_eq_zeroCount_add_positive
          V a start T)
    _ = (∫⁻ z in {z | (realizedJumpClock z.1).count (T : ℝ) = 0},
          qfbOriginalBackwardResidualIntervalMaxSqENN V a start T z ∂P) +
        (∫⁻ z in {z | (realizedJumpClock z.1).count (T : ℝ) = 0}ᶜ,
          qfbOriginalBackwardResidualIntervalMaxSqENN V a start T z ∂P) := by
      rw [lintegral_qfbOriginalBackwardResidualIntervalMaxSqENN_restrict_count_zero_exp]
    _ ≤ ENNReal.ofReal (D * e) +
        (ENNReal.ofReal (8 * I) + ENNReal.ofReal ((2 - e) * D)) :=
      add_le_add hzero hpositive
    _ = ENNReal.ofReal (8 * I) +
        (ENNReal.ofReal (D * e) + ENNReal.ofReal ((2 - e) * D)) := by ac_rfl
    _ = ENNReal.ofReal (8 * I) + ENNReal.ofReal (2 * D) := by rw [hdrift]
    _ = ENNReal.ofReal (8 * I + 2 * D) := by
      rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) hI)
        (mul_nonneg (by norm_num) hD)]

end

end SquareIce.Probability.OriginalBackwardStrataBudget
