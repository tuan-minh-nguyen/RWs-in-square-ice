/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.OriginalBackwardPositiveCountMoment

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-!
# Literal reversed-cell control on positive-count original horizons

On a horizon with `k + 1` completed jumps, the terminal-anchored reversed-cell
residual is controlled pathwise by the original backward residual at the
running time and at the horizon. This uses only the proved terminal-minus-
prefix identity: it does not reverse the process law or assert a martingale.
The resulting running-supremum estimate is integrated on the unchanged
quenched clock/skeleton law and summed over all positive Poisson horizons.
It is deliberately a crude finite budget, not the sharp `8I+(2-exp(-2T))D`
input and not an adjoint-law substitution.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.Probability.OriginalBackwardPositiveCountReversedCell

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ClockBridge
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.FullPlaneWalk.RawFiniteExitProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.PoissonRestart
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.Analysis.O2OriginalQcurFixedInterval
open SquareIce.Probability.OriginalBackwardPositiveCountMoment

/-- A deterministic squared running-maximum majorant on the successor-count
horizon. It retains both the original jump count and unfinished drift. -/
def qfbOriginalBackwardReversedCellCountMajorant (B : ℝ) (T : ℝ≥0) (k : ℕ) : ℝ :=
  (2 * ((k + 1 : ℝ) * B + 4 * B * (T : ℝ))) ^ 2

/-- Bounded-current control of the original backward residual, with its exact
realized count and horizon retained. -/
theorem norm_qfbBackwardResidual_le_count_add_drift {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (a : Environment × GridOffset U)
    (start : Lattice) {T : ℝ} (hT : 0 ≤ T) (z : QuenchedSpace) :
    ‖qfbBackwardResidual U V a start T z‖ ≤
      ((realizedJumpClock z.1).count T : ℝ) * B + 4 * B * T := by
  have hsum := norm_qfbSignedJumpSum_le V hB a start
    ((realizedJumpClock z.1).count T) z.2
  have hocc := norm_qfbCurrentOccupation_le (qfbBackwardCompensator U V)
    a start T z (residualIntegrability_norm_backwardCompensator_le V hB)
  rw [max_eq_left hT] at hocc
  unfold qfbBackwardResidual
  calc
    _ ≤ ‖-qfbSignedJumpSum U V a start ((realizedJumpClock z.1).count T) z.2‖ +
        ‖qfbCurrentOccupation U (qfbBackwardCompensator U V) a start T z‖ :=
      norm_sub_le _ _
    _ = ‖qfbSignedJumpSum U V a start ((realizedJumpClock z.1).count T) z.2‖ +
        ‖qfbCurrentOccupation U (qfbBackwardCompensator U V) a start T z‖ := by
      rw [norm_neg]
    _ ≤ _ := add_le_add hsum hocc

/-- On a good positive-count path, every reversed-cell residual is bounded by
the two original backward endpoint amplitudes. No time reversal of the law is
used. -/
theorem norm_qfbOriginalAdjointClockCellResidual_le {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (a : Environment × GridOffset U)
    (start : Lattice) (T : ℝ≥0) (k : ℕ) (t : ℝ≥0) (ht : t ≤ T)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1)
    (hcountT : (realizedJumpClock z.1).count (T : ℝ) = k + 1) :
    ‖qfbOriginalAdjointClockCellResidual V a start T k t z‖ ≤
      2 * ((k + 1 : ℝ) * B + 4 * B * (T : ℝ)) := by
  have hB0 : 0 ≤ B := (norm_nonneg (V 0 a)).trans (hB 0 a)
  have hid := qfbBackwardResidual_eq_terminal_sub_adjointCell_of_counts
    V a start z hg T.2 t.2 (by exact_mod_cast ht) hcountT
    (n := (realizedJumpClock z.1).count (t : ℝ)) rfl
  have hid' : qfbBackwardResidual U V a start (t : ℝ) z =
      qfbBackwardResidual U V a start (T : ℝ) z -
        qfbOriginalAdjointClockCellResidual V a start T k t z := hid
  have hA : qfbOriginalAdjointClockCellResidual V a start T k t z =
      qfbBackwardResidual U V a start (T : ℝ) z -
        qfbBackwardResidual U V a start (t : ℝ) z := by
    linarith
  have hterminal : ‖qfbBackwardResidual U V a start (T : ℝ) z‖ ≤
      (k + 1 : ℝ) * B + 4 * B * (T : ℝ) := by
    have hraw := norm_qfbBackwardResidual_le_count_add_drift V hB a start T.2 z
    change ‖qfbBackwardResidual U V a start (T : ℝ) z‖ ≤
      (((realizedJumpClock z.1).count (T : ℝ) : ℕ) : ℝ) * B +
        4 * B * (T : ℝ) at hraw
    have hcast : (((realizedJumpClock z.1).count (T : ℝ) : ℕ) : ℝ) =
        (k + 1 : ℝ) := by exact_mod_cast hcountT
    rw [hcast] at hraw
    exact hraw
  have hcount : ((realizedJumpClock z.1).count (t : ℝ) : ℝ) ≤ (k + 1 : ℝ) := by
    have hc : (realizedJumpClock z.1).count (t : ℝ) ≤ k + 1 := by
      rw [← hcountT]
      exact (realizedJumpClock z.1).monotone_count (by exact_mod_cast ht)
    exact_mod_cast hc
  have hrunning : ‖qfbBackwardResidual U V a start (t : ℝ) z‖ ≤
      (k + 1 : ℝ) * B + 4 * B * (T : ℝ) := by
    refine (norm_qfbBackwardResidual_le_count_add_drift V hB a start t.2 z).trans ?_
    have htreal : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht
    exact add_le_add (mul_le_mul_of_nonneg_right hcount hB0)
      (mul_le_mul_of_nonneg_left htreal (mul_nonneg (by norm_num) hB0))
  rw [hA]
  calc
    _ ≤ ‖qfbBackwardResidual U V a start (T : ℝ) z‖ +
        ‖qfbBackwardResidual U V a start (t : ℝ) z‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

/-- Pathwise squared-supremum control of the literal terminal-anchored
reversed-cell process on one successor-count horizon. -/
theorem qfbOriginalAdjointClockCellIntervalMaxSqENN_le_of_count_succ {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (a : Environment × GridOffset U)
    (start : Lattice) (T : ℝ≥0) (k : ℕ) (z : QuenchedSpace)
    (hg : GoodRateTwoGaps z.1)
    (hcountT : (realizedJumpClock z.1).count (T : ℝ) = k + 1) :
    qfbOriginalAdjointClockCellIntervalMaxSqENN V a start T k z ≤
      ENNReal.ofReal (qfbOriginalBackwardReversedCellCountMajorant B T k) := by
  unfold qfbOriginalAdjointClockCellIntervalMaxSqENN
  refine iSup_le fun t => iSup_le fun ht => ?_
  have hnorm := norm_qfbOriginalAdjointClockCellResidual_le
    V hB a start T k t ht z hg hcountT
  have hright : 0 ≤ 2 * ((k + 1 : ℝ) * B + 4 * B * (T : ℝ)) := by
    have hB0 : 0 ≤ B := (norm_nonneg (V 0 a)).trans (hB 0 a)
    positivity
  have hsq : ‖qfbOriginalAdjointClockCellResidual V a start T k t z‖ ^ 2 ≤
      qfbOriginalBackwardReversedCellCountMajorant B T k := by
    exact (sq_le_sq₀ (norm_nonneg _) hright).2 hnorm
  change ENNReal.ofReal ‖qfbOriginalAdjointClockCellResidual V a start T k t z‖ ^ 2 ≤ _
  rw [← ENNReal.ofReal_pow (norm_nonneg _) 2]
  exact ENNReal.ofReal_le_ofReal hsq

/-- Exact `ENNReal` mass of a successor-count horizon on the original
quenched product law. -/
theorem measure_quenched_realizedCount_eq_succ
    (ω : Environment) (start : Lattice) (T : ℝ≥0) (k : ℕ) :
    independentQuenchedLaw ω start
      {z : QuenchedSpace | (realizedJumpClock z.1).count (T : ℝ) = k + 1} =
      ENNReal.ofReal (rateTwoPoissonWeight (T : ℝ) (k + 1)) := by
  have hm : MeasurableSet {x : ℕ | x = k + 1} := by
    simpa only [ofPred_eq_eq_singleton] using (measurableSet_singleton (k + 1))
  calc
    _ = poissonMeasure ((2 : ℝ≥0) * T) {x : ℕ | x = k + 1} :=
      (hasLaw_quenchedRealizedCount ω start T).measure_eq hm
    _ = _ := by
      rw [ofPred_eq_eq_singleton, poissonMeasure_singleton]
      congr 1

/-- Count-local integrated running-maximum estimate on the unchanged original
law, with the exact Poisson mass retained. -/
theorem lintegral_qfbOriginalAdjointClockCellIntervalMaxSqENN_count_succ_le
    {U : Rect} (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (a : Environment × GridOffset U)
    (start : Lattice) (T : ℝ≥0) (k : ℕ) :
    (∫⁻ z in {z : QuenchedSpace | (realizedJumpClock z.1).count (T : ℝ) = k + 1},
      qfbOriginalAdjointClockCellIntervalMaxSqENN V a start T k z
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) ≤
    ENNReal.ofReal (qfbOriginalBackwardReversedCellCountMajorant B T k *
      rateTwoPoissonWeight (T : ℝ) (k + 1)) := by
  rw [← independentQuenchedLaw_eq_dynkin a.1 start]
  let P := independentQuenchedLaw a.1 start
  let S : Set QuenchedSpace :=
    {z | (realizedJumpClock z.1).count (T : ℝ) = k + 1}
  let C := qfbOriginalBackwardReversedCellCountMajorant B T k
  have hS : MeasurableSet S :=
    zeroAssembly_measurableSet_quenched_realizedCount_eq (T : ℝ) (k + 1)
  calc
    (∫⁻ z in S, qfbOriginalAdjointClockCellIntervalMaxSqENN V a start T k z ∂P) ≤
        ∫⁻ _z in S, ENNReal.ofReal C ∂P := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae (ae_goodRateTwoGaps_quenched a.1 start),
        ae_restrict_mem hS] with z hg hz
      exact qfbOriginalAdjointClockCellIntervalMaxSqENN_le_of_count_succ
        V hB a start T k z hg hz
    _ = ENNReal.ofReal C * P S := setLIntegral_const S (ENNReal.ofReal C)
    _ = ENNReal.ofReal (C * rateTwoPoissonWeight (T : ℝ) (k + 1)) := by
      rw [show P S = ENNReal.ofReal (rateTwoPoissonWeight (T : ℝ) (k + 1)) from
        measure_quenched_realizedCount_eq_succ a.1 start T k]
      have hC0 : 0 ≤ C := by
        dsimp only [C, qfbOriginalBackwardReversedCellCountMajorant]
        positivity
      exact (ENNReal.ofReal_mul hC0).symm

/-- The finite constant obtained by summing all reversed-cell majorants over
positive horizons.  The first and second Poisson moments are exact; only the
zero-horizon mass is removed from the time-independent term. -/
def qfbOriginalBackwardReversedCellPositiveMajorant (B : ℝ) (T : ℝ≥0) : ℝ :=
  4 * B ^ 2 * ((2 * (T : ℝ)) ^ 2 + 2 * (T : ℝ)) +
    32 * B ^ 2 * (T : ℝ) * (2 * (T : ℝ)) +
    64 * B ^ 2 * (T : ℝ) ^ 2 *
      (1 - rateTwoPoissonWeight (T : ℝ) 0)

/-- Exact summation of the pathwise reversed-cell majorants over all positive
Poisson horizons. -/
theorem tsum_qfbOriginalBackwardReversedCellCountMajorant_mul_weight
    (B : ℝ) (T : ℝ≥0) :
    (∑' k : ℕ, qfbOriginalBackwardReversedCellCountMajorant B T k *
      rateTwoPoissonWeight (T : ℝ) (k + 1)) =
      qfbOriginalBackwardReversedCellPositiveMajorant B T := by
  let w : ℕ → ℝ := rateTwoPoissonWeight (T : ℝ)
  let q₂ : ℕ → ℝ := fun n => (n : ℝ) ^ 2 * w n
  let q₁ : ℕ → ℝ := fun n => (n : ℝ) * w n
  have hq₂ : Summable q₂ := summable_nat_sq_mul_rateTwoPoissonWeight (T : ℝ)
  have hq₁ : Summable q₁ := summable_nat_mul_rateTwoPoissonWeight (T : ℝ)
  have hw : Summable w := summable_rateTwoPoissonWeight (T : ℝ)
  have hq₂shift : Summable (fun k => q₂ (k + 1)) := (summable_nat_add_iff 1).2 hq₂
  have hq₁shift : Summable (fun k => q₁ (k + 1)) := (summable_nat_add_iff 1).2 hq₁
  have hwshift : Summable (fun k => w (k + 1)) := (summable_nat_add_iff 1).2 hw
  have hdef (k : ℕ) :
      4 * B ^ 2 * q₂ (k + 1) + 32 * B ^ 2 * (T : ℝ) * q₁ (k + 1) +
          64 * B ^ 2 * (T : ℝ) ^ 2 * w (k + 1) =
        qfbOriginalBackwardReversedCellCountMajorant B T k * w (k + 1) := by
    dsimp only [q₂, q₁, w, qfbOriginalBackwardReversedCellCountMajorant]
    push_cast
    ring
  have hsum : Summable (fun k =>
      4 * B ^ 2 * q₂ (k + 1) + 32 * B ^ 2 * (T : ℝ) * q₁ (k + 1) +
        64 * B ^ 2 * (T : ℝ) ^ 2 * w (k + 1)) :=
    ((hq₂shift.mul_left _).add (hq₁shift.mul_left _)).add (hwshift.mul_left _)
  have hsumw : (∑' k : ℕ, w (k + 1)) = 1 - w 0 := by
    rw [← tsum_rateTwoPoissonWeight (T : ℝ), hw.tsum_eq_zero_add]
    ring
  have hsumq₁ : (∑' k : ℕ, q₁ (k + 1)) = 2 * (T : ℝ) := by
    calc
      _ = ∑' n : ℕ, q₁ n := by
        have h := hq₁shift.sum_add_tsum_nat_add' (k := 1)
        simpa [q₁] using h
      _ = _ := by
        simpa only [q₁, w] using tsum_nat_mul_rateTwoPoissonWeight (T : ℝ)
  have hsumq₂ : (∑' k : ℕ, q₂ (k + 1)) =
      (2 * (T : ℝ)) ^ 2 + 2 * (T : ℝ) := by
    calc
      _ = ∑' n : ℕ, q₂ n := by
        have h := hq₂shift.sum_add_tsum_nat_add' (k := 1)
        simpa [q₂] using h
      _ = _ := by
        simpa only [q₂, w] using tsum_nat_sq_mul_rateTwoPoissonWeight (T : ℝ)
  change (∑' k : ℕ, qfbOriginalBackwardReversedCellCountMajorant B T k * w (k + 1)) = _
  calc
    _ = ∑' k : ℕ, (4 * B ^ 2 * q₂ (k + 1) +
        32 * B ^ 2 * (T : ℝ) * q₁ (k + 1) +
        64 * B ^ 2 * (T : ℝ) ^ 2 * w (k + 1)) :=
      tsum_congr fun k => (hdef k).symm
    _ = (∑' k : ℕ, 4 * B ^ 2 * q₂ (k + 1)) +
        (∑' k : ℕ, 32 * B ^ 2 * (T : ℝ) * q₁ (k + 1)) +
        ∑' k : ℕ, 64 * B ^ 2 * (T : ℝ) ^ 2 * w (k + 1) := by
      rw [Summable.tsum_add ((hq₂shift.mul_left _).add (hq₁shift.mul_left _))
        (hwshift.mul_left _), Summable.tsum_add (hq₂shift.mul_left _)
        (hq₁shift.mul_left _)]
    _ = 4 * B ^ 2 * (∑' k : ℕ, q₂ (k + 1)) +
        32 * B ^ 2 * (T : ℝ) * (∑' k : ℕ, q₁ (k + 1)) +
        64 * B ^ 2 * (T : ℝ) ^ 2 * (∑' k : ℕ, w (k + 1)) := by
      rw [tsum_mul_left, tsum_mul_left, tsum_mul_left]
    _ = _ := by rw [hsumq₂, hsumq₁, hsumw]; rfl

/-- `ENNReal` form of the exact finite reversed-cell-majorant sum. -/
theorem tsum_ofReal_qfbOriginalBackwardReversedCellCountMajorant_mul_weight
    (B : ℝ) (T : ℝ≥0) :
    (∑' k : ℕ, ENNReal.ofReal
      (qfbOriginalBackwardReversedCellCountMajorant B T k *
        rateTwoPoissonWeight (T : ℝ) (k + 1))) =
      ENNReal.ofReal (qfbOriginalBackwardReversedCellPositiveMajorant B T) := by
  let w : ℕ → ℝ := rateTwoPoissonWeight (T : ℝ)
  let q₂ : ℕ → ℝ := fun n => (n : ℝ) ^ 2 * w n
  let q₁ : ℕ → ℝ := fun n => (n : ℝ) * w n
  have hq₂ : Summable q₂ := summable_nat_sq_mul_rateTwoPoissonWeight (T : ℝ)
  have hq₁ : Summable q₁ := summable_nat_mul_rateTwoPoissonWeight (T : ℝ)
  have hw : Summable w := summable_rateTwoPoissonWeight (T : ℝ)
  have hq₂shift : Summable (fun k => q₂ (k + 1)) := (summable_nat_add_iff 1).2 hq₂
  have hq₁shift : Summable (fun k => q₁ (k + 1)) := (summable_nat_add_iff 1).2 hq₁
  have hwshift : Summable (fun k => w (k + 1)) := (summable_nat_add_iff 1).2 hw
  have hdef (k : ℕ) :
      4 * B ^ 2 * q₂ (k + 1) + 32 * B ^ 2 * (T : ℝ) * q₁ (k + 1) +
          64 * B ^ 2 * (T : ℝ) ^ 2 * w (k + 1) =
        qfbOriginalBackwardReversedCellCountMajorant B T k * w (k + 1) := by
    dsimp only [q₂, q₁, w, qfbOriginalBackwardReversedCellCountMajorant]
    push_cast
    ring
  have hs : Summable (fun k => qfbOriginalBackwardReversedCellCountMajorant B T k *
      w (k + 1)) := by
    apply (((hq₂shift.mul_left _).add (hq₁shift.mul_left _)).add
      (hwshift.mul_left _)).congr
    exact fun k => hdef k
  have hnonneg (k : ℕ) : 0 ≤ qfbOriginalBackwardReversedCellCountMajorant B T k *
      w (k + 1) := by
    apply mul_nonneg (sq_nonneg _)
    exact rateTwoPoissonWeight_nonneg T.2 (k + 1)
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hs,
    tsum_qfbOriginalBackwardReversedCellCountMajorant_mul_weight]

/-- The full positive-stratum original backward maximum now has an explicit
finite crude budget.  Both its terminal and literal reversed-cell contributions
are included on the unchanged original quenched law. -/
theorem lintegral_qfbOriginalBackwardResidualIntervalMaxSqENN_positiveCount_le_crude
    {U : Rect} (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (a : Environment × GridOffset U)
    (start : Lattice) (T : ℝ≥0) :
    (∫⁻ z in {z : QuenchedSpace | (realizedJumpClock z.1).count (T : ℝ) = 0}ᶜ,
      qfbOriginalBackwardResidualIntervalMaxSqENN V a start T z
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) ≤
    2 * ENNReal.ofReal (qfbOriginalBackwardTerminalPositiveMajorant B T) +
    2 * ENNReal.ofReal (qfbOriginalBackwardReversedCellPositiveMajorant B T) := by
  have h := lintegral_qfbOriginalBackwardResidualIntervalMaxSqENN_positiveCount_le_explicit_terminal
    V hV hB a start T
  have hrev : (∑' k : ℕ, ∫⁻ z in {z : QuenchedSpace |
      (realizedJumpClock z.1).count (T : ℝ) = k + 1},
      qfbOriginalAdjointClockCellIntervalMaxSqENN V a start T k z
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) ≤
      ∑' k : ℕ, ENNReal.ofReal (qfbOriginalBackwardReversedCellCountMajorant B T k *
        rateTwoPoissonWeight (T : ℝ) (k + 1)) := by
    apply ENNReal.tsum_le_tsum
    intro k
    exact lintegral_qfbOriginalAdjointClockCellIntervalMaxSqENN_count_succ_le
      V hB a start T k
  rw [tsum_ofReal_qfbOriginalBackwardReversedCellCountMajorant_mul_weight] at hrev
  exact h.trans (add_le_add le_rfl (mul_le_mul_right hrev 2))

/-- A complete crude original-law interval estimate, obtained by adding the
exact zero-count drift stratum to the explicit positive-count budget.  This is
not the sharp completed-bracket `hback` theorem. -/
theorem lintegral_qfbOriginalBackwardResidualIntervalMaxSqENN_le_crude
    {U : Rect} (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (a : Environment × GridOffset U)
    (start : Lattice) (T : ℝ≥0) :
    (∫⁻ z, qfbOriginalBackwardResidualIntervalMaxSqENN V a start T z
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) ≤
    ENNReal.ofReal (((4 * B * (T : ℝ)) ^ 2) * Real.exp (-(2 * (T : ℝ)))) +
    2 * ENNReal.ofReal (qfbOriginalBackwardTerminalPositiveMajorant B T) +
    2 * ENNReal.ofReal (qfbOriginalBackwardReversedCellPositiveMajorant B T) := by
  have hzero := OriginalBackwardStrataBudget.lintegral_qfbOriginalBackwardResidualIntervalMaxSqENN_zeroCount_le_exp
    V hB a start T
  have hpos := lintegral_qfbOriginalBackwardResidualIntervalMaxSqENN_positiveCount_le_crude
    V hV hB a start T
  calc
    _ = (∫⁻ z in {z : QuenchedSpace | (realizedJumpClock z.1).count (T : ℝ) = 0},
        qfbOriginalBackwardResidualIntervalMaxSqENN V a start T z
        ∂dynkinQuenchedClockSkeletonLaw a.1 start) +
      (∫⁻ z in {z : QuenchedSpace | (realizedJumpClock z.1).count (T : ℝ) = 0}ᶜ,
        qfbOriginalBackwardResidualIntervalMaxSqENN V a start T z
        ∂dynkinQuenchedClockSkeletonLaw a.1 start) := by
      rw [OriginalBackwardStrataBudget.lintegral_qfbOriginalBackwardResidualIntervalMaxSqENN_eq_zeroCount_add_positive,
        OriginalLeftLimitZeroStratum.lintegral_qfbOriginalBackwardResidualIntervalMaxSqENN_restrict_count_zero_exp]
    _ ≤ ENNReal.ofReal (((4 * B * (T : ℝ)) ^ 2) * Real.exp (-(2 * (T : ℝ)))) +
        (2 * ENNReal.ofReal (qfbOriginalBackwardTerminalPositiveMajorant B T) +
        2 * ENNReal.ofReal (qfbOriginalBackwardReversedCellPositiveMajorant B T)) :=
      add_le_add hzero hpos
    _ = _ := by ac_rfl

end

end SquareIce.Probability.OriginalBackwardPositiveCountReversedCell
