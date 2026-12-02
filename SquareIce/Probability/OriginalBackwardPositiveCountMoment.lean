/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.OriginalBackwardStrataBudget
import SquareIce.Probability.RawFiniteExitProbability

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-!
# Count-local terminal control for the original backward maximum

On each positive-count horizon `count T = k + 1`, the original backward
terminal-minus-reversed-cell estimate is integrated on the unchanged quenched
clock/skeleton law.  The terminal square is bounded by an explicit constant
times the exact rate-two Poisson mass of that horizon.  The running maximum of
the terminal-anchored reversed-cell residual is retained as an integrand on
the same stratum.  No adjoint-law substitution, all-time reversal, or sharp
positive-count `hback` estimate is asserted.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.Probability.OriginalBackwardPositiveCountMoment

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

/-- The deterministic majorant of the original terminal residual on the
horizon with `k+1` completed jumps. -/
def qfbOriginalBackwardTerminalCountMajorant (B : ℝ) (T : ℝ≥0) (k : ℕ) : ℝ :=
  2 * B ^ 2 + 32 * B ^ 2 * (T : ℝ) ^ 2 +
    2 * B ^ 2 * (k + 1 : ℝ) ^ 4

/-- The exact real mass of a positive-count horizon on the original
quenched product law. -/
theorem measureReal_quenched_realizedCount_eq_succ
    (ω : Environment) (start : Lattice) (T : ℝ≥0) (k : ℕ) :
    (independentQuenchedLaw ω start).real
      {z : QuenchedSpace | (realizedJumpClock z.1).count (T : ℝ) = k + 1} =
      rateTwoPoissonWeight (T : ℝ) (k + 1) := by
  have hm : MeasurableSet {x : ℕ | x = k + 1} := by
    simpa only [ofPred_eq_eq_singleton] using (measurableSet_singleton (k + 1))
  calc
    _ = (poissonMeasure ((2 : ℝ≥0) * T)).real {x : ℕ | x = k + 1} :=
      (hasLaw_quenchedRealizedCount ω start T).measureReal_eq hm
    _ = _ := by
      simpa only [ofPred_eq_eq_singleton] using
        SquareIce.FixedTimePoisson.poissonMeasure_real_singleton_rateTwo T (k + 1)

/-- Restricted real terminal second moment, with the exact fixed-count
Poisson mass and the original unfinished terminal age retained by the
pathwise majorant. -/
theorem integral_restrict_qfbBackwardResidual_sq_count_succ_le
    {U : Rect} (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (a : Environment × GridOffset U)
    (start : Lattice) (T : ℝ≥0) (k : ℕ) :
    (∫ z in {z : QuenchedSpace | (realizedJumpClock z.1).count (T : ℝ) = k + 1},
      (qfbBackwardResidual U V a start (T : ℝ) z) ^ 2
      ∂independentQuenchedLaw a.1 start) ≤
    qfbOriginalBackwardTerminalCountMajorant B T k *
      rateTwoPoissonWeight (T : ℝ) (k + 1) := by
  let P := independentQuenchedLaw a.1 start
  let S : Set QuenchedSpace :=
    {z | (realizedJumpClock z.1).count (T : ℝ) = k + 1}
  let C := qfbOriginalBackwardTerminalCountMajorant B T k
  have hS : MeasurableSet S :=
    zeroAssembly_measurableSet_quenched_realizedCount_eq (T : ℝ) (k + 1)
  have hR : Integrable (fun z => (qfbBackwardResidual U V a start (T : ℝ) z) ^ 2)
      (P.restrict S) :=
    (integrable_qfbBackwardResidual_sq_quenched V hV hB a start T.2).restrict
  have hC : Integrable (fun _z : QuenchedSpace => C) (P.restrict S) :=
    integrable_const C
  have hle : (∫ z in S, (qfbBackwardResidual U V a start (T : ℝ) z) ^ 2 ∂P) ≤
      ∫ _z in S, C ∂P := by
    apply integral_mono_ae hR hC
    filter_upwards [ae_restrict_mem hS] with z hz
    have hmajor := qfbBackwardResidual_sq_le_majorant V hB a start T.2 z
    change (realizedJumpClock z.1).count (T : ℝ) = k + 1 at hz
    have hcount : (((realizedJumpClock z.1).count (T : ℝ) : ℕ) : ℝ) =
        (k + 1 : ℝ) := by exact_mod_cast hz
    calc
      (qfbBackwardResidual U V a start (T : ℝ) z) ^ 2 ≤
          2 * B ^ 2 + 32 * B ^ 2 * (T : ℝ) ^ 2 +
            2 * B ^ 2 * (((realizedJumpClock z.1).count (T : ℝ) : ℕ) : ℝ) ^ 4 :=
        hmajor
      _ = C := by
        simp only [C, qfbOriginalBackwardTerminalCountMajorant]
        rw [hcount]
  calc
    _ ≤ ∫ _z in S, C ∂P := hle
    _ = C * rateTwoPoissonWeight (T : ℝ) (k + 1) := by
      rw [integral_const, measureReal_restrict_apply_univ,
        measureReal_quenched_realizedCount_eq_succ]
      simp only [smul_eq_mul]
      ring

/-- `ENNReal` form of the fixed-count terminal second-moment estimate. -/
theorem lintegral_restrict_qfbBackwardResidual_terminalSq_count_succ_le
    {U : Rect} (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (a : Environment × GridOffset U)
    (start : Lattice) (T : ℝ≥0) (k : ℕ) :
    (∫⁻ z in {z : QuenchedSpace | (realizedJumpClock z.1).count (T : ℝ) = k + 1},
      ENNReal.ofReal ‖qfbBackwardResidual U V a start (T : ℝ) z‖ ^ 2
      ∂independentQuenchedLaw a.1 start) ≤
    ENNReal.ofReal (qfbOriginalBackwardTerminalCountMajorant B T k *
      rateTwoPoissonWeight (T : ℝ) (k + 1)) := by
  let P := independentQuenchedLaw a.1 start
  let S : Set QuenchedSpace :=
    {z | (realizedJumpClock z.1).count (T : ℝ) = k + 1}
  have hR : Integrable (fun z => (qfbBackwardResidual U V a start (T : ℝ) z) ^ 2)
      (P.restrict S) :=
    (integrable_qfbBackwardResidual_sq_quenched V hV hB a start T.2).restrict
  calc
    _ = ∫⁻ z in S, ENNReal.ofReal
        ((qfbBackwardResidual U V a start (T : ℝ) z) ^ 2) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [] with z
      rw [← ENNReal.ofReal_pow (norm_nonneg _) 2]
      simp only [Real.norm_eq_abs, sq_abs]
    _ = ENNReal.ofReal (∫ z in S,
        (qfbBackwardResidual U V a start (T : ℝ) z) ^ 2 ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal hR
        (Eventually.of_forall fun z => sq_nonneg _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (integral_restrict_qfbBackwardResidual_sq_count_succ_le V hV hB a start T k)

/-- Count-local integrated terminal/reversed-cell estimate for the literal
original backward real-interval maximum.  The only unestimated term on the
right is the running reversed-cell maximum on the same original-law stratum. -/
theorem lintegral_qfbOriginalBackwardResidualIntervalMaxSqENN_count_succ_le
    {U : Rect} (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (a : Environment × GridOffset U)
    (start : Lattice) (T : ℝ≥0) (k : ℕ) :
    (∫⁻ z in {z : QuenchedSpace | (realizedJumpClock z.1).count (T : ℝ) = k + 1},
      qfbOriginalBackwardResidualIntervalMaxSqENN V a start T z
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) ≤
    2 * ENNReal.ofReal (qfbOriginalBackwardTerminalCountMajorant B T k *
      rateTwoPoissonWeight (T : ℝ) (k + 1)) +
    2 * (∫⁻ z in {z : QuenchedSpace |
        (realizedJumpClock z.1).count (T : ℝ) = k + 1},
      qfbOriginalAdjointClockCellIntervalMaxSqENN V a start T k z
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) := by
  rw [← independentQuenchedLaw_eq_dynkin a.1 start]
  let P := independentQuenchedLaw a.1 start
  let S : Set QuenchedSpace :=
    {z | (realizedJumpClock z.1).count (T : ℝ) = k + 1}
  let Q : QuenchedSpace → ℝ≥0∞ := fun z =>
    ENNReal.ofReal ‖qfbBackwardResidual U V a start (T : ℝ) z‖ ^ 2
  let A : QuenchedSpace → ℝ≥0∞ :=
    qfbOriginalAdjointClockCellIntervalMaxSqENN V a start T k
  have hS : MeasurableSet S :=
    zeroAssembly_measurableSet_quenched_realizedCount_eq (T : ℝ) (k + 1)
  have hmR : Measurable (fun z : QuenchedSpace =>
      qfbBackwardResidual U V a start (T : ℝ) z) :=
    (measurable_qfbBackwardResidual V hV start T.2).comp
      (measurable_const.prodMk measurable_id)
  have hQ : Measurable Q := hmR.norm.ennreal_ofReal.pow_const 2
  have hpoint :
      (∫⁻ z in S, qfbOriginalBackwardResidualIntervalMaxSqENN V a start T z ∂P) ≤
        ∫⁻ z in S, 2 * Q z + 2 * A z ∂P := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae (ae_goodRateTwoGaps_quenched a.1 start),
      ae_restrict_mem hS] with z hg hz
    exact qfbOriginalBackwardResidualIntervalMaxSqENN_le_terminal_add_clockCell
      V a start T k z hg hz
  have hterminal : (∫⁻ z in S, Q z ∂P) ≤
      ENNReal.ofReal (qfbOriginalBackwardTerminalCountMajorant B T k *
        rateTwoPoissonWeight (T : ℝ) (k + 1)) :=
    lintegral_restrict_qfbBackwardResidual_terminalSq_count_succ_le V hV hB a start T k
  calc
    _ ≤ ∫⁻ z in S, 2 * Q z + 2 * A z ∂P := hpoint
    _ = (∫⁻ z in S, 2 * Q z ∂P) + ∫⁻ z in S, 2 * A z ∂P :=
      lintegral_add_left (hQ.const_mul 2) _
    _ = 2 * (∫⁻ z in S, Q z ∂P) + 2 * (∫⁻ z in S, A z ∂P) := by
      rw [lintegral_const_mul _ hQ, lintegral_const_mul' 2 A (by simp)]
    _ ≤ _ := add_le_add (mul_le_mul_right hterminal 2) le_rfl

/-- The finite real constant obtained by summing the fixed-count terminal
majorants over all positive horizons. -/
def qfbOriginalBackwardTerminalPositiveMajorant (B : ℝ) (T : ℝ≥0) : ℝ :=
  (2 * B ^ 2 + 32 * B ^ 2 * (T : ℝ) ^ 2) *
      (1 - rateTwoPoissonWeight (T : ℝ) 0) +
    2 * B ^ 2 * ((2 * (T : ℝ)) ^ 4 + 6 * (2 * (T : ℝ)) ^ 3 +
      7 * (2 * (T : ℝ)) ^ 2 + 2 * (T : ℝ))

/-- Exact positive-horizon summation of the terminal majorants.  The zero
term of the fourth-moment series vanishes, while the zero-count term of the
time-independent part is precisely the omitted Poisson weight. -/
theorem tsum_qfbOriginalBackwardTerminalCountMajorant_mul_weight
    (B : ℝ) (T : ℝ≥0) :
    (∑' k : ℕ, qfbOriginalBackwardTerminalCountMajorant B T k *
      rateTwoPoissonWeight (T : ℝ) (k + 1)) =
      qfbOriginalBackwardTerminalPositiveMajorant B T := by
  let a : ℝ := 2 * B ^ 2 + 32 * B ^ 2 * (T : ℝ) ^ 2
  let b : ℝ := 2 * B ^ 2
  let w : ℕ → ℝ := rateTwoPoissonWeight (T : ℝ)
  let q : ℕ → ℝ := fun n => (n : ℝ) ^ 4 * w n
  have hq : Summable q := by
    have hi := (ProbabilityTheory.integrable_poissonMeasure_iff).1
      (QuenchedJ1.integrable_nat_fourth_clock (T : ℝ) T.2)
    apply hi.congr
    intro n
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ 4)]
    change (Real.exp (-(2 * (T : ℝ))) * (2 * (T : ℝ)) ^ n /
        (n.factorial : ℝ)) * (n : ℝ) ^ 4 =
      (n : ℝ) ^ 4 * (Real.exp (-(2 * (T : ℝ))) * (2 * (T : ℝ)) ^ n /
        (n.factorial : ℝ))
    ring
  have hw : Summable w := summable_rateTwoPoissonWeight (T : ℝ)
  have hqshift : Summable (fun k => q (k + 1)) := (summable_nat_add_iff 1).2 hq
  have hwshift : Summable (fun k => w (k + 1)) := (summable_nat_add_iff 1).2 hw
  have hdef (k : ℕ) :
      a * w (k + 1) + b * q (k + 1) =
        qfbOriginalBackwardTerminalCountMajorant B T k *
          rateTwoPoissonWeight (T : ℝ) (k + 1) := by
    dsimp [a, b, q, w, qfbOriginalBackwardTerminalCountMajorant]
    push_cast
    ring
  have hsum : Summable (fun k => a * w (k + 1) + b * q (k + 1)) :=
    (hwshift.mul_left a).add (hqshift.mul_left b)
  have hsumw : (∑' k : ℕ, w (k + 1)) = 1 - w 0 := by
    rw [← tsum_rateTwoPoissonWeight (T : ℝ), hw.tsum_eq_zero_add]
    ring
  have hsumq : (∑' k : ℕ, q (k + 1)) =
      (2 * (T : ℝ)) ^ 4 + 6 * (2 * (T : ℝ)) ^ 3 +
        7 * (2 * (T : ℝ)) ^ 2 + 2 * (T : ℝ) := by
    calc
      _ = ∑' n : ℕ, q n := by
        have h := hqshift.sum_add_tsum_nat_add' (k := 1)
        simpa [q] using h
      _ = _ := by
        simpa only [q, w] using
          QuenchedJ1.tsum_nat_fourth_mul_rateTwoPoissonWeight (T : ℝ)
  change (∑' k : ℕ, qfbOriginalBackwardTerminalCountMajorant B T k * w (k + 1)) = _
  calc
    _ = ∑' k : ℕ, (a * w (k + 1) + b * q (k + 1)) :=
      tsum_congr fun k => (hdef k).symm
    _ = (∑' k : ℕ, a * w (k + 1)) + ∑' k : ℕ, b * q (k + 1) :=
      Summable.tsum_add (hwshift.mul_left a) (hqshift.mul_left b)
    _ = a * (∑' k : ℕ, w (k + 1)) + b * (∑' k : ℕ, q (k + 1)) := by
      rw [tsum_mul_left, tsum_mul_left]
    _ = _ := by
      rw [hsumw, hsumq]
      rfl

/-- `ENNReal` form of the exact finite terminal-majorant sum. -/
theorem tsum_ofReal_qfbOriginalBackwardTerminalCountMajorant_mul_weight
    (B : ℝ) (T : ℝ≥0) :
    (∑' k : ℕ, ENNReal.ofReal
      (qfbOriginalBackwardTerminalCountMajorant B T k *
        rateTwoPoissonWeight (T : ℝ) (k + 1))) =
      ENNReal.ofReal (qfbOriginalBackwardTerminalPositiveMajorant B T) := by
  let w : ℕ → ℝ := rateTwoPoissonWeight (T : ℝ)
  let q : ℕ → ℝ := fun n => (n : ℝ) ^ 4 * w n
  let a : ℝ := 2 * B ^ 2 + 32 * B ^ 2 * (T : ℝ) ^ 2
  let b : ℝ := 2 * B ^ 2
  have hq : Summable q := by
    have hi := (ProbabilityTheory.integrable_poissonMeasure_iff).1
      (QuenchedJ1.integrable_nat_fourth_clock (T : ℝ) T.2)
    apply hi.congr
    intro n
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ 4)]
    change (Real.exp (-(2 * (T : ℝ))) * (2 * (T : ℝ)) ^ n /
        (n.factorial : ℝ)) * (n : ℝ) ^ 4 =
      (n : ℝ) ^ 4 * (Real.exp (-(2 * (T : ℝ))) * (2 * (T : ℝ)) ^ n /
        (n.factorial : ℝ))
    ring
  have hw : Summable w := summable_rateTwoPoissonWeight (T : ℝ)
  have hqshift : Summable (fun k => q (k + 1)) := (summable_nat_add_iff 1).2 hq
  have hwshift : Summable (fun k => w (k + 1)) := (summable_nat_add_iff 1).2 hw
  have hsum : Summable (fun k => a * w (k + 1) + b * q (k + 1)) :=
    (hwshift.mul_left a).add (hqshift.mul_left b)
  have hdef (k : ℕ) :
      a * w (k + 1) + b * q (k + 1) =
        qfbOriginalBackwardTerminalCountMajorant B T k *
          rateTwoPoissonWeight (T : ℝ) (k + 1) := by
    dsimp [a, b, q, w, qfbOriginalBackwardTerminalCountMajorant]
    push_cast
    ring
  have hs : Summable (fun k => qfbOriginalBackwardTerminalCountMajorant B T k *
      rateTwoPoissonWeight (T : ℝ) (k + 1)) := hsum.congr hdef
  have hnonneg (k : ℕ) : 0 ≤ qfbOriginalBackwardTerminalCountMajorant B T k *
      rateTwoPoissonWeight (T : ℝ) (k + 1) := by
    apply mul_nonneg _ (rateTwoPoissonWeight_nonneg T.2 (k + 1))
    unfold qfbOriginalBackwardTerminalCountMajorant
    positivity
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hs,
    tsum_qfbOriginalBackwardTerminalCountMajorant_mul_weight]

/-- The positive-count restriction is exactly the sum over all successor-count
restrictions.  No measurability or summability premise on `F` is needed in the
extended-nonnegative-real integral. -/
theorem lintegral_restrict_count_ne_zero_eq_tsum_succCount
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (N : α → ℕ)
    (hN : Measurable N) (F : α → ℝ≥0∞) :
    (∫⁻ x in {x | N x = 0}ᶜ, F x ∂μ) =
      ∑' k : ℕ, ∫⁻ x in {x | N x = k + 1}, F x ∂μ := by
  let S : ℕ → Set α := fun k => {x | N x = k + 1}
  have hsets (k : ℕ) : MeasurableSet (S k) := hN (measurableSet_singleton (k + 1))
  have hdisj : Pairwise (Disjoint on S) := by
    intro i j hij
    apply Set.disjoint_left.2
    intro x hxi hxj
    change N x = i + 1 at hxi
    change N x = j + 1 at hxj
    exact hij (by omega)
  have hunion : (⋃ k, S k) = {x | N x = 0}ᶜ := by
    ext x
    simp only [S, mem_iUnion, mem_compl_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk⟩ hzero
      omega
    · intro hx
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hx
      exact ⟨k, by omega⟩
  calc
    _ = ∫⁻ x, F x ∂Measure.sum (fun k => μ.restrict (S k)) := by
      rw [← Measure.restrict_iUnion hdisj hsets, hunion]
    _ = _ := lintegral_sum_measure F _

/-- Positive-count original backward maximum, assembled over every fixed
positive horizon.  The first sum is the explicit terminal contribution and
the second retains each literal reversed-cell running maximum on its original
stratum. -/
theorem lintegral_qfbOriginalBackwardResidualIntervalMaxSqENN_positiveCount_le
    {U : Rect} (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (a : Environment × GridOffset U)
    (start : Lattice) (T : ℝ≥0) :
    (∫⁻ z in {z : QuenchedSpace | (realizedJumpClock z.1).count (T : ℝ) = 0}ᶜ,
      qfbOriginalBackwardResidualIntervalMaxSqENN V a start T z
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) ≤
    2 * (∑' k : ℕ, ENNReal.ofReal
      (qfbOriginalBackwardTerminalCountMajorant B T k *
        rateTwoPoissonWeight (T : ℝ) (k + 1))) +
    2 * (∑' k : ℕ, ∫⁻ z in {z : QuenchedSpace |
        (realizedJumpClock z.1).count (T : ℝ) = k + 1},
      qfbOriginalAdjointClockCellIntervalMaxSqENN V a start T k z
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) := by
  let P := dynkinQuenchedClockSkeletonLaw a.1 start
  let N : QuenchedSpace → ℕ := fun z => (realizedJumpClock z.1).count (T : ℝ)
  let H : QuenchedSpace → ℝ≥0∞ := qfbOriginalBackwardResidualIntervalMaxSqENN V a start T
  let C : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal
    (qfbOriginalBackwardTerminalCountMajorant B T k *
      rateTwoPoissonWeight (T : ℝ) (k + 1))
  let A : ℕ → QuenchedSpace → ℝ≥0∞ := fun k =>
    qfbOriginalAdjointClockCellIntervalMaxSqENN V a start T k
  have hN : Measurable N := by
    exact (ContinuousNaturalFiltration.measurable_realizedCount T).comp measurable_fst
  have hdecomp : (∫⁻ z in {z | N z = 0}ᶜ, H z ∂P) =
      ∑' k : ℕ, ∫⁻ z in {z | N z = k + 1}, H z ∂P :=
    lintegral_restrict_count_ne_zero_eq_tsum_succCount P N hN H
  have hterm (k : ℕ) :
      (∫⁻ z in {z | N z = k + 1}, H z ∂P) ≤ 2 * C k + 2 * (∫⁻ z in {z | N z = k + 1},
        A k z ∂P) :=
    lintegral_qfbOriginalBackwardResidualIntervalMaxSqENN_count_succ_le
      V hV hB a start T k
  change (∫⁻ z in {z | N z = 0}ᶜ, H z ∂P) ≤ _
  calc
    _ = ∑' k : ℕ, ∫⁻ z in {z | N z = k + 1}, H z ∂P := hdecomp
    _ ≤ ∑' k : ℕ, (2 * C k + 2 * (∫⁻ z in {z | N z = k + 1}, A k z ∂P)) :=
      ENNReal.tsum_le_tsum hterm
    _ = (∑' k : ℕ, 2 * C k) +
        ∑' k : ℕ, 2 * (∫⁻ z in {z | N z = k + 1}, A k z ∂P) :=
      ENNReal.summable.tsum_add ENNReal.summable
    _ = 2 * (∑' k : ℕ, C k) +
        2 * (∑' k : ℕ, ∫⁻ z in {z | N z = k + 1}, A k z ∂P) := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]

/-- Explicit finite-terminal form of the positive-count estimate.  This is
not the sharp `8I+(2-exp(-2T))D` input: the terminal majorant is deliberately
coarse, and the original reversed-cell maximal sum remains to be estimated. -/
theorem lintegral_qfbOriginalBackwardResidualIntervalMaxSqENN_positiveCount_le_explicit_terminal
    {U : Rect} (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (a : Environment × GridOffset U)
    (start : Lattice) (T : ℝ≥0) :
    (∫⁻ z in {z : QuenchedSpace | (realizedJumpClock z.1).count (T : ℝ) = 0}ᶜ,
      qfbOriginalBackwardResidualIntervalMaxSqENN V a start T z
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) ≤
    2 * ENNReal.ofReal (qfbOriginalBackwardTerminalPositiveMajorant B T) +
    2 * (∑' k : ℕ, ∫⁻ z in {z : QuenchedSpace |
        (realizedJumpClock z.1).count (T : ℝ) = k + 1},
      qfbOriginalAdjointClockCellIntervalMaxSqENN V a start T k z
      ∂dynkinQuenchedClockSkeletonLaw a.1 start) := by
  have h := lintegral_qfbOriginalBackwardResidualIntervalMaxSqENN_positiveCount_le
    V hV hB a start T
  rw [tsum_ofReal_qfbOriginalBackwardTerminalCountMajorant_mul_weight] at h
  exact h

end

end SquareIce.Probability.OriginalBackwardPositiveCountMoment
