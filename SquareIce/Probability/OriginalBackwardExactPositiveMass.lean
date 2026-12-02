/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.OriginalBackwardStoppedInterval

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# Exact count masses for the original annealed backward interval

The original quenched realized count has the rate-two Poisson law.  This
module evaluates that law on the annealed tiled augmented product, then keeps
the exact zero/positive masses in the accepted stopped-bracket interval
estimate.  It does not assert the sharp positive-count estimate or `hback`.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.Probability.OriginalBackwardExactPositiveMass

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
open SquareIce.Probability.OriginalBackwardAnnealedInterval
open SquareIce.FullPlaneWalk.RawFiniteExitProbability

/-- Every fixed realized-count stratum has the exact rate-two Poisson mass on
the original quenched product law. -/
theorem measure_quenched_realizedCount_eq
    (ω : Environment) (start : Lattice) (T : ℝ≥0) (n : ℕ) :
    independentQuenchedLaw ω start
      {z : QuenchedSpace | (realizedJumpClock z.1).count (T : ℝ) = n} =
      ENNReal.ofReal (rateTwoPoissonWeight (T : ℝ) n) := by
  have hm : MeasurableSet {x : ℕ | x = n} := by
    simpa only [ofPred_eq_eq_singleton] using (measurableSet_singleton n)
  calc
    _ = poissonMeasure ((2 : ℝ≥0) * T) {x : ℕ | x = n} :=
      (hasLaw_quenchedRealizedCount ω start T).measure_eq hm
    _ = _ := by
      rw [ofPred_eq_eq_singleton, poissonMeasure_singleton]
      congr 1

/-- The annealed successor-count mass is the same exact Poisson weight. -/
theorem measure_tiledAugmentedQuenched_realizedCount_eq_succ
    (D : StationaryModel) (U : Rect) (start : Lattice) (T : ℝ≥0) (k : ℕ) :
    tiledAugmentedQuenchedLaw D U start
      {q | (realizedJumpClock q.2.1).count (T : ℝ) = k + 1} =
      ENNReal.ofReal (rateTwoPoissonWeight (T : ℝ) (k + 1)) := by
  let S : Set ((Environment × GridOffset U) × QuenchedSpace) :=
    {q | (realizedJumpClock q.2.1).count (T : ℝ) = k + 1}
  have hS : MeasurableSet S := measurable_augmented_realizedCount U (T : ℝ)
    (measurableSet_singleton (k + 1))
  change tiledAugmentedQuenchedLaw D U start S = _
  rw [tiledAugmentedQuenchedLaw, Measure.compProd_apply hS]
  have hsection (a : Environment × GridOffset U) :
      tiledAugmentedQuenchedKernel U start a (Prod.mk a ⁻¹' S) =
        ENNReal.ofReal (rateTwoPoissonWeight (T : ℝ) (k + 1)) := by
    rw [tiledAugmentedQuenchedKernel_apply]
    exact measure_quenched_realizedCount_eq a.1 start T (k + 1)
  simp_rw [hsection]
  simp

/-- The exact zero-count mass on the annealed tiled augmented product. -/
theorem measure_tiledAugmentedQuenched_realizedCount_eq_zero
    (D : StationaryModel) (U : Rect) (start : Lattice) (T : ℝ≥0) :
    tiledAugmentedQuenchedLaw D U start
      {q | (realizedJumpClock q.2.1).count (T : ℝ) = 0} =
      ENNReal.ofReal (Real.exp (-(2 * (T : ℝ)))) := by
  let S : Set ((Environment × GridOffset U) × QuenchedSpace) :=
    {q | (realizedJumpClock q.2.1).count (T : ℝ) = 0}
  have hS : MeasurableSet S := measurable_augmented_realizedCount U (T : ℝ)
    (measurableSet_singleton 0)
  change tiledAugmentedQuenchedLaw D U start S = _
  rw [tiledAugmentedQuenchedLaw, Measure.compProd_apply hS]
  have hsection (a : Environment × GridOffset U) :
      tiledAugmentedQuenchedKernel U start a (Prod.mk a ⁻¹' S) =
        ENNReal.ofReal (Real.exp (-(2 * (T : ℝ)))) := by
    rw [tiledAugmentedQuenchedKernel_apply]
    change independentQuenchedLaw a.1 start
      {z : QuenchedSpace | (realizedJumpClock z.1).count (T : ℝ) = 0} = _
    rw [measure_quenched_realizedCount_eq a.1 start T 0]
    simp [rateTwoPoissonWeight]
  simp_rw [hsection]
  simp

/-- The exact positive-count mass is `1 - exp (-2T)`. -/
theorem measure_tiledAugmentedQuenched_realizedCount_ne_zero
    (D : StationaryModel) (U : Rect) (start : Lattice) (T : ℝ≥0) :
    tiledAugmentedQuenchedLaw D U start
      {q | (realizedJumpClock q.2.1).count (T : ℝ) = 0}ᶜ =
      ENNReal.ofReal (1 - Real.exp (-(2 * (T : ℝ)))) := by
  let P := tiledAugmentedQuenchedLaw D U start
  let Z : Set ((Environment × GridOffset U) × QuenchedSpace) :=
    {q | (realizedJumpClock q.2.1).count (T : ℝ) = 0}
  have hZ : MeasurableSet Z := measurable_augmented_realizedCount U (T : ℝ)
    (measurableSet_singleton 0)
  have he : 0 ≤ Real.exp (-(2 * (T : ℝ))) := (Real.exp_pos _).le
  change P Zᶜ = _
  rw [measure_compl hZ (measure_ne_top _ _), measure_univ,
    show P Z = ENNReal.ofReal (Real.exp (-(2 * (T : ℝ)))) from
      measure_tiledAugmentedQuenched_realizedCount_eq_zero D U start T,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub (1 : ℝ) he]

end

end SquareIce.Probability.OriginalBackwardExactPositiveMass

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

/-- The accepted positive-count stopped-bracket estimate with its exact
positive-count mass, rather than an abstract probability left on the right. -/
theorem lintegral_originalBackwardResidualIntervalMaxSqENN_positive_le_exactMass
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (start : Lattice) (T : ℝ≥0) :
    (∫⁻ q in {q | (realizedJumpClock q.2.1).count (T : ℝ) = 0}ᶜ,
      qfbOriginalBackwardResidualIntervalMaxSqENN V q.1 start T q.2
      ∂tiledAugmentedQuenchedLaw D U start) ≤
    18 * (∫⁻ a, ENNReal.ofReal (∫ z, qfbBackwardTerminalBracket U V a 0
        (firstArrivalAfter (T : ℝ)) z ∂qfbAdjointClockSkeletonLaw U a 0)
      ∂jointLaw D U) +
    4 * ENNReal.ofReal ((4 * B * (T : ℝ)) ^ 2) *
      ENNReal.ofReal (1 - Real.exp (-(2 * (T : ℝ)))) := by
  rw [← measure_tiledAugmentedQuenched_realizedCount_ne_zero D U start T]
  exact lintegral_originalBackwardResidualIntervalMaxSqENN_positive_le
    D U V hV hB start T

/-- Complete original annealed backward real-interval estimate retaining the
exact zero and positive count masses.  Its drift coefficient is
`4 - 3 * exp (-2T)`, strictly below the accepted coarse coefficient `4`
whenever `T > 0`.  The stopped-bracket coefficient remains `18`; this is not
the sharp `8I + (2 - exp (-2T))D` premise or `hback`. -/
theorem lintegral_originalBackwardResidualIntervalMaxSqENN_le_exactCountMass
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (start : Lattice) (T : ℝ≥0) :
    (∫⁻ q, qfbOriginalBackwardResidualIntervalMaxSqENN V q.1 start T q.2
      ∂tiledAugmentedQuenchedLaw D U start) ≤
    18 * (∫⁻ a, ENNReal.ofReal (∫ z, qfbBackwardTerminalBracket U V a 0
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
  have hpos : (∫⁻ q in Zᶜ, H q ∂P) ≤ 18 * A + 4 * C * P Zᶜ := by
    exact lintegral_originalBackwardResidualIntervalMaxSqENN_positive_le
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
  change (∫⁻ q, H q ∂P) ≤ 18 * A + ENNReal.ofReal ((4 - 3 * e) * d)
  calc
    _ = (∫⁻ q in Z, H q ∂P) + ∫⁻ q in Zᶜ, H q ∂P :=
      (lintegral_add_compl H hZ).symm
    _ ≤ C * P Z + (18 * A + 4 * C * P Zᶜ) := add_le_add hzero hpos
    _ = 18 * A + (C * E + 4 * C * F) := by rw [hZmass, hZcmass]; ring
    _ = 18 * A + ENNReal.ofReal ((4 - 3 * e) * d) := by rw [hdrift]

end

end SquareIce.Probability.OriginalBackwardExactPositiveMass
