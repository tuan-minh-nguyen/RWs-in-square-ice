/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.TiledCorrectorBackwardResidualGateA
import SquareIce.Probability.TiledCorrectorForwardResidualHcur
import SquareIce.Probability.TiledCorrectorBackwardZeroCountAssembly

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# Global count assembly for the backward comparison

This file contains the nonnegativity, integrability, and countable-stratum
bookkeeping needed to apply the adjoint fixed-time moment only after all count
strata have been reunited. It does not assert the missing positive-count
projection: the remaining reversed-prefix transport is kept as an explicit
premise of the final assembly.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.PoissonRestart
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection.GridTranspose

/-- The literal backward bracket occupation is nonnegative on every clock,
including the fallback off the good fibre. -/
theorem zeroAssembly_qfbBackwardBracketOccupation_nonneg {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ) (z : QuenchedSpace) :
    0 ≤ qfbCurrentOccupation U (qfbBackwardBracketDensity U V) a start T z := by
  unfold qfbCurrentOccupation
  apply integral_nonneg
  intro u
  exact qfbBackwardBracketDensity_nonneg U V _

/-- The adjoint residual square is integrable on its actual clock/skeleton law. -/
theorem zeroAssembly_integrable_qfbAdjointResidual_sq {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (a : Environment × GridOffset U)
    (start : Lattice) {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun z => (qfbAdjointResidual U V a start T z) ^ 2)
      (qfbAdjointClockSkeletonLaw U a start) := by
  have hrev : Measurable (qfbJointReverse (U := U)) :=
    (InfiniteVolume.measurable_reverse.comp measurable_fst).prodMk measurable_snd
  have hWm : ∀ i, Measurable (qfbReverseCurrent V i) := by
    intro i
    exact (hV i).comp hrev
  have hWB : ∀ i b, ‖qfbReverseCurrent V i b‖ ≤ B := by
    intro i b
    exact hB i (qfbJointReverse b)
  rw [qfbAdjointClockSkeletonLaw_eq_independent_reverse]
  change Integrable (fun z => (qfbAdjointResidual U V a start T z) ^ 2)
    (independentQuenchedLaw (qfbJointReverse a).1 start)
  simpa only [qfbForwardResidual_reverseCurrent_reverse] using
    (integrable_qfbForwardResidual_sq_quenched (qfbReverseCurrent V) hWm hWB
      (qfbJointReverse a) start hT)

/-- Bounded backward bracket density gives an integrable adjoint occupation. -/
theorem zeroAssembly_integrable_qfbAdjointBackwardBracketOccupation {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {E : ℝ}
    (hE : ∀ a, ‖qfbBackwardBracketDensity U V a‖ ≤ E)
    (a : Environment × GridOffset U) (start : Lattice) {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun z => qfbCurrentOccupation U (qfbBackwardBracketDensity U V)
      a start T z) (qfbAdjointClockSkeletonLaw U a start) := by
  apply Integrable.mono' (integrable_const (E * T))
    ((measurable_qfbCurrentOccupation (qfbBackwardBracketDensity U V)
      (measurable_qfbBackwardBracketDensity V hV) start hT).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  filter_upwards [] with z
  simpa only [Function.comp_apply, id_eq, max_eq_left hT] using
    (norm_qfbCurrentOccupation_le (qfbBackwardBracketDensity U V) a start T z hE)

/-- `ENNReal` form of the exact fixed-time adjoint moment on one terminal-state
fibre. This is the only place where the global optional-stopping identity is
converted to the count-summable `ofReal` integrals. -/
theorem lintegral_qfbAdjointResidual_sq_eq_backwardBracket_zeroAssembly {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B E : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (hE : ∀ a, ‖qfbBackwardBracketDensity U V a‖ ≤ E)
    (a : Environment × GridOffset U) (start : Lattice) {T : ℝ} (hT : 0 ≤ T) :
    (∫⁻ z, ENNReal.ofReal ((qfbAdjointResidual U V a start T z) ^ 2)
      ∂qfbAdjointClockSkeletonLaw U a start) =
    ∫⁻ z, ENNReal.ofReal (qfbCurrentOccupation U (qfbBackwardBracketDensity U V)
      a start T z) ∂qfbAdjointClockSkeletonLaw U a start := by
  have hR := zeroAssembly_integrable_qfbAdjointResidual_sq V hV hB a start hT
  have hOcc := zeroAssembly_integrable_qfbAdjointBackwardBracketOccupation
    V hV hE a start hT
  calc
    (∫⁻ z, ENNReal.ofReal ((qfbAdjointResidual U V a start T z) ^ 2)
        ∂qfbAdjointClockSkeletonLaw U a start) =
        ENNReal.ofReal (∫ z, (qfbAdjointResidual U V a start T z) ^ 2
          ∂qfbAdjointClockSkeletonLaw U a start) :=
      (ofReal_integral_eq_lintegral_ofReal hR
        (Eventually.of_forall fun z => sq_nonneg _)).symm
    _ = ENNReal.ofReal (∫ z, qfbCurrentOccupation U (qfbBackwardBracketDensity U V)
        a start T z ∂qfbAdjointClockSkeletonLaw U a start) := by
      rw [integral_qfbAdjointResidual_sq_eq_occupation_of_nonneg V hB a start hT]
    _ = _ := ofReal_integral_eq_lintegral_ofReal hOcc
      (Eventually.of_forall fun z =>
        zeroAssembly_qfbBackwardBracketOccupation_nonneg V a start T z)

/-- A measurable natural count splits any lintegral into its no-jump term and
the sum of all positive-count restrictions. -/
theorem zeroAssembly_lintegral_eq_zeroCount_add_tsum_succCount
    {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (N : α → ℕ) (hN : Measurable N) (F : α → ℝ≥0∞) :
    (∫⁻ x, F x ∂μ) =
      (∫⁻ x in {x | N x = 0}, F x ∂μ) +
        ∑' k : ℕ, ∫⁻ x in {x | N x = k + 1}, F x ∂μ := by
  have hsets (n : ℕ) : MeasurableSet {x | N x = n} := hN (measurableSet_singleton n)
  have hdisj : Pairwise (Disjoint on fun n => {x | N x = n}) := by
    intro i j hij
    apply Set.disjoint_left.2
    intro x hxi hxj
    exact hij (hxi.symm.trans hxj)
  have hunion : (⋃ n, {x | N x = n}) = (Set.univ : Set α) := by
    ext x
    simp
  have hdecomp : (∫⁻ x, F x ∂μ) =
      ∑' n : ℕ, ∫⁻ x in {x | N x = n}, F x ∂μ := by
    calc
      (∫⁻ x, F x ∂μ) = ∫⁻ x, F x ∂Measure.sum (fun n => μ.restrict {x | N x = n}) := by
        rw [← Measure.restrict_iUnion hdisj hsets, hunion, Measure.restrict_univ]
      _ = _ := lintegral_sum_measure F _
  rw [hdecomp]
  simpa using (Summable.sum_add_tsum_nat_add' (k := 1)
    (ENNReal.summable : Summable fun k : ℕ => ∫⁻ x in {x | N x = k + 1}, F x ∂μ)).symm

/-- Joint measurability of the compensated adjoint residual in its terminal
state and actual trajectory. -/
theorem zeroAssembly_measurable_qfbAdjointResidual {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) (start : Lattice) {T : ℝ} (hT : 0 ≤ T) :
    Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      qfbAdjointResidual U V q.1 start T q.2) := by
  unfold qfbAdjointResidual
  exact (measurable_qfbSignedJumpSum V hV start T).sub
    (measurable_qfbCurrentOccupation (qfbBackwardCompensator U V)
      (measurable_qfbBackwardCompensator V hV) start hT)

/-- Exact `ENNReal` backward residual/bracket comparison after all count
strata have been reunited.  Positive strata use the genuine finite-history
projection; the zero stratum uses the common start-zero encoding. -/
theorem lintegral_qfbBackwardResidual_sq_eq_backwardBracket_zeroAssembly
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B E : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (hE : ∀ a, ‖qfbBackwardBracketDensity U V a‖ ≤ E)
    (start : Lattice) {T : ℝ} (hT : 0 ≤ T) :
    (∫⁻ q : (Environment × GridOffset U) × QuenchedSpace,
      ENNReal.ofReal ((qfbBackwardResidual U V q.1 start T q.2) ^ 2)
      ∂tiledAugmentedQuenchedLaw D U start) =
    ∫⁻ q : (Environment × GridOffset U) × QuenchedSpace,
      ENNReal.ofReal (qfbCurrentOccupation U (qfbBackwardBracketDensity U V)
        q.1 start T q.2) ∂tiledAugmentedQuenchedLaw D U start := by
  let R : ((Environment × GridOffset U) × QuenchedSpace) → ℝ≥0∞ := fun q =>
    ENNReal.ofReal ((qfbBackwardResidual U V q.1 start T q.2) ^ 2)
  let O : ((Environment × GridOffset U) × QuenchedSpace) → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (qfbCurrentOccupation U (qfbBackwardBracketDensity U V)
      q.1 start T q.2)
  let RA : (Environment × GridOffset U) → QuenchedSpace → ℝ≥0∞ := fun a z =>
    ENNReal.ofReal ((qfbAdjointResidual U V a 0 T z) ^ 2)
  let OA : (Environment × GridOffset U) → QuenchedSpace → ℝ≥0∞ := fun a z =>
    ENNReal.ofReal (qfbCurrentOccupation U (qfbBackwardBracketDensity U V) a 0 T z)
  have hRA : Measurable (uncurry RA) := ENNReal.measurable_ofReal.comp
    ((zeroAssembly_measurable_qfbAdjointResidual V hV 0 hT).pow_const 2)
  have hOA : Measurable (uncurry OA) := ENNReal.measurable_ofReal.comp
    (measurable_qfbCurrentOccupation (qfbBackwardBracketDensity U V)
      (measurable_qfbBackwardBracketDensity V hV) 0 hT)
  have hzeroR : (∫⁻ q in {q | (realizedJumpClock q.2.1).count T = 0}, R q
      ∂tiledAugmentedQuenchedLaw D U start) =
      ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count T = 0}, RA a z
        ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
    simpa only [R, RA] using
      (lintegral_zeroCount_backwardResidualSq_eq_startZeroAdjoint D U V hV start hT)
  have hzeroO : (∫⁻ q in {q | (realizedJumpClock q.2.1).count T = 0}, O q
      ∂tiledAugmentedQuenchedLaw D U start) =
      ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count T = 0}, OA a z
        ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
    simpa only [O, OA] using
      (lintegral_zeroCount_backwardBracket_eq_startZeroAdjoint D U V hV start hT)
  have hsuccR (k : ℕ) : (∫⁻ q in {q | (realizedJumpClock q.2.1).count T = k + 1},
      R q ∂tiledAugmentedQuenchedLaw D U start) =
      ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count T = k + 1}, RA a z
        ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
    simpa only [R, RA] using
      (lintegral_restrict_qfbBackwardResidual_sq_eq_adjoint D U V hV start k hT)
  have hsuccO (k : ℕ) : (∫⁻ q in {q | (realizedJumpClock q.2.1).count T = k + 1},
      O q ∂tiledAugmentedQuenchedLaw D U start) =
      ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count T = k + 1}, OA a z
        ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
    simpa only [O, OA] using
      (lintegral_restrict_qfbBackwardBracket_eq_adjoint D U V hV start k hT)
  have hdecompR := zeroAssembly_lintegral_eq_zeroCount_add_tsum_succCount
    (tiledAugmentedQuenchedLaw D U start)
    (fun q => (realizedJumpClock q.2.1).count T)
    (measurable_augmented_realizedCount U T) R
  have hdecompO := zeroAssembly_lintegral_eq_zeroCount_add_tsum_succCount
    (tiledAugmentedQuenchedLaw D U start)
    (fun q => (realizedJumpClock q.2.1).count T)
    (measurable_augmented_realizedCount U T) O
  have hdecompRA := lintegral_adjoint_fibres_eq_zeroCount_add_tsum_succCount
    (jointLaw D U) T RA hRA
  have hdecompOA := lintegral_adjoint_fibres_eq_zeroCount_add_tsum_succCount
    (jointLaw D U) T OA hOA
  have hmoment : (∫⁻ a, ∫⁻ z, RA a z ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U) =
      ∫⁻ a, ∫⁻ z, OA a z ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
    apply lintegral_congr
    intro a
    exact lintegral_qfbAdjointResidual_sq_eq_backwardBracket_zeroAssembly
      V hV hB hE a 0 hT
  change (∫⁻ q, R q ∂tiledAugmentedQuenchedLaw D U start) =
    ∫⁻ q, O q ∂tiledAugmentedQuenchedLaw D U start
  calc
    (∫⁻ q, R q ∂tiledAugmentedQuenchedLaw D U start) =
        (∫⁻ q in {q | (realizedJumpClock q.2.1).count T = 0}, R q
          ∂tiledAugmentedQuenchedLaw D U start) +
        ∑' k : ℕ, ∫⁻ q in {q | (realizedJumpClock q.2.1).count T = k + 1}, R q
          ∂tiledAugmentedQuenchedLaw D U start := hdecompR
    _ = (∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count T = 0}, RA a z
          ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U) +
        ∑' k : ℕ, ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count T = k + 1},
          RA a z ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U :=
      congrArg₂ (· + ·) hzeroR (tsum_congr hsuccR)
    _ = ∫⁻ a, ∫⁻ z, RA a z ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U :=
      hdecompRA.symm
    _ = ∫⁻ a, ∫⁻ z, OA a z ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U :=
      hmoment
    _ = (∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count T = 0}, OA a z
          ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U) +
        ∑' k : ℕ, ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count T = k + 1},
          OA a z ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := hdecompOA
    _ = (∫⁻ q in {q | (realizedJumpClock q.2.1).count T = 0}, O q
          ∂tiledAugmentedQuenchedLaw D U start) +
        ∑' k : ℕ, ∫⁻ q in {q | (realizedJumpClock q.2.1).count T = k + 1}, O q
          ∂tiledAugmentedQuenchedLaw D U start :=
      congrArg₂ (· + ·) hzeroO.symm (tsum_congr fun k => (hsuccO k).symm)
    _ = ∫⁻ q, O q ∂tiledAugmentedQuenchedLaw D U start := hdecompO.symm

/-- Exact real-valued backward residual second moment, with the literal
backward bracket occupation on the original annealed law. -/
theorem integral_qfbBackwardResidual_sq_eq_bracketOccupation_zeroAssembly
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B E : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (hE : ∀ a, ‖qfbBackwardBracketDensity U V a‖ ≤ E)
    (start : Lattice) {T : ℝ} (hT : 0 ≤ T) :
    (∫ q : (Environment × GridOffset U) × QuenchedSpace,
      (qfbBackwardResidual U V q.1 start T q.2) ^ 2
      ∂tiledAugmentedQuenchedLaw D U start) =
    ∫ q : (Environment × GridOffset U) × QuenchedSpace,
      qfbCurrentOccupation U (qfbBackwardBracketDensity U V) q.1 start T q.2
      ∂tiledAugmentedQuenchedLaw D U start := by
  have hRint := integrable_qfbBackwardResidual_sq_compProd D V hV hB start hT
  have hOint : Integrable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      qfbCurrentOccupation U (qfbBackwardBracketDensity U V) q.1 start T q.2)
      (tiledAugmentedQuenchedLaw D U start) := by
    apply Integrable.mono' (integrable_const (E * T))
      (measurable_qfbCurrentOccupation (qfbBackwardBracketDensity U V)
        (measurable_qfbBackwardBracketDensity V hV) start hT).aestronglyMeasurable
    filter_upwards [] with q
    simpa only [max_eq_left hT] using
      (norm_qfbCurrentOccupation_le (qfbBackwardBracketDensity U V)
        q.1 start T q.2 hE)
  have hRnonneg : 0 ≤ ∫ q : (Environment × GridOffset U) × QuenchedSpace,
      (qfbBackwardResidual U V q.1 start T q.2) ^ 2
      ∂tiledAugmentedQuenchedLaw D U start :=
    integral_nonneg fun q => sq_nonneg _
  have hOnonneg : 0 ≤ ∫ q : (Environment × GridOffset U) × QuenchedSpace,
      qfbCurrentOccupation U (qfbBackwardBracketDensity U V) q.1 start T q.2
      ∂tiledAugmentedQuenchedLaw D U start :=
    integral_nonneg fun q => zeroAssembly_qfbBackwardBracketOccupation_nonneg
      V q.1 start T q.2
  apply (ENNReal.ofReal_eq_ofReal_iff hRnonneg hOnonneg).mp
  calc
    ENNReal.ofReal (∫ q : (Environment × GridOffset U) × QuenchedSpace,
        (qfbBackwardResidual U V q.1 start T q.2) ^ 2
        ∂tiledAugmentedQuenchedLaw D U start) =
        ∫⁻ q : (Environment × GridOffset U) × QuenchedSpace,
          ENNReal.ofReal ((qfbBackwardResidual U V q.1 start T q.2) ^ 2)
          ∂tiledAugmentedQuenchedLaw D U start :=
      ofReal_integral_eq_lintegral_ofReal hRint
        (Eventually.of_forall fun q => sq_nonneg _)
    _ = ∫⁻ q : (Environment × GridOffset U) × QuenchedSpace,
        ENNReal.ofReal (qfbCurrentOccupation U (qfbBackwardBracketDensity U V)
          q.1 start T q.2) ∂tiledAugmentedQuenchedLaw D U start :=
      lintegral_qfbBackwardResidual_sq_eq_backwardBracket_zeroAssembly
        D U V hV hB hE start hT
    _ = ENNReal.ofReal (∫ q : (Environment × GridOffset U) × QuenchedSpace,
        qfbCurrentOccupation U (qfbBackwardBracketDensity U V) q.1 start T q.2
        ∂tiledAugmentedQuenchedLaw D U start) :=
      (ofReal_integral_eq_lintegral_ofReal hOint
        (Eventually.of_forall fun q =>
          zeroAssembly_qfbBackwardBracketOccupation_nonneg V q.1 start T q.2)).symm

/-- The literal Gate A comparison is an exact equality for every bounded
measurable current and nonnegative horizon. -/
theorem integral_qfbBackwardResidual_sq_eq_annealedOccupation
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B E : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (hE : ∀ a, ‖qfbBackwardBracketDensity U V a‖ ≤ E)
    (start : Lattice) {T : ℝ} (hT : 0 ≤ T) :
    (∫ q : (Environment × GridOffset U) × QuenchedSpace,
      (qfbBackwardResidual U V q.1 start T q.2) ^ 2
      ∂tiledAugmentedQuenchedLaw D U start) =
    (tiledAnnealedOccupation D U (fun a =>
      (qfbBackwardBracketDensity U V a : ℂ)) start T).re := by
  calc
    (∫ q : (Environment × GridOffset U) × QuenchedSpace,
        (qfbBackwardResidual U V q.1 start T q.2) ^ 2
        ∂tiledAugmentedQuenchedLaw D U start) =
        ∫ q : (Environment × GridOffset U) × QuenchedSpace,
          qfbCurrentOccupation U (qfbBackwardBracketDensity U V) q.1 start T q.2
          ∂tiledAugmentedQuenchedLaw D U start :=
      integral_qfbBackwardResidual_sq_eq_bracketOccupation_zeroAssembly
        D U V hV hB hE start hT
    _ = _ := integral_qfbForwardBracketOccupation_annealed D U
      (qfbBackwardBracketDensity U V) (measurable_qfbBackwardBracketDensity V hV)
      hE start hT

/-- Exact Gate A comparison specialized to the literal square-ice current. -/
theorem integral_qfbBackwardResidual_sq_tiled_eq_annealedOccupation
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (start : Lattice) {T : ℝ} (hT : 0 ≤ T) :
    (∫ q : (Environment × GridOffset U) × QuenchedSpace,
      (qfbBackwardResidual U (tiledArrowWeightedOriginCurrent G U ν hν P)
        q.1 start T q.2) ^ 2 ∂tiledAugmentedQuenchedLaw D U start) =
    (tiledAnnealedOccupation D U (fun a =>
      (qfbBackwardBracketDensity U
        (tiledArrowWeightedOriginCurrent G U ν hν P) a : ℂ)) start T).re := by
  obtain ⟨B, hB⟩ := exists_tiledArrowWeightedOriginCurrent_common_bound G U ν hν P
  obtain ⟨E, _hf, hEb⟩ := exists_qfbBracketDensity_tiled_bound G U ν hν P
  have hEr : ∀ a, ‖qfbBackwardBracketDensity U
      (tiledArrowWeightedOriginCurrent G U ν hν P) a‖ ≤ E := by
    intro a
    simpa only [Complex.norm_real] using hEb a
  exact integral_qfbBackwardResidual_sq_eq_annealedOccupation D U
    (tiledArrowWeightedOriginCurrent G U ν hν P)
    (measurable_tiledArrowWeightedOriginCurrent G U ν hν P) hB hEr start hT

/-- Terminal `8*T` estimate with no remaining backward-comparison premise. -/
theorem integral_tiledDivergenceCurrent_sq_le_eight_backwardExact
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (start : Lattice) {T : ℝ} (hT : 0 ≤ T) :
    (∫ q : (Environment × GridOffset U) × QuenchedSpace,
      (tiledQuenchedDivergenceCurrentIntegral G U ν hν P q.1 start T q.2) ^ 2
      ∂tiledAugmentedQuenchedLaw D U start) ≤
        8 * T * ∫ a, qfbCurrentSquaredNorm
          (tiledArrowWeightedOriginCurrent G U ν hν P) a ∂jointLaw D U := by
  exact integral_tiledDivergenceCurrent_sq_le_eight_of_backwardResidualBracket
    D G U ν hν P start hT
    (integral_qfbBackwardResidual_sq_tiled_eq_annealedOccupation
      D G U ν hν P start hT).le

/-- Exact changing-square `400*(2^n*m)*(N n)^2*sCell n^8` interface, with the
original start, positivity, mass, cell-bound, and coordinate normalization. -/
theorem dyadic_tiledDivergenceCurrent_hcur_coordinateDatum_backwardExact
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (i : Axis) (sCell : ℕ → ℝ) (C : ℝ)
    (hC : ∀ n (ω : Environment) (x : Lattice), |(G n).data.toFun ω x| ≤ C)
    (hsMass : ∀ n, max 1 (ν n)⁻¹ ≤ sCell n)
    (hsC : ∀ n, 2 * C ≤ sCell n) (start : Lattice) {m : ℝ} (hm : 0 ≤ m) :
    ∀ n, (∫ q : (Environment × GridOffset (squareRect (N n) (hN n))) × QuenchedSpace,
      (tiledQuenchedDivergenceCurrentIntegral (G n) (squareRect (N n) (hN n))
        (ν n) (hν n) (coordinateDatum i (sCell n • EuclideanSpace.single i (1 : ℝ)))
        q.1 start ((2 : ℝ) ^ n * m) q.2) ^ 2
      ∂tiledAugmentedQuenchedLaw D (squareRect (N n) (hN n)) start) ≤
        400 * ((2 : ℝ) ^ n * m) * (N n : ℝ) ^ 2 * sCell n ^ 8 := by
  have hTn (n : ℕ) : 0 ≤ (2 : ℝ) ^ n * m := mul_nonneg (by positivity) hm
  apply dyadic_tiledDivergenceCurrent_hcur_coordinateDatum_of_backwardResidualBracket
    D G N hN ν hν i sCell C hC hsMass hsC start hm
  intro n
  exact (integral_qfbBackwardResidual_sq_tiled_eq_annealedOccupation
    D (G n) (squareRect (N n) (hN n)) (ν n) (hν n)
    (coordinateDatum i (sCell n • EuclideanSpace.single i (1 : ℝ))) start (hTn n)).le

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
