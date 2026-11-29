/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.TiledCorrectorBackwardResidualAdjointPrefix
import SquareIce.Probability.TiledCorrectorBackwardLabelledRealTimeReversal

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# Common start-zero encoding of the zero-count stratum

The no-jump stratum is transported at the level of arbitrary measurable state
observables. The unchanged clock supplies the same no-jump mass on the original
and adjoint sides, while stationarity identifies the original
`jointTranslate U start a` state with the start-zero adjoint fibre at `a`.
Choices are integrated by the independent quenched product law. The residual
square and bracket occupation are transported separately; no zero-count
second-moment/bracket identity is asserted on either side.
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

/-- Count events on the actual quenched trajectory are measurable. -/
theorem zeroAssembly_measurableSet_quenched_realizedCount_eq (T : ℝ) (n : ℕ) :
    MeasurableSet {z : QuenchedSpace | (realizedJumpClock z.1).count T = n} := by
  have hc : Measurable (fun z : QuenchedSpace => (realizedJumpClock z.1).count T) := by
    rw [show (fun z : QuenchedSpace => (realizedJumpClock z.1).count T) =
        (fun z => ClockBridge.realizedCount z.1 (Real.toNNReal T)) by
      funext z
      exact ClockBridge.realizedRealCount_eq_toNNReal z.1 T]
    exact (ContinuousNaturalFiltration.measurable_realizedCount (Real.toNNReal T)).comp
      measurable_fst
  exact hc (measurableSet_singleton n)

/-- Count events on the bare exponential clock are measurable. -/
theorem zeroAssembly_measurableSet_rateTwo_realizedCount_eq (T : ℝ) (n : ℕ) :
    MeasurableSet {g : RateTwoClockSpace | (realizedJumpClock g).count T = n} := by
  have hc : Measurable (fun g : RateTwoClockSpace => (realizedJumpClock g).count T) := by
    rw [show (fun g : RateTwoClockSpace => (realizedJumpClock g).count T) =
        (fun g => ClockBridge.realizedCount g (Real.toNNReal T)) by
      funext g
      exact ClockBridge.realizedRealCount_eq_toNNReal g T]
    exact ContinuousNaturalFiltration.measurable_realizedCount (Real.toNNReal T)
  exact hc (measurableSet_singleton n)

/-- The literal realized count is jointly measurable on the augmented path. -/
theorem zeroAssembly_measurable_augmented_realizedCount (U : Rect) (T : ℝ) :
    Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      (realizedJumpClock q.2.1).count T) := by
  rw [show (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      (realizedJumpClock q.2.1).count T) =
      (fun q => ClockBridge.realizedCount q.2.1 (Real.toNNReal T)) by
    funext q
    exact ClockBridge.realizedRealCount_eq_toNNReal q.2.1 T]
  exact (ContinuousNaturalFiltration.measurable_realizedCount (Real.toNNReal T)).comp
    (measurable_fst.comp measurable_snd)

/-- A constant integrand on a quenched count stratum factors through the bare
clock marginal. All independent choices have been integrated, not discarded
by an assumed choice law reversal. -/
theorem zeroAssembly_lintegral_independentQuenchedLaw_count_const
    (ω : Environment) (start : Lattice) (T : ℝ) (n : ℕ) (c : ℝ≥0∞) :
    (∫⁻ _z in {z | (realizedJumpClock z.1).count T = n}, c
      ∂independentQuenchedLaw ω start) =
      c * (rateTwoGapLaw.restrict {g | (realizedJumpClock g).count T = n}) Set.univ := by
  have hmass : (independentQuenchedLaw ω start).restrict
      {z | (realizedJumpClock z.1).count T = n} Set.univ =
      (rateTwoGapLaw.restrict {g | (realizedJumpClock g).count T = n}) Set.univ := by
    rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ]
    have hpre : {z : QuenchedSpace | (realizedJumpClock z.1).count T = n} =
        Prod.fst ⁻¹' {g : RateTwoClockSpace | (realizedJumpClock g).count T = n} := rfl
    rw [hpre, ← Measure.map_apply measurable_fst
      (zeroAssembly_measurableSet_rateTwo_realizedCount_eq T n)]
    exact congrArg (fun μ : Measure RateTwoClockSpace => μ _)
      (fst_independentQuenchedLaw ω start)
  rw [lintegral_const, hmass]

/-- Common start-zero form of every state-only no-jump observable. -/
theorem lintegral_zeroCount_state_eq_startZeroAdjoint
    (D : StationaryModel) (U : Rect) (start : Lattice) (T : ℝ)
    (F : (Environment × GridOffset U) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ q in {q | (realizedJumpClock q.2.1).count T = 0},
      F (jointTranslate U start q.1) ∂tiledAugmentedQuenchedLaw D U start) =
    ∫⁻ a, ∫⁻ _z in {z | (realizedJumpClock z.1).count T = 0}, F a
      ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
  let A : Set ((Environment × GridOffset U) × QuenchedSpace) :=
    {q | (realizedJumpClock q.2.1).count T = 0}
  have hA : MeasurableSet A := (zeroAssembly_measurable_augmented_realizedCount U T)
    (measurableSet_singleton 0)
  have hInd : Measurable (A.indicator (fun q => F (jointTranslate U start q.1))) :=
    (hF.comp ((measurable_jointTranslate_uncurry U).comp
      (measurable_fst.prodMk measurable_const))).indicator hA
  calc
    (∫⁻ q in {q | (realizedJumpClock q.2.1).count T = 0},
        F (jointTranslate U start q.1) ∂tiledAugmentedQuenchedLaw D U start) =
        ∫⁻ q, A.indicator (fun q => F (jointTranslate U start q.1)) q
          ∂tiledAugmentedQuenchedLaw D U start := (lintegral_indicator hA _).symm
    _ = ∫⁻ a, ∫⁻ z, A.indicator (fun q => F (jointTranslate U start q.1)) (a, z)
        ∂independentQuenchedLaw a.1 start ∂jointLaw D U := by
      rw [tiledAugmentedQuenchedLaw, Measure.lintegral_compProd hInd]
      simp_rw [tiledAugmentedQuenchedKernel_apply]
    _ = ∫⁻ a, F (jointTranslate U start a) *
        (rateTwoGapLaw.restrict {g : RateTwoClockSpace |
          (realizedJumpClock g).count T = 0}) Set.univ ∂jointLaw D U := by
      apply lintegral_congr
      intro a
      change (∫⁻ z, {z : QuenchedSpace | (realizedJumpClock z.1).count T = 0}.indicator
        (fun _ => F (jointTranslate U start a)) z ∂independentQuenchedLaw a.1 start) = _
      rw [lintegral_indicator (zeroAssembly_measurableSet_quenched_realizedCount_eq T 0),
        zeroAssembly_lintegral_independentQuenchedLaw_count_const]
    _ = ∫⁻ a, F a * (rateTwoGapLaw.restrict
        {g : RateTwoClockSpace | (realizedJumpClock g).count T = 0}) Set.univ
        ∂jointLaw D U := by
      exact (measurePreserving_jointTranslate D U start).lintegral_comp
        (hF.mul measurable_const)
    _ = ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count T = 0}, F a
        ∂independentQuenchedLaw (SquareIce.reverse a.1) 0 ∂jointLaw D U := by
      apply lintegral_congr
      intro a
      rw [zeroAssembly_lintegral_independentQuenchedLaw_count_const]
    _ = _ := by
      simp_rw [← qfbAdjointClockSkeletonLaw_eq_independent_reverse U]

/-- The zero-count residual squares agree after the common start-zero change
of variables. This uses only the exact no-jump formulas on the two sides. -/
theorem lintegral_zeroCount_backwardResidualSq_eq_startZeroAdjoint
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) (start : Lattice) {T : ℝ} (hT : 0 ≤ T) :
    (∫⁻ q in {q | (realizedJumpClock q.2.1).count T = 0},
      ENNReal.ofReal ((qfbBackwardResidual U V q.1 start T q.2) ^ 2)
      ∂tiledAugmentedQuenchedLaw D U start) =
    ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count T = 0},
      ENNReal.ofReal ((qfbAdjointResidual U V a 0 T z) ^ 2)
      ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
  let F : (Environment × GridOffset U) → ℝ≥0∞ := fun a =>
    ENNReal.ofReal ((T * qfbBackwardCompensator U V a) ^ 2)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp
    ((measurable_const.mul (measurable_qfbBackwardCompensator V hV)).pow_const 2)
  have hA : MeasurableSet {q : (Environment × GridOffset U) × QuenchedSpace |
      (realizedJumpClock q.2.1).count T = 0} :=
    (zeroAssembly_measurable_augmented_realizedCount U T) (measurableSet_singleton 0)
  calc
    (∫⁻ q in {q | (realizedJumpClock q.2.1).count T = 0},
        ENNReal.ofReal ((qfbBackwardResidual U V q.1 start T q.2) ^ 2)
        ∂tiledAugmentedQuenchedLaw D U start) =
        ∫⁻ q in {q | (realizedJumpClock q.2.1).count T = 0},
          F (jointTranslate U start q.1) ∂tiledAugmentedQuenchedLaw D U start := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hA] with q hq
      rw [qfbBackwardResidual_count_zero U V q.1 start q.2 hT hq]
      simp only [F, neg_sq]
    _ = ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count T = 0}, F a
        ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U :=
      lintegral_zeroCount_state_eq_startZeroAdjoint D U start T F hF
    _ = _ := by
      apply lintegral_congr
      intro a
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem
        (zeroAssembly_measurableSet_quenched_realizedCount_eq T 0)] with z hz
      rw [qfbAdjointResidual_of_count_zero U V a 0 z hT hz]
      simp only [F, neg_sq, jointTranslate_zero]

/-- The zero-count bracket occupations agree by the same change of variables;
this is independent of the residual-square transport above. -/
theorem lintegral_zeroCount_backwardBracket_eq_startZeroAdjoint
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) (start : Lattice) {T : ℝ} (hT : 0 ≤ T) :
    (∫⁻ q in {q | (realizedJumpClock q.2.1).count T = 0},
      ENNReal.ofReal (qfbCurrentOccupation U (qfbBackwardBracketDensity U V)
        q.1 start T q.2) ∂tiledAugmentedQuenchedLaw D U start) =
    ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count T = 0},
      ENNReal.ofReal (qfbCurrentOccupation U (qfbBackwardBracketDensity U V)
        a 0 T z) ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
  let F : (Environment × GridOffset U) → ℝ≥0∞ := fun a =>
    ENNReal.ofReal (T * qfbBackwardBracketDensity U V a)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp
    (measurable_const.mul (measurable_qfbBackwardBracketDensity V hV))
  have hA : MeasurableSet {q : (Environment × GridOffset U) × QuenchedSpace |
      (realizedJumpClock q.2.1).count T = 0} :=
    (zeroAssembly_measurable_augmented_realizedCount U T) (measurableSet_singleton 0)
  calc
    (∫⁻ q in {q | (realizedJumpClock q.2.1).count T = 0},
        ENNReal.ofReal (qfbCurrentOccupation U (qfbBackwardBracketDensity U V)
          q.1 start T q.2) ∂tiledAugmentedQuenchedLaw D U start) =
        ∫⁻ q in {q | (realizedJumpClock q.2.1).count T = 0},
          F (jointTranslate U start q.1) ∂tiledAugmentedQuenchedLaw D U start := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hA] with q hq
      rw [qfbBackwardBracketOccupation_of_count_zero U V q.1 start q.2 hT hq]
    _ = ∫⁻ a, ∫⁻ z in {z | (realizedJumpClock z.1).count T = 0}, F a
        ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U :=
      lintegral_zeroCount_state_eq_startZeroAdjoint D U start T F hF
    _ = _ := by
      apply lintegral_congr
      intro a
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem
        (zeroAssembly_measurableSet_quenched_realizedCount_eq T 0)] with z hz
      rw [qfbBackwardBracketOccupation_of_count_zero U V a 0 z hT hz]
      simp only [F, jointTranslate_zero]

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
