/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.Current.ForwardResidualOccupation

set_option autoImplicit false

/-!
# Annealed normalization of the forward qfb occupation

This module identifies the expectation of the actual fixed-time qfb bracket
occupation with the real part of `tiledAnnealedOccupation`.  The proof uses the
canonical count/skeleton common-space law, joint arrival-indicator
measurability, Fubini, and the existing tiled stationarity theorem; it does not
change the clock, substitute a count law for the original path, or introduce an
occupation premise.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.RealizedTrajectory.Canonical
open SquareIce.FixedTimePoisson
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

/-- Actual realized-clock state on a path/time pair. -/
def qfbRealizedTimeState {U : Rect} (a : Environment × GridOffset U)
    (start : Lattice) (zt : QuenchedSpace × ℝ) : Environment × GridOffset U :=
  tiledSkeletonState U a start zt.1.2 ((realizedJumpClock zt.1.1).count zt.2)

/-- Canonical `Set.ncard` clock state on the same path/time pair. -/
def qfbCanonicalTimeState {U : Rect} (a : Environment × GridOffset U)
    (start : Lattice) (zt : QuenchedSpace × ℝ) : Environment × GridOffset U :=
  tiledSkeletonState U a start zt.1.2 (realCount zt.1.1 zt.2)

/-- Joint path/time measurability of the canonical arrival count, from its
literal `ncard` of arrival indicators. -/
lemma measurable_realCount_pathTime :
    Measurable (fun zt : QuenchedSpace × ℝ => realCount zt.1.1 zt.2) := by
  unfold realCount SquareIce.FixedTimePoisson.count
  apply measurable_ncard.comp
  apply MeasurableEquiv.setOfPred.measurable.comp
  apply measurable_pi_lambda
  intro n
  have hA : Measurable (fun zt : QuenchedSpace × ℝ =>
      SquareIce.FixedTimePoisson.arrivalTime canonicalGap (n + 1) zt.1.1) :=
    (measurable_arrivalTime (n + 1)).comp (measurable_fst.comp measurable_fst)
  have ht : Measurable (fun zt : QuenchedSpace × ℝ =>
      ((Real.toNNReal zt.2 : ℝ≥0) : ℝ)) :=
    measurable_coe_nnreal_real.comp (measurable_real_toNNReal.comp measurable_snd)
  exact measurableSet_setOfPred.mp (measurableSet_le hA ht)

/-- Joint path/time measurability of the canonical tiled state. -/
lemma measurable_qfbCanonicalTimeState {U : Rect} (a : Environment × GridOffset U)
    (start : Lattice) : Measurable (qfbCanonicalTimeState a start) := by
  let Y : (QuenchedSpace × ℝ) × ℕ → Environment × GridOffset U := fun ztn =>
    tiledSkeletonState U a start ztn.1.1.2 ztn.2
  have hY : Measurable Y := by
    apply measurable_from_prod_countable_left
    intro n
    have hpair : Measurable (fun x : QuenchedSpace × ℝ => x.1.2) :=
      measurable_snd.comp measurable_fst
    exact (measurable_tiledSkeletonProcess_at U a start n).comp hpair
  exact hY.comp (measurable_id.prodMk measurable_realCount_pathTime)

/-- The good gap fibre under the annealed augmented quenched law. -/
lemma ae_goodRateTwoGaps_tiledAugmentedQuenchedLaw
    (D : StationaryModel) (U : Rect) (start : Lattice) :
    ∀ᵐ q ∂tiledAugmentedQuenchedLaw D U start, GoodRateTwoGaps q.2.1 := by
  apply Measure.ae_compProd_of_ae_ae (measurable_snd measurableSet_goodClock)
  filter_upwards with a
  rw [tiledAugmentedQuenchedKernel_apply]
  exact ae_goodRateTwoGaps_independentQuenchedLaw a.1 start

/-- Canonical and realized states agree on one product-full-measure set valid
simultaneously at every time. -/
lemma qfbRealizedTimeState_ae_eq_canonical
    (D : StationaryModel) (U : Rect) (start : Lattice) (T : ℝ)
    (Φ : Environment × GridOffset U → ℝ) :
    (fun qt : ((Environment × GridOffset U) × QuenchedSpace) × ℝ =>
      Φ (qfbRealizedTimeState qt.1.1 start (qt.1.2, qt.2))) =ᵐ[
        (tiledAugmentedQuenchedLaw D U start).prod (volume.restrict (Set.Ioc 0 T))]
    fun qt => Φ (qfbCanonicalTimeState qt.1.1 start (qt.1.2, qt.2)) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_goodRateTwoGaps_tiledAugmentedQuenchedLaw D U start)] with qt hg
  unfold qfbRealizedTimeState qfbCanonicalTimeState realCount
  rw [ClockBridge.canonicalCount_eq_realizedCount_of_good _ hg,
    ← ClockBridge.realizedRealCount_eq_toNNReal]
  rfl

/-- Fixed-time common-space expectation of the canonical tiled state.  This is
an exact Bochner-integral change of variables, not just a marginal count law. -/
lemma integral_qfbCanonicalTimeState_expectation {U : Rect}
    (Φ : Environment × GridOffset U → ℝ) (hΦ : Measurable Φ)
    (a : Environment × GridOffset U) (start : Lattice) (t : ℝ) (ht : 0 ≤ t) :
    (∫ z, Φ (qfbCanonicalTimeState a start (z, t))
      ∂independentQuenchedLaw a.1 start) =
    (tiledTimeExpectation U (fun a => (Φ a : ℂ)) a start t ht).re := by
  let P := independentQuenchedLaw a.1 start
  let Φc : Environment × GridOffset U → ℂ := fun a => (Φ a : ℂ)
  have hΦc : Measurable Φc := Complex.measurable_ofReal.comp hΦ
  have hm : Measurable (countSkeletonAt realCount t) :=
    measurable_countSkeletonAt realCount t (measurable_realCount t)
  have hstate : Measurable (fun q : ℕ × (ℕ → Choice) =>
      tiledClockSkeletonState U a start q) :=
    (measurable_tiledClockSkeletonState_uncurry U start).comp
      (measurable_const.prodMk measurable_id)
  have hc : (∫ z, (Φ (qfbCanonicalTimeState a start (z, t)) : ℂ) ∂P) =
      tiledTimeExpectation U Φc a start t ht := by
    unfold tiledTimeExpectation
    calc
      _ = ∫ q, Φc (tiledClockSkeletonState U a start q)
          ∂P.map (countSkeletonAt realCount t) := by
        symm
        exact integral_map hm.aemeasurable (hΦc.comp hstate).aestronglyMeasurable
      _ = _ := by rw [map_independentQuenchedLaw_realCountSkeletonAt a.1 start t ht]
  have hr := congrArg Complex.re hc
  simpa only [integral_complex_ofReal, Complex.ofReal_re] using hr

/-- Joint augmented-cell/path/time measurability of the canonical state. -/
lemma measurable_qfbCanonicalTimeState_augmented (U : Rect) (start : Lattice) :
    Measurable (fun qt : ((Environment × GridOffset U) × QuenchedSpace) × ℝ =>
      qfbCanonicalTimeState qt.1.1 start (qt.1.2, qt.2)) := by
  let Y : (((Environment × GridOffset U) × QuenchedSpace) × ℝ) × ℕ →
      Environment × GridOffset U := fun qn =>
    tiledSkeletonState U qn.1.1.1 start qn.1.1.2.2 qn.2
  have hY : Measurable Y := by
    apply measurable_from_prod_countable_left
    intro n
    have hpair : Measurable (fun q : ((Environment × GridOffset U) × QuenchedSpace) × ℝ =>
        (q.1.1, q.1.2.2)) :=
      (measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_fst))
    exact (measurable_tiledSkeletonState_uncurry U start n).comp hpair
  have hclock : Measurable (fun q : ((Environment × GridOffset U) × QuenchedSpace) × ℝ =>
      realCount q.1.2.1 q.2) := by
    change Measurable ((fun zt : QuenchedSpace × ℝ => realCount zt.1.1 zt.2) ∘
      (fun q : ((Environment × GridOffset U) × QuenchedSpace) × ℝ => (q.1.2, q.2)))
    have hzt : Measurable (fun q : ((Environment × GridOffset U) × QuenchedSpace) × ℝ =>
        ((q.1.2, q.2) : QuenchedSpace × ℝ)) :=
      (measurable_snd.comp measurable_fst).prodMk measurable_snd
    exact measurable_realCount_pathTime.comp hzt
  exact hY.comp (measurable_id.prodMk hclock)

/-- Bounded canonical state occupands are product integrable on a finite time
window, without any truncation of the skeleton path. -/
lemma integrable_qfbCanonicalTimeState_product
    (D : StationaryModel) (U : Rect) (start : Lattice) (T : ℝ)
    (Φ : Environment × GridOffset U → ℝ) (hΦ : Measurable Φ)
    {B : ℝ} (hB : ∀ a, ‖Φ a‖ ≤ B) :
    Integrable (fun qt : ((Environment × GridOffset U) × QuenchedSpace) × ℝ =>
      Φ (qfbCanonicalTimeState qt.1.1 start (qt.1.2, qt.2)))
      ((tiledAugmentedQuenchedLaw D U start).prod (volume.restrict (Set.Ioc 0 T))) := by
  apply Integrable.of_bound
    (hΦ.comp (measurable_qfbCanonicalTimeState_augmented U start)).aestronglyMeasurable B
  filter_upwards with qt
  exact hB _

/-- **Annealed fixed-time qfb physical occupation.** The left side is the
literal occupation on the realized clock.  The right side is the existing
annealed time expectation; no stationary replacement is made pathwise. -/
theorem integral_qfbForwardBracketOccupation_annealed
    (D : StationaryModel) (U : Rect)
    (Φ : Environment × GridOffset U → ℝ) (hΦ : Measurable Φ)
    {B : ℝ} (hB : ∀ a, ‖Φ a‖ ≤ B) (start : Lattice) {T : ℝ} (hT : 0 ≤ T) :
    (∫ q : (Environment × GridOffset U) × QuenchedSpace,
      qfbCurrentOccupation U Φ q.1 start T q.2 ∂tiledAugmentedQuenchedLaw D U start) =
    (tiledAnnealedOccupation D U (fun a => (Φ a : ℂ)) start T).re := by
  let μ := tiledAugmentedQuenchedLaw D U start
  let ν := volume.restrict (Set.Ioc 0 T)
  let Φc : Environment × GridOffset U → ℂ := fun a => (Φ a : ℂ)
  have hΦc : Measurable Φc := Complex.measurable_ofReal.comp hΦ
  have hBc : ∀ a, ‖Φc a‖ ≤ B := by
    intro a
    simpa only [Φc, Complex.norm_real] using hB a
  have hIntC := integrable_qfbCanonicalTimeState_product D U start T Φ hΦ hB
  have hEq := qfbRealizedTimeState_ae_eq_canonical D U start T Φ
  have hIntR : Integrable (fun qt : ((Environment × GridOffset U) × QuenchedSpace) × ℝ =>
      Φ (qfbRealizedTimeState qt.1.1 start (qt.1.2, qt.2))) (μ.prod ν) := by
    exact hIntC.congr hEq.symm
  have htime (t : ℝ) : Integrable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      Φ (qfbCanonicalTimeState q.1 start (q.2, t))) μ := by
    have hm : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
        qfbCanonicalTimeState q.1 start (q.2, t)) := by
      have hpair : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
          ((q, t) : ((Environment × GridOffset U) × QuenchedSpace) × ℝ)) :=
        measurable_id.prodMk measurable_const
      exact (measurable_qfbCanonicalTimeState_augmented U start).comp hpair
    exact Integrable.of_bound (hΦ.comp hm).aestronglyMeasurable B
      (ae_of_all _ (fun q => hB _))
  calc
    _ = ∫ q : (Environment × GridOffset U) × QuenchedSpace,
        (∫ t, Φ (qfbRealizedTimeState q.1 start (q.2, t)) ∂ν) ∂μ := by
      dsimp only [μ, ν, qfbCurrentOccupation]
      rfl
    _ = ∫ qt : ((Environment × GridOffset U) × QuenchedSpace) × ℝ,
        Φ (qfbRealizedTimeState qt.1.1 start (qt.1.2, qt.2)) ∂(μ.prod ν) :=
      (integral_prod _ hIntR).symm
    _ = ∫ qt : ((Environment × GridOffset U) × QuenchedSpace) × ℝ,
        Φ (qfbCanonicalTimeState qt.1.1 start (qt.1.2, qt.2)) ∂(μ.prod ν) :=
      integral_congr_ae hEq
    _ = ∫ q : (Environment × GridOffset U) × QuenchedSpace,
        (∫ t, Φ (qfbCanonicalTimeState q.1 start (q.2, t)) ∂ν) ∂μ :=
      integral_prod _ hIntC
    _ = ∫ t, ∫ q : (Environment × GridOffset U) × QuenchedSpace,
        Φ (qfbCanonicalTimeState q.1 start (q.2, t)) ∂μ ∂ν :=
      integral_integral_swap hIntC
    _ = ∫ _t in Set.Ioc 0 T, ∫ a, Φ a ∂jointLaw D U := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 ≤ t := ht.1.le
      change (∫ q : (Environment × GridOffset U) × QuenchedSpace,
        Φ (qfbCanonicalTimeState q.1 start (q.2, t))
          ∂tiledAugmentedQuenchedLaw D U start) = _
      rw [tiledAugmentedQuenchedLaw, Measure.integral_compProd (htime t)]
      simp_rw [tiledAugmentedQuenchedKernel_apply]
      calc
        _ = ∫ a, (tiledTimeExpectation U Φc a start t ht0).re ∂jointLaw D U := by
          apply integral_congr_ae
          filter_upwards with a
          exact integral_qfbCanonicalTimeState_expectation Φ hΦ a start t ht0
        _ = (∫ a, tiledTimeExpectation U Φc a start t ht0 ∂jointLaw D U).re :=
          integral_re (integrable_tiledTimeExpectation D U Φc hΦc hBc start t ht0)
        _ = _ := by
          rw [annealed_tiledTimeExpectation_stationarity D U Φc hΦc hBc start t ht0]
          simp only [Φc, integral_complex_ofReal, Complex.ofReal_re]
    _ = T * ∫ a, Φ a ∂jointLaw D U := by
      simp [Real.volume_real_Ioc, max_eq_left hT, smul_eq_mul]
    _ = (tiledAnnealedOccupation D U Φc start T).re := by
      rw [tiledAnnealedOccupation_eq D U Φc hΦc hBc start T]
      simp [Φc, RCLike.real_smul_eq_coe_mul, integral_complex_ofReal, Complex.mul_re]

/-- The forward residual at time zero is literally zero, including its clock
count and occupation terms. -/
lemma qfbForwardResidual_apply_zero {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (z : QuenchedSpace) :
    qfbForwardResidual U V a start 0 z = 0 := by
  have hc : (realizedJumpClock z.1).count 0 = 0 :=
    ((realizedJumpClock z.1).count_eq_zero_iff 0).2 (realizedJumpClock z.1).first_pos
  simp [qfbForwardResidual, qfbSignedJumpSum, qfbCurrentOccupation, hc]

/-- **Annealed forward residual/bracket identity.** This is the exact forward
comparison used by `hcur`; its right side is not a first-arrival surrogate. -/
theorem integral_qfbForwardResidual_sq_annealed
    (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hVm : ∀ i, Measurable (V i)) {B E : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B)
    (hE : ∀ a, ‖qfbForwardBracketDensity U V a‖ ≤ E)
    (start : Lattice) {T : ℝ} (hT : 0 ≤ T) :
    (∫ q : (Environment × GridOffset U) × QuenchedSpace,
      (qfbForwardResidual U V q.1 start T q.2) ^ 2
        ∂tiledAugmentedQuenchedLaw D U start) =
    (tiledAnnealedOccupation D U (fun a =>
      (qfbForwardBracketDensity U V a : ℂ)) start T).re := by
  by_cases hzero : T = 0
  · subst T
    simp [qfbForwardResidual_apply_zero, tiledAnnealedOccupation]
  · have hpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hzero)
    let s : ℝ≥0 := ⟨T, hT⟩
    have hs : 0 < s := hpos
    have hXi := integrable_qfbForwardResidual_sq_compProd D V hVm hB start hT
    have hΦm : Measurable (qfbForwardBracketDensity U V) :=
      measurable_qfbForwardBracketDensity V hVm
    have hOm : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
        qfbCurrentOccupation U (qfbForwardBracketDensity U V) q.1 start T q.2) :=
      measurable_qfbCurrentOccupation (qfbForwardBracketDensity U V) hΦm start hT
    have hOi : Integrable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
        qfbCurrentOccupation U (qfbForwardBracketDensity U V) q.1 start T q.2)
        (tiledAugmentedQuenchedLaw D U start) := by
      apply Integrable.of_bound hOm.aestronglyMeasurable (4 * B ^ 2 * T)
      filter_upwards with q
      have h := norm_qfbCurrentOccupation_le (qfbForwardBracketDensity U V)
        q.1 start T q.2 (norm_qfbForwardBracketDensity_le V hB)
      rw [max_eq_left hT] at h
      exact h
    calc
      _ = ∫ a : Environment × GridOffset U,
          ∫ z, (qfbForwardResidual U V a start T z) ^ 2
            ∂independentQuenchedLaw a.1 start ∂jointLaw D U := by
        rw [tiledAugmentedQuenchedLaw, Measure.integral_compProd hXi]
        simp_rw [tiledAugmentedQuenchedKernel_apply]
      _ = ∫ a : Environment × GridOffset U,
          ∫ z, qfbCurrentOccupation U (qfbForwardBracketDensity U V) a start T z
            ∂independentQuenchedLaw a.1 start ∂jointLaw D U := by
        apply integral_congr_ae
        filter_upwards with a
        simpa only [show (s : ℝ) = T from rfl] using
          integral_qfbForwardResidual_sq_eq_occupation V hB a start hs
      _ = ∫ q : (Environment × GridOffset U) × QuenchedSpace,
          qfbCurrentOccupation U (qfbForwardBracketDensity U V) q.1 start T q.2
            ∂tiledAugmentedQuenchedLaw D U start := by
        rw [tiledAugmentedQuenchedLaw, Measure.integral_compProd hOi]
        simp_rw [tiledAugmentedQuenchedKernel_apply]
      _ = _ := integral_qfbForwardBracketOccupation_annealed D U
        (qfbForwardBracketDensity U V) hΦm hE start hT

/-- The literal tiled forward residual satisfies the exact annealed occupation
identity required by the terminal forward/backward current estimate. -/
theorem integral_qfbForwardResidual_sq_tiled_eq_bracketOccupation
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (start : Lattice) {T : ℝ} (hT : 0 ≤ T) :
    (∫ q : (Environment × GridOffset U) × QuenchedSpace,
      (qfbForwardResidual U (tiledArrowWeightedOriginCurrent G U ν hν P)
        q.1 start T q.2) ^ 2 ∂tiledAugmentedQuenchedLaw D U start) =
    (tiledAnnealedOccupation D U (fun a =>
      (qfbForwardBracketDensity U
        (tiledArrowWeightedOriginCurrent G U ν hν P) a : ℂ)) start T).re := by
  obtain ⟨B, hB⟩ := exists_tiledArrowWeightedOriginCurrent_common_bound G U ν hν P
  obtain ⟨E, hE, _⟩ := exists_qfbBracketDensity_tiled_bound G U ν hν P
  have hEr : ∀ a, ‖qfbForwardBracketDensity U
      (tiledArrowWeightedOriginCurrent G U ν hν P) a‖ ≤ E := by
    intro a
    simpa only [Complex.norm_real] using hE a
  exact integral_qfbForwardResidual_sq_annealed D U
    (tiledArrowWeightedOriginCurrent G U ν hν P)
    (measurable_tiledArrowWeightedOriginCurrent G U ν hν P) hB hEr start hT

/-- Terminal `hcur` reduction with the forward comparison now proved and only
the genuine backward residual/bracket comparison retained. -/
theorem integral_tiledDivergenceCurrent_sq_le_eight_of_backwardResidualBracket
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (start : Lattice) {T : ℝ} (hT : 0 ≤ T)
    (hB : (∫ q : (Environment × GridOffset U) × QuenchedSpace,
      (qfbBackwardResidual U (tiledArrowWeightedOriginCurrent G U ν hν P)
        q.1 start T q.2) ^ 2 ∂tiledAugmentedQuenchedLaw D U start) ≤
      (tiledAnnealedOccupation D U (fun a =>
        (qfbBackwardBracketDensity U
          (tiledArrowWeightedOriginCurrent G U ν hν P) a : ℂ)) start T).re) :
    (∫ q : (Environment × GridOffset U) × QuenchedSpace,
      (tiledQuenchedDivergenceCurrentIntegral G U ν hν P q.1 start T q.2) ^ 2
      ∂tiledAugmentedQuenchedLaw D U start) ≤
        8 * T * ∫ a, qfbCurrentSquaredNorm
          (tiledArrowWeightedOriginCurrent G U ν hν P) a ∂jointLaw D U := by
  exact integral_tiledDivergenceCurrent_sq_le_eight_of_residualControl
    D G U ν hν P start hT
    (integrable_qfbForwardResidual_sq_tiled D G U ν hν P start hT)
    (integrable_qfbBackwardResidual_sq_tiled D G U ν hν P start hT)
    (integral_qfbForwardResidual_sq_tiled_eq_bracketOccupation
      D G U ν hν P start hT).le hB

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
