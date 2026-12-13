import SquareIce.Analysis.Occupation.ActualCurrentMoments

/-! # Simultaneous reversal of the compensated current and its bracket -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Filter MeasureTheory Set
open scoped ENNReal
open SquareIce.CellGrid
open SquareIce.InfiniteVolume StationaryCellTrial
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent O2ActualCurrentMoments
open SquareIce.PoissonRestart

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

variable (D : StationaryModel) (U : Rect) (V : Axis → Environment × GridOffset U → ℝ)
    (hV : ∀ i, Measurable (V i)) (start : Lattice)
    {T : ℝ} (hT : 0 ≤ T)

include hV hT

/-- We transport a nonnegative function of the endpoint maximum and
the terminal bracket. We require monotonicity only in the first variable.
The bracket is unchanged by simultaneous reversal of the states and the
clipped holding times. -/
theorem lintegral_backward_endpoint_bracket_le_adjoint
    (f : ℝ≥0∞ → ℝ → ℝ≥0∞) (hf : Measurable (Function.uncurry f))
    (hmono : ∀ b, Monotone fun y => f y b) :
    let Φ := qfbBackwardCompensator U V
    let B := qfbBackwardBracketDensity U V
    (∫⁻ q, f (pathEndpointMoment V (-1) Φ start T q)
      (qfbCurrentOccupation U B q.1 start T q.2) ∂tiledAugmentedQuenchedLaw D U start) ≤
    ∫⁻ a, ∫⁻ z, f (781250 * pathEndpointMoment V 1 Φ 0 T (a,z))
      (qfbCurrentOccupation U B a 0 T z) ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U := by
  intro Φ B
  let F (q : (Environment × GridOffset U) × QuenchedSpace) :=
    f (pathEndpointMoment V (-1) Φ start T q) (qfbCurrentOccupation U B q.1 start T q.2)
  let G (a : Environment × GridOffset U) (z : QuenchedSpace) :=
    f (781250 * pathEndpointMoment V 1 Φ 0 T (a,z)) (qfbCurrentOccupation U B a 0 T z)
  have hΦ : Measurable Φ := measurable_qfbBackwardCompensator V hV
  have hB : Measurable B := measurable_qfbBackwardBracketDensity V hV
  have hG : Measurable (Function.uncurry G) :=
    hf.comp (((measurable_pathEndpointMoment V hV 1 Φ hΦ 0 T).const_mul 781250).prodMk
      (measurable_qfbCurrentOccupation B hB 0 hT))
  change (∫⁻ q, F q ∂tiledAugmentedQuenchedLaw D U start) ≤
    ∫⁻ a, ∫⁻ z, G a z ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U
  rw [lintegral_eq_zeroCount_add_tsum_succCount _ _
    (measurable_augmented_realizedCount U T) F,
    lintegral_adjoint_fibres_eq_zeroCount_add_tsum_succCount (jointLaw D U) T G hG]
  apply add_le_add
  · let H (a : Environment × GridOffset U) :=
      f (781250 * ENNReal.ofReal ((T * Φ a) ^ 8)) (T * B a)
    have hH : Measurable H := hf.comp
      ((((hΦ.const_mul T).pow_const 8).ennreal_ofReal.const_mul 781250).prodMk (hB.const_mul T))
    calc
      _ ≤ ∫⁻ q in {q | (realizedJumpClock q.2.1).count T = 0},
          H (jointTranslate U start q.1) ∂tiledAugmentedQuenchedLaw D U start := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem ((measurable_augmented_realizedCount U T)
          (measurableSet_singleton 0))] with q hq
        unfold F H
        rw [pathEndpointMoment_eq_of_count V (-1) Φ start T q 0 hq,
          qfbCurrentOccupation_of_count_zero U B q.1 start q.2 hT hq]
        exact hmono _ (le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 781250))
      _ = ∫⁻ a, ∫⁻ _z in {z | (realizedJumpClock z.1).count T = 0}, H a
          ∂qfbAdjointClockSkeletonLaw U a 0 ∂jointLaw D U :=
        lintegral_zeroCount_state_eq_adjoint D U start T H hH
      _ = _ := by
        apply lintegral_congr
        intro a
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (measurableSet_quenched_realizedCount_eq T 0)] with z hz
        unfold G
        rw [pathEndpointMoment_eq_of_count V 1 Φ 0 T (a,z) 0 hz,
          qfbCurrentOccupation_of_count_zero U B a 0 z hT hz]
        simp [H, endpointAtCount]
  · apply ENNReal.tsum_le_tsum
    intro k
    let H (w : ClockPrefix k × ((Fin (k+2) → Environment × GridOffset U) ×
        (Fin (k+1) → Choice))) :=
      f (781250 * finiteEndpointMoment (finitePathJumps V 1 w.2.1 w.2.2)
          (finitePathDrifts Φ w.2.1 (clippedHoldingTimes T w.1)))
        (qfbBackwardBracketOccupationOnPrefix U V T w)
    have hH : Measurable H := hf.comp
      (((measurable_finitePathEndpointMoment V hV 1 Φ hΦ T).const_mul 781250).prodMk
        (measurable_qfbBackwardBracketOccupationOnPrefix U V hV T))
    let R (q : (Environment × GridOffset U) × QuenchedSpace) :=
      H (reverseClockPrefix T (rateTwoClockPrefix k q.2.1),
        ((qfbFiniteStatePath U q.1 start q.2.2 (k+1)) ∘ Fin.rev,
          fun j => qfbReverseChoices (k+1) q.2.2 j.val))
    calc
      _ ≤ ∫⁻ q in {q | (realizedJumpClock q.2.1).count T = k+1}, R q
          ∂tiledAugmentedQuenchedLaw D U start := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_of_ae (ae_goodRateTwoGaps_tiledAugmentedQuenchedLaw D U start),
          ae_restrict_mem ((measurable_augmented_realizedCount U T)
            (measurableSet_singleton (k+1)))] with q hg hq
        unfold F B
        rw [pathEndpointMoment_eq_of_count V (-1) Φ start T q (k+1) hq,
          qfbBackwardBracketOccupation_eq_onPrefix_of_count_eq_succ U V q.1 start q.2 hg hT hq]
        unfold qfbFinitePathChoiceMark
        rw [qfbFiniteStatePath_reverse]
        exact hmono _ (finiteEndpointMoment_backward_le_reversed V q.1 start q.2.2 T
          (rateTwoClockPrefix k q.2.1))
      _ = _ := by
        rw [lintegral_restrict_original_eq_adjoint_of_pointwise D U start k T R H hH
          (fun _ _ _ => rfl)]
        apply lintegral_congr
        intro a
        apply lintegral_restrict_adjoint_onPrefix_eq_of_pointwise U a 0 k T (G a) H
        intro z hg hz
        unfold G B
        rw [pathEndpointMoment_eq_of_count V 1 Φ 0 T (a,z) (k+1) hz,
          qfbAdjointBracketOccupation_eq_onPrefix_of_count_eq_succ U V a 0 z hg hT hz]
        rfl

open SquareIce.Analysis.O2DiscreteEighthMoment

omit hV in
private lemma endpoint_lt_of_signed_crossing (s : ℝ) (Φ : Environment × GridOffset U → ℝ)
    {x t : ℝ} (hx : 0 < x) (a : Environment × GridOffset U)
    (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1) (ht : t ∈ Icc 0 T)
    (h : x < |signedResidual V s Φ a start t z|) :
    ENNReal.ofReal (x ^ 8) < pathEndpointMoment V s Φ start T (a,z) := by
  have hs := signedPathSup_le_pathEndpointMoment V s Φ a start z hg hT
  have he := pow_lt_pow_left₀ h hx.le (by decide : (8 : ℕ) ≠ 0)
  rw [abs_pow_eight] at he
  exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity : 0 ≤ x ^ 8)).mpr he).trans_le
    ((le_iSup (fun t : Icc (0 : ℝ) T => ENNReal.ofReal
      ((signedResidual V s Φ a start t.val z)^8)) ⟨t, ht⟩).trans hs)

omit hV in
private lemma endpoint_le_of_signed_bound (Φ : Environment × GridOffset U → ℝ)
    {x : ℝ} (a : Environment × GridOffset U) (z : QuenchedSpace) (hg : GoodRateTwoGaps z.1)
    (h : ∀ t ∈ Icc 0 T, |signedResidual V 1 Φ a start t z| ≤ x / 32) :
    781250 * pathEndpointMoment V 1 Φ start T (a,z) ≤ ENNReal.ofReal (x ^ 8) := by
  have h₁ := pathEndpointMoment_le_signedPathSup V 1 Φ a start z hg hT
  have h₂ : pathEndpointMoment V 1 Φ start T (a,z) ≤
      400000 * ENNReal.ofReal ((x / 32) ^ 8) := by
    refine h₁.trans (mul_le_mul_right (iSup_le ?_) _)
    intro t
    have h' := h t.val t.property
    have he := pow_le_pow_left₀ (abs_nonneg _) h' 8
    rw [abs_pow_eight] at he
    exact ENNReal.ofReal_le_ofReal he
  refine (mul_le_mul_right h₂ _).trans ?_
  have h₃ : (781250 : ℝ) * (400000 * ((x / 32) ^ 8)) ≤ x ^ 8 := by
    linarith only [show 0 ≤ x ^ 8 by positivity]
  have h₄ := ENNReal.ofReal_le_ofReal h₃
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 781250),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 400000)] at h₄
  norm_num only [ENNReal.ofReal_ofNat] at h₄
  exact h₄

local instance (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance (U : Rect) : IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance
local instance (D : StationaryModel) (U : Rect) : IsProbabilityMeasure (jointLaw D U) := by
  unfold jointLaw
  infer_instance

/-- A forward bound uniform in the starting state suffices for the
annealed backward bound. We keep the same terminal bracket threshold and
divide the crossing level by 32 to account for the endpoint estimates. -/
theorem backward_bracket_crossing_le {x v p : ℝ} (hx : 0 < x)
    (hF : ∀ a : Environment × GridOffset U,
      (independentQuenchedLaw a.1 0).real {z | (∃ t ∈ Icc 0 T,
        x / 32 < |qfbForwardResidual U (qfbReverseCurrent V) a 0 t z|) ∧
        qfbCurrentOccupation U (qfbForwardBracketDensity U (qfbReverseCurrent V)) a 0 T z ≤ v} ≤ p) :
    (tiledAugmentedQuenchedLaw D U start).real {q | (∃ t ∈ Icc 0 T,
      x < |qfbBackwardResidual U V q.1 start t q.2|) ∧
      qfbCurrentOccupation U (qfbBackwardBracketDensity U V) q.1 start T q.2 ≤ v} ≤ p := by
  let μ := tiledAugmentedQuenchedLaw D U start
  let Φ := qfbBackwardCompensator U V
  let B := qfbBackwardBracketDensity U V
  let A := {w : ℝ≥0∞ × ℝ | ENNReal.ofReal (x ^ 8) < w.1 ∧ w.2 ≤ v}
  let Y (q : (Environment × GridOffset U) × QuenchedSpace) :=
    (pathEndpointMoment V (-1) Φ start T q, qfbCurrentOccupation U B q.1 start T q.2)
  let f (y : ℝ≥0∞) (b : ℝ) := A.indicator (1 : ℝ≥0∞ × ℝ → ℝ≥0∞) (y,b)
  have hA : MeasurableSet A := (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_le measurable_snd measurable_const)
  have hY : Measurable Y :=
    (measurable_pathEndpointMoment V hV (-1) Φ (measurable_qfbBackwardCompensator V hV)
      start T).prodMk (measurable_qfbCurrentOccupation B (measurable_qfbBackwardBracketDensity V hV)
        start hT)
  have hf : Measurable (Function.uncurry f) := measurable_const.indicator hA
  have hmono (b : ℝ) : Monotone fun y => f y b := by
    intro y y' hyy
    dsimp only [f]
    by_cases hy : (y,b) ∈ A
    · have hy' : (y',b) ∈ A := ⟨hy.1.trans_le hyy, hy.2⟩
      rw [indicator_of_mem hy, indicator_of_mem hy']
      exact le_rfl
    · rw [indicator_of_notMem hy]
      exact zero_le
  have hsub : {q | (∃ t ∈ Icc 0 T, x < |qfbBackwardResidual U V q.1 start t q.2|) ∧
      qfbCurrentOccupation U B q.1 start T q.2 ≤ v} ≤ᵐ[μ] Y ⁻¹' A := by
    filter_upwards [ae_goodRateTwoGaps_tiledAugmentedQuenchedLaw D U start] with q hg
    rintro ⟨⟨t, ht, h⟩, hB⟩
    refine ⟨?_, hB⟩
    apply endpoint_lt_of_signed_crossing U V start hT (-1) Φ hx q.1 q.2 hg ht
    simpa only [Φ, signedResidual, qfbBackwardResidual, neg_one_mul] using h
  obtain ⟨a₀⟩ := nonempty_of_isProbabilityMeasure (jointLaw D U)
  have hp : 0 ≤ p := measureReal_nonneg.trans (hF a₀)
  rw [Measure.real, ← ENNReal.toReal_ofReal hp]
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono_ae hsub).trans ?_)
  rw [← lintegral_indicator_one (hY hA)]
  change (∫⁻ q, f (Y q).1 (Y q).2 ∂μ) ≤ _
  refine (lintegral_backward_endpoint_bracket_le_adjoint D U V hV start hT f hf hmono).trans ?_
  calc
    _ ≤ ∫⁻ _a, ENNReal.ofReal p ∂jointLaw D U := by
      apply lintegral_mono
      intro a
      dsimp only
      rw [qfbAdjointClockSkeletonLaw_eq_independent_reverse]
      let W := qfbReverseCurrent V
      let E := {z : QuenchedSpace | (∃ t ∈ Icc 0 T,
        x / 32 < |qfbForwardResidual U W (qfbJointReverse a) 0 t z|) ∧
        qfbCurrentOccupation U (qfbForwardBracketDensity U W) (qfbJointReverse a) 0 T z ≤ v}
      let ν := independentQuenchedLaw (qfbJointReverse a).1 0
      have hν : ν E ≤ ENNReal.ofReal p := by
        have h' := ENNReal.ofReal_le_ofReal (hF (qfbJointReverse a))
        rwa [ofReal_measureReal] at h'
      refine le_trans ?_ ((lintegral_indicator_one_le (μ := ν) E).trans hν)
      apply lintegral_mono_ae
      filter_upwards [PhysicalOccupationBracket.ae_goodRateTwoGaps_independentQuenchedLaw
        (SquareIce.reverse a.1) 0] with z hg
      let w := (781250 * pathEndpointMoment V 1 Φ 0 T (a,z),
        qfbCurrentOccupation U B a 0 T z)
      change A.indicator 1 w ≤ E.indicator 1 z
      by_cases hw : w ∈ A
      · have hz : z ∈ E := by
          refine ⟨?_, ?_⟩
          · by_contra! hn
            apply not_le.mpr hw.1
            apply endpoint_le_of_signed_bound U V 0 hT Φ a z hg
            intro t ht
            have hh := hn t ht
            unfold W at hh
            rw [qfbForwardResidual_reverseCurrent_reverse] at hh
            simpa only [Φ, signedResidual, qfbAdjointResidual, one_mul] using hh
          · unfold W
            rw [qfbCurrentOccupation_reverseCurrent_backwardBracket]
            exact hw.2
        rw [indicator_of_mem hw, indicator_of_mem hz]
        exact le_rfl
      · rw [indicator_of_notMem hw]
        exact zero_le
    _ = _ := by simp

/-- For the forward residual we first take the measurable endpoint
maximum and then condition on the initial state. -/
private lemma annealed_forward_bracket_crossing_le {x v p : ℝ} (hx : 0 < x)
    (hF : ∀ a : Environment × GridOffset U,
      (independentQuenchedLaw a.1 start).real {z | (∃ t ∈ Icc 0 T,
        x / 32 < |qfbForwardResidual U V a start t z|) ∧
        qfbCurrentOccupation U (qfbForwardBracketDensity U V) a start T z ≤ v} ≤ p) :
    (tiledAugmentedQuenchedLaw D U start).real {q | (∃ t ∈ Icc 0 T,
      x < |qfbForwardResidual U V q.1 start t q.2|) ∧
      qfbCurrentOccupation U (qfbForwardBracketDensity U V) q.1 start T q.2 ≤ v} ≤ p := by
  let μ := tiledAugmentedQuenchedLaw D U start
  let Φ := qfbForwardCompensator U V
  let B := qfbForwardBracketDensity U V
  let E := {q : (Environment × GridOffset U) × QuenchedSpace |
    ENNReal.ofReal (x ^ 8) < pathEndpointMoment V 1 Φ start T q ∧
      qfbCurrentOccupation U B q.1 start T q.2 ≤ v}
  have hE : MeasurableSet E :=
    (measurableSet_lt measurable_const (measurable_pathEndpointMoment V hV 1 Φ
      (measurable_qfbForwardCompensator V hV) start T)).inter
      (measurableSet_le (measurable_qfbCurrentOccupation B
        (measurable_qfbForwardBracketDensity V hV) start hT) measurable_const)
  have hsub : {q | (∃ t ∈ Icc 0 T, x < |qfbForwardResidual U V q.1 start t q.2|) ∧
      qfbCurrentOccupation U B q.1 start T q.2 ≤ v} ≤ᵐ[μ] E := by
    filter_upwards [ae_goodRateTwoGaps_tiledAugmentedQuenchedLaw D U start] with q hg
    rintro ⟨⟨t, ht, h⟩, hB⟩
    refine ⟨endpoint_lt_of_signed_crossing U V start hT 1 Φ hx q.1 q.2 hg ht ?_, hB⟩
    simpa only [Φ, signedResidual, qfbForwardResidual, one_mul] using h
  obtain ⟨a₀⟩ := nonempty_of_isProbabilityMeasure (jointLaw D U)
  have hp : 0 ≤ p := measureReal_nonneg.trans (hF a₀)
  rw [Measure.real, ← ENNReal.toReal_ofReal hp]
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono_ae hsub).trans ?_)
  rw [show μ = tiledAugmentedQuenchedLaw D U start from rfl,
    tiledAugmentedQuenchedLaw, Measure.compProd_apply hE]
  calc
    _ ≤ ∫⁻ _a, ENNReal.ofReal p ∂jointLaw D U := by
      apply lintegral_mono
      intro a
      dsimp only
      rw [tiledAugmentedQuenchedKernel_apply]
      have hh := ENNReal.ofReal_le_ofReal (hF a)
      rw [ofReal_measureReal] at hh
      refine (measure_mono_ae ?_).trans hh
      filter_upwards [PhysicalOccupationBracket.ae_goodRateTwoGaps_independentQuenchedLaw
        a.1 start] with z hg
      intro hz
      refine ⟨?_, hz.2⟩
      by_contra! hn
      apply not_le.mpr hz.1
      refine (le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 781250)).trans ?_
      apply endpoint_le_of_signed_bound U V start hT Φ a z hg
      intro t ht
      simpa only [Φ, signedResidual, qfbForwardResidual, one_mul] using hn t ht
    _ = _ := by simp

/-- In the forward and backward decomposition of the divergence we
compare both terminal brackets with the same unweighted energy. -/
theorem divergence_bracket_crossing_le {x v p : ℝ} (hx : 0 < x)
    (hF : ∀ a : Environment × GridOffset U,
      (independentQuenchedLaw a.1 start).real {z | (∃ t ∈ Icc 0 T,
        x / 64 < |qfbForwardResidual U V a start t z|) ∧
        qfbCurrentOccupation U (qfbForwardBracketDensity U V) a start T z ≤ v} ≤ p)
    (hR : ∀ a : Environment × GridOffset U,
      (independentQuenchedLaw a.1 0).real {z | (∃ t ∈ Icc 0 T,
        x / 64 < |qfbForwardResidual U (qfbReverseCurrent V) a 0 t z|) ∧
        qfbCurrentOccupation U (qfbForwardBracketDensity U (qfbReverseCurrent V)) a 0 T z ≤ v} ≤ p) :
    (tiledAugmentedQuenchedLaw D U start).real {q | (∃ t ∈ Icc 0 T,
      x < |qfbCurrentOccupation U (qfbCurrentDivergence U V) q.1 start t q.2|) ∧
      qfbCurrentOccupation U (qfbCurrentEnergy U V) q.1 start T q.2 ≤ v} ≤ 2 * p := by
  have he : x / 64 = x / 2 / 32 := by ring
  rw [he] at hF hR
  have hf := annealed_forward_bracket_crossing_le D U V hV start hT (half_pos hx) hF
  have hb := backward_bracket_crossing_le D U V hV start hT (half_pos hx) hR
  rw [two_mul]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add hf hb))
  rintro q ⟨⟨t, ht, h⟩, hB⟩
  have hE (B : Environment × GridOffset U → ℝ) (h' : ∀ a, B a ≤ qfbCurrentEnergy U V a) :
      qfbCurrentOccupation U B q.1 start T q.2 ≤ v :=
    (integral_mono (integrableOn_qfbCurrentOccupand U B q.1 start q.2)
      (integrableOn_qfbCurrentOccupand U (qfbCurrentEnergy U V) q.1 start q.2)
        (fun _ => h' _)).trans hB
  rw [← qfb_residuals_add] at h
  by_cases hf' : x / 2 < |qfbForwardResidual U V q.1 start t q.2|
  · exact Or.inl ⟨⟨t, ht, hf'⟩, hE _ (qfbForwardBracketDensity_le_energy U V)⟩
  · refine Or.inr ⟨⟨t, ht, ?_⟩, hE _ (qfbBackwardBracketDensity_le_energy U V)⟩
    linarith only [h.trans_le (abs_add_le _ _), le_of_not_gt hf']

end
end SquareIce.FiniteCell.ShortInterval
