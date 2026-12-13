/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license.
-/
import SquareIce.Probability.Current.ForwardBackwardCurrentHcur
import SquareIce.Probability.Current.ForwardJumpCompensation
import SquareIce.Probability.Occupation.RealizedClockRandomCountOccupation

set_option autoImplicit false

/-!
# Square integrability of the terminal forward/backward qfb residuals

The residual square integrability required by the terminal current estimate is
proved from a uniform current bound and the fourth moment of the actual
realized Poisson count.  The unfinished occupation is bounded by the elapsed
horizon.  No optional-sampling or bracket premise is used here.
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
open SquareIce.FullPlaneWalk.RealizedClockRandomCountOccupation
open SquareIce.FullPlaneWalk.QuenchedJ1
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoReflection.GridTranspose

/-- Joint measurability of a signed jump in its augmented state and choice. -/
lemma residualIntegrability_measurable_signedJump_uncurried {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) :
    Measurable (fun q : (Environment × GridOffset U) × Choice =>
      qfbSignedJump V q.1 q.2) := by
  apply measurable_from_prod_countable_left
  rintro ⟨i, s⟩
  cases s
  · change Measurable (fun x => -V i (jointTranslate U (-step i) x))
    have hm : Measurable (fun x => V i (jointTranslate U (-step i) x)) :=
      (hV i).comp (measurable_qfbJointTranslate U (-step i))
    exact hm.neg
  · simpa only [qfbSignedJump] using hV i

/-- The random-length signed jump sum is measurable on the unchanged path. -/
lemma measurable_qfbSignedJumpSum {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) (start : Lattice) (T : ℝ) :
    Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      qfbSignedJumpSum U V q.1 start ((realizedJumpClock q.2.1).count T) q.2.2) := by
  have hcount : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      (realizedJumpClock q.2.1).count T) := by
    rw [show (fun q : (Environment × GridOffset U) × QuenchedSpace =>
        (realizedJumpClock q.2.1).count T) =
        (fun q => ClockBridge.realizedCount q.2.1 (Real.toNNReal T)) by
      funext q
      exact ClockBridge.realizedRealCount_eq_toNNReal q.2.1 T]
    exact (measurable_realizedCount (Real.toNNReal T)).comp
      (measurable_fst.comp measurable_snd)
  have hval (k : ℕ) : Measurable (fun q :
      (Environment × GridOffset U) × QuenchedSpace =>
      qfbSignedJump V (tiledSkeletonState U q.1 start q.2.2 k) (q.2.2 k)) := by
    have hpair : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
        (q.1, q.2.2)) := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    have hstate := (measurable_tiledSkeletonState_uncurry U start k).comp hpair
    have hchoice : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
        q.2.2 k) := (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)
    exact (residualIntegrability_measurable_signedJump_uncurried V hV).comp (hstate.prodMk hchoice)
  exact measurable_nat_prefixSum _ _ hcount hval

/-- The forward qfb compensator is measurable for measurable current components. -/
lemma measurable_qfbForwardCompensator {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) :
    Measurable (qfbForwardCompensator U V) := by
  unfold qfbForwardCompensator
  apply Finset.measurable_sum
  intro i _hi
  exact (((measurable_currentForwardRate 0 i).comp measurable_fst).mul (hV i)).sub
    (((measurable_currentBackwardRate 0 i).comp measurable_fst).mul
      ((hV i).comp (measurable_qfbJointTranslate U (-step i))))

/-- The adjoint qfb compensator is measurable for measurable current components. -/
lemma residualIntegrability_measurable_backwardCompensator {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) :
    Measurable (qfbBackwardCompensator U V) := by
  unfold qfbBackwardCompensator
  apply Finset.measurable_sum
  intro i _hi
  exact ((measurable_qfbAdjointForwardRate U i).mul (hV i)).sub
    ((measurable_qfbAdjointBackwardRate U i).mul
      ((hV i).comp (measurable_qfbJointTranslate U (-step i))))

/-- Occupations on the actual clock/choice path are jointly measurable. -/
lemma measurable_qfbCurrentOccupation {U : Rect}
    (Φ : Environment × GridOffset U → ℝ) (hΦ : Measurable Φ)
    (start : Lattice) {T : ℝ} (hT : 0 ≤ T) :
    Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      qfbCurrentOccupation U Φ q.1 start T q.2) := by
  have hcount : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      (realizedJumpClock q.2.1).count T) := by
    have hc : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
        ClockBridge.realizedCount q.2.1 (Real.toNNReal T)) :=
      (measurable_realizedCount (Real.toNNReal T)).comp
        (measurable_fst.comp measurable_snd)
    rw [show (fun q : (Environment × GridOffset U) × QuenchedSpace =>
        (realizedJumpClock q.2.1).count T) =
        (fun q => ClockBridge.realizedCount q.2.1 (Real.toNNReal T)) by
      funext q
      exact ClockBridge.realizedRealCount_eq_toNNReal q.2.1 T]
    exact hc
  have hval (k : ℕ) : Measurable (fun q :
      (Environment × GridOffset U) × QuenchedSpace =>
      Φ (tiledSkeletonState U q.1 start q.2.2 k)) := by
    have hpair : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
        (q.1, q.2.2)) := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    exact hΦ.comp ((measurable_tiledSkeletonState_uncurry U start k).comp hpair)
  have hhold (k : ℕ) : Measurable (fun q :
      (Environment × GridOffset U) × QuenchedSpace =>
      (realizedJumpClock q.2.1).holdingTime k) :=
    (measurable_realizedHoldingTime k).comp (measurable_fst.comp measurable_snd)
  let Y : ((Environment × GridOffset U) × QuenchedSpace) × ℕ → ℝ := fun qn =>
    (∑ k ∈ Finset.range qn.2,
      (realizedJumpClock qn.1.2.1).holdingTime k •
        Φ (tiledSkeletonState U qn.1.1 start qn.1.2.2 k)) +
    (T - ∑ k ∈ Finset.range qn.2,
      (realizedJumpClock qn.1.2.1).holdingTime k) •
      Φ (tiledSkeletonState U qn.1.1 start qn.1.2.2 qn.2)
  have hY : Measurable Y := by
    apply measurable_from_prod_countable_left
    intro n
    have hsum : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
        ∑ k ∈ Finset.range n, (realizedJumpClock q.2.1).holdingTime k •
          Φ (tiledSkeletonState U q.1 start q.2.2 k)) := by
      apply Finset.measurable_sum
      intro k _hk
      exact (hhold k).smul (hval k)
    have htimes : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
        ∑ k ∈ Finset.range n, (realizedJumpClock q.2.1).holdingTime k) := by
      apply Finset.measurable_sum
      intro k _hk
      exact hhold k
    exact hsum.add ((measurable_const.sub htimes).smul (hval n))
  have hcomp : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      Y (q, (realizedJumpClock q.2.1).count T)) :=
    hY.comp (measurable_id.prodMk hcount)
  have heq : (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      qfbCurrentOccupation U Φ q.1 start T q.2) =
      (fun q => Y (q, (realizedJumpClock q.2.1).count T)) := by
    funext q
    rw [qfbCurrentOccupation_eq_holdingSum U Φ q.1 start q.2 hT]
    rw [jumpClock_holdingStart_eq_sum_holdingTime]
  rw [heq]
  exact hcomp

/-- Terminal forward residual measurability, including the unfinished drift. -/
lemma measurable_qfbForwardResidual {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) (start : Lattice) {T : ℝ} (hT : 0 ≤ T) :
    Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      qfbForwardResidual U V q.1 start T q.2) := by
  exact (measurable_qfbSignedJumpSum V hV start T).sub
    (measurable_qfbCurrentOccupation (qfbForwardCompensator U V)
      (measurable_qfbForwardCompensator V hV) start hT)

/-- Terminal backward residual measurability on the same original path. -/
lemma measurable_qfbBackwardResidual {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) (start : Lattice) {T : ℝ} (hT : 0 ≤ T) :
    Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      qfbBackwardResidual U V q.1 start T q.2) := by
  exact (measurable_qfbSignedJumpSum V hV start T).neg.sub
    (measurable_qfbCurrentOccupation (qfbBackwardCompensator U V)
      (residualIntegrability_measurable_backwardCompensator V hV) start hT)

/-- Both adjoint outgoing rates give the same `4*B` compensator bound. -/
lemma residualIntegrability_norm_backwardCompensator_le {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (b : Environment × GridOffset U) :
    ‖qfbBackwardCompensator U V b‖ ≤ 4 * B := by
  have hterm (i : Axis) :
      ‖qfbAdjointForwardRate U i b * V i b -
        qfbAdjointBackwardRate U i b * qfbCurrentTranslate V (-step i) i b‖ ≤ 2 * B := by
    have hf : ‖qfbAdjointForwardRate U i b‖ ≤ 1 := by
      change ‖currentBackwardRate (jointTranslate U (step i) b).1 0 i‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (currentBackwardRate_nonneg _ _ i)]
      exact currentRate_le_one _ _ (i, false)
    have hb : ‖qfbAdjointBackwardRate U i b‖ ≤ 1 := by
      change ‖currentForwardRate (jointTranslate U (-step i) b).1 0 i‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (currentForwardRate_nonneg _ _ i)]
      exact currentRate_le_one _ _ (i, true)
    calc
      _ ≤ ‖qfbAdjointForwardRate U i b * V i b‖ +
          ‖qfbAdjointBackwardRate U i b * qfbCurrentTranslate V (-step i) i b‖ :=
        norm_sub_le _ _
      _ = ‖qfbAdjointForwardRate U i b‖ * ‖V i b‖ +
          ‖qfbAdjointBackwardRate U i b‖ * ‖qfbCurrentTranslate V (-step i) i b‖ := by
        rw [norm_mul, norm_mul]
      _ ≤ 1 * B + 1 * B := add_le_add
        (mul_le_mul hf (hB i b) (norm_nonneg _) zero_le_one)
        (mul_le_mul hb (hB i _) (norm_nonneg _) zero_le_one)
      _ = 2 * B := by ring
  unfold qfbBackwardCompensator
  calc
    _ ≤ ∑ i : Axis, ‖qfbAdjointForwardRate U i b * V i b -
        qfbAdjointBackwardRate U i b * qfbCurrentTranslate V (-step i) i b‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i : Axis, 2 * B := Finset.sum_le_sum (fun i _hi => hterm i)
    _ = 4 * B := by rw [Fin.sum_univ_two]; ring

/-- Any bounded observable has a deterministic finite-horizon occupation bound. -/
lemma norm_qfbCurrentOccupation_le {U : Rect}
    (Φ : Environment × GridOffset U → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (T : ℝ) (z : QuenchedSpace)
    {B : ℝ} (hB : ∀ b, ‖Φ b‖ ≤ B) :
    ‖qfbCurrentOccupation U Φ a start T z‖ ≤ B * max T 0 := by
  unfold qfbCurrentOccupation
  calc
    _ ≤ B * volume.real (Set.Ioc 0 T) :=
      norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top (fun _u _hu => hB _)
    _ = B * max T 0 := by rw [Real.volume_real_Ioc, sub_zero]

/-- A uniform current bound controls every signed jump. -/
lemma residualIntegrability_norm_signedJump_le {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (b : Environment × GridOffset U) (c : Choice) :
    ‖qfbSignedJump V b c‖ ≤ B := by
  rcases c with ⟨i, s⟩
  cases s
  · simpa only [qfbSignedJump, qfbCurrentTranslate, norm_neg] using
      hB i (jointTranslate U (-step i) b)
  · simpa only [qfbSignedJump] using hB i b

/-- The random jump prefix has at most `N*B` absolute variation. -/
lemma norm_qfbSignedJumpSum_le {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (a : Environment × GridOffset U)
    (start : Lattice) (N : ℕ) (C : ℕ → Choice) :
    ‖qfbSignedJumpSum U V a start N C‖ ≤ (N : ℝ) * B := by
  unfold qfbSignedJumpSum
  calc
    _ ≤ ∑ k ∈ Finset.range N,
        ‖qfbSignedJump V (tiledSkeletonState U a start C k) (C k)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range N, B :=
      Finset.sum_le_sum (fun k _hk => residualIntegrability_norm_signedJump_le V hB _ _)
    _ = (N : ℝ) * B := by simp

private lemma residual_sq_le_count {u N B T : ℝ} (h : ‖u‖ ≤ N * B + 4 * B * T) :
    u ^ 2 ≤ 2 * B ^ 2 + 32 * B ^ 2 * T ^ 2 + 2 * B ^ 2 * N ^ 4 := by
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [Real.norm_eq_abs, sq_abs] at hs
  have hcount : N ^ 2 ≤ 1 + N ^ 4 := by
    nlinarith only [sq_nonneg (N ^ 2 - 1), sq_nonneg N]
  calc
    u ^ 2 ≤ (N * B + 4 * B * T) ^ 2 := hs
    _ ≤ 2 * B ^ 2 * N ^ 2 + 32 * B ^ 2 * T ^ 2 := by
      nlinarith only [sq_nonneg (N * B - 4 * B * T)]
    _ ≤ 2 * B ^ 2 * (1 + N ^ 4) + 32 * B ^ 2 * T ^ 2 :=
      add_le_add_left (mul_le_mul_of_nonneg_left hcount (by positivity)) _
    _ = _ := by ring

/-- The forward residual square is dominated by the realized count's fourth
power and a deterministic unfinished-occupation term. -/
lemma qfbForwardResidual_sq_le_majorant {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (a : Environment × GridOffset U)
    (start : Lattice) {T : ℝ} (hT : 0 ≤ T) (z : QuenchedSpace) :
    (qfbForwardResidual U V a start T z) ^ 2 ≤
      2 * B ^ 2 + 32 * B ^ 2 * T ^ 2 +
        2 * B ^ 2 * ((realizedJumpClock z.1).count T : ℝ) ^ 4 := by
  have hsum := norm_qfbSignedJumpSum_le V hB a start
    ((realizedJumpClock z.1).count T) z.2
  have hocc := norm_qfbCurrentOccupation_le (qfbForwardCompensator U V)
    a start T z (norm_qfbForwardCompensator_le V hB)
  rw [max_eq_left hT] at hocc
  apply residual_sq_le_count
  unfold qfbForwardResidual
  refine (norm_sub_le _ _).trans (add_le_add ?_ hocc)
  exact hsum

/-- Both residuals admit the same fourth moment estimate for the jump count. -/
private lemma residual_sq_quenched (ω : Environment) (start : Lattice) {T B : ℝ}
    (hT : 0 ≤ T) (f : QuenchedSpace → ℝ) (hf : Measurable f)
    (h : ∀ z, f z ^ 2 ≤ 2 * B ^ 2 + 32 * B ^ 2 * T ^ 2 +
      2 * B ^ 2 * ((realizedJumpClock z.1).count T : ℝ) ^ 4) :
    Integrable (fun z => f z ^ 2) (independentQuenchedLaw ω start) ∧
    (∫ z, f z ^ 2 ∂independentQuenchedLaw ω start) ≤
      2 * B ^ 2 + 32 * B ^ 2 * T ^ 2 + 2 * B ^ 2 *
        ((2 * T) ^ 4 + 6 * (2 * T) ^ 3 + 7 * (2 * T) ^ 2 + 2 * T) := by
  have hcount4 : Integrable (fun z : QuenchedSpace =>
      ((realizedJumpClock z.1).count T : ℝ) ^ 4)
      (independentQuenchedLaw ω start) := by
    simpa only [independentQuenchedLaw, ClockBridge.realizedCount, Real.coe_toNNReal T hT] using
      (integrable_realizedCount_fourth (Real.toNNReal T)).comp_fst (skeletonLaw ω start)
  have hdom : Integrable (fun z : QuenchedSpace =>
      2 * B ^ 2 + 32 * B ^ 2 * T ^ 2 +
        2 * B ^ 2 * ((realizedJumpClock z.1).count T : ℝ) ^ 4)
      (independentQuenchedLaw ω start) :=
    (integrable_const _).add (hcount4.const_mul _)
  have hInt : Integrable (fun z => f z ^ 2) (independentQuenchedLaw ω start) := by
    apply Integrable.mono' hdom (hf.pow_const 2).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact h z
  refine ⟨hInt, (integral_mono hInt hdom h).trans_eq ?_⟩
  have hcount4int : (∫ z : QuenchedSpace,
      ((realizedJumpClock z.1).count T : ℝ) ^ 4
      ∂independentQuenchedLaw ω start) =
      (2 * T) ^ 4 + 6 * (2 * T) ^ 3 + 7 * (2 * T) ^ 2 + 2 * T := by
    rw [independentQuenchedLaw, integral_prod _ hcount4]
    simpa only [integral_const, probReal_univ, one_smul, smul_eq_mul, one_mul,
      ClockBridge.realizedCount, Real.coe_toNNReal T hT] using
      (integral_realizedCount_fourth (Real.toNNReal T))
  rw [integral_add (integrable_const _) (hcount4.const_mul _), integral_const,
    probReal_univ, one_smul, integral_const_mul, hcount4int]

/-- Square integrability of the forward residual conditionally on its initial
augmented state. -/
lemma integrable_qfbForwardResidual_sq_quenched {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (a : Environment × GridOffset U)
    (start : Lattice) {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun z => (qfbForwardResidual U V a start T z) ^ 2)
      (independentQuenchedLaw a.1 start) := by
  exact (residual_sq_quenched a.1 start (B := B) hT (qfbForwardResidual U V a start T)
    (Measurable.of_uncurry_left (x := a) (f := fun x => qfbForwardResidual U V x start T)
      (measurable_qfbForwardResidual V hV start hT))
    (qfbForwardResidual_sq_le_majorant V hB a start hT)).1

/-- A uniform conditional second-moment budget; its fourth-order horizon part
comes only from the crude count majorant, not from a claimed bracket estimate. -/
lemma integral_qfbForwardResidual_sq_quenched_le {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (a : Environment × GridOffset U)
    (start : Lattice) {T : ℝ} (hT : 0 ≤ T) :
    (∫ z, (qfbForwardResidual U V a start T z) ^ 2
      ∂independentQuenchedLaw a.1 start) ≤
      2 * B ^ 2 + 32 * B ^ 2 * T ^ 2 + 2 * B ^ 2 *
        ((2 * T) ^ 4 + 6 * (2 * T) ^ 3 + 7 * (2 * T) ^ 2 + 2 * T) := by
  exact (residual_sq_quenched a.1 start (B := B) hT (qfbForwardResidual U V a start T)
    (Measurable.of_uncurry_left (x := a) (f := fun x => qfbForwardResidual U V x start T)
      (measurable_qfbForwardResidual V hV start hT))
    (qfbForwardResidual_sq_le_majorant V hB a start hT)).2

/-- The backward residual has the same count/unfinished majorant on the literal
original trajectory; this is not a reversed-process or martingale assertion. -/
lemma qfbBackwardResidual_sq_le_majorant {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (a : Environment × GridOffset U)
    (start : Lattice) {T : ℝ} (hT : 0 ≤ T) (z : QuenchedSpace) :
    (qfbBackwardResidual U V a start T z) ^ 2 ≤
      2 * B ^ 2 + 32 * B ^ 2 * T ^ 2 +
        2 * B ^ 2 * ((realizedJumpClock z.1).count T : ℝ) ^ 4 := by
  have hsum := norm_qfbSignedJumpSum_le V hB a start
    ((realizedJumpClock z.1).count T) z.2
  have hocc := norm_qfbCurrentOccupation_le (qfbBackwardCompensator U V)
    a start T z (residualIntegrability_norm_backwardCompensator_le V hB)
  rw [max_eq_left hT] at hocc
  apply residual_sq_le_count
  unfold qfbBackwardResidual
  refine (norm_sub_le _ _).trans (add_le_add ?_ hocc)
  simpa only [norm_neg] using hsum

/-- Square integrability of the backward endpoint residual on the unchanged
original quenched law. -/
lemma integrable_qfbBackwardResidual_sq_quenched {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (a : Environment × GridOffset U)
    (start : Lattice) {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun z => (qfbBackwardResidual U V a start T z) ^ 2)
      (independentQuenchedLaw a.1 start) := by
  exact (residual_sq_quenched a.1 start (B := B) hT (qfbBackwardResidual U V a start T)
    (Measurable.of_uncurry_left (x := a) (f := fun x => qfbBackwardResidual U V x start T)
      (measurable_qfbBackwardResidual V hV start hT))
    (qfbBackwardResidual_sq_le_majorant V hB a start hT)).1

/-- The backward coarse second-moment bound has exactly the same Poisson
count budget; no bracket identification is inferred from it. -/
lemma integral_qfbBackwardResidual_sq_quenched_le {U : Rect}
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (a : Environment × GridOffset U)
    (start : Lattice) {T : ℝ} (hT : 0 ≤ T) :
    (∫ z, (qfbBackwardResidual U V a start T z) ^ 2
      ∂independentQuenchedLaw a.1 start) ≤
      2 * B ^ 2 + 32 * B ^ 2 * T ^ 2 + 2 * B ^ 2 *
        ((2 * T) ^ 4 + 6 * (2 * T) ^ 3 + 7 * (2 * T) ^ 2 + 2 * T) := by
  exact (residual_sq_quenched a.1 start (B := B) hT (qfbBackwardResidual U V a start T)
    (Measurable.of_uncurry_left (x := a) (f := fun x => qfbBackwardResidual U V x start T)
      (measurable_qfbBackwardResidual V hV start hT))
    (qfbBackwardResidual_sq_le_majorant V hB a start hT)).2

private lemma integrable_sq_of_uniform_quenched_bound {U : Rect}
    (D : StationaryModel) (start : Lattice)
    (f : (Environment × GridOffset U) × QuenchedSpace → ℝ) (hf : Measurable f)
    {K : ℝ} (hi : ∀ a : Environment × GridOffset U,
      Integrable (fun z => f (a, z) ^ 2) (independentQuenchedLaw a.1 start))
    (h : ∀ a : Environment × GridOffset U, (∫ z, f (a, z) ^ 2 ∂independentQuenchedLaw a.1 start) ≤ K) :
    Integrable (fun q => f q ^ 2) (tiledAugmentedQuenchedLaw D U start) := by
  have hm := hf.pow_const 2
  apply (Measure.integrable_compProd_iff hm.aestronglyMeasurable).2
  constructor
  · filter_upwards with a
    rw [tiledAugmentedQuenchedKernel_apply]
    exact hi a
  · apply Integrable.of_bound
      (hm.norm.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable) K
    filter_upwards with a
    rw [Real.norm_of_nonneg (integral_nonneg (fun z => norm_nonneg _)),
      tiledAugmentedQuenchedKernel_apply]
    change (∫ z, ‖f (a, z) ^ 2‖ ∂independentQuenchedLaw a.1 start) ≤ K
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using h a

/-- Annealing preserves forward residual square integrability: the conditional
moment bound is uniform in the initial augmented cell. -/
lemma integrable_qfbForwardResidual_sq_compProd {U : Rect}
    (D : StationaryModel) (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (start : Lattice) {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      (qfbForwardResidual U V q.1 start T q.2) ^ 2)
      (tiledAugmentedQuenchedLaw D U start) := by
  exact integrable_sq_of_uniform_quenched_bound D start
    (fun q => qfbForwardResidual U V q.1 start T q.2) (measurable_qfbForwardResidual V hV start hT)
    (fun a => integrable_qfbForwardResidual_sq_quenched V hV hB a start hT)
    (fun a => integral_qfbForwardResidual_sq_quenched_le V hV hB a start hT)

/-- The literal tiled forward residual is square integrable on its actual
augmented quenched law, with no residual integrability premise. -/
lemma integrable_qfbForwardResidual_sq_tiled
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (start : Lattice) {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      (qfbForwardResidual U (tiledArrowWeightedOriginCurrent G U ν hν P)
        q.1 start T q.2) ^ 2) (tiledAugmentedQuenchedLaw D U start) := by
  obtain ⟨B, hB⟩ := exists_tiledArrowWeightedOriginCurrent_common_bound G U ν hν P
  exact integrable_qfbForwardResidual_sq_compProd D
    (tiledArrowWeightedOriginCurrent G U ν hν P)
    (measurable_tiledArrowWeightedOriginCurrent G U ν hν P) hB start hT

/-- Annealing also preserves backward residual square integrability on the same
kernel; this does not assert that the backward endpoint is a martingale. -/
lemma integrable_qfbBackwardResidual_sq_compProd {U : Rect}
    (D : StationaryModel) (V : Axis → (Environment × GridOffset U) → ℝ)
    (hV : ∀ i, Measurable (V i)) {B : ℝ}
    (hB : ∀ i b, ‖V i b‖ ≤ B) (start : Lattice) {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      (qfbBackwardResidual U V q.1 start T q.2) ^ 2)
      (tiledAugmentedQuenchedLaw D U start) := by
  exact integrable_sq_of_uniform_quenched_bound D start
    (fun q => qfbBackwardResidual U V q.1 start T q.2) (measurable_qfbBackwardResidual V hV start hT)
    (fun a => integrable_qfbBackwardResidual_sq_quenched V hV hB a start hT)
    (fun a => integral_qfbBackwardResidual_sq_quenched_le V hV hB a start hT)

/-- The literal tiled backward residual is square integrable on the unchanged
augmented law; only its bracket comparison remains external for `hcur`. -/
lemma integrable_qfbBackwardResidual_sq_tiled
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (start : Lattice) {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      (qfbBackwardResidual U (tiledArrowWeightedOriginCurrent G U ν hν P)
        q.1 start T q.2) ^ 2) (tiledAugmentedQuenchedLaw D U start) := by
  obtain ⟨B, hB⟩ := exists_tiledArrowWeightedOriginCurrent_common_bound G U ν hν P
  exact integrable_qfbBackwardResidual_sq_compProd D
    (tiledArrowWeightedOriginCurrent G U ν hν P)
    (measurable_tiledArrowWeightedOriginCurrent G U ν hν P) hB start hT

/-- Terminal `hcur` reduction with both residual-square integrability premises
now proved.  Only the two genuine residual/bracket comparisons remain. -/
theorem integral_tiledDivergenceCurrent_sq_le_eight_of_residualBracket
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (start : Lattice) {T : ℝ} (hT : 0 ≤ T)
    (hF : (∫ q : (Environment × GridOffset U) × QuenchedSpace,
      (qfbForwardResidual U (tiledArrowWeightedOriginCurrent G U ν hν P)
        q.1 start T q.2) ^ 2 ∂tiledAugmentedQuenchedLaw D U start) ≤
      (tiledAnnealedOccupation D U (fun a =>
        (qfbForwardBracketDensity U
          (tiledArrowWeightedOriginCurrent G U ν hν P) a : ℂ)) start T).re)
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
    (integrable_qfbBackwardResidual_sq_tiled D G U ν hν P start hT) hF hB

/-- Changing-square-cell `hcur` with only the forward/backward bracket inputs.
The dyadic horizon, random unfinished count, `squareRect` radius, `m≥0`, and
`N_n²*sCell_n⁸` normalization are unchanged. -/
theorem dyadic_tiledDivergenceCurrent_hcur_coordinateDatum_of_residualBracket
    (D : StationaryModel) (G : ℕ → FiniteRangeFaceField)
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (i : Axis) (sCell : ℕ → ℝ) (C : ℝ)
    (hC : ∀ n (ω : Environment) (x : Lattice), |(G n).data.toFun ω x| ≤ C)
    (hsMass : ∀ n, max 1 (ν n)⁻¹ ≤ sCell n)
    (hsC : ∀ n, 2 * C ≤ sCell n) (start : Lattice) {m : ℝ} (hm : 0 ≤ m)
    (hF : ∀ n, (∫ q :
      (Environment × GridOffset (squareRect (N n) (hN n))) × QuenchedSpace,
      (qfbForwardResidual (squareRect (N n) (hN n))
        (tiledArrowWeightedOriginCurrent (G n) (squareRect (N n) (hN n)) (ν n) (hν n)
          (coordinateDatum i (sCell n • EuclideanSpace.single i (1 : ℝ))))
        q.1 start ((2 : ℝ) ^ n * m) q.2) ^ 2
      ∂tiledAugmentedQuenchedLaw D (squareRect (N n) (hN n)) start) ≤
      (tiledAnnealedOccupation D (squareRect (N n) (hN n)) (fun a =>
        (qfbForwardBracketDensity (squareRect (N n) (hN n))
          (tiledArrowWeightedOriginCurrent (G n) (squareRect (N n) (hN n)) (ν n) (hν n)
            (coordinateDatum i (sCell n • EuclideanSpace.single i (1 : ℝ)))) a : ℂ))
        start ((2 : ℝ) ^ n * m)).re)
    (hB : ∀ n, (∫ q :
      (Environment × GridOffset (squareRect (N n) (hN n))) × QuenchedSpace,
      (qfbBackwardResidual (squareRect (N n) (hN n))
        (tiledArrowWeightedOriginCurrent (G n) (squareRect (N n) (hN n)) (ν n) (hν n)
          (coordinateDatum i (sCell n • EuclideanSpace.single i (1 : ℝ))))
        q.1 start ((2 : ℝ) ^ n * m) q.2) ^ 2
      ∂tiledAugmentedQuenchedLaw D (squareRect (N n) (hN n)) start) ≤
      (tiledAnnealedOccupation D (squareRect (N n) (hN n)) (fun a =>
        (qfbBackwardBracketDensity (squareRect (N n) (hN n))
          (tiledArrowWeightedOriginCurrent (G n) (squareRect (N n) (hN n)) (ν n) (hν n)
            (coordinateDatum i (sCell n • EuclideanSpace.single i (1 : ℝ)))) a : ℂ))
        start ((2 : ℝ) ^ n * m)).re) :
    ∀ n, (∫ q : (Environment × GridOffset (squareRect (N n) (hN n))) × QuenchedSpace,
      (tiledQuenchedDivergenceCurrentIntegral (G n) (squareRect (N n) (hN n))
        (ν n) (hν n) (coordinateDatum i (sCell n • EuclideanSpace.single i (1 : ℝ)))
        q.1 start ((2 : ℝ) ^ n * m) q.2) ^ 2
      ∂tiledAugmentedQuenchedLaw D (squareRect (N n) (hN n)) start) ≤
        400 * ((2 : ℝ) ^ n * m) * (N n : ℝ) ^ 2 * sCell n ^ 8 := by
  have hTn (n : ℕ) : 0 ≤ (2 : ℝ) ^ n * m := mul_nonneg (by positivity) hm
  exact dyadic_tiledDivergenceCurrent_hcur_coordinateDatum_of_residualControl
    D G N hN ν hν i sCell C hC hsMass hsC start hm
    (fun n => integrable_qfbForwardResidual_sq_tiled D (G n)
      (squareRect (N n) (hN n)) (ν n) (hν n)
      (coordinateDatum i (sCell n • EuclideanSpace.single i (1 : ℝ))) start (hTn n))
    (fun n => integrable_qfbBackwardResidual_sq_tiled D (G n)
      (squareRect (N n) (hN n)) (ν n) (hν n)
      (coordinateDatum i (sCell n • EuclideanSpace.single i (1 : ℝ))) start (hTn n))
    hF hB

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
