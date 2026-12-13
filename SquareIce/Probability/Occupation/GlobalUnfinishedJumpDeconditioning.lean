import SquareIce.Probability.Occupation.DeterministicTimeUnfinishedJump
import SquareIce.Probability.Poisson.PostStraddleCount
import SquareIce.Probability.Poisson.IncrementDeconditioning
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option maxHeartbeats 400000

/-!
# Global integrability of the unfinished jump

The fixed-straddle correction is evaluated at the actual canonical count and
then deconditioned over the countable good-path straddle cover.  The key
analytic input is a uniform bound for one corrected innovation; it follows
from boundedness of the observable and does not assume any spatial corrector
band.  Conditional exponential first moments control the overshoot.

No optional-sampling statement, real-time filtration, PPP claim, `thm:main`,
or `qip` is made here.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk
namespace DeterministicTime

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel
open SquareIce.FixedTimePoisson
open SquareIce.PoissonRestart

/-- A uniform bound on one corrected skeleton innovation.  Unlike the bound
on the whole skeleton martingale, this is independent of the arrival index. -/
lemma norm_correctedSkeletonInnovation_le_uniform
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (C : ℕ → Choice) (k : ℕ) :
    ‖correctedSkeletonInnovation i F ω start C k‖ ≤
      1 + 2 * F.bound + (1 + 8 * F.bound) / 2 := by
  have hdrift : ‖(drift i (environmentSeen ω start C k) +
      complexEnvironmentGenerator F.toFun (environmentSeen ω start C k)) / 2‖ ≤
      (1 + 8 * F.bound) / 2 := by
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact (norm_add_le _ _).trans
      (add_le_add (norm_drift i _)
        (norm_complexEnvironmentGenerator_le_of_bound F.toFun F.norm_le _))
  unfold correctedSkeletonInnovation
  calc
    _ ≤ ‖latticeCoordinate i (spatialJump (C k)) +
        F.toFun (environmentSeen ω start C (k + 1)) -
        F.toFun (environmentSeen ω start C k)‖ +
        ‖(drift i (environmentSeen ω start C k) +
          complexEnvironmentGenerator F.toFun (environmentSeen ω start C k)) / 2‖ :=
      norm_sub_le _ _
    _ ≤ (‖latticeCoordinate i (spatialJump (C k)) +
        F.toFun (environmentSeen ω start C (k + 1))‖ +
        ‖F.toFun (environmentSeen ω start C k)‖) + _ :=
      add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ ((‖latticeCoordinate i (spatialJump (C k))‖ +
        ‖F.toFun (environmentSeen ω start C (k + 1))‖) +
        ‖F.toFun (environmentSeen ω start C k)‖) + _ := by
      exact add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    _ ≤ 1 + 2 * F.bound + (1 + 8 * F.bound) / 2 := by
      have h₁ := norm_latticeCoordinate_spatialJump i (C k)
      have h₂ := F.norm_le (environmentSeen ω start C (k + 1))
      have h₃ := F.norm_le (environmentSeen ω start C k)
      linarith

/-- Measurability of a fixed-straddle correction on the quenched product. -/
lemma measurable_unfinishedStraddleCorrection
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ) (k : ℕ) :
    Measurable (unfinishedStraddleCorrection i F ω start s k) := by
  have hJ : Measurable (fun z : RateTwoClockSpace × (ℕ → Choice) =>
      correctedSkeletonInnovation i F ω start z.2 k) := by
    have heq : (fun z : RateTwoClockSpace × (ℕ → Choice) =>
        correctedSkeletonInnovation i F ω start z.2 k) =
        (fun z => correctedSkeletonMartingale i F ω start z.2 (k + 1)) -
          (fun z => correctedSkeletonMartingale i F ω start z.2 k) := by
      funext z
      change correctedSkeletonInnovation i F ω start z.2 k =
        correctedSkeletonMartingale i F ω start z.2 (k + 1) -
          correctedSkeletonMartingale i F ω start z.2 k
      rw [correctedSkeletonMartingale_succ_eq_add_innovation]
      abel
    rw [heq]
    apply Measurable.sub
    · exact (((adapted_correctedSkeletonMartingale i F ω start (k + 1)).mono
        (correctedSkeletonFiltration.le (k + 1))).measurable.comp measurable_snd)
    · exact (((adapted_correctedSkeletonMartingale i F ω start k).mono
        (correctedSkeletonFiltration.le k)).measurable.comp measurable_snd)
  have hD : Measurable (fun z : RateTwoClockSpace × (ℕ → Choice) =>
      continuousCorrectedDrift i F ω start z.2 k) :=
    (stronglyMeasurable_continuousCorrectedDrift i F ω start k).measurable.comp
      measurable_snd
  have hV : Measurable (fun z : RateTwoClockSpace × (ℕ → Choice) =>
      rateTwoCenteredValue (quenchedOvershoot s k z)) := by
    exact (Complex.measurable_ofReal.comp (measurable_const.sub measurable_id)).comp
      (measurable_quenchedOvershoot s k)
  unfold unfinishedStraddleCorrection
  exact hJ.neg.sub (hV.mul hD)

lemma measurable_unfinishedStraddleCorrection_prod
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ) :
    Measurable (fun p : (RateTwoClockSpace × (ℕ → Choice)) × ℕ =>
      unfinishedStraddleCorrection i F ω start s p.2 p.1) := by
  apply measurable_from_prod_countable_left'
  · intro k
    exact measurable_unfinishedStraddleCorrection i F ω start s k
  · intro k k' z hk'
    rw [measurableAtom_of_measurableSingletonClass] at hk'
    have hkk : k' = k := by simpa only [mem_singleton_iff] using hk'
    subst k'
    rfl

/-- The correction evaluated at the actual canonical fixed-time count.  This
is total on all fibres; only on good fibres is it identified with the jump
clock's unfinished correction. -/
noncomputable def realizedUnfinishedCorrection
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (z : RateTwoClockSpace × (ℕ → Choice)) : ℂ :=
  unfinishedStraddleCorrection i F ω start (s : ℝ)
    (count canonicalGap s z.1) z

lemma measurable_realizedUnfinishedCorrection
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) : Measurable (realizedUnfinishedCorrection i F ω start s) := by
  let Z := RateTwoClockSpace × (ℕ → Choice)
  have hpair : Measurable (fun p : Z × ℕ =>
      unfinishedStraddleCorrection i F ω start (s : ℝ) p.2 p.1) :=
    measurable_unfinishedStraddleCorrection_prod i F ω start (s : ℝ)
  have hcount : Measurable (fun z : Z => count canonicalGap s z.1) :=
    (SquareIce.FixedTimePoisson.IncrementDeconditioning.measurable_count
      measurable_canonicalGap s).comp measurable_fst
  change Measurable ((fun p : Z × ℕ =>
    unfinishedStraddleCorrection i F ω start (s : ℝ) p.2 p.1) ∘
      (fun z : Z => (z, count canonicalGap s z.1)))
  exact Measurable.comp hpair (measurable_id.prodMk hcount)

/-- On a good fixed straddle, the realized and fixed-index corrections agree. -/
lemma realizedUnfinishedCorrection_eq_of_good_straddle
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} {k : ℕ} (z : RateTwoClockSpace × (ℕ → Choice))
    (hg : GoodRateTwoGaps z.1) (hz : z ∈ quenchedStraddle (s : ℝ) k) :
    realizedUnfinishedCorrection i F ω start s z =
      unfinishedStraddleCorrection i F ω start (s : ℝ) k z := by
  unfold realizedUnfinishedCorrection
  congr 2
  exact SquareIce.FixedTimePoisson.IncrementDeconditioning.count_eq_of_mem_straddleEvent
    (ClockBridge.goodPathOfGoodRateTwoGaps z.1 hg) hz

/-- The elementary dominating constant used for every stratum. -/
noncomputable def unfinishedJumpL1Bound (F : BoundedObservable) : ℝ :=
  1 + 2 * F.bound + (1 + 8 * F.bound) / 2 + (1 + 8 * F.bound)

lemma unfinishedJumpL1Bound_nonneg (F : BoundedObservable)
    (ω : Environment) (start : Lattice) : 0 ≤ unfinishedJumpL1Bound F := by
  have hF : 0 ≤ F.bound :=
    (norm_nonneg (F.toFun (translate start ω))).trans (F.norm_le _)
  unfold unfinishedJumpL1Bound
  positivity

/-- Pointwise domination of a fixed-straddle correction. -/
lemma norm_unfinishedStraddleCorrection_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ) (k : ℕ) (z : RateTwoClockSpace × (ℕ → Choice)) :
    ‖unfinishedStraddleCorrection i F ω start s k z‖ ≤
      1 + 2 * F.bound + (1 + 8 * F.bound) / 2 +
        ‖rateTwoCenteredValue (quenchedOvershoot s k z)‖ * (1 + 8 * F.bound) := by
  calc
    _ ≤ ‖-correctedSkeletonInnovation i F ω start z.2 k‖ +
        ‖rateTwoCenteredValue (quenchedOvershoot s k z) *
          continuousCorrectedDrift i F ω start z.2 k‖ := norm_sub_le _ _
    _ = ‖correctedSkeletonInnovation i F ω start z.2 k‖ +
        ‖rateTwoCenteredValue (quenchedOvershoot s k z)‖ *
          ‖continuousCorrectedDrift i F ω start z.2 k‖ := by
      rw [norm_neg, norm_mul]
    _ ≤ _ := add_le_add
      (norm_correctedSkeletonInnovation_le_uniform i F ω start z.2 k)
      (mul_le_mul_of_nonneg_left
        (norm_continuousCorrectedDrift_le i F ω start z.2 k) (norm_nonneg _))

/-- Nonnegativity of a rate-two exponential variate, used only to simplify
its absolute value in the first-moment estimate. -/
lemma ae_nonneg_expMeasure_two : ∀ᵐ x ∂expMeasure (2 : ℝ), 0 ≤ x := by
  rw [ae_iff]
  have heq : {a : ℝ | ¬0 ≤ a} = Set.Iio 0 := by ext; simp
  rw [heq, expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iio]
  exact lintegral_gammaPDF_of_nonpos le_rfl

/-- The uniform conditional `L¹` estimate for the unfinished correction. -/
theorem integral_norm_unfinishedStraddleCorrection_cond_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ} (hs : 0 < s) (k : ℕ) :
    (∫ z, ‖unfinishedStraddleCorrection i F ω start s k z‖
      ∂((independentQuenchedLaw ω start)[|quenchedStraddle s k])) ≤
        unfinishedJumpL1Bound F := by
  let Q := (independentQuenchedLaw ω start)[|quenchedStraddle s k]
  let _ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure
    (quenchedStraddle_ne_zero ω start hs k)
  let A : ℝ := 1 + 2 * F.bound + (1 + 8 * F.bound) / 2
  let B : ℝ := 1 + 8 * F.bound
  have hF : 0 ≤ F.bound :=
    (norm_nonneg (F.toFun (translate start ω))).trans (F.norm_le _)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hRlaw := hasLaw_quenchedOvershoot_cond_straddle ω start hs k
  have hR : Integrable (quenchedOvershoot s k) Q := by
    have hbase : Integrable (id : ℝ → ℝ) (expMeasure (2 : ℝ)) :=
      SquareIce.Probability.integrable_id_expMeasure_two
    have h := (hRlaw.measurePreserving (measurable_quenchedOvershoot s k)).integrable_comp
      (g := id) aestronglyMeasurable_id |>.2 hbase
    simpa only [Function.comp_def, id_eq] using h
  have hRint : (∫ z, quenchedOvershoot s k z ∂Q) = (1 / 2 : ℝ) := by
    have h := hRlaw.integral_comp (f := id) aestronglyMeasurable_id
    simpa only [Function.comp_apply, id_eq,
      SquareIce.Probability.integral_id_expMeasure_two] using h
  have hRnonneg : ∀ᵐ z ∂Q, 0 ≤ quenchedOvershoot s k z :=
    (hRlaw.ae_iff measurableSet_Ici.mem).2 ae_nonneg_expMeasure_two
  have hV : Integrable (fun z => rateTwoCenteredValue (quenchedOvershoot s k z)) Q := by
    change Integrable (rateTwoCenteredValue ∘ quenchedOvershoot s k) Q
    exact (hRlaw.measurePreserving (measurable_quenchedOvershoot s k)).integrable_comp
      integrable_rateTwoCenteredValue.1 |>.2 integrable_rateTwoCenteredValue
  have hVnorm_le : (∫ z, ‖rateTwoCenteredValue (quenchedOvershoot s k z)‖ ∂Q) ≤ 1 := by
    calc
      _ ≤ ∫ z, (1 / 2 : ℝ) + quenchedOvershoot s k z ∂Q := by
        apply integral_mono_ae hV.norm ((integrable_const _).add hR)
        filter_upwards [hRnonneg] with z hz
        change ‖(((1 / 2 : ℝ) - quenchedOvershoot s k z : ℝ) : ℂ)‖ ≤ _
        rw [Complex.norm_real, Real.norm_eq_abs]
        calc
          |(1 / 2 : ℝ) - quenchedOvershoot s k z| ≤
              |(1 / 2 : ℝ)| + |quenchedOvershoot s k z| := abs_sub _ _
          _ = (1 / 2 : ℝ) + quenchedOvershoot s k z := by
            rw [abs_of_nonneg hz]
            norm_num
      _ = 1 := by
        rw [integral_add (integrable_const _) hR, integral_const,
          probReal_univ, one_smul, hRint]
        norm_num
  have hdom : Integrable (fun z => A +
      ‖rateTwoCenteredValue (quenchedOvershoot s k z)‖ * B) Q :=
    (integrable_const A).add (hV.norm.mul_const B)
  have hcorr := integrable_unfinishedStraddleCorrection_cond i F ω start hs k
  calc
    _ ≤ ∫ z, A + ‖rateTwoCenteredValue (quenchedOvershoot s k z)‖ * B ∂Q := by
      apply integral_mono hcorr.norm hdom
      exact norm_unfinishedStraddleCorrection_le i F ω start s k
    _ = A + (∫ z, ‖rateTwoCenteredValue (quenchedOvershoot s k z)‖ ∂Q) * B := by
      rw [integral_add (integrable_const A) (hV.norm.mul_const B),
        integral_const, probReal_univ, one_smul, integral_mul_const]
    _ ≤ A + 1 * B := add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hVnorm_le hB)
    _ = unfinishedJumpL1Bound F := by
      dsimp [A, B, unfinishedJumpL1Bound]
      ring

/-- Conditional integrability pulls back to the unnormalised restricted
measure on a nonnull stratum. -/
lemma integrable_restrict_of_integrable_cond
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {P : Measure Ω} [IsFiniteMeasure P]
    {A : Set Ω} {f : Ω → E} (hA : P A ≠ 0)
    (hf : Integrable f (P[|A])) : Integrable f (P.restrict A) := by
  unfold ProbabilityTheory.cond at hf
  exact (integrable_inv_smul_measure hA (measure_ne_top _ _)).1 hf

/-- Total expectation over a stratum, including the null case. -/
lemma setIntegral_eq_measureReal_mul_cond
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    (A : Set Ω) (f : Ω → E) :
    (∫ x in A, f x ∂P) = P.real A • ∫ x, f x ∂(P[|A]) := by
  by_cases hzero : P A = 0
  · have hr : P.restrict A = 0 := Measure.restrict_eq_zero.mpr hzero
    have hc : P[|A] = 0 := ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hzero
    simp [hr, hc, measureReal_def, hzero]
  · have htop : P A ≠ ∞ := measure_ne_top _ _
    have hreal : (P A).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hzero, htop⟩
    rw [ProbabilityTheory.cond, integral_smul_measure, measureReal_def,
      ENNReal.toReal_inv, smul_smul, mul_inv_cancel₀ hreal, one_smul]

/-- The exact mass of a quenched straddle is the rate-two Poisson weight. -/
lemma measure_quenchedStraddle
    (ω : Environment) (start : Lattice) (s : ℝ≥0) (k : ℕ) :
    independentQuenchedLaw ω start (quenchedStraddle (s : ℝ) k) =
      ENNReal.ofReal (rateTwoPoissonWeight (s : ℝ) k) := by
  calc
    _ = rateTwoGapLaw (SquareIce.PoissonRestart.straddleEvent
        (fun i (g : RateTwoClockSpace) => g i) (s : ℝ) k) := by
      rw [quenchedStraddle_eq_preimage, independentQuenchedLaw,
        show Prod.fst ⁻¹' SquareIce.PoissonRestart.straddleEvent
          (fun i (g : RateTwoClockSpace) => g i) (s : ℝ) k =
          SquareIce.PoissonRestart.straddleEvent
            (fun i (g : RateTwoClockSpace) => g i) (s : ℝ) k ×ˢ
              (Set.univ : Set (ℕ → Choice)) by ext; simp,
        Measure.prod_prod, measure_univ, mul_one]
    _ = _ := by
      rw [SquareIce.PoissonRestart.measure_straddleEvent (by norm_num : (0 : ℝ) < 2)
        s.coe_nonneg (fun i => hasLaw_rateTwoGap i) iIndepFun_rateTwoGap]
      rfl

/-- Almost every quenched clock is good. -/
lemma ae_goodRateTwoGaps_quenched (ω : Environment) (start : Lattice) :
    ∀ᵐ z ∂independentQuenchedLaw ω start, GoodRateTwoGaps z.1 :=
  Measure.quasiMeasurePreserving_fst.ae ClockBridge.ae_goodRateTwoGaps

/-- The sampled correction agrees with the fixed correction on a fixed
straddle, except on the global bad-clock null set. -/
lemma realizedUnfinishedCorrection_ae_eq_on_straddle
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (k : ℕ) :
    realizedUnfinishedCorrection i F ω start s =ᵐ[
      (independentQuenchedLaw ω start).restrict (quenchedStraddle (s : ℝ) k)]
      unfinishedStraddleCorrection i F ω start (s : ℝ) k := by
  filter_upwards [ae_restrict_of_ae (ae_goodRateTwoGaps_quenched ω start),
    ae_restrict_mem (measurableSet_quenchedStraddle (s : ℝ) k)] with z hg hz
  exact realizedUnfinishedCorrection_eq_of_good_straddle i F ω start z hg hz

/-- Positive-time fixed-stratum integrability for the sampled correction. -/
lemma integrableOn_realizedUnfinishedCorrection_straddle
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (k : ℕ) :
    IntegrableOn (realizedUnfinishedCorrection i F ω start s)
      (quenchedStraddle (s : ℝ) k) (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  let E := quenchedStraddle (s : ℝ) k
  have hbase : Integrable (unfinishedStraddleCorrection i F ω start (s : ℝ) k)
      (P.restrict E) := by
    by_cases hzero : P E = 0
    · rw [Measure.restrict_eq_zero.mpr hzero]
      exact integrable_zero_measure
    · exact integrable_restrict_of_integrable_cond hzero
        (integrable_unfinishedStraddleCorrection_cond i F ω start (s.coe_pos.mpr hs) k)
  exact hbase.congr (realizedUnfinishedCorrection_ae_eq_on_straddle
    i F ω start s k).symm

/-- The exact stratum estimate for the sampled correction. -/
lemma setIntegral_norm_realizedUnfinishedCorrection_straddle_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (k : ℕ) :
    (∫ z in quenchedStraddle (s : ℝ) k,
      ‖realizedUnfinishedCorrection i F ω start s z‖
        ∂independentQuenchedLaw ω start) ≤
      (independentQuenchedLaw ω start).real (quenchedStraddle (s : ℝ) k) *
        unfinishedJumpL1Bound F := by
  have hnorm : (fun z => ‖realizedUnfinishedCorrection i F ω start s z‖) =ᵐ[
      (independentQuenchedLaw ω start).restrict (quenchedStraddle (s : ℝ) k)]
      (fun z => ‖unfinishedStraddleCorrection i F ω start (s : ℝ) k z‖) := by
    filter_upwards [realizedUnfinishedCorrection_ae_eq_on_straddle i F ω start s k]
      with z hz
    rw [hz]
  rw [integral_congr_ae hnorm, setIntegral_eq_measureReal_mul_cond, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (integral_norm_unfinishedStraddleCorrection_cond_le i F ω start (s.coe_pos.mpr hs) k)
    measureReal_nonneg

/-- Every positive-time stratum has zero unnormalised integral. -/
lemma setIntegral_realizedUnfinishedCorrection_straddle
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (k : ℕ) :
    (∫ z in quenchedStraddle (s : ℝ) k,
      realizedUnfinishedCorrection i F ω start s z
        ∂independentQuenchedLaw ω start) = 0 := by
  rw [integral_congr_ae (realizedUnfinishedCorrection_ae_eq_on_straddle
    i F ω start s k), setIntegral_eq_measureReal_mul_cond,
    integral_unfinishedStraddleCorrection_cond i F ω start (s.coe_pos.mpr hs) k,
    smul_zero]

/-- The good strata are AE pairwise disjoint and cover the quenched product. -/
lemma quenchedStraddle_aePartition
    (ω : Environment) (start : Lattice) (s : ℝ≥0) :
    Pairwise (Function.onFun (AEDisjoint (independentQuenchedLaw ω start))
      (fun k => quenchedStraddle (s : ℝ) k)) ∧
    (∀ᵐ z ∂independentQuenchedLaw ω start,
      z ∈ ⋃ k, quenchedStraddle (s : ℝ) k) := by
  constructor
  · intro a b hab
    change AEDisjoint (independentQuenchedLaw ω start)
      (quenchedStraddle (s : ℝ) a) (quenchedStraddle (s : ℝ) b)
    rw [AEDisjoint]
    apply measure_mono_null_ae (t := ∅) ?_ measure_empty
    filter_upwards [ae_goodRateTwoGaps_quenched ω start] with z hg
    rintro ⟨ha, hb⟩
    have hca := goodJumpClock_count_eq_of_quenchedStraddle z hg ha
    have hcb := goodJumpClock_count_eq_of_quenchedStraddle z hg hb
    exact hab (hca.symm.trans hcb)
  · filter_upwards [ae_goodRateTwoGaps_quenched ω start] with z hg
    have hg' : SquareIce.FullPlaneWalk.ArrivalCount.GoodPath quenchedGap z := by
      constructor
      · exact hg.positive
      · exact hg.unbounded
    exact SquareIce.FixedTimePoisson.IncrementDeconditioning.mem_iUnion_straddleEvent
      (T := quenchedGap) hg' s

/-- Real-valued straddle masses. -/
lemma measureReal_quenchedStraddle
    (ω : Environment) (start : Lattice) (s : ℝ≥0) (k : ℕ) :
    (independentQuenchedLaw ω start).real (quenchedStraddle (s : ℝ) k) =
      rateTwoPoissonWeight (s : ℝ) k := by
  rw [measureReal_def, measure_quenchedStraddle,
    ENNReal.toReal_ofReal (rateTwoPoissonWeight_nonneg s.coe_nonneg k)]

/-- The stratum norms are summable with a uniform majorant. -/
lemma summable_setIntegral_norm_realizedUnfinishedCorrection
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    Summable (fun k => ∫ z in quenchedStraddle (s : ℝ) k,
      ‖realizedUnfinishedCorrection i F ω start s z‖
        ∂independentQuenchedLaw ω start) := by
  have hmajor : Summable (fun k =>
      (independentQuenchedLaw ω start).real (quenchedStraddle (s : ℝ) k) *
        unfinishedJumpL1Bound F) := by
    have h := (summable_rateTwoPoissonWeight (s : ℝ)).mul_right
      (unfinishedJumpL1Bound F)
    apply h.congr
    intro k
    rw [measureReal_quenchedStraddle]
  apply Summable.of_nonneg_of_le
    (fun k => integral_nonneg (fun z => norm_nonneg _))
    (fun k => setIntegral_norm_realizedUnfinishedCorrection_straddle_le
      i F ω start hs k) hmajor

/-- Absolute integrability on the whole good-path straddle union. -/
lemma integrableOn_iUnion_realizedUnfinishedCorrection
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    IntegrableOn (realizedUnfinishedCorrection i F ω start s)
      (⋃ k, quenchedStraddle (s : ℝ) k) (independentQuenchedLaw ω start) := by
  exact integrableOn_iUnion_of_summable_integral_norm
    (integrableOn_realizedUnfinishedCorrection_straddle i F ω start hs)
    (summable_setIntegral_norm_realizedUnfinishedCorrection i F ω start hs)

/-- **Global unfinished-jump integrability at positive deterministic time.** -/
theorem integrable_realizedUnfinishedCorrection_pos
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    Integrable (realizedUnfinishedCorrection i F ω start s)
      (independentQuenchedLaw ω start) := by
  have h := integrableOn_iUnion_realizedUnfinishedCorrection i F ω start hs
  change Integrable (realizedUnfinishedCorrection i F ω start s)
    ((independentQuenchedLaw ω start).restrict (⋃ k, quenchedStraddle (s : ℝ) k)) at h
  rw [Measure.restrict_eq_self_of_ae_mem (quenchedStraddle_aePartition ω start s).2] at h
  exact h

/-- The uniform global `L¹` estimate, independent of positive time. -/
theorem integral_norm_realizedUnfinishedCorrection_pos_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    (∫ z, ‖realizedUnfinishedCorrection i F ω start s z‖
      ∂independentQuenchedLaw ω start) ≤ unfinishedJumpL1Bound F := by
  let P := independentQuenchedLaw ω start
  let E : ℕ → Set (RateTwoClockSpace × (ℕ → Choice)) :=
    fun k => quenchedStraddle (s : ℝ) k
  have hdisj := (quenchedStraddle_aePartition ω start s).1
  have hcover := (quenchedStraddle_aePartition ω start s).2
  have hnorm : IntegrableOn (fun z => ‖realizedUnfinishedCorrection i F ω start s z‖)
      (⋃ k, E k) P := (integrableOn_iUnion_realizedUnfinishedCorrection
    i F ω start hs).norm
  have hsum := summable_setIntegral_norm_realizedUnfinishedCorrection i F ω start hs
  have hmajor : Summable (fun k => P.real (E k) * unfinishedJumpL1Bound F) := by
    have h := (summable_rateTwoPoissonWeight (s : ℝ)).mul_right
      (unfinishedJumpL1Bound F)
    apply h.congr
    intro k
    rw [measureReal_quenchedStraddle]
  calc
    _ = ∫ z in ⋃ k, E k, ‖realizedUnfinishedCorrection i F ω start s z‖ ∂P := by
      rw [Measure.restrict_eq_self_of_ae_mem hcover]
    _ = ∑' k, ∫ z in E k, ‖realizedUnfinishedCorrection i F ω start s z‖ ∂P := by
      exact integral_iUnion_ae (fun k => (measurableSet_quenchedStraddle
        (s : ℝ) k).nullMeasurableSet) hdisj hnorm
    _ ≤ ∑' k, P.real (E k) * unfinishedJumpL1Bound F := by
      apply Summable.tsum_le_tsum
        (fun k => setIntegral_norm_realizedUnfinishedCorrection_straddle_le
          i F ω start hs k) hsum hmajor
    _ = unfinishedJumpL1Bound F := by
      have hreal (k : ℕ) : P.real (E k) = rateTwoPoissonWeight (s : ℝ) k :=
        measureReal_quenchedStraddle ω start s k
      simp_rw [hreal]
      rw [tsum_mul_right, tsum_rateTwoPoissonWeight, one_mul]

/-- **Unconditional deconditioning of the centre cancellation at positive
time.**  No independent-increment or optional-stopping premise is used. -/
theorem integral_realizedUnfinishedCorrection_pos
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    (∫ z, realizedUnfinishedCorrection i F ω start s z
      ∂independentQuenchedLaw ω start) = 0 := by
  let P := independentQuenchedLaw ω start
  let E : ℕ → Set (RateTwoClockSpace × (ℕ → Choice)) :=
    fun k => quenchedStraddle (s : ℝ) k
  have hdisj := (quenchedStraddle_aePartition ω start s).1
  have hcover := (quenchedStraddle_aePartition ω start s).2
  have hint := integrableOn_iUnion_realizedUnfinishedCorrection i F ω start hs
  calc
    _ = ∫ z in ⋃ k, E k, realizedUnfinishedCorrection i F ω start s z ∂P := by
      rw [Measure.restrict_eq_self_of_ae_mem hcover]
    _ = ∑' k, ∫ z in E k, realizedUnfinishedCorrection i F ω start s z ∂P := by
      exact integral_iUnion_ae (fun k => (measurableSet_quenchedStraddle
        (s : ℝ) k).nullMeasurableSet) hdisj hint
    _ = 0 := by
      change (∑' k, ∫ z in quenchedStraddle (s : ℝ) k,
        realizedUnfinishedCorrection i F ω start s z
          ∂independentQuenchedLaw ω start) = 0
      simp_rw [setIntegral_realizedUnfinishedCorrection_straddle i F ω start hs]
      exact tsum_zero

/-- The realized correction fits the actual continuous corrected process on
every good clock fibre, with the completed count selected by the path itself. -/
theorem continuousCorrectedProcess_eq_completedJump_add_realizedCorrection
    (z : RateTwoClockSpace × (ℕ → Choice)) (hg : GoodRateTwoGaps z.1)
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    continuousCorrectedProcess (goodJumpClock z.1 hg) i F ω start z.2 (s : ℝ) =
      completedJumpRawProcess i F ω start (count canonicalGap s z.1 + 1) z +
        realizedUnfinishedCorrection i F ω start s z := by
  have hg' : SquareIce.FullPlaneWalk.ArrivalCount.GoodPath quenchedGap z := by
    constructor
    · exact hg.positive
    · exact hg.unbounded
  have hcount : ArrivalCount.arrivalNCardNN quenchedGap s z = count canonicalGap s z.1 := by
    change ArrivalCount.arrivalNCardNN canonicalGap s z.1 = count canonicalGap s z.1
    exact (ClockBridge.canonical_count_eq_arrivalNCardNN z.1 s).symm
  have hk : z ∈ quenchedStraddle (s : ℝ) (count canonicalGap s z.1) := by
    rw [← hcount]
    exact PostStraddleCount.straddleEvent_arrivalNCardNN quenchedGap z hg' s
  rw [realizedUnfinishedCorrection_eq_of_good_straddle i F ω start z hg hk]
  exact continuousCorrectedProcess_eq_completedJump_add_unfinishedCorrection
    z hg i F ω start hk

/-- At zero, pathwise zero identifies the correction with the negative of the
first completed raw innovation. -/
lemma realizedUnfinishedCorrection_zero_eq_neg_completed_of_good
    (z : RateTwoClockSpace × (ℕ → Choice)) (hg : GoodRateTwoGaps z.1)
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    realizedUnfinishedCorrection i F ω start 0 z =
      -completedJumpRawProcess i F ω start 1 z := by
  have hgood : SquareIce.FullPlaneWalk.ArrivalCount.GoodPath canonicalGap z.1 :=
    ClockBridge.goodPathOfGoodRateTwoGaps z.1 hg
  have hcount : count canonicalGap 0 z.1 = 0 :=
    SquareIce.FullPlaneWalk.ArrivalCount.arrivalNCardNN_zero canonicalGap z.1 hgood
  have h := continuousCorrectedProcess_eq_completedJump_add_realizedCorrection
    z hg i F ω start (0 : ℝ≥0)
  simp only [NNReal.coe_zero] at h
  rw [continuousCorrectedProcess_zero, hcount, Nat.zero_add] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- Integrability at zero, without conditioning on degenerate later strata. -/
theorem integrable_realizedUnfinishedCorrection_zero
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    Integrable (realizedUnfinishedCorrection i F ω start 0)
      (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  have hcompleted : Integrable (completedJumpRawProcess i F ω start 1) P := by
    change Integrable (completedJumpRawProcess i F ω start 1)
      (independentQuenchedLaw ω start)
    rw [independentQuenchedLaw_eq_dynkin]
    exact integrable_completedJumpRawProcess i F ω start 1
  have heq : realizedUnfinishedCorrection i F ω start 0 =ᵐ[P]
      (fun z => -completedJumpRawProcess i F ω start 1 z) := by
    filter_upwards [ae_goodRateTwoGaps_quenched ω start] with z hg
    exact realizedUnfinishedCorrection_zero_eq_neg_completed_of_good z hg i F ω start
  exact hcompleted.neg.congr heq.symm

/-- Unconditional centre cancellation at zero, again using the pathwise-zero
identity rather than positive-straddle conditioning. -/
theorem integral_realizedUnfinishedCorrection_zero
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    (∫ z, realizedUnfinishedCorrection i F ω start 0 z
      ∂independentQuenchedLaw ω start) = 0 := by
  let P := independentQuenchedLaw ω start
  have heq : realizedUnfinishedCorrection i F ω start 0 =ᵐ[P]
      (fun z => -completedJumpRawProcess i F ω start 1 z) := by
    filter_upwards [ae_goodRateTwoGaps_quenched ω start] with z hg
    exact realizedUnfinishedCorrection_zero_eq_neg_completed_of_good z hg i F ω start
  have hcompleted : (∫ z, completedJumpRawProcess i F ω start 1 z ∂P) = 0 := by
    change (∫ z, completedJumpRawProcess i F ω start 1 z
      ∂independentQuenchedLaw ω start) = 0
    rw [independentQuenchedLaw_eq_dynkin]
    simpa [completedJumpRawProcess] using
      (integral_sum_rawContinuousDynkinInnovation i F ω start 1)
  rw [integral_congr_ae heq, integral_neg, hcompleted, neg_zero]

/-- Global unfinished-jump integrability at every nonnegative deterministic
time. -/
theorem integrable_realizedUnfinishedCorrection
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    Integrable (realizedUnfinishedCorrection i F ω start s)
      (independentQuenchedLaw ω start) := by
  by_cases hs : s = 0
  · subst s
    exact integrable_realizedUnfinishedCorrection_zero i F ω start
  · exact integrable_realizedUnfinishedCorrection_pos i F ω start (pos_iff_ne_zero.mpr hs)

/-- Unconditional mean zero of the count-varying unfinished correction at
every nonnegative deterministic time. -/
theorem integral_realizedUnfinishedCorrection
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    (∫ z, realizedUnfinishedCorrection i F ω start s z
      ∂independentQuenchedLaw ω start) = 0 := by
  by_cases hs : s = 0
  · subst s
    exact integral_realizedUnfinishedCorrection_zero i F ω start
  · exact integral_realizedUnfinishedCorrection_pos i F ω start (pos_iff_ne_zero.mpr hs)

end
end DeterministicTime
end SquareIce.FullPlaneWalk
