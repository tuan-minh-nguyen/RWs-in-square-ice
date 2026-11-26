/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

All constructions and proofs in this file are native to the pinned SquareIce
source revision. No external compiled artifacts are used.
-/
import SquareIce.Probability.CorrectedNaturalMixedCurrentCompensation

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Mixed current compensation on the initial no-arrival stratum

The bottom-past initial case is proved from the actual residual-first-gap and
initial-choice law. The initial Doob density is identified with the raw
initial Hermitian product moment. Both mixed cross terms and the
completed-holding residual remain present.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalMixedZeroArrival

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.CompletedArrival.SecondMoment
open SquareIce.FullPlaneWalk.CompletedArrival.PredictableCovariation
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealTimeSecondMoment
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridHermitian
open SquareIce.FullPlaneWalk.CorrectedNaturalProjectedCurrentMartingale
open SquareIce.FullPlaneWalk.CorrectedNaturalMixedCurrentCompensation

/-- The initial completed-arrival Hermitian Doob density is exactly the raw
initial innovation product moment. In particular it is deterministic; there
is no positive-prefix choice kernel in this case. -/
theorem completedHermitianBracketDensity_zero
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (z : (ℕ → ℝ) × (ℕ → Choice)) :
    completedHermitianBracketDensity i j F ω start 0 z =
      ∫ w, rawContinuousDynkinInnovation w.1 i F ω start w.2 0 *
        conj (rawContinuousDynkinInnovation w.1 j F ω start w.2 0)
        ∂dynkinQuenchedClockSkeletonLaw ω start := by
  unfold completedHermitianBracketDensity completedJumpHermitianCovariation
  rw [show (1 : ℕ) = 0 + 1 by omega, predictablePart_add_one,
    predictablePart_zero]
  simp only [zero_add, zero_mul, map_zero, sub_zero, Pi.zero_apply,
    completedJumpRawProcess, Finset.range_zero, Finset.sum_empty, Finset.range_one,
    Finset.sum_singleton]
  rw [show (fun _ : (ℕ → ℝ) × (ℕ → Choice) => (0 : ℂ)) = 0 from rfl,
    sub_zero]
  change (dynkinQuenchedClockSkeletonLaw ω start)[
    fun w => rawContinuousDynkinInnovation w.1 i F ω start w.2 0 *
      conj (rawContinuousDynkinInnovation w.1 j F ω start w.2 0) | ⊥] z = _
  rw [condExp_bot]

/-- Exact mixed second moment of the unfinished initial correction. On the
zero-arrival stratum its bottom-past conditional mean is the actual initial
Hermitian Doob density. -/
theorem condExp_unfinishedStraddleCorrection_mul_conj_zero
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) 0]
    Q[(fun z => unfinishedStraddleCorrection i F ω start (s : ℝ) 0 z *
        conj (unfinishedStraddleCorrection j F ω start (s : ℝ) 0 z)) |
      realTimeStratumPast 0] =ᵐ[Q]
      completedHermitianBracketDensity i j F ω start 0 := by
  let P := independentQuenchedLaw ω start
  let Q := P[|quenchedStraddle (s : ℝ) 0]
  let _ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure
    (quenchedStraddle_ne_zero ω start (s.coe_pos.mpr hs) 0)
  let Y := initialRealTimeNext (s : ℝ)
  let Ji := initialCorrectedChoiceIncrement i F ω start
  let Jj := initialCorrectedChoiceIncrement j F ω start
  let di : ℂ := drift i (translate start ω) +
    complexEnvironmentGenerator F.toFun (translate start ω)
  let dj : ℂ := drift j (translate start ω) +
    complexEnvironmentGenerator F.toFun (translate start ω)
  let H : ℝ × Choice → ℂ := fun y =>
    (Ji y.2 + rateTwoCenteredValue y.1 * di) *
      conj (Jj y.2 + rateTwoCenteredValue y.1 * dj)
  have hHm : StronglyMeasurable H := by
    apply StronglyMeasurable.mul
    · apply StronglyMeasurable.add
      · exact ((measurable_of_countable Ji).comp measurable_snd).stronglyMeasurable
      · exact (Complex.measurable_ofReal.comp
          (measurable_const.sub measurable_fst)).stronglyMeasurable.mul stronglyMeasurable_const
    · apply Complex.continuous_conj.comp_stronglyMeasurable
      apply StronglyMeasurable.add
      · exact ((measurable_of_countable Jj).comp measurable_snd).stronglyMeasurable
      · exact (Complex.measurable_ofReal.comp
          (measurable_const.sub measurable_fst)).stronglyMeasurable.mul stronglyMeasurable_const
  have hfun : (fun z => unfinishedStraddleCorrection i F ω start (s : ℝ) 0 z *
      conj (unfinishedStraddleCorrection j F ω start (s : ℝ) 0 z)) =
      fun z => H (Y z) := by
    funext z
    simp only [H, Y, Ji, Jj, di, dj, initialRealTimeNext,
      unfinishedStraddleCorrection, correctedSkeletonInnovation_zero_eq_initial,
      continuousCorrectedDrift, environmentSeen, walkState_zero, map_add,
      map_neg, map_sub]
    ring
  have hlaw : HasLaw Y ((expMeasure (2 : ℝ)).prod (choicePMF ω start).toMeasure) Q :=
    hasLaw_initialRealTimeNext_zero ω start (s.coe_pos.mpr hs)
  have htransport := hlaw.integral_comp (f := H) hHm.aestronglyMeasurable
  have hraw : (∫ z, rawContinuousDynkinInnovation z.1 i F ω start z.2 0 *
      conj (rawContinuousDynkinInnovation z.1 j F ω start z.2 0)
      ∂dynkinQuenchedClockSkeletonLaw ω start) =
      ∫ y, H y ∂(expMeasure (2 : ℝ)).prod (choicePMF ω start).toMeasure := by
    let X₀ := fun z : (ℕ → ℝ) × (ℕ → Choice) => (z.1 0, z.2 0)
    have ht := (hasLaw_initialHoldingChoice ω start).integral_comp
      (f := H) hHm.aestronglyMeasurable
    calc
      _ = ∫ z, (H ∘ X₀) z ∂dynkinQuenchedClockSkeletonLaw ω start := by
        apply integral_congr_ae
        filter_upwards with z
        simp only [Function.comp_apply, H, X₀, Ji, Jj, di, dj]
        have hrawi : rawContinuousDynkinInnovation z.1 i F ω start z.2 0 =
            Ji (z.2 0) + rateTwoCenteredValue (z.1 0) * di := by
          simp [rawContinuousDynkinInnovation, correctedSkeletonInnovation_zero_eq_initial,
            rateTwoCenteredHolding, rateTwoCenteredValue, continuousCorrectedDrift,
            environmentSeen, Ji, di]
        have hrawj : rawContinuousDynkinInnovation z.1 j F ω start z.2 0 =
            Jj (z.2 0) + rateTwoCenteredValue (z.1 0) * dj := by
          simp [rawContinuousDynkinInnovation, correctedSkeletonInnovation_zero_eq_initial,
            rateTwoCenteredHolding, rateTwoCenteredValue, continuousCorrectedDrift,
            environmentSeen, Jj, dj]
        rw [hrawi, hrawj]
      _ = _ := by simpa only [X₀] using ht
  change Q[fun z => unfinishedStraddleCorrection i F ω start (s : ℝ) 0 z *
    conj (unfinishedStraddleCorrection j F ω start (s : ℝ) 0 z) | ⊥] =ᵐ[Q] _
  rw [condExp_bot]
  apply ae_of_all
  intro z
  change (∫ z, unfinishedStraddleCorrection i F ω start (s : ℝ) 0 z *
    conj (unfinishedStraddleCorrection j F ω start (s : ℝ) 0 z) ∂Q) = _
  rw [hfun]
  rw [show (∫ z, H (Y z) ∂Q) = ∫ y, H y
      ∂(expMeasure (2 : ℝ)).prod (choicePMF ω start).toMeasure from htransport]
  rw [← hraw, completedHermitianBracketDensity_zero]

/-- The mixed unfinished product moment on every real-time count stratum.
The successor case is the already native positive-prefix kernel theorem. -/
theorem condExp_unfinishedStraddleCorrection_mul_conj_stratum
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (k : ℕ) :
    let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k]
    Q[(fun z => unfinishedStraddleCorrection i F ω start (s : ℝ) k z *
        conj (unfinishedStraddleCorrection j F ω start (s : ℝ) k z)) |
      realTimeStratumPast k] =ᵐ[Q]
      completedHermitianBracketDensity i j F ω start k := by
  cases k with
  | zero => exact condExp_unfinishedStraddleCorrection_mul_conj_zero i j F ω start hs
  | succ a => exact condExp_unfinishedStraddleCorrection_mul_conj_succ i j F ω start hs a

private lemma memLp_cond_of_memLp_zero {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {A : Set Ω} {f : Ω → E} {p : ℝ≥0∞}
    (hA : P A ≠ 0) (hf : MemLp f p P) : MemLp f p (P[|A]) := by
  unfold ProbabilityTheory.cond
  exact (hf.restrict A).smul_measure (by simp [hA])

private lemma condExp_conj_eq_zero_of_condExp_eq_zero_zero
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} (X : Ω → ℂ) (hX : Integrable X P)
    (hzero : P[X | m] =ᵐ[P] 0) :
    P[fun z => conj (X z) | m] =ᵐ[P] 0 := by
  have hcomm := Complex.conjCLE.toContinuousLinearMap.comp_condExp_comm
    (μ := P) (m := m) hX
  filter_upwards [hcomm, hzero] with z hz h0
  change P[fun w => conj (X w) | m] z = 0
  have hfun : (Complex.conjCLE.toContinuousLinearMap ∘ X) =
      (fun w => conj (X w)) := by
    funext w
    rfl
  rw [hfun] at hz
  calc
    _ = conj (P[X | m] z) := hz.symm
    _ = 0 := by rw [h0]; exact map_zero _

private lemma condExp_unfinishedHermitianResidue_sub_zero
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    (Xi Xj Ri Rj B : Ω → ℂ) (hXi : StronglyMeasurable[m] Xi)
    (hXj : StronglyMeasurable[m] Xj) (hXimem : MemLp Xi 2 P)
    (hXjmem : MemLp Xj 2 P) (hRimem : MemLp Ri 2 P) (hRjmem : MemLp Rj 2 P)
    (hRiint : Integrable Ri P) (hRjint : Integrable Rj P)
    (hRizero : P[Ri | m] =ᵐ[P] 0) (hRjzero : P[Rj | m] =ᵐ[P] 0)
    (hRR : P[fun z => Ri z * conj (Rj z) | m] =ᵐ[P] B) :
    P[fun z => unfinishedHermitianResidue (Xi z - Ri z) (Xj z - Rj z)
      (Ri z) (Rj z) | m] =ᵐ[P] -B := by
  let _ : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  let _ : SigmaFinite (P.trim hm) := inferInstance
  have hRRint : Integrable (fun z => Ri z * conj (Rj z)) P := by
    have hstar : MemLp (fun z => conj (Rj z)) 2 P := by
      change MemLp (star Rj) 2 P
      exact hRjmem.star
    exact hRimem.integrable_mul hstar
  have hC1int : Integrable (fun z => Xi z * conj (Rj z)) P := by
    have hstar : MemLp (fun z => conj (Rj z)) 2 P := by
      change MemLp (star Rj) 2 P
      exact hRjmem.star
    exact hXimem.integrable_mul hstar
  have hC2int : Integrable (fun z => Ri z * conj (Xj z)) P := by
    have hstar : MemLp (fun z => conj (Xj z)) 2 P := by
      change MemLp (star Xj) 2 P
      exact hXjmem.star
    exact hRimem.integrable_mul hstar
  have hRjcint : Integrable (fun z => conj (Rj z)) P :=
    hRjmem.star.integrable one_le_two
  have hRjc0 : P[fun z => conj (Rj z) | m] =ᵐ[P] 0 :=
    condExp_conj_eq_zero_of_condExp_eq_zero_zero Rj hRjint hRjzero
  have hpull1 := condExp_bilin_of_stronglyMeasurable_left
    (μ := P) (m := m) (ContinuousLinearMap.mul ℝ ℂ) hXi hC1int hRjcint
  have hC10 : P[fun z => Xi z * conj (Rj z) | m] =ᵐ[P] 0 := by
    filter_upwards [hpull1, hRjc0] with z hz h0
    change P[fun w => Xi w * conj (Rj w) | m] z =
      Xi z * P[fun w => conj (Rj w) | m] z at hz
    simp only [Pi.zero_apply] at h0
    change P[fun w => Xi w * conj (Rj w) | m] z = 0
    rw [hz, h0, mul_zero]
  have hpull2 := condExp_bilin_of_stronglyMeasurable_right
    (μ := P) (m := m) (ContinuousLinearMap.mul ℝ ℂ)
      (Complex.continuous_conj.comp_stronglyMeasurable hXj) hC2int hRiint
  have hC20 : P[fun z => Ri z * conj (Xj z) | m] =ᵐ[P] 0 := by
    filter_upwards [hpull2, hRizero] with z hz h0
    change P[fun w => Ri w * conj (Xj w) | m] z =
      P[Ri | m] z * conj (Xj z) at hz
    simp only [Pi.zero_apply] at h0
    change P[fun w => Ri w * conj (Xj w) | m] z = 0
    rw [hz, h0, zero_mul]
  have hpoint : (fun z => unfinishedHermitianResidue (Xi z - Ri z) (Xj z - Rj z)
      (Ri z) (Rj z)) = -(fun z => Ri z * conj (Rj z)) +
        (fun z => Xi z * conj (Rj z)) + (fun z => Ri z * conj (Xj z)) := by
    funext z
    simp only [Pi.add_apply, Pi.neg_apply]
    unfold unfinishedHermitianResidue
    simp only [map_sub]
    ring
  have hchange := condExp_congr_ae (μ := P) (m := m) hpoint.eventuallyEq
  have hadd := condExp_add (hRRint.neg.add hC1int) hC2int m
  have hadd' := condExp_add hRRint.neg hC1int m
  have hneg := condExp_neg (fun z => Ri z * conj (Rj z)) m (μ := P)
  filter_upwards [hchange, hadd, hadd', hneg, hC10, hC20, hRR]
    with z hch ha hb hn h1 h2 hRRz
  change P[fun w => unfinishedHermitianResidue (Xi w - Ri w) (Xj w - Rj w)
    (Ri w) (Rj w) | m] z = (-B) z
  rw [hch]
  change P[-(fun w => Ri w * conj (Rj w)) + (fun w => Xi w * conj (Rj w)) +
    (fun w => Ri w * conj (Xj w)) | m] z = (-B) z
  rw [ha]
  simp only [Pi.add_apply]
  rw [hb]
  simp only [Pi.add_apply, Pi.neg_apply] at hn ⊢
  rw [hn, h1, h2]
  simp only [Pi.zero_apply, add_zero]
  rw [hRRz]

private lemma stronglyMeasurable_realTimeAgeDriftCorrection_zero
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ) (k : ℕ) :
    StronglyMeasurable[realTimeStratumPast k]
      (realTimeAgeDriftCorrection i F ω start s k) := by
  cases k with
  | zero =>
      change StronglyMeasurable[⊥] (fun z : QuenchedSpace =>
        (s : ℂ) * continuousCorrectedDrift i F ω start z.2 0)
      have heq : (fun z : QuenchedSpace => (s : ℂ) *
          continuousCorrectedDrift i F ω start z.2 0) =
          (fun _ : QuenchedSpace => (s : ℂ) *
            (drift i (translate start ω) +
              complexEnvironmentGenerator F.toFun (translate start ω))) := by
        funext z
        simp [continuousCorrectedDrift, environmentSeen]
      rw [heq]
      exact stronglyMeasurable_const
  | succ a =>
      let m := realTimeStratumPast (a + 1)
      have hp : Measurable[m] (realTimePast a) := Measurable.of_comap_le le_rfl
      have hage : Measurable[m] (fun z => realTimeCurrentAge s (realTimePast a z).1) :=
        (measurable_realTimeCurrentAge s a).comp (measurable_fst.comp hp)
      have hdrift : Measurable[m] (fun z : QuenchedSpace =>
          continuousCorrectedDrift i F ω start
            (prefixChoices (frestrictLe a z.2)) (a + 1)) :=
        (measurable_of_countable (fun h : (j : ↥(Finset.Iic a)) → Choice =>
          continuousCorrectedDrift i F ω start (prefixChoices h) (a + 1))).comp
            (measurable_snd.comp hp)
      exact (Complex.measurable_ofReal.comp hage).stronglyMeasurable.mul
        hdrift.stronglyMeasurable

/-- Signed conditional mean of the complete mixed unfinished residue on every
count stratum. This includes the initial bottom-past case and retains both
past/current terms in addition to the unfinished self product. -/
theorem condExp_unfinishedHermitianResidue_stratum
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (k : ℕ) :
    let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k]
    Q[(fun z => unfinishedHermitianResidue
        (stoppedValue (completedJumpRawProcess i F ω start)
          (firstArrivalAfter (s : ℝ)) z)
        (stoppedValue (completedJumpRawProcess j F ω start)
          (firstArrivalAfter (s : ℝ)) z)
        (unfinishedStraddleCorrection i F ω start (s : ℝ) k z)
        (unfinishedStraddleCorrection j F ω start (s : ℝ) k z)) |
      realTimeStratumPast k] =ᵐ[Q]
      -(completedHermitianBracketDensity i j F ω start k) := by
  let P := independentQuenchedLaw ω start
  let Q := P[|quenchedStraddle (s : ℝ) k]
  let _ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure
    (quenchedStraddle_ne_zero ω start (s.coe_pos.mpr hs) k)
  let Mi := stoppedValue (completedJumpRawProcess i F ω start) (firstArrivalAfter (s : ℝ))
  let Mj := stoppedValue (completedJumpRawProcess j F ω start) (firstArrivalAfter (s : ℝ))
  let Ri := unfinishedStraddleCorrection i F ω start (s : ℝ) k
  let Rj := unfinishedStraddleCorrection j F ω start (s : ℝ) k
  let Xi : QuenchedSpace → ℂ := fun z => completedJumpRawProcess i F ω start k z -
    realTimeAgeDriftCorrection i F ω start (s : ℝ) k z
  let Xj : QuenchedSpace → ℂ := fun z => completedJumpRawProcess j F ω start k z -
    realTimeAgeDriftCorrection j F ω start (s : ℝ) k z
  have hgood : ∀ᵐ z ∂Q, GoodRateTwoGaps z.1 :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le (ae_goodRateTwoGaps_quenched ω start)
  have hmem (l : Axis) : MemLp (unfinishedStraddleCorrection l F ω start (s : ℝ) k) 2 Q := by
    apply (memLp_two_iff_integrable_sq_norm
      (measurable_unfinishedStraddleCorrection l F ω start (s : ℝ) k).aestronglyMeasurable).2
    simpa only [Complex.normSq_eq_norm_sq] using
      integrable_normSq_unfinishedStraddleCorrection_cond l F ω start (s.coe_pos.mpr hs) k
  have hdec (l : Axis) :
      (stoppedValue (completedJumpRawProcess l F ω start) (firstArrivalAfter (s : ℝ))) =ᵐ[Q]
        (fun z => completedJumpRawProcess l F ω start k z -
          realTimeAgeDriftCorrection l F ω start (s : ℝ) k z) -
        unfinishedStraddleCorrection l F ω start (s : ℝ) k := by
    filter_upwards [hgood, ae_cond_mem (measurableSet_quenchedStraddle (s : ℝ) k)]
      with z hg hz
    rw [stoppedValue_completedJumpRawProcess_straddle z hg l F ω start hz]
    have hsum : completedJumpRawProcess l F ω start (k + 1) z =
        completedJumpRawProcess l F ω start k z +
          rawContinuousDynkinInnovation z.1 l F ω start z.2 k := by
      simp [completedJumpRawProcess, Finset.sum_range_succ]
    rw [hsum, raw_eq_neg_unfinished_sub_ageCorrection]
    change _ = (completedJumpRawProcess l F ω start k z -
      realTimeAgeDriftCorrection l F ω start (s : ℝ) k z) -
      unfinishedStraddleCorrection l F ω start (s : ℝ) k z
    ring
  have hMi : Mi =ᵐ[Q] Xi - Ri := hdec i
  have hMj : Mj =ᵐ[Q] Xj - Rj := hdec j
  have hMX_i : (fun z => Mi z + Ri z) =ᵐ[Q] Xi := by
    filter_upwards [hMi] with z hz
    change Mi z = Xi z - Ri z at hz
    rw [hz]
    ring
  have hMX_j : (fun z => Mj z + Rj z) =ᵐ[Q] Xj := by
    filter_upwards [hMj] with z hz
    change Mj z = Xj z - Rj z at hz
    rw [hz]
    ring
  have hMimem : MemLp Mi 2 Q := memLp_cond_of_memLp_zero
    (quenchedStraddle_ne_zero ω start (s.coe_pos.mpr hs) k)
    (memLp_completedJumpRawProcess_firstArrivalAfter_two_independent i F ω start s)
  have hMjmem : MemLp Mj 2 Q := memLp_cond_of_memLp_zero
    (quenchedStraddle_ne_zero ω start (s.coe_pos.mpr hs) k)
    (memLp_completedJumpRawProcess_firstArrivalAfter_two_independent j F ω start s)
  have hXimem : MemLp Xi 2 Q := (hMimem.add (hmem i)).ae_eq hMX_i
  have hXjmem : MemLp Xj 2 Q := (hMjmem.add (hmem j)).ae_eq hMX_j
  have hXimeas : StronglyMeasurable[realTimeStratumPast k] Xi := by
    apply StronglyMeasurable.sub
    · cases k with
      | zero =>
          change StronglyMeasurable[⊥] (completedJumpRawProcess i F ω start 0)
          exact stronglyMeasurable_const
      | succ a => exact stronglyMeasurable_completedJumpRawProcess_realTimePast i F ω start a
    · exact stronglyMeasurable_realTimeAgeDriftCorrection_zero i F ω start (s : ℝ) k
  have hXjmeas : StronglyMeasurable[realTimeStratumPast k] Xj := by
    apply StronglyMeasurable.sub
    · cases k with
      | zero =>
          change StronglyMeasurable[⊥] (completedJumpRawProcess j F ω start 0)
          exact stronglyMeasurable_const
      | succ a => exact stronglyMeasurable_completedJumpRawProcess_realTimePast j F ω start a
    · exact stronglyMeasurable_realTimeAgeDriftCorrection_zero j F ω start (s : ℝ) k
  have hRiint : Integrable Ri Q :=
    integrable_unfinishedStraddleCorrection_cond i F ω start (s.coe_pos.mpr hs) k
  have hRjint : Integrable Rj Q :=
    integrable_unfinishedStraddleCorrection_cond j F ω start (s.coe_pos.mpr hs) k
  have hRizero : Q[Ri | realTimeStratumPast k] =ᵐ[Q] 0 := by
    cases k with
    | zero => exact condExp_unfinishedStraddleCorrection_zero i F ω start (s.coe_pos.mpr hs)
    | succ a => exact condExp_unfinishedStraddleCorrection_succ i F ω start (s.coe_pos.mpr hs) a
  have hRjzero : Q[Rj | realTimeStratumPast k] =ᵐ[Q] 0 := by
    cases k with
    | zero => exact condExp_unfinishedStraddleCorrection_zero j F ω start (s.coe_pos.mpr hs)
    | succ a => exact condExp_unfinishedStraddleCorrection_succ j F ω start (s.coe_pos.mpr hs) a
  have hRR := condExp_unfinishedStraddleCorrection_mul_conj_stratum i j F ω start hs k
  have hmain := condExp_unfinishedHermitianResidue_sub_zero
    (realTimeStratumPast_le k) Xi Xj Ri Rj
      (completedHermitianBracketDensity i j F ω start k)
      hXimeas hXjmeas hXimem hXjmem (hmem i) (hmem j) hRiint hRjint
      hRizero hRjzero hRR
  have hrep : (fun z => unfinishedHermitianResidue (Mi z) (Mj z) (Ri z) (Rj z)) =ᵐ[Q]
      (fun z => unfinishedHermitianResidue (Xi z - Ri z) (Xj z - Rj z) (Ri z) (Rj z)) := by
    filter_upwards [hMi, hMj] with z hi hj
    rw [show Mi z = Xi z - Ri z from hi, show Mj z = Xj z - Rj z from hj]
  have hchange := condExp_congr_ae (m := realTimeStratumPast k) hrep
  change Q[fun z => unfinishedHermitianResidue (Mi z) (Mj z) (Ri z) (Rj z) |
    realTimeStratumPast k] =ᵐ[Q] _
  exact hchange.trans hmain

/-- Initial-stratum specialization of the complete mixed residue identity. -/
theorem condExp_unfinishedHermitianResidue_zero
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) 0]
    Q[(fun z => unfinishedHermitianResidue
        (stoppedValue (completedJumpRawProcess i F ω start)
          (firstArrivalAfter (s : ℝ)) z)
        (stoppedValue (completedJumpRawProcess j F ω start)
          (firstArrivalAfter (s : ℝ)) z)
        (unfinishedStraddleCorrection i F ω start (s : ℝ) 0 z)
        (unfinishedStraddleCorrection j F ω start (s : ℝ) 0 z)) |
      realTimeStratumPast 0] =ᵐ[Q]
      -(completedHermitianBracketDensity i j F ω start 0) := by
  exact condExp_unfinishedHermitianResidue_stratum i j F ω start hs 0

private lemma memLp_overshoot_complex_cond_zero
    (ω : Environment) (start : Lattice) {s : ℝ} (hs : 0 < s) (k : ℕ) :
    MemLp (fun z => ((quenchedOvershoot s k z : ℝ) : ℂ)) 2
      ((independentQuenchedLaw ω start)[|quenchedStraddle s k]) := by
  let Q := (independentQuenchedLaw ω start)[|quenchedStraddle s k]
  let O : QuenchedSpace → ℂ := fun z => ((quenchedOvershoot s k z : ℝ) : ℂ)
  have hRlaw := hasLaw_quenchedOvershoot_cond_straddle ω start hs k
  have hexp : Integrable (fun r : ℝ => Complex.normSq ((r : ℂ))) (expMeasure (2 : ℝ)) := by
    simpa only [Complex.normSq_ofReal, pow_two] using
      (SquareIce.Probability.integrable_pow_expMeasure_of_pos (r := (2 : ℝ)) (by norm_num) 2)
  have hV : Integrable (fun z => Complex.normSq (O z)) Q := by
    change Integrable ((fun r : ℝ => Complex.normSq ((r : ℂ))) ∘
      quenchedOvershoot s k) Q
    exact (hRlaw.measurePreserving (measurable_quenchedOvershoot s k)).integrable_comp
      hexp.1 |>.2 hexp
  change MemLp O 2 Q
  apply (memLp_two_iff_integrable_sq_norm (f := O) (μ := Q)
    (Complex.measurable_ofReal.comp (measurable_quenchedOvershoot s k)).aestronglyMeasurable).2
  simpa only [Complex.normSq_eq_norm_sq] using hV

private lemma condExp_overshoot_complex_zero
    (ω : Environment) (start : Lattice) {s : ℝ≥0} (hs : 0 < s) :
    let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) 0]
    Q[(fun z => ((quenchedOvershoot (s : ℝ) 0 z : ℝ) : ℂ)) |
      realTimeStratumPast 0] =ᵐ[Q] fun _ => (1 / 2 : ℂ) := by
  let P := independentQuenchedLaw ω start
  let Q := P[|quenchedStraddle (s : ℝ) 0]
  let _ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure
    (quenchedStraddle_ne_zero ω start (s.coe_pos.mpr hs) 0)
  let Y := initialRealTimeNext (s : ℝ)
  let O : QuenchedSpace → ℂ := fun z => ((quenchedOvershoot (s : ℝ) 0 z : ℝ) : ℂ)
  let H : ℝ × Choice → ℂ := fun y => ((y.1 : ℝ) : ℂ)
  have hHm : StronglyMeasurable H :=
    (Complex.measurable_ofReal.comp measurable_fst).stronglyMeasurable
  have hfun : O = fun z => H (Y z) := by rfl
  have hlaw : HasLaw Y ((expMeasure (2 : ℝ)).prod (choicePMF ω start).toMeasure) Q :=
    hasLaw_initialRealTimeNext_zero ω start (s.coe_pos.mpr hs)
  have htransport := hlaw.integral_comp (f := H) hHm.aestronglyMeasurable
  change Q[O | realTimeStratumPast 0] =ᵐ[Q] fun _ => (1 / 2 : ℂ)
  change Q[O | ⊥] =ᵐ[Q] fun _ => (1 / 2 : ℂ)
  rw [condExp_bot]
  apply ae_of_all
  intro z
  change (∫ z, O z ∂Q) = (1 / 2 : ℂ)
  rw [hfun]
  change (∫ z, H (Y z) ∂Q) = _
  rw [show (∫ z, H (Y z) ∂Q) = ∫ y, H y
      ∂(expMeasure (2 : ℝ)).prod (choicePMF ω start).toMeasure from htransport]
  let μ : Measure ℝ := expMeasure (2 : ℝ)
  let ν : Measure Choice := (choicePMF ω start).toMeasure
  change (∫ y : ℝ × Choice, ((y.1 : ℝ) : ℂ) ∂μ.prod ν) = (1 / 2 : ℂ)
  calc
    _ = ν.real Set.univ • ∫ r : ℝ, ((r : ℂ)) ∂μ := integral_fun_fst (fun r : ℝ => ((r : ℂ)))
    _ = _ := by
      rw [probReal_univ, one_smul, integral_complex_ofReal,
        SquareIce.Probability.integral_id_expMeasure_two]
      norm_num

/-- Conditional mean of the mixed remaining-current occupation on the
initial no-arrival stratum. The initial Doob density is pulled out as a
  constant and the residual gap has exponential mean one half. -/
theorem condExp_currentJumpHermitianOccupation_zero
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) 0]
    Q[currentJumpHermitianOccupation i j F ω start s |
      realTimeStratumPast 0] =ᵐ[Q]
      completedHermitianBracketDensity i j F ω start 0 := by
  let P := independentQuenchedLaw ω start
  let Q := P[|quenchedStraddle (s : ℝ) 0]
  let D := completedHermitianBracketDensity i j F ω start 0
  let H := hermitianOccupationDensity i j F ω start 0
  let O : QuenchedSpace → ℂ := fun z => ((quenchedOvershoot (s : ℝ) 0 z : ℝ) : ℂ)
  let _ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure
    (quenchedStraddle_ne_zero ω start (s.coe_pos.mpr hs) 0)
  have hDconst : D = fun _ => ∫ w, rawContinuousDynkinInnovation w.1 i F ω start w.2 0 *
      conj (rawContinuousDynkinInnovation w.1 j F ω start w.2 0)
      ∂dynkinQuenchedClockSkeletonLaw ω start := by
    funext z
    exact completedHermitianBracketDensity_zero i j F ω start z
  have hDmeas : StronglyMeasurable[realTimeStratumPast 0] D := by
    rw [hDconst]
    exact stronglyMeasurable_const
  have hDmem : MemLp D 2 Q := by
    rw [hDconst]
    exact memLp_const _
  have hHmem : MemLp H 2 Q := by
    change MemLp (fun z => 2 * D z) 2 Q
    exact hDmem.const_mul (2 : ℂ)
  have hOmem : MemLp O 2 Q := memLp_overshoot_complex_cond_zero ω start (s.coe_pos.mpr hs) 0
  have hUint : Integrable (fun z => O z * H z) Q := hOmem.integrable_mul hHmem
  have hOint : Integrable O Q := hOmem.integrable one_le_two
  have hHmeas : StronglyMeasurable[realTimeStratumPast 0] H := by
    change StronglyMeasurable[realTimeStratumPast 0] (fun z => 2 * D z)
    exact hDmeas.const_mul (2 : ℂ)
  have hpull := condExp_bilin_of_stronglyMeasurable_right
    (μ := Q) (m := realTimeStratumPast 0) (ContinuousLinearMap.mul ℝ ℂ)
      hHmeas hUint hOint
  have hOmean := condExp_overshoot_complex_zero ω start hs
  have hmean : Q[fun z => O z * H z | realTimeStratumPast 0] =ᵐ[Q] D := by
    filter_upwards [hpull, hOmean] with z hz hO
    change Q[fun w => O w * H w | realTimeStratumPast 0] z = D z
    change Q[fun w => O w * H w | realTimeStratumPast 0] z =
      Q[O | realTimeStratumPast 0] z * H z at hz
    rw [hz, hO]
    change (1 / 2 : ℂ) * hermitianOccupationDensity i j F ω start 0 z = D z
    unfold hermitianOccupationDensity
    change (1 / 2 : ℂ) * (2 * D z) = D z
    ring
  have hgood : ∀ᵐ z ∂Q, GoodRateTwoGaps z.1 :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le (ae_goodRateTwoGaps_quenched ω start)
  have hrep : currentJumpHermitianOccupation i j F ω start s =ᵐ[Q]
      (fun z => O z * H z) := by
    filter_upwards [hgood, ae_cond_mem (measurableSet_quenchedStraddle (s : ℝ) 0)]
      with z hg hz
    exact currentJumpHermitianOccupation_eq_overshoot_straddle z hg i j F ω start hz
  have hchange := condExp_congr_ae (m := realTimeStratumPast 0) hrep
  exact hchange.trans hmean

/-- Mixed remaining-current conditional mean on every count stratum. -/
theorem condExp_currentJumpHermitianOccupation_stratum
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (k : ℕ) :
    let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k]
    Q[currentJumpHermitianOccupation i j F ω start s |
      realTimeStratumPast k] =ᵐ[Q]
      completedHermitianBracketDensity i j F ω start k := by
  cases k with
  | zero => exact condExp_currentJumpHermitianOccupation_zero i j F ω start hs
  | succ a => exact condExp_currentJumpHermitianOccupation_succ i j F ω start hs a

private lemma integrable_currentJumpHermitianOccupation_zero
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    Integrable (currentJumpHermitianOccupation i j F ω start s)
      ((independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) 0]) := by
  let P := independentQuenchedLaw ω start
  let Q := P[|quenchedStraddle (s : ℝ) 0]
  let D := completedHermitianBracketDensity i j F ω start 0
  let H := hermitianOccupationDensity i j F ω start 0
  let O : QuenchedSpace → ℂ := fun z => ((quenchedOvershoot (s : ℝ) 0 z : ℝ) : ℂ)
  have hDconst : D = fun _ => ∫ w, rawContinuousDynkinInnovation w.1 i F ω start w.2 0 *
      conj (rawContinuousDynkinInnovation w.1 j F ω start w.2 0)
      ∂dynkinQuenchedClockSkeletonLaw ω start := by
    funext z
    exact completedHermitianBracketDensity_zero i j F ω start z
  have hDmem : MemLp D 2 Q := by
    rw [hDconst]
    exact memLp_const _
  have hHmem : MemLp H 2 Q := by
    change MemLp (fun z => 2 * D z) 2 Q
    exact hDmem.const_mul (2 : ℂ)
  have hOmem : MemLp O 2 Q := memLp_overshoot_complex_cond_zero ω start (s.coe_pos.mpr hs) 0
  have hInt : Integrable (fun z => O z * H z) Q := hOmem.integrable_mul hHmem
  have hgood : ∀ᵐ z ∂Q, GoodRateTwoGaps z.1 :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le (ae_goodRateTwoGaps_quenched ω start)
  apply hInt.congr
  filter_upwards [hgood, ae_cond_mem (measurableSet_quenchedStraddle (s : ℝ) 0)]
    with z hg hz
  exact (currentJumpHermitianOccupation_eq_overshoot_straddle z hg i j F ω start hz).symm

private lemma stronglyMeasurable_completedHermitianBracketDensity_succ_zero
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (a : ℕ) :
    StronglyMeasurable[realTimeStratumPast (a + 1)]
      (completedHermitianBracketDensity i j F ω start (a + 1)) := by
  have hD : StronglyMeasurable[completedJumpFiltration (a + 1)]
      (completedHermitianBracketDensity i j F ω start (a + 1)) := by
    unfold completedHermitianBracketDensity completedJumpHermitianCovariation
    rw [predictablePart_add_one]
    exact ((stronglyAdapted_predictablePart' (a + 1)).add stronglyMeasurable_condExp).sub
      (stronglyAdapted_predictablePart' (a + 1))
  apply hD.mono
  change ((Filtration.piLE a (X := fun _ : ℕ => ℝ)).prod
    (Filtration.piLE a (X := fun _ : ℕ => Choice))) ≤
      MeasurableSpace.comap (realTimePast a) inferInstance
  rw [completedJumpPast_eq_comap_prefix, completedJumpPrefix_eq_realTimePastToCompletedPrefix]
  exact ((measurable_realTimePastToCompletedPrefix a).comp
    (Measurable.of_comap_le le_rfl)).comap_le

private lemma integrable_currentJumpHermitianOccupation_succ_zero
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (a : ℕ) :
    Integrable (currentJumpHermitianOccupation i j F ω start s)
      ((independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) (a + 1)]) := by
  let P := independentQuenchedLaw ω start
  let Q := P[|quenchedStraddle (s : ℝ) (a + 1)]
  let D := completedHermitianBracketDensity i j F ω start (a + 1)
  let H := hermitianOccupationDensity i j F ω start (a + 1)
  let O : QuenchedSpace → ℂ := fun z => ((quenchedOvershoot (s : ℝ) (a + 1) z : ℝ) : ℂ)
  have hbracketP : D =ᵐ[P] fun z => completedJumpNextHermitianMoment i j F ω start
      (completedJumpPrefix a z) := by
    simpa only [P, D, independentQuenchedLaw_eq_dynkin] using
      completedHermitianBracketDensity_succ_ae_eq i j F ω start a
  have hbracketQ : D =ᵐ[Q] fun z => completedJumpNextHermitianMoment i j F ω start
      (completedJumpPrefix a z) := ProbabilityTheory.cond_absolutelyContinuous.ae_le hbracketP
  have hDbound : ∀ᵐ z ∂Q, ‖D z‖ ≤ completedJumpEnergyCap i F ω start := by
    filter_upwards [hbracketQ] with z hz
    rw [hz]
    exact norm_completedJumpNextHermitianMoment_le i j F ω start (completedJumpPrefix a z)
  have hDmeas : StronglyMeasurable[realTimeStratumPast (a + 1)] D :=
    stronglyMeasurable_completedHermitianBracketDensity_succ_zero i j F ω start a
  have hDmem : MemLp D 2 Q := MemLp.of_bound
    (hDmeas.mono (realTimeStratumPast_le (a + 1))).aestronglyMeasurable
      (completedJumpEnergyCap i F ω start) hDbound
  have hHmem : MemLp H 2 Q := by
    change MemLp (fun z => 2 * D z) 2 Q
    exact hDmem.const_mul (2 : ℂ)
  have hOmem : MemLp O 2 Q :=
    memLp_overshoot_complex_cond_zero ω start (s.coe_pos.mpr hs) (a + 1)
  have hInt : Integrable (fun z => O z * H z) Q := hOmem.integrable_mul hHmem
  have hgood : ∀ᵐ z ∂Q, GoodRateTwoGaps z.1 :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le (ae_goodRateTwoGaps_quenched ω start)
  apply hInt.congr
  filter_upwards [hgood, ae_cond_mem (measurableSet_quenchedStraddle (s : ℝ) (a + 1))]
    with z hg hz
  exact (currentJumpHermitianOccupation_eq_overshoot_straddle z hg i j F ω start hz).symm

private lemma integrable_currentJumpHermitianOccupation_stratum
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (k : ℕ) :
    Integrable (currentJumpHermitianOccupation i j F ω start s)
      ((independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k]) := by
  cases k with
  | zero => exact integrable_currentJumpHermitianOccupation_zero i j F ω start hs
  | succ a =>
      exact integrable_currentJumpHermitianOccupation_succ_zero i j F ω start hs a

/-- Complete mixed current/unfinished cancellation on every count stratum,
including the zero-arrival stratum. This is still a stratified statement, not
an all-count pre-stopping or joint-natural projection. -/
theorem condExp_hermitianCurrentResidueCorrection_stratum
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (k : ℕ) :
    let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k]
    Q[hermitianCurrentResidueCorrection i j F ω start s |
      realTimeStratumPast k] =ᵐ[Q] 0 := by
  let P := independentQuenchedLaw ω start
  let Q := P[|quenchedStraddle (s : ℝ) k]
  let U := currentJumpHermitianOccupation i j F ω start s
  let Mi := stoppedValue (completedJumpRawProcess i F ω start) (firstArrivalAfter (s : ℝ))
  let Mj := stoppedValue (completedJumpRawProcess j F ω start) (firstArrivalAfter (s : ℝ))
  let Ri := unfinishedStraddleCorrection i F ω start (s : ℝ) k
  let Rj := unfinishedStraddleCorrection j F ω start (s : ℝ) k
  let V := fun z => unfinishedHermitianResidue (Mi z) (Mj z) (Ri z) (Rj z)
  let _ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure
    (quenchedStraddle_ne_zero ω start (s.coe_pos.mpr hs) k)
  have hmem (l : Axis) : MemLp (unfinishedStraddleCorrection l F ω start (s : ℝ) k) 2 Q := by
    apply (memLp_two_iff_integrable_sq_norm
      (measurable_unfinishedStraddleCorrection l F ω start (s : ℝ) k).aestronglyMeasurable).2
    simpa only [Complex.normSq_eq_norm_sq] using
      integrable_normSq_unfinishedStraddleCorrection_cond l F ω start (s.coe_pos.mpr hs) k
  have hMimem : MemLp Mi 2 Q := memLp_cond_of_memLp_zero
    (quenchedStraddle_ne_zero ω start (s.coe_pos.mpr hs) k)
    (memLp_completedJumpRawProcess_firstArrivalAfter_two_independent i F ω start s)
  have hMjmem : MemLp Mj 2 Q := memLp_cond_of_memLp_zero
    (quenchedStraddle_ne_zero ω start (s.coe_pos.mpr hs) k)
    (memLp_completedJumpRawProcess_firstArrivalAfter_two_independent j F ω start s)
  have hVint : Integrable V Q := by
    have hRR : Integrable (fun z => Ri z * conj (Rj z)) Q :=
      (hmem i).integrable_mul (hmem j).star
    have hMR : Integrable (fun z => Mi z * conj (Rj z)) Q := hMimem.integrable_mul (hmem j).star
    have hRM : Integrable (fun z => Ri z * conj (Mj z)) Q := (hmem i).integrable_mul hMjmem.star
    exact (hRR.add hMR).add hRM
  have hUint : Integrable U Q := integrable_currentJumpHermitianOccupation_stratum i j F ω start hs k
  have hU := condExp_currentJumpHermitianOccupation_stratum i j F ω start hs k
  have hV := condExp_unfinishedHermitianResidue_stratum i j F ω start hs k
  have hgood : ∀ᵐ z ∂Q, GoodRateTwoGaps z.1 :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le (ae_goodRateTwoGaps_quenched ω start)
  have hrep : hermitianCurrentResidueCorrection i j F ω start s =ᵐ[Q] U + V := by
    filter_upwards [hgood, ae_cond_mem (measurableSet_quenchedStraddle (s : ℝ) k)]
      with z hg hz
    unfold hermitianCurrentResidueCorrection
    rw [realizedUnfinishedCorrection_eq_of_good_straddle i F ω start z hg hz,
      realizedUnfinishedCorrection_eq_of_good_straddle j F ω start z hg hz]
    rfl
  have hchange := condExp_congr_ae (m := realTimeStratumPast k) hrep
  have hadd := condExp_add hUint hVint (realTimeStratumPast k)
  change Q[hermitianCurrentResidueCorrection i j F ω start s |
    realTimeStratumPast k] =ᵐ[Q] 0
  filter_upwards [hchange, hadd, hU, hV] with z hch ha hUz hVz
  change Q[hermitianCurrentResidueCorrection i j F ω start s |
    realTimeStratumPast k] z = 0
  rw [hch, ha]
  simp only [Pi.add_apply]
  rw [hUz, hVz]
  simp

/-- Complete mixed current/unfinished cancellation on the initial stratum. -/
theorem condExp_hermitianCurrentResidueCorrection_zero
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) 0]
    Q[hermitianCurrentResidueCorrection i j F ω start s |
      realTimeStratumPast 0] =ᵐ[Q] 0 := by
  exact condExp_hermitianCurrentResidueCorrection_stratum i j F ω start hs 0

/-- Equivalent mixed product equation on every count stratum, retaining the
literal fixed occupation and the completed-holding residual. -/
theorem condExp_realizedHermitianProduct_sub_fixedOccupation_sub_completedResidual_stratum
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (k : ℕ) :
    let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k]
    Q[(fun z => realizedCorrectedVectorProcess F ω start s z i *
        conj (realizedCorrectedVectorProcess F ω start s z j) -
      fixedTimeHermitianOccupation i j F ω start s z -
      hermitianCompletedHoldingResidual i j F ω start s z) |
      realTimeStratumPast k] =ᵐ[Q] 0 := by
  let P := independentQuenchedLaw ω start
  let Q := P[|quenchedStraddle (s : ℝ) k]
  have hgood : ∀ᵐ z ∂Q, GoodRateTwoGaps z.1 :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le (ae_goodRateTwoGaps_quenched ω start)
  have hrep : (fun z => realizedCorrectedVectorProcess F ω start s z i *
      conj (realizedCorrectedVectorProcess F ω start s z j) -
      fixedTimeHermitianOccupation i j F ω start s z -
      hermitianCompletedHoldingResidual i j F ω start s z) =ᵐ[Q]
      hermitianCurrentResidueCorrection i j F ω start s := by
    filter_upwards [hgood, ae_cond_mem (measurableSet_quenchedStraddle (s : ℝ) k)]
      with z hg hz
    have hprod := realizedHermitianProduct_eq_fixedOccupation_currentResidue_add_residual_of_good
      z hg i j F ω start hz
      (firstArrivalHermitianOccupation_eq_fixed_add_current_of_good z hg i j F ω start s)
    rw [hprod]
    ring
  have hchange := condExp_congr_ae (m := realTimeStratumPast k) hrep
  exact hchange.trans (condExp_hermitianCurrentResidueCorrection_stratum i j F ω start hs k)

/-- Initial-stratum mixed product, fixed occupation and completed-holding
residual identity. -/
theorem condExp_realizedHermitianProduct_sub_fixedOccupation_sub_completedResidual_zero
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) 0]
    Q[(fun z => realizedCorrectedVectorProcess F ω start s z i *
        conj (realizedCorrectedVectorProcess F ω start s z j) -
      fixedTimeHermitianOccupation i j F ω start s z -
      hermitianCompletedHoldingResidual i j F ω start s z) |
      realTimeStratumPast 0] =ᵐ[Q] 0 := by
  exact condExp_realizedHermitianProduct_sub_fixedOccupation_sub_completedResidual_stratum
    i j F ω start hs 0

end

end SquareIce.FullPlaneWalk.CorrectedNaturalMixedZeroArrival
