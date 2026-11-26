/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.CorrectedNaturalNormalizedGridOccupation
import SquareIce.Probability.RealTimePreStoppingBridge
import SquareIce.Probability.PhysicalOccupationFittedIncrementClient

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Cancellation of the projected current/unfinished correction

The residual holding/choice kernel gives an exact signed second-moment
cancellation: the unfinished self/cross residue has conditional mean minus
the mean remaining-current occupation. Consequently the joint-natural
projection of the full correction is zero at every deterministic time.

No mesh limit, tightness, QIP or model-level prefix reconstruction is claimed.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalProjectedCurrentMartingale

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.CompletedArrival.SecondMoment
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.DeterministicTimePredictableOccupation
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.RealTimeSecondMoment
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.NaturalPhysicalOccupationCandidate
open SquareIce.FullPlaneWalk.PhysicalOccupationConditionalDefect
open SquareIce.FullPlaneWalk.PhysicalOccupationFittedIncrement
open SquareIce.FullPlaneWalk.PhysicalOccupationFittedIncrementClient
open SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptation
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridOccupation
open SquareIce.FullPlaneWalk.CorrectedNaturalFittedCompensatedSquare

private lemma memLp_cond_of_memLp {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {A : Set Ω} {f : Ω → E} {p : ℝ≥0∞}
    (hA : P A ≠ 0) (hf : MemLp f p P) : MemLp f p (P[|A]) := by
  unfold ProbabilityTheory.cond
  exact (hf.restrict A).smul_measure (by simp [hA])

private lemma integral_normSq_realTimeNextCorrection
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {a : ℕ} (p : (↥(Finset.range (a + 1)) → ℝ) ×
      ((j : ↥(Finset.Iic a)) → Choice)) :
    (∫ y, Complex.normSq (realTimeNextCorrection i F ω start (p, y))
      ∂realTimeNextKernel ω start a p) =
      nextPhysicalJumpSecondMoment i F ω start p.2 := by
  let dummy : ((j : ↥(Finset.Iic a)) → ℝ) × ((j : ↥(Finset.Iic a)) → Choice) :=
    (fun _ ↦ 0, p.2)
  have hK : realTimeNextKernel ω start a p =
      (expMeasure (2 : ℝ)).prod (nextChoiceKernel ω start a p.2) := by
    rw [realTimeNextKernel, Kernel.prod_apply]
    rfl
  have hKdummy : completedJumpNextKernel ω start a dummy =
      (expMeasure (2 : ℝ)).prod (nextChoiceKernel ω start a p.2) := by
    rw [completedJumpNextKernel, Kernel.prod_apply]
    rfl
  rw [hK, ← hKdummy]
  have hfun : (fun y => Complex.normSq (realTimeNextCorrection i F ω start (p, y))) =
      (fun y => Complex.normSq (completedJumpNextInnovation i F ω start (dummy, y))) := by
    funext y
    change Complex.normSq (-nextCorrectedIncrement i F ω start p.2 y.2 -
      rateTwoCenteredValue y.1 * continuousCorrectedDrift i F ω start
        (prefixChoices p.2) (a + 1)) = _
    change _ = Complex.normSq (nextCorrectedIncrement i F ω start p.2 y.2 +
      rateTwoCenteredValue y.1 * continuousCorrectedDrift i F ω start
        (prefixChoices p.2) (a + 1))
    rw [show -nextCorrectedIncrement i F ω start p.2 y.2 -
      rateTwoCenteredValue y.1 * continuousCorrectedDrift i F ω start
        (prefixChoices p.2) (a + 1) =
      -(nextCorrectedIncrement i F ω start p.2 y.2 +
        rateTwoCenteredValue y.1 * continuousCorrectedDrift i F ω start
          (prefixChoices p.2) (a + 1)) by abel, Complex.normSq_neg]
  rw [hfun, integral_completedJumpNextInnovation_normSq,
    completedJumpNextSecondMoment_eq_physical]

/-- Exact conditional self second moment of the unfinished correction on a
positive-count real-time straddle. -/
theorem condExp_normSq_unfinishedStraddleCorrection_succ
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (a : ℕ) :
    let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) (a + 1)]
    Q[(fun z => Complex.normSq (unfinishedStraddleCorrection i F ω start (s : ℝ) (a + 1) z)) |
        realTimeStratumPast (a + 1)] =ᵐ[Q]
      fun z => (1 / 2 : ℝ) * physicalJumpBracketDensity i F ω start (a + 1) z := by
  let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) (a + 1)]
  let X := realTimePast a
  let Y := realTimeNext (s : ℝ) a
  let H := fun q => Complex.normSq (realTimeNextCorrection i F ω start (a := a) q)
  have hfun : (fun z => Complex.normSq
      (unfinishedStraddleCorrection i F ω start (s : ℝ) (a + 1) z)) =
      fun z => H (X z, Y z) := by
    funext z
    exact congrArg Complex.normSq (realTimeNextCorrection_apply i F ω start z).symm
  have hfi : Integrable (fun z => H (X z, Y z)) Q := by
    rw [← hfun]
    exact integrable_normSq_unfinishedStraddleCorrection_cond i F ω start
      (s.coe_pos.mpr hs) (a + 1)
  have hHm : StronglyMeasurable H :=
    Complex.continuous_normSq.comp_stronglyMeasurable
      (stronglyMeasurable_realTimeNextCorrection i F ω start)
  have hcond := condExp_prod_ae_eq_integral_condDistrib
    (μ := Q) (X := X) (Y := Y) (f := H)
    (measurable_realTimePast a) (measurable_realTimeNext (s : ℝ) a).aemeasurable
    hHm hfi
  have hdist : condDistrib Y X Q =ᵐ[Q.map X] realTimeNextKernel ω start a :=
    condDistrib_realTimeNext_succ ω start (s.coe_pos.mpr hs) a
  have hdist' : ∀ᵐ z ∂Q, condDistrib Y X Q (X z) =
      realTimeNextKernel ω start a (X z) :=
    ae_of_ae_map (measurable_realTimePast a).aemeasurable hdist
  change Q[fun z => Complex.normSq
    (unfinishedStraddleCorrection i F ω start (s : ℝ) (a + 1) z) |
      MeasurableSpace.comap X inferInstance] =ᵐ[Q] _
  rw [hfun]
  filter_upwards [hcond, hdist'] with z hz hk
  rw [hz, hk, integral_normSq_realTimeNextCorrection]
  change nextPhysicalJumpSecondMoment i F ω start (X z).2 =
    (1 / 2 : ℝ) * physicalJumpBracketDensity i F ω start (a + 1) z
  rw [← realTimePastPhysicalDensity_realTimePast i F ω start a z]
  unfold realTimePastPhysicalDensity
  ring

/-- Exact conditional self second moment on the initial no-arrival stratum. -/
theorem condExp_normSq_unfinishedStraddleCorrection_zero
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) 0]
    Q[(fun z => Complex.normSq (unfinishedStraddleCorrection i F ω start (s : ℝ) 0 z)) |
        realTimeStratumPast 0] =ᵐ[Q]
      fun z => (1 / 2 : ℝ) * physicalJumpBracketDensity i F ω start 0 z := by
  let P := independentQuenchedLaw ω start
  let Q := P[|quenchedStraddle (s : ℝ) 0]
  let _ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure
    (quenchedStraddle_ne_zero ω start (s.coe_pos.mpr hs) 0)
  let Y := initialRealTimeNext (s : ℝ)
  let J := initialCorrectedChoiceIncrement i F ω start
  let d : ℂ := drift i (translate start ω) +
    complexEnvironmentGenerator F.toFun (translate start ω)
  let H : ℝ × Choice → ℝ := fun y =>
    Complex.normSq (J y.2 + rateTwoCenteredValue y.1 * d)
  have hHm : StronglyMeasurable H := by
    apply Complex.continuous_normSq.comp_stronglyMeasurable
    apply StronglyMeasurable.add
    · exact ((measurable_of_countable J).comp measurable_snd).stronglyMeasurable
    · exact (Complex.measurable_ofReal.comp
        (measurable_const.sub measurable_fst)).stronglyMeasurable.mul stronglyMeasurable_const
  have hfun : (fun z => Complex.normSq
      (unfinishedStraddleCorrection i F ω start (s : ℝ) 0 z)) = fun z => H (Y z) := by
    funext z
    simp only [H, Y, J, d, initialRealTimeNext, unfinishedStraddleCorrection,
      correctedSkeletonInnovation_zero_eq_initial, continuousCorrectedDrift,
      environmentSeen, walkState_zero]
    rw [show initialCorrectedChoiceIncrement i F ω start (z.2 0) +
      rateTwoCenteredValue (quenchedOvershoot (s : ℝ) 0 z) * d =
      -(-initialCorrectedChoiceIncrement i F ω start (z.2 0) -
        rateTwoCenteredValue (quenchedOvershoot (s : ℝ) 0 z) * d) by abel,
      Complex.normSq_neg]
  have hlaw : HasLaw Y ((expMeasure (2 : ℝ)).prod (choicePMF ω start).toMeasure) Q :=
    hasLaw_initialRealTimeNext_zero ω start (s.coe_pos.mpr hs)
  have htransport := hlaw.integral_comp (f := H) hHm.aestronglyMeasurable
  have hraw : (∫ z, Complex.normSq
      (rawContinuousDynkinInnovation z.1 i F ω start z.2 0)
      ∂dynkinQuenchedClockSkeletonLaw ω start) =
      ∫ y, H y ∂(expMeasure (2 : ℝ)).prod (choicePMF ω start).toMeasure := by
    let X₀ := fun z : (ℕ → ℝ) × (ℕ → Choice) => (z.1 0, z.2 0)
    have ht := (hasLaw_initialHoldingChoice ω start).integral_comp
      (f := H) hHm.aestronglyMeasurable
    calc
      _ = ∫ z, (H ∘ X₀) z ∂dynkinQuenchedClockSkeletonLaw ω start := by
        apply integral_congr_ae
        filter_upwards with z
        simp only [Function.comp_apply, H, X₀, J, d]
        have hraw₀ : rawContinuousDynkinInnovation z.1 i F ω start z.2 0 =
            initialCorrectedChoiceIncrement i F ω start (z.2 0) +
              rateTwoCenteredValue (z.1 0) * d := by
          simp [rawContinuousDynkinInnovation, correctedSkeletonInnovation_zero_eq_initial,
            rateTwoCenteredHolding, rateTwoCenteredValue, continuousCorrectedDrift,
            environmentSeen, d]
        rw [hraw₀]
      _ = _ := by simpa only [X₀] using ht
  change Q[fun z => Complex.normSq
    (unfinishedStraddleCorrection i F ω start (s : ℝ) 0 z) | ⊥] =ᵐ[Q] _
  rw [condExp_bot]
  apply ae_of_all
  intro z
  change (∫ z, Complex.normSq
    (unfinishedStraddleCorrection i F ω start (s : ℝ) 0 z) ∂Q) = _
  rw [hfun]
  change (∫ z, H (Y z) ∂Q) = _
  rw [show (∫ z, H (Y z) ∂Q) = ∫ y, H y
      ∂(expMeasure (2 : ℝ)).prod (choicePMF ω start).toMeasure from htransport]
  rw [← hraw]
  change completedJumpInitialSecondMoment i F ω start = _
  rw [completedJumpInitialSecondMoment_eq_physical]
  change initialPhysicalJumpSecondMoment i F ω start =
    (1 / 2 : ℝ) * (2 * initialPhysicalJumpSecondMoment i F ω start)
  ring

/-- The self second moment on every real-time count stratum. -/
theorem condExp_normSq_unfinishedStraddleCorrection_stratum
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (k : ℕ) :
    let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k]
    Q[(fun z => Complex.normSq (unfinishedStraddleCorrection i F ω start (s : ℝ) k z)) |
        realTimeStratumPast k] =ᵐ[Q]
      fun z => (1 / 2 : ℝ) * physicalJumpBracketDensity i F ω start k z := by
  cases k with
  | zero => exact condExp_normSq_unfinishedStraddleCorrection_zero i F ω start hs
  | succ a => exact condExp_normSq_unfinishedStraddleCorrection_succ i F ω start hs a


private lemma condExp_unfinishedResidue_sub_of_condExp_zero
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    (X R : Ω → ℂ) (hX : StronglyMeasurable[m] X)
    (hXmem : MemLp X 2 P) (hRmem : MemLp R 2 P)
    (hRint : Integrable R P) (hRzero : P[R | m] =ᵐ[P] 0) :
    P[fun z => unfinishedSecondMomentResidue (X z - R z) (R z) | m] =ᵐ[P]
      -(P[fun z => Complex.normSq (R z) | m]) := by
  let _ : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  let _ : SigmaFinite (P.trim hm) := inferInstance
  have hRnorm : Integrable (fun z => Complex.normSq (R z)) P := by
    simpa only [Complex.normSq_eq_norm_sq] using hRmem.integrable_norm_pow (by norm_num)
  have hXstar : MemLp (fun z => conj (X z)) 2 P := by
    change MemLp (star X) 2 P
    exact hXmem.star
  have hcross : Integrable (fun z => conj (X z) * R z) P := by
    exact hXstar.integrable_mul hRmem
  have hconjX : StronglyMeasurable[m] (fun z => conj (X z)) :=
    Complex.continuous_conj.comp_stronglyMeasurable hX
  have hpull := condExp_bilin_of_stronglyMeasurable_left
    (ContinuousLinearMap.mul ℝ ℂ) hconjX hcross hRint
  have hQzero : P[fun z => conj (X z) * R z | m] =ᵐ[P] 0 := by
    filter_upwards [hpull, hRzero] with z hz hRz
    change P[fun z => conj (X z) * R z | m] z = 0
    calc
      _ = conj (X z) * P[R | m] z := hz
      _ = 0 := by rw [hRz]; simp
  have hre := Complex.reCLM.comp_condExp_comm (μ := P) (m := m) hcross
  have hReZero : P[fun z => (conj (X z) * R z).re | m] =ᵐ[P] 0 := by
    filter_upwards [hre, hQzero] with z hz hQz
    change P[fun z => (conj (X z) * R z).re | m] z = 0
    calc
      _ = (P[fun z => conj (X z) * R z | m] z).re := hz.symm
      _ = 0 := by rw [hQz]; simp
  have hReTwoZero : P[fun z => 2 * (conj (X z) * R z).re | m] =ᵐ[P] 0 := by
    have hsmul := condExp_smul (2 : ℝ) (fun z => (conj (X z) * R z).re) m (μ := P)
    filter_upwards [hsmul, hReZero] with z hz hRz
    change P[(2 : ℝ) • (fun z => (conj (X z) * R z).re) | m] z = 0
    rw [hz]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hRz ⊢
    rw [hRz, mul_zero]
  have hpoint : (fun z => unfinishedSecondMomentResidue (X z - R z) (R z)) =
      (fun z => -Complex.normSq (R z) + 2 * (conj (X z) * R z).re) := by
    funext z
    have hreal : ((X z) * conj (R z)).re = (conj (X z) * R z).re := by
      have hconj : conj ((X z) * conj (R z)) = conj (X z) * R z := by
        simp [mul_comm]
      calc
        ((X z) * conj (R z)).re = (conj ((X z) * conj (R z))).re := by simp
        _ = (conj (X z) * R z).re := by rw [hconj]
    unfold unfinishedSecondMomentResidue
    have hmul : (X z - R z) * conj (R z) =
        (X z) * conj (R z) - (Complex.normSq (R z) : ℂ) := by
      rw [sub_mul, Complex.mul_conj]
    rw [hmul]
    simp only [map_sub, Complex.sub_re, Complex.ofReal_re]
    rw [hreal]
    ring
  have hadd := condExp_add hRnorm.neg ((hcross.re).const_mul 2) m
  have hneg := condExp_neg (fun z => Complex.normSq (R z)) m (μ := P)
  rw [hpoint]
  filter_upwards [hadd, hneg, hReTwoZero] with z hz hnegz hzeroz
  simp only [Pi.add_apply, Pi.neg_apply] at hz hnegz ⊢
  change P[(fun z => -Complex.normSq (R z)) +
    (fun z => 2 * (conj (X z) * R z).re) | m] z = _
  calc
    _ = P[-(fun z => Complex.normSq (R z)) | m] z +
        P[fun z => 2 * (conj (X z) * R z).re | m] z := hz
    _ = _ := by rw [hnegz, hzeroz]; simp


private lemma stronglyMeasurable_realTimeAgeDriftCorrection
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ) (k : ℕ) :
    StronglyMeasurable[realTimeStratumPast k]
      (realTimeAgeDriftCorrection i F ω start s k) := by
  cases k with
  | zero =>
      change StronglyMeasurable[⊥] (fun z : QuenchedSpace =>
        (s : ℂ) * continuousCorrectedDrift i F ω start z.2 0)
      have heq : (fun z : QuenchedSpace =>
          (s : ℂ) * continuousCorrectedDrift i F ω start z.2 0) =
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
            (prefixChoices (frestrictLe a z.2)) (a + 1)) := by
        exact (measurable_of_countable (fun h : (j : ↥(Finset.Iic a)) → Choice =>
          continuousCorrectedDrift i F ω start (prefixChoices h) (a + 1))).comp
            (measurable_snd.comp hp)
      exact (Complex.measurable_ofReal.comp hage).stronglyMeasurable.mul
        hdrift.stronglyMeasurable

/-- Exact signed conditional mean of the complete unfinished self/cross
residue on every real-time count stratum. -/
theorem condExp_unfinishedSecondMomentResidue_stratum
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (k : ℕ) :
    let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k]
    Q[(fun z => unfinishedSecondMomentResidue
        (stoppedValue (completedJumpRawProcess i F ω start)
          (firstArrivalAfter (s : ℝ)) z)
        (unfinishedStraddleCorrection i F ω start (s : ℝ) k z)) |
      realTimeStratumPast k] =ᵐ[Q]
      fun z => -(1 / 2 : ℝ) * physicalJumpBracketDensity i F ω start k z := by
  let P := independentQuenchedLaw ω start
  let Q := P[|quenchedStraddle (s : ℝ) k]
  let _ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure
    (quenchedStraddle_ne_zero ω start (s.coe_pos.mpr hs) k)
  let M := stoppedValue (completedJumpRawProcess i F ω start) (firstArrivalAfter (s : ℝ))
  let R := unfinishedStraddleCorrection i F ω start (s : ℝ) k
  let X : QuenchedSpace → ℂ := fun z => completedJumpRawProcess i F ω start k z -
    realTimeAgeDriftCorrection i F ω start (s : ℝ) k z
  have hm : realTimeStratumPast k ≤ (inferInstance : MeasurableSpace QuenchedSpace) :=
    realTimeStratumPast_le k
  have hgood : ∀ᵐ z ∂Q, GoodRateTwoGaps z.1 :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le (ae_goodRateTwoGaps_quenched ω start)
  have hMR : M =ᵐ[Q] fun z => X z - R z := by
    filter_upwards [hgood, ae_cond_mem (measurableSet_quenchedStraddle (s : ℝ) k)] with z hg hz
    dsimp only [M]
    rw [stoppedValue_completedJumpRawProcess_straddle z hg i F ω start hz]
    have hsum : completedJumpRawProcess i F ω start (k + 1) z =
        completedJumpRawProcess i F ω start k z +
          rawContinuousDynkinInnovation z.1 i F ω start z.2 k := by
      simp [completedJumpRawProcess, Finset.sum_range_succ]
    rw [hsum, raw_eq_neg_unfinished_sub_ageCorrection]
    dsimp only [X, R]
    ring
  have hMX : (fun z => M z + R z) =ᵐ[Q] X := by
    filter_upwards [hMR] with z hz
    change M z + R z = X z
    rw [hz]
    ring
  have hXmeas : StronglyMeasurable[realTimeStratumPast k] X := by
    apply StronglyMeasurable.sub
    · cases k with
      | zero =>
          change StronglyMeasurable[⊥] (completedJumpRawProcess i F ω start 0)
          exact stronglyMeasurable_const
      | succ a => exact stronglyMeasurable_completedJumpRawProcess_realTimePast i F ω start a
    · exact stronglyMeasurable_realTimeAgeDriftCorrection i F ω start (s : ℝ) k
  have hMmem : MemLp M 2 Q := memLp_cond_of_memLp
    (quenchedStraddle_ne_zero ω start (s.coe_pos.mpr hs) k)
    (memLp_completedJumpRawProcess_firstArrivalAfter_two_independent i F ω start s)
  have hRmem : MemLp R 2 Q := by
    apply (memLp_two_iff_integrable_sq_norm
      (measurable_unfinishedStraddleCorrection i F ω start (s : ℝ) k).aestronglyMeasurable).2
    simpa only [Complex.normSq_eq_norm_sq] using
      integrable_normSq_unfinishedStraddleCorrection_cond i F ω start (s.coe_pos.mpr hs) k
  have hXmem : MemLp X 2 Q := (hMmem.add hRmem).ae_eq hMX
  have hRint : Integrable R Q :=
    integrable_unfinishedStraddleCorrection_cond i F ω start (s.coe_pos.mpr hs) k
  have hRzero : Q[R | realTimeStratumPast k] =ᵐ[Q] 0 := by
    cases k with
    | zero => exact condExp_unfinishedStraddleCorrection_zero i F ω start (s.coe_pos.mpr hs)
    | succ a => exact condExp_unfinishedStraddleCorrection_succ i F ω start (s.coe_pos.mpr hs) a
  have hmain := condExp_unfinishedResidue_sub_of_condExp_zero hm X R hXmeas hXmem hRmem hRint hRzero
  have hrep : (fun z => unfinishedSecondMomentResidue (M z) (R z)) =ᵐ[Q]
      (fun z => unfinishedSecondMomentResidue (X z - R z) (R z)) := by
    filter_upwards [hMR] with z hz
    rw [hz]
  have hchange := condExp_congr_ae (m := realTimeStratumPast k) hrep
  have hself := condExp_normSq_unfinishedStraddleCorrection_stratum i F ω start hs k
  change Q[fun z => unfinishedSecondMomentResidue (M z) (R z) |
    realTimeStratumPast k] =ᵐ[Q] _
  filter_upwards [hchange, hmain, hself] with z hchangez hmainz hselfz
  change Q[fun w => unfinishedSecondMomentResidue (M w) (R w) |
    realTimeStratumPast k] z = _
  rw [hchangez]
  change Q[fun w => unfinishedSecondMomentResidue (X w - R w) (R w) |
    realTimeStratumPast k] z = _ at hmainz
  rw [hmainz]
  change -Q[fun w => Complex.normSq (R w) | realTimeStratumPast k] z = _
  rw [hselfz]
  ring


private lemma condExp_stratifiedCurrentResidueCorrection_stratum
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (k : ℕ) :
    let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k]
    Q[(fun z => quenchedOvershoot (s : ℝ) k z * physicalJumpBracketDensity i F ω start k z +
      unfinishedSecondMomentResidue
        (stoppedValue (completedJumpRawProcess i F ω start)
          (firstArrivalAfter (s : ℝ)) z)
        (unfinishedStraddleCorrection i F ω start (s : ℝ) k z)) |
      realTimeStratumPast k] =ᵐ[Q] 0 := by
  let P := independentQuenchedLaw ω start
  let Q := P[|quenchedStraddle (s : ℝ) k]
  let U := fun z => quenchedOvershoot (s : ℝ) k z * physicalJumpBracketDensity i F ω start k z
  let D := fun z => unfinishedSecondMomentResidue
    (stoppedValue (completedJumpRawProcess i F ω start) (firstArrivalAfter (s : ℝ)) z)
    (unfinishedStraddleCorrection i F ω start (s : ℝ) k z)
  let _ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure
    (quenchedStraddle_ne_zero ω start (s.coe_pos.mpr hs) k)
  let _ : IsFiniteMeasure (Q.trim (realTimeStratumPast_le k)) :=
    isFiniteMeasure_trim (realTimeStratumPast_le k)
  let _ : SigmaFinite (Q.trim (realTimeStratumPast_le k)) := inferInstance
  have hUint : Integrable U Q := integrable_overshoot_mul_density_cond i F ω start hs k
  have hDint : Integrable D Q := by
    have hbase := integrable_cond_of_integrable
      (quenchedStraddle_ne_zero ω start (s.coe_pos.mpr hs) k)
      (integrable_unfinishedSecondMomentResidue_firstArrivalAfter i F ω start s)
    apply hbase.congr
    filter_upwards [ProbabilityTheory.cond_absolutelyContinuous.ae_le
      (ae_goodRateTwoGaps_quenched ω start),
      ae_cond_mem (measurableSet_quenchedStraddle (s : ℝ) k)] with z hg hz
    exact congrArg (unfinishedSecondMomentResidue
      (stoppedValue (completedJumpRawProcess i F ω start) (firstArrivalAfter (s : ℝ)) z))
      (realizedUnfinishedCorrection_eq_of_good_straddle i F ω start z hg hz)
  have hadd := condExp_add hUint hDint (realTimeStratumPast k)
  have hU := condExp_overshoot_mul_density_stratum i F ω start hs k
  have hD := condExp_unfinishedSecondMomentResidue_stratum i F ω start hs k
  change Q[U + D | realTimeStratumPast k] =ᵐ[Q] 0
  filter_upwards [hadd, hU, hD] with z hz hUz hDz
  change Q[U + D | realTimeStratumPast k] z = 0
  rw [hz]
  change Q[U | realTimeStratumPast k] z + Q[D | realTimeStratumPast k] z = 0
  rw [hUz, hDz]
  ring

private lemma setIntegral_physicalCurrentResidueCorrection_on_goodStratum
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) {A : Set QuenchedSpace}
    (hA : MeasurableSet[realTimePreStoppingMeasurableSpace s] A) (k : ℕ) :
    (∫ z in A ∩ goodRealTimeStratum s k,
      physicalCurrentResidueCorrection i F ω start s z
        ∂independentQuenchedLaw ω start) = 0 := by
  let P := independentQuenchedLaw ω start
  let E := quenchedStraddle (s : ℝ) k
  let G := goodRealTimeStratum s k
  let Q := P[|E]
  let U := fun z => quenchedOvershoot (s : ℝ) k z * physicalJumpBracketDensity i F ω start k z
  let D := fun z => unfinishedSecondMomentResidue
    (stoppedValue (completedJumpRawProcess i F ω start) (firstArrivalAfter (s : ℝ)) z)
    (unfinishedStraddleCorrection i F ω start (s : ℝ) k z)
  obtain ⟨B, hBpast, hAB⟩ := hA.2 k
  have hB : MeasurableSet B := realTimeStratumPast_le k B hBpast
  have hsets : (A ∩ G : Set QuenchedSpace) =ᵐ[P] (E ∩ B : Set QuenchedSpace) := by
    filter_upwards [goodRealTimeStratum_ae_eq_straddle ω start s k] with z hz
    apply propext
    change (z ∈ A ∧ z ∈ G) ↔ (z ∈ E ∧ z ∈ B)
    have hAG : (z ∈ A ∧ z ∈ G) ↔ (z ∈ B ∧ z ∈ G) := by
      simpa only [mem_inter_iff] using Set.ext_iff.mp hAB z
    have hz' : z ∈ G ↔ z ∈ E := Iff.of_eq hz
    apply hAG.trans
    constructor
    · rintro ⟨hzB, hzG⟩
      exact ⟨hz'.mp hzG, hzB⟩
    · rintro ⟨hzE, hzB⟩
      exact ⟨hzB, hz'.mpr hzE⟩
  have hH : MeasurableSet (A ∩ G) := hA.1.inter (measurableSet_goodRealTimeStratum s k)
  have hrep : (fun z => physicalCurrentResidueCorrection i F ω start s z) =ᵐ[
      P.restrict (A ∩ G)] (U + D) := by
    filter_upwards [ae_restrict_mem hH] with z hz
    unfold physicalCurrentResidueCorrection
    rw [currentJumpPhysicalBracketOccupation_eq_overshoot_mul_density_of_mem_goodStratum
      i F ω start hz.2, realizedUnfinishedCorrection_eq_of_good_straddle
        i F ω start z hz.2.2 hz.2.1]
    change _ = U z + D z
    rfl
  let _ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure
    (quenchedStraddle_ne_zero ω start (s.coe_pos.mpr hs) k)
  let _ : IsFiniteMeasure (Q.trim (realTimeStratumPast_le k)) :=
    isFiniteMeasure_trim (realTimeStratumPast_le k)
  let _ : SigmaFinite (Q.trim (realTimeStratumPast_le k)) := inferInstance
  have hUint : Integrable U Q := integrable_overshoot_mul_density_cond i F ω start hs k
  have hDint : Integrable D Q := by
    have hbase := integrable_cond_of_integrable
      (quenchedStraddle_ne_zero ω start (s.coe_pos.mpr hs) k)
      (integrable_unfinishedSecondMomentResidue_firstArrivalAfter i F ω start s)
    apply hbase.congr
    filter_upwards [ProbabilityTheory.cond_absolutelyContinuous.ae_le
      (ae_goodRateTwoGaps_quenched ω start),
      ae_cond_mem (measurableSet_quenchedStraddle (s : ℝ) k)] with z hg hz
    exact congrArg (unfinishedSecondMomentResidue
      (stoppedValue (completedJumpRawProcess i F ω start) (firstArrivalAfter (s : ℝ)) z))
      (realizedUnfinishedCorrection_eq_of_good_straddle i F ω start z hg hz)
  have hcond := condExp_stratifiedCurrentResidueCorrection_stratum i F ω start hs k
  calc
    _ = ∫ z in A ∩ G, (U + D) z ∂P := integral_congr_ae hrep
    _ = ∫ z in E ∩ B, (U + D) z ∂P := by rw [Measure.restrict_congr_set hsets]
    _ = P.real E • ∫ z in B, (U + D) z ∂Q := by
      exact setIntegral_quenchedStraddle_inter_eq_measureReal_mul_cond_real
        ω start s k B hB (U + D)
    _ = P.real E • ∫ z in B, Q[U + D | realTimeStratumPast k] z ∂Q := by
      congr 1
      exact (setIntegral_condExp (realTimeStratumPast_le k) (hUint.add hDint) hBpast).symm
    _ = P.real E • ∫ z in B, (0 : QuenchedSpace → ℝ) z ∂Q := by
      congr 1
      exact integral_congr_ae (ae_restrict_of_ae hcond)
    _ = 0 := by simp

private lemma setIntegral_physicalCurrentResidueCorrection_of_preStopping
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) {A : Set QuenchedSpace}
    (hA : MeasurableSet[realTimePreStoppingMeasurableSpace s] A) :
    (∫ z in A, physicalCurrentResidueCorrection i F ω start s z
      ∂independentQuenchedLaw ω start) = 0 := by
  let P := independentQuenchedLaw ω start
  let H : ℕ → Set QuenchedSpace := fun k => A ∩ goodRealTimeStratum s k
  have hHm : ∀ k, NullMeasurableSet (H k) P := fun k =>
    (hA.1.inter (measurableSet_goodRealTimeStratum s k)).nullMeasurableSet
  have hdisjExact : Pairwise (Disjoint on H) := by
    intro a b hab
    exact (pairwise_disjoint_goodRealTimeStratum s hab).mono
      inter_subset_right inter_subset_right
  have hdisj : Pairwise (Function.onFun (AEDisjoint P) H) :=
    hdisjExact.mono fun _ _ h => h.aedisjoint
  have hcover : (⋃ k, H k) =ᵐ[P] A := by
    filter_upwards [ae_mem_iUnion_goodRealTimeStratum ω start s] with z hz
    obtain ⟨k, hk⟩ := mem_iUnion.mp hz
    apply propext
    constructor
    · intro hzu
      obtain ⟨j, hzA, _⟩ := mem_iUnion.mp hzu
      exact hzA
    · intro hzA
      exact mem_iUnion.mpr ⟨k, hzA, hk⟩
  have hCint : Integrable (physicalCurrentResidueCorrection i F ω start s) P :=
    (integrable_currentJumpPhysicalBracketOccupation i F ω start s).add
      (integrable_unfinishedSecondMomentResidue_firstArrivalAfter i F ω start s)
  calc
    _ = ∫ z in ⋃ k, H k, physicalCurrentResidueCorrection i F ω start s z ∂P := by
      rw [Measure.restrict_congr_set hcover]
    _ = ∑' k, ∫ z in H k, physicalCurrentResidueCorrection i F ω start s z ∂P :=
      integral_iUnion_ae hHm hdisj hCint.integrableOn
    _ = ∑' _k : ℕ, (0 : ℝ) := by
      apply tsum_congr
      intro k
      exact setIntegral_physicalCurrentResidueCorrection_on_goodStratum i F ω start hs hA k
    _ = 0 := by simp

/-- The full remaining-current occupation and unfinished self/cross residue
have exact conditional sum zero on the positive-time pre-stopping past. -/
theorem condExp_physicalCurrentResidueCorrection_preStopping
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    (independentQuenchedLaw ω start)[physicalCurrentResidueCorrection i F ω start s |
      realTimePreStoppingMeasurableSpace s] =ᵐ[independentQuenchedLaw ω start] 0 := by
  let P := independentQuenchedLaw ω start
  have hm : realTimePreStoppingMeasurableSpace s ≤
      (inferInstance : MeasurableSpace QuenchedSpace) :=
    realTimePreStoppingMeasurableSpace_le s
  let _ : IsProbabilityMeasure P := inferInstance
  let _ : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  let _ : SigmaFinite (P.trim hm) := inferInstance
  have hCint : Integrable (physicalCurrentResidueCorrection i F ω start s) P :=
    (integrable_currentJumpPhysicalBracketOccupation i F ω start s).add
      (integrable_unfinishedSecondMomentResidue_firstArrivalAfter i F ω start s)
  have hmain : (0 : QuenchedSpace → ℝ) =ᵐ[P]
      P[physicalCurrentResidueCorrection i F ω start s |
        realTimePreStoppingMeasurableSpace s] := by
    apply ae_eq_condExp_of_forall_setIntegral_eq hm hCint
    · intro A hA hμ
      exact (integrable_const (0 : ℝ)).integrableOn
    · intro A hA hμ
      simpa using (setIntegral_physicalCurrentResidueCorrection_of_preStopping
        i F ω start hs hA).symm
    · exact stronglyMeasurable_zero.aestronglyMeasurable
  exact hmain.symm

/-- At every positive deterministic time, the literal joint-natural projection
of the complete current/unfinished correction vanishes almost surely. -/
theorem jointNaturalCurrentResidueProjection_eq_zero_of_pos
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    jointNaturalCurrentResidueProjection i F ω start s =ᵐ[
      independentQuenchedLaw ω start] 0 := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start s
  let C := physicalCurrentResidueCorrection i F ω start s
  have hNm : N ≤ realTimePreStoppingMeasurableSpace s :=
    jointCorrectedPastSigma_le_preStopping F ω start s
  have hm : realTimePreStoppingMeasurableSpace s ≤
      (Prod.instMeasurableSpace : MeasurableSpace QuenchedSpace) :=
    realTimePreStoppingMeasurableSpace_le s
  have htower : P[P[C | realTimePreStoppingMeasurableSpace s] | N] =ᵐ[P] P[C | N] :=
    condExp_condExp_of_le hNm hm
  have hzero : P[P[C | realTimePreStoppingMeasurableSpace s] | N] =ᵐ[P] 0 := by
    have h := condExp_congr_ae (m := N)
      (condExp_physicalCurrentResidueCorrection_preStopping i F ω start hs)
    simpa using h
  change P[C | N] =ᵐ[P] 0
  exact htower.symm.trans hzero


/-- The initial projection vanishes using the bottom initial natural past and
zero initial expectation of the completed-arrival residual. -/
theorem jointNaturalCurrentResidueProjection_eq_zero_at_zero
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    jointNaturalCurrentResidueProjection i F ω start 0 =ᵐ[
      independentQuenchedLaw ω start] 0 := by
  let P := independentQuenchedLaw ω start
  let C := physicalCurrentResidueCorrection i F ω start 0
  let Q := physicalSquareResidualProcess i F ω start 0
  have hrep := physicalSquareResidualProcess_ae_eq_occupation i F ω start 0
  have hCQ : C =ᵐ[P] -Q := by
    filter_upwards [hrep] with z hz
    change C z = -Q z
    change Q z = _ at hz
    simp only [NNReal.coe_zero] at hz
    rw [continuousCorrectedProcess_zero, fixedTimePhysicalBracketOccupation_zero] at hz
    simp only [Complex.normSq_zero, zero_sub, sub_zero, Pi.neg_apply] at hz ⊢
    linarith
  have hCint : (∫ z, C z ∂P) = 0 := by
    calc
      _ = ∫ z, (-Q) z ∂P := integral_congr_ae hCQ
      _ = -∫ z, Q z ∂P := integral_neg _
      _ = 0 := by rw [integral_physicalSquareResidualProcess, neg_zero]
  change P[C | jointCorrectedNaturalFiltration F ω start 0] =ᵐ[P] 0
  rw [jointCorrectedNaturalFiltration_zero, condExp_bot]
  apply ae_of_all
  intro z
  change (∫ w, C w ∂P) = 0
  exact hCint

/-- The complete current/unfinished joint-natural projection is AE zero at
every deterministic time, including the separately checked initial time. -/
theorem jointNaturalCurrentResidueProjection_eq_zero
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    jointNaturalCurrentResidueProjection i F ω start s =ᵐ[
      independentQuenchedLaw ω start] 0 := by
  by_cases hs : s = 0
  · subst s
    exact jointNaturalCurrentResidueProjection_eq_zero_at_zero i F ω start
  · exact jointNaturalCurrentResidueProjection_eq_zero_of_pos i F ω start
      (pos_iff_ne_zero.mpr hs)

/-- The literal full current/unfinished correction has a joint-natural
martingale projection, because every fixed-time value is AE zero. -/
theorem martingale_jointNaturalCurrentResidueProjection
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    Martingale (jointNaturalCurrentResidueProjection i F ω start)
      (jointCorrectedNaturalFiltration F ω start) (independentQuenchedLaw ω start) := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let J := jointNaturalCurrentResidueProjection i F ω start
  have hJadapt : StronglyAdapted N J := by
    intro t
    exact stronglyMeasurable_condExp
  refine ⟨hJadapt, ?_⟩
  intro s t hst
  have hct : P[J t | N s] =ᵐ[P] 0 := by
    have h := condExp_congr_ae (m := N s)
      (jointNaturalCurrentResidueProjection_eq_zero i F ω start t)
    simpa using h
  have hs0 := jointNaturalCurrentResidueProjection_eq_zero i F ω start s
  filter_upwards [hct, hs0] with z htz hsz
  change P[J t | N s] z = J s z
  rw [htz]
  exact hsz.symm

/-- **New joint-natural conditional-increment equation.**  For every strongly
adapted version of physical occupation, the squared corrected increment minus
the occupation increment has conditional mean zero.  Both current-occupation
and unfinished self/cross inputs have been discharged by their signed kernel
cancellation; no residue-negligibility hypothesis is assumed. -/
theorem condExp_normSq_increment_sub_occupationVersion_eq_zero
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (A : ℝ≥0 → QuenchedSpace → ℝ)
    (hAadapt : StronglyAdapted (correctedNaturalFiltration i F ω start) A)
    (hAversion : ∀ u, A u =ᵐ[independentQuenchedLaw ω start]
      fixedTimePhysicalBracketOccupation i F ω start u)
    {s t : ℝ≥0} (hst : s ≤ t) :
    let P := independentQuenchedLaw ω start
    let N := jointCorrectedNaturalFiltration F ω start
    let D := realizedCorrectedVectorIncrement F ω start
    P[fun z => Complex.normSq (D s t z i) - (A t z - A s z) | N s] =ᵐ[P] 0 := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let D := realizedCorrectedVectorIncrement F ω start
  let C := physicalCurrentResidueCorrection i F ω start
  let _ : IsProbabilityMeasure P := inferInstance
  have hfit := condExp_normSq_increment_sub_occupationVersion_eq_projectedDefect
    i F ω start A hAadapt hAversion hst
  have htower : P[P[C t | N t] | N s] =ᵐ[P] P[C t | N s] :=
    condExp_condExp_of_le (N.mono hst) (N.le t)
  have hnested : P[P[C t | N t] | N s] =ᵐ[P] 0 := by
    have ht0 := jointNaturalCurrentResidueProjection_eq_zero i F ω start t
    change P[C t | N t] =ᵐ[P] 0 at ht0
    have h := condExp_congr_ae (m := N s) ht0
    simpa using h
  have hct : P[C t | N s] =ᵐ[P] 0 := htower.symm.trans hnested
  have hs0 := jointNaturalCurrentResidueProjection_eq_zero i F ω start s
  change P[C s | N s] =ᵐ[P] 0 at hs0
  change P[fun z => Complex.normSq (D s t z i) - (A t z - A s z) | N s] =ᵐ[P] 0
  filter_upwards [hfit, hct, hs0] with z hfitz hctz hsz
  change P[fun w => Complex.normSq (D s t w i) - (A t w - A s w) | N s] z = 0
  rw [hfitz, hctz]
  change 0 - P[C s | N s] z = 0
  rw [hsz]
  simp

/-- Under the same native reconstruction and null-visibility inputs that make
literal occupation strongly predictable, the occupation alone is now the
joint-natural compensator of the diagonal corrected square. -/
theorem martingale_normSq_sub_fixedTimePhysicalBracketOccupation_of_reconstruction
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s)
    (hnull : ∀ (s : ℝ≥0) (A : Set QuenchedSpace),
      independentQuenchedLaw ω start A = 0 →
        MeasurableSet[correctedNaturalFiltration i F ω start s] A) :
    Martingale (fun (t : ℝ≥0) z =>
        Complex.normSq (realizedCorrectedVectorProcess F ω start t z i) -
          fixedTimePhysicalBracketOccupation i F ω start t z)
      (jointCorrectedNaturalFiltration F ω start) (independentQuenchedLaw ω start) := by
  exact (martingale_normSq_sub_occupation_iff_martingale_projectedCurrentResidue R hnull).2
    (martingale_jointNaturalCurrentResidueProjection i F ω start)

end

end SquareIce.FullPlaneWalk.CorrectedNaturalProjectedCurrentMartingale
