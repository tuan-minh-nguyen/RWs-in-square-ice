import SquareIce.Probability.Martingale.CompletedJumpProductMartingale
import SquareIce.Probability.Poisson.ExponentialRestart
import SquareIce.Probability.Poisson.ClockBridge

/-!
# The unfinished jump at deterministic time

On a fixed arrival straddle of the independent exponential clock, the actual
square-ice skeleton retains its quenched law and the overshoot is again
exponential.  These facts give an exact conditional cancellation for the one
unfinished-jump correction in the continuous Dynkin decomposition.  The file
also records the pathwise identity which consumes that correction.

This is not yet optional sampling at an unbounded random count, nor a
real-time martingale or QIP statement.  The countable-straddle deconditioning
and the optional-sampling estimate for the remaining completed-jump term are
kept as separate mathematical inputs.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk

/-- Conditioning a product on an event in its first coordinate is the product
of the conditioned first law and the unchanged second law. -/
lemma cond_prod_event_fst {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (E : Set A) :
    (μ.prod ν)[|Prod.fst ⁻¹' E] = (μ[|E]).prod ν := by
  have hE : Prod.fst ⁻¹' E = E ×ˢ (Set.univ : Set B) := by ext; simp
  unfold ProbabilityTheory.cond
  rw [hE, ← Measure.restrict_prod_eq_prod_univ, Measure.prod_smul_left]
  congr 2
  rw [Measure.prod_prod, measure_univ, mul_one]

namespace DeterministicTime

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel

/-- The two independently constructed names for the same quenched product
measure used by the clock/restart and completed-jump-martingale modules. -/
theorem independentQuenchedLaw_eq_dynkin (ω : Environment) (start : Lattice) :
    independentQuenchedLaw ω start = dynkinQuenchedClockSkeletonLaw ω start := rfl

/-- Lifted clock coordinates on the quenched clock/skeleton product. -/
def quenchedGap (i : ℕ) (z : RateTwoClockSpace × (ℕ → Choice)) : ℝ := z.1 i

/-- The event that arrival `k+1` is the first arrival after deterministic `s`,
with arrival zero included at time zero. -/
def quenchedStraddle (s : ℝ) (k : ℕ) : Set (RateTwoClockSpace × (ℕ → Choice)) :=
  SquareIce.PoissonRestart.straddleEvent quenchedGap s k

/-- Overshoot of deterministic `s` by the straddling arrival. -/
noncomputable def quenchedOvershoot (s : ℝ) (k : ℕ)
    (z : RateTwoClockSpace × (ℕ → Choice)) : ℝ :=
  SquareIce.PoissonRestart.overshoot quenchedGap s k z

lemma measurable_quenchedGap (i : ℕ) : Measurable (quenchedGap i) :=
  (measurable_pi_apply i).comp measurable_fst

lemma measurable_quenchedOvershoot (s : ℝ) (k : ℕ) :
    Measurable (quenchedOvershoot s k) :=
  SquareIce.PoissonRestart.measurable_overshoot measurable_quenchedGap s k

lemma measurableSet_quenchedStraddle (s : ℝ) (k : ℕ) :
    MeasurableSet (quenchedStraddle s k) :=
  SquareIce.PoissonRestart.measurableSet_straddleEvent measurable_quenchedGap s k

lemma quenchedStraddle_eq_preimage (s : ℝ) (k : ℕ) :
    quenchedStraddle s k = Prod.fst ⁻¹'
      (SquareIce.PoissonRestart.straddleEvent (fun i (g : RateTwoClockSpace) => g i) s k) := rfl

lemma quenchedOvershoot_comp_fst (s : ℝ) (k : ℕ) :
    quenchedOvershoot s k = (fun p : RateTwoClockSpace × (ℕ → Choice) =>
      SquareIce.PoissonRestart.overshoot (fun i (g : RateTwoClockSpace) => g i)
        s k p.1) := rfl

lemma hasLaw_quenchedGap (ω : Environment) (start : Lattice) (i : ℕ) :
    HasLaw (quenchedGap i) (expMeasure (2 : ℝ)) (independentQuenchedLaw ω start) :=
  hasLaw_independentQuenched_gap ω start i

/-- The lifted gap coordinates are independent on the actual product. -/
theorem iIndepFun_quenchedGap (ω : Environment) (start : Lattice) :
    iIndepFun quenchedGap (independentQuenchedLaw ω start) := by
  unfold independentQuenchedLaw
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map measurable_quenchedGap).2
  have hμ := (iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun i => measurable_pi_apply i : ∀ i, Measurable (fun g : RateTwoClockSpace => g i))).1
      iIndepFun_rateTwoGap
  have hi (i : ℕ) : (rateTwoGapLaw.prod (skeletonLaw ω start)).map (quenchedGap i) =
      rateTwoGapLaw.map (fun g : RateTwoClockSpace => g i) := by
    rw [show quenchedGap i = (fun g : RateTwoClockSpace => g i) ∘ Prod.fst from rfl,
      ← Measure.map_map (measurable_pi_apply i) measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul]
  rw [show (fun z : RateTwoClockSpace × (ℕ → Choice) => fun i => quenchedGap i z) =
      Prod.fst from rfl, Measure.map_fst_prod, measure_univ, one_smul]
  simp_rw [hi]
  have hid : (fun g : RateTwoClockSpace => fun i => g i) = id := rfl
  rw [hid, Measure.map_id] at hμ
  exact hμ

/-- Exact product form of the quenched law after conditioning on a clock
straddle. -/
theorem cond_independentQuenched_straddle (ω : Environment) (start : Lattice)
    (s : ℝ) (k : ℕ) :
    (independentQuenchedLaw ω start)[|quenchedStraddle s k] =
      (rateTwoGapLaw[|SquareIce.PoissonRestart.straddleEvent
        (fun i (g : RateTwoClockSpace) => g i) s k]).prod (skeletonLaw ω start) := by
  unfold independentQuenchedLaw
  rw [quenchedStraddle_eq_preimage]
  exact cond_prod_event_fst rateTwoGapLaw (skeletonLaw ω start) _

lemma straddle_clock_ne_zero {s : ℝ} (hs : 0 < s) (k : ℕ) :
    rateTwoGapLaw (SquareIce.PoissonRestart.straddleEvent
      (fun i (g : RateTwoClockSpace) => g i) s k) ≠ 0 :=
  SquareIce.PoissonRestart.straddleEvent_ne_zero (by norm_num) hs
    hasLaw_rateTwoGap iIndepFun_rateTwoGap k

lemma quenchedStraddle_ne_zero (ω : Environment) (start : Lattice)
    {s : ℝ} (hs : 0 < s) (k : ℕ) :
    independentQuenchedLaw ω start (quenchedStraddle s k) ≠ 0 := by
  rw [quenchedStraddle_eq_preimage, independentQuenchedLaw,
    show Prod.fst ⁻¹' SquareIce.PoissonRestart.straddleEvent
      (fun i (g : RateTwoClockSpace) => g i) s k =
        SquareIce.PoissonRestart.straddleEvent (fun i (g : RateTwoClockSpace) => g i) s k ×ˢ
          (Set.univ : Set (ℕ → Choice)) by ext; simp,
    Measure.prod_prod, measure_univ, mul_one]
  exact straddle_clock_ne_zero hs k

/-- Conditioning on any fixed positive-time clock straddle preserves the whole
outgoing skeleton law. -/
theorem hasLaw_skeleton_cond_quenchedStraddle (ω : Environment) (start : Lattice)
    {s : ℝ} (hs : 0 < s) (k : ℕ) :
    HasLaw (fun z : RateTwoClockSpace × (ℕ → Choice) => z.2)
      (skeletonLaw ω start) ((independentQuenchedLaw ω start)[|quenchedStraddle s k]) := by
  let _ : IsProbabilityMeasure (rateTwoGapLaw[|SquareIce.PoissonRestart.straddleEvent
      (fun i (g : RateTwoClockSpace) => g i) s k]) :=
    ProbabilityTheory.cond_isProbabilityMeasure (straddle_clock_ne_zero hs k)
  rw [cond_independentQuenched_straddle]
  exact measurePreserving_snd.hasLaw

/-- The memoryless overshoot on a fixed straddle retains its rate-two law on
the actual quenched product. -/
theorem hasLaw_quenchedOvershoot_cond_straddle
    (ω : Environment) (start : Lattice) {s : ℝ} (hs : 0 < s) (k : ℕ) :
    HasLaw (quenchedOvershoot s k) (expMeasure (2 : ℝ))
      ((independentQuenchedLaw ω start)[|quenchedStraddle s k]) :=
  SquareIce.PoissonRestart.hasLaw_overshoot_cond_straddle (by norm_num) hs
    measurable_quenchedGap (hasLaw_quenchedGap ω start) (iIndepFun_quenchedGap ω start) k

/-- On a fixed straddle the complete square-ice skeleton, not only a finite
choice prefix, is independent of the overshoot. -/
theorem indepFun_skeleton_quenchedOvershoot_cond_straddle
    (ω : Environment) (start : Lattice) {s : ℝ} (hs : 0 < s) (k : ℕ) :
    IndepFun (fun z : RateTwoClockSpace × (ℕ → Choice) => z.2)
      (quenchedOvershoot s k)
      ((independentQuenchedLaw ω start)[|quenchedStraddle s k]) := by
  let _ : IsProbabilityMeasure (rateTwoGapLaw[|SquareIce.PoissonRestart.straddleEvent
      (fun i (g : RateTwoClockSpace) => g i) s k]) :=
    ProbabilityTheory.cond_isProbabilityMeasure (straddle_clock_ne_zero hs k)
  rw [cond_independentQuenched_straddle]
  have hbase := indepFun_prod
    (μ := rateTwoGapLaw[|SquareIce.PoissonRestart.straddleEvent
      (fun i (g : RateTwoClockSpace) => g i) s k])
    (ν := skeletonLaw ω start) (X := id) (Y := id) measurable_id measurable_id
  have hR : Measurable (fun p : RateTwoClockSpace × (ℕ → Choice) =>
      SquareIce.PoissonRestart.overshoot (fun i (g : RateTwoClockSpace) => g i)
        s k p.1) :=
    (SquareIce.PoissonRestart.measurable_overshoot
      (fun i => measurable_pi_apply i) s k).comp measurable_fst
  have hbase' : IndepFun (fun p : RateTwoClockSpace × (ℕ → Choice) => p.2)
      (fun p => p.1) ((rateTwoGapLaw[|SquareIce.PoissonRestart.straddleEvent
        (fun i (g : RateTwoClockSpace) => g i) s k]).prod (skeletonLaw ω start)) := by
    simpa only [id_eq] using hbase.symm
  have h := hbase'.comp (φ := id)
    (ψ := fun g : RateTwoClockSpace => SquareIce.PoissonRestart.overshoot
      (fun i (g : RateTwoClockSpace) => g i) s k g) measurable_id
    ((SquareIce.PoissonRestart.measurable_overshoot
      (fun i => measurable_pi_apply i) s k))
  rw [quenchedOvershoot_comp_fst]
  simpa only [Function.comp_def, id_eq] using h

/-- The correction which removes the first unfinished arrival from the
completed-jump martingale and leaves the deterministic-time continuous Dynkin
process.  The signs are forced by `continuousCorrectedProcess_succ_sub` below. -/
def unfinishedStraddleCorrection (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s : ℝ) (k : ℕ)
    (z : RateTwoClockSpace × (ℕ → Choice)) : ℂ :=
  -correctedSkeletonInnovation i F ω start z.2 k -
    rateTwoCenteredValue (quenchedOvershoot s k z) *
      continuousCorrectedDrift i F ω start z.2 k

/-- The centered overshoot has the same explicit first-moment cancellation as
an unconditioned exponential holding coordinate. -/
theorem integral_rateTwoCenteredOvershoot_cond
    (ω : Environment) (start : Lattice) {s : ℝ} (hs : 0 < s) (k : ℕ) :
    (∫ z, rateTwoCenteredValue (quenchedOvershoot s k z)
      ∂((independentQuenchedLaw ω start)[|quenchedStraddle s k])) = 0 := by
  have hR := hasLaw_quenchedOvershoot_cond_straddle ω start hs k
  have h := hR.integral_comp (f := rateTwoCenteredValue) integrable_rateTwoCenteredValue.1
  simpa only [Function.comp_apply, integral_rateTwoCenteredValue] using h

/-- Integrability of every term in the unfinished-jump correction under the
fixed-straddle conditional law. -/
theorem integrable_unfinishedStraddleCorrection_cond
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ} (hs : 0 < s) (k : ℕ) :
    Integrable (unfinishedStraddleCorrection i F ω start s k)
      ((independentQuenchedLaw ω start)[|quenchedStraddle s k]) := by
  let Q := (independentQuenchedLaw ω start)[|quenchedStraddle s k]
  have hC := hasLaw_skeleton_cond_quenchedStraddle ω start hs k
  have hR := hasLaw_quenchedOvershoot_cond_straddle ω start hs k
  have hCR := indepFun_skeleton_quenchedOvershoot_cond_straddle ω start hs k
  have hJ0 := integrable_correctedSkeletonInnovation i F ω start k
  have hD0 := integrable_continuousCorrectedDrift i F ω start k
  have hJ : Integrable (fun z : RateTwoClockSpace × (ℕ → Choice) =>
      correctedSkeletonInnovation i F ω start z.2 k) Q := by
    change Integrable ((fun C => correctedSkeletonInnovation i F ω start C k) ∘ Prod.snd) Q
    exact (hC.measurePreserving measurable_snd).integrable_comp hJ0.1 |>.2 hJ0
  have hD : Integrable (fun z : RateTwoClockSpace × (ℕ → Choice) =>
      continuousCorrectedDrift i F ω start z.2 k) Q := by
    change Integrable ((fun C => continuousCorrectedDrift i F ω start C k) ∘ Prod.snd) Q
    exact (hC.measurePreserving measurable_snd).integrable_comp hD0.1 |>.2 hD0
  have hV : Integrable (fun z : RateTwoClockSpace × (ℕ → Choice) =>
      rateTwoCenteredValue (quenchedOvershoot s k z)) Q := by
    change Integrable (rateTwoCenteredValue ∘ quenchedOvershoot s k) Q
    exact (hR.measurePreserving (measurable_quenchedOvershoot s k)).integrable_comp
      integrable_rateTwoCenteredValue.1 |>.2 integrable_rateTwoCenteredValue
  have hVm : Measurable rateTwoCenteredValue :=
    Complex.measurable_ofReal.comp (measurable_const.sub measurable_id)
  have hDm : Measurable (fun C => continuousCorrectedDrift i F ω start C k) :=
    (stronglyMeasurable_continuousCorrectedDrift i F ω start k).measurable
  have hInd : IndepFun
      (fun z : RateTwoClockSpace × (ℕ → Choice) =>
        rateTwoCenteredValue (quenchedOvershoot s k z))
      (fun z => continuousCorrectedDrift i F ω start z.2 k) Q := by
    simpa only [Function.comp_def] using hCR.symm.comp hVm hDm
  have hprod : Integrable (fun z : RateTwoClockSpace × (ℕ → Choice) =>
      rateTwoCenteredValue (quenchedOvershoot s k z) *
        continuousCorrectedDrift i F ω start z.2 k) Q := by
    change Integrable ((fun z : RateTwoClockSpace × (ℕ → Choice) =>
      rateTwoCenteredValue (quenchedOvershoot s k z)) *
        (fun z => continuousCorrectedDrift i F ω start z.2 k)) Q
    exact hInd.integrable_mul hV hD
  exact hJ.neg.sub hprod

/-- **Unfinished-jump centre cancellation.**  On every fixed positive-time
straddle, the outgoing-choice innovation and the centered-overshoot drift
combine to a genuinely integrable random variable of conditional mean zero.
No AE holding-realization premise is used. -/
theorem integral_unfinishedStraddleCorrection_cond
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ} (hs : 0 < s) (k : ℕ) :
    (∫ z, unfinishedStraddleCorrection i F ω start s k z
      ∂((independentQuenchedLaw ω start)[|quenchedStraddle s k])) = 0 := by
  let Q := (independentQuenchedLaw ω start)[|quenchedStraddle s k]
  have hC := hasLaw_skeleton_cond_quenchedStraddle ω start hs k
  have hR := hasLaw_quenchedOvershoot_cond_straddle ω start hs k
  have hCR := indepFun_skeleton_quenchedOvershoot_cond_straddle ω start hs k
  have hJ0 := integrable_correctedSkeletonInnovation i F ω start k
  have hD0 := integrable_continuousCorrectedDrift i F ω start k
  have hJ : Integrable (fun z : RateTwoClockSpace × (ℕ → Choice) =>
      correctedSkeletonInnovation i F ω start z.2 k) Q := by
    change Integrable ((fun C => correctedSkeletonInnovation i F ω start C k) ∘ Prod.snd) Q
    exact (hC.measurePreserving measurable_snd).integrable_comp hJ0.1 |>.2 hJ0
  have hD : Integrable (fun z : RateTwoClockSpace × (ℕ → Choice) =>
      continuousCorrectedDrift i F ω start z.2 k) Q := by
    change Integrable ((fun C => continuousCorrectedDrift i F ω start C k) ∘ Prod.snd) Q
    exact (hC.measurePreserving measurable_snd).integrable_comp hD0.1 |>.2 hD0
  have hV : Integrable (fun z : RateTwoClockSpace × (ℕ → Choice) =>
      rateTwoCenteredValue (quenchedOvershoot s k z)) Q := by
    change Integrable (rateTwoCenteredValue ∘ quenchedOvershoot s k) Q
    exact (hR.measurePreserving (measurable_quenchedOvershoot s k)).integrable_comp
      integrable_rateTwoCenteredValue.1 |>.2 integrable_rateTwoCenteredValue
  have hVm : Measurable rateTwoCenteredValue :=
    Complex.measurable_ofReal.comp (measurable_const.sub measurable_id)
  have hDm : Measurable (fun C => continuousCorrectedDrift i F ω start C k) :=
    (stronglyMeasurable_continuousCorrectedDrift i F ω start k).measurable
  have hInd : IndepFun
      (fun z : RateTwoClockSpace × (ℕ → Choice) =>
        rateTwoCenteredValue (quenchedOvershoot s k z))
      (fun z => continuousCorrectedDrift i F ω start z.2 k) Q := by
    simpa only [Function.comp_def] using hCR.symm.comp hVm hDm
  have hprod : Integrable (fun z : RateTwoClockSpace × (ℕ → Choice) =>
      rateTwoCenteredValue (quenchedOvershoot s k z) *
        continuousCorrectedDrift i F ω start z.2 k) Q := by
    change Integrable ((fun z : RateTwoClockSpace × (ℕ → Choice) =>
      rateTwoCenteredValue (quenchedOvershoot s k z)) *
        (fun z => continuousCorrectedDrift i F ω start z.2 k)) Q
    exact hInd.integrable_mul hV hD
  have hJint : (∫ z : RateTwoClockSpace × (ℕ → Choice),
      correctedSkeletonInnovation i F ω start z.2 k ∂Q) = 0 := by
    have h := hC.integral_comp (f := fun C => correctedSkeletonInnovation i F ω start C k) hJ0.1
    simpa only [Function.comp_apply, integral_correctedSkeletonInnovation] using h
  have hVint : (∫ z : RateTwoClockSpace × (ℕ → Choice),
      rateTwoCenteredValue (quenchedOvershoot s k z) ∂Q) = 0 := by
    exact integral_rateTwoCenteredOvershoot_cond ω start hs k
  have hprodInt : (∫ z : RateTwoClockSpace × (ℕ → Choice),
      rateTwoCenteredValue (quenchedOvershoot s k z) *
        continuousCorrectedDrift i F ω start z.2 k ∂Q) = 0 := by
    calc
      _ = (∫ z, rateTwoCenteredValue (quenchedOvershoot s k z) ∂Q) *
          ∫ z, continuousCorrectedDrift i F ω start z.2 k ∂Q := by
        simpa only [Pi.mul_apply] using hInd.integral_mul_eq_mul_integral hV.1 hD.1
      _ = 0 := by rw [hVint, zero_mul]
  have hJneg : Integrable (fun z : RateTwoClockSpace × (ℕ → Choice) =>
      -correctedSkeletonInnovation i F ω start z.2 k) Q := by
    change Integrable (-(fun z : RateTwoClockSpace × (ℕ → Choice) =>
      correctedSkeletonInnovation i F ω start z.2 k)) Q
    exact hJ.neg
  change (∫ z, -correctedSkeletonInnovation i F ω start z.2 k -
    rateTwoCenteredValue (quenchedOvershoot s k z) *
      continuousCorrectedDrift i F ω start z.2 k ∂Q) = 0
  rw [integral_sub hJneg hprod, integral_neg, hJint, hprodInt]
  simp

/-- The same cancellation on the completed-jump martingale's literal measure. -/
theorem integral_unfinishedStraddleCorrection_cond_dynkin
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ} (hs : 0 < s) (k : ℕ) :
    (∫ z, unfinishedStraddleCorrection i F ω start s k z
      ∂((dynkinQuenchedClockSkeletonLaw ω start)[|quenchedStraddle s k])) = 0 := by
  rw [← independentQuenchedLaw_eq_dynkin]
  exact integral_unfinishedStraddleCorrection_cond i F ω start hs k

lemma poissonArrival_zero (z : RateTwoClockSpace × (ℕ → Choice)) :
    SquareIce.PoissonRestart.arrival quenchedGap 0 z = 0 := by
  simp [SquareIce.PoissonRestart.arrival]

lemma poissonArrival_succ_eq_fullPlane (z : RateTwoClockSpace × (ℕ → Choice)) (n : ℕ) :
    SquareIce.PoissonRestart.arrival quenchedGap (n + 1) z = arrivalTime z.1 n := rfl

lemma goodJumpClock_holdingStart_eq_poissonArrival
    (z : RateTwoClockSpace × (ℕ → Choice)) (hg : GoodRateTwoGaps z.1) (k : ℕ) :
    (goodJumpClock z.1 hg).holdingStart k =
      SquareIce.PoissonRestart.arrival quenchedGap k z := by
  cases k with
  | zero => simp [JumpClock.holdingStart, poissonArrival_zero]
  | succ n =>
      rw [JumpClock.holdingStart, goodJumpClock_jumpTime]
      exact (poissonArrival_succ_eq_fullPlane z n).symm

lemma goodJumpClock_holdingTime_eq_quenchedGap
    (z : RateTwoClockSpace × (ℕ → Choice)) (hg : GoodRateTwoGaps z.1) (k : ℕ) :
    (goodJumpClock z.1 hg).holdingTime k = quenchedGap k z := by
  rw [JumpClock.holdingTime, goodJumpClock_holdingStart_eq_poissonArrival z hg k]
  have hj : (goodJumpClock z.1 hg).jumpTime k =
      SquareIce.PoissonRestart.arrival quenchedGap (k + 1) z := by
    rw [goodJumpClock_jumpTime]
    exact (poissonArrival_succ_eq_fullPlane z k).symm
  rw [hj, SquareIce.PoissonRestart.arrival_succ]
  ring

/-- On a good exponential-clock fibre the fixed straddle is exactly the event
that the actual cadlag jump count at `s` is `k`. -/
theorem goodJumpClock_count_eq_of_quenchedStraddle
    (z : RateTwoClockSpace × (ℕ → Choice)) (hg : GoodRateTwoGaps z.1)
    {s : ℝ} {k : ℕ} (hk : z ∈ quenchedStraddle s k) :
    (goodJumpClock z.1 hg).count s = k := by
  change SquareIce.PoissonRestart.arrival quenchedGap k z ≤ s ∧
    s < SquareIce.PoissonRestart.arrival quenchedGap (k + 1) z at hk
  cases k with
  | zero =>
      rw [(goodJumpClock z.1 hg).count_eq_zero_iff s]
      rw [goodJumpClock_jumpTime]
      exact hk.2
  | succ n =>
      rw [(goodJumpClock z.1 hg).count_eq_succ_iff s n]
      rw [goodJumpClock_jumpTime, goodJumpClock_jumpTime]
      rw [poissonArrival_succ_eq_fullPlane] at hk
      exact hk

/-- **Real-time pathwise bridge.**  On the `k`-th straddle of a good clock,
the actual continuous corrected process at `s` is the completed-jump process
through `k+1` jumps plus the unfinished-jump correction whose conditional mean
was evaluated above. -/
theorem continuousCorrectedProcess_eq_completedJump_add_unfinishedCorrection
    (z : RateTwoClockSpace × (ℕ → Choice)) (hg : GoodRateTwoGaps z.1)
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ} {k : ℕ} (hk : z ∈ quenchedStraddle s k) :
    continuousCorrectedProcess (goodJumpClock z.1 hg) i F ω start z.2 s =
      completedJumpRawProcess i F ω start (k + 1) z +
        unfinishedStraddleCorrection i F ω start s k z := by
  have hcount := goodJumpClock_count_eq_of_quenchedStraddle z hg hk
  have hhold : ∀ j, (goodJumpClock z.1 hg).holdingTime j = z.1 j := by
    intro j
    exact goodJumpClock_holdingTime_eq_quenchedGap z hg j
  have hraw (j : ℕ) :
      continuousDynkinInnovation (goodJumpClock z.1 hg) i F ω start z.2 j =
        rawContinuousDynkinInnovation z.1 i F ω start z.2 j :=
    continuousDynkinInnovation_eq_raw_of_holdingTime
      (goodJumpClock z.1 hg) z.1 hhold i F ω start z.2 j
  have hsum : completedJumpRawProcess i F ω start (k + 1) z =
      (∑ j ∈ Finset.range k, continuousDynkinInnovation
        (goodJumpClock z.1 hg) i F ω start z.2 j) +
        continuousDynkinInnovation (goodJumpClock z.1 hg) i F ω start z.2 k := by
    unfold completedJumpRawProcess
    calc
      (∑ j ∈ Finset.range (k + 1), rawContinuousDynkinInnovation z.1
          i F ω start z.2 j) =
          ∑ j ∈ Finset.range (k + 1), continuousDynkinInnovation
            (goodJumpClock z.1 hg) i F ω start z.2 j := by
        apply Finset.sum_congr rfl
        intro j _hj
        exact (hraw j).symm
      _ = _ := Finset.sum_range_succ _ k
  rw [continuousCorrectedProcess_eq_sum_dynkinInnovations, hcount, hsum]
  have hstart := goodJumpClock_holdingStart_eq_poissonArrival z hg k
  have hreal : quenchedOvershoot s k z - z.1 k =
      (goodJumpClock z.1 hg).holdingStart k - s := by
    rw [hstart]
    unfold quenchedOvershoot SquareIce.PoissonRestart.overshoot
    rw [SquareIce.PoissonRestart.arrival_succ]
    change SquareIce.PoissonRestart.arrival quenchedGap k z + z.1 k - s - z.1 k = _
    ring
  have hover : quenchedOvershoot s k z =
      z.1 k + ((goodJumpClock z.1 hg).holdingStart k - s) := by linarith
  simp only [unfinishedStraddleCorrection, continuousDynkinInnovation,
    rateTwoCenteredValue, hover]
  simp_rw [hhold]
  push_cast
  ring

end

end DeterministicTime

end SquareIce.FullPlaneWalk
