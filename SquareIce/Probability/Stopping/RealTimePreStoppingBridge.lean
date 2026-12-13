import SquareIce.Probability.Stopping.RealTimeStrongMarkov
import SquareIce.Probability.Occupation.GlobalUnfinishedJumpDeconditioning

/-!
# The age correction at a fixed real-time straddle

On a positive-count straddle the residual overshoot is exponential, but the
full current holding time is the already observed age plus that residual.  This
file computes the conditional mean of the actual next raw completed-jump
increment given the real-time pre-jump past.  The answer contains the explicit
age--drift term; replacing the full gap by a fresh exponential would erase it.

This is a fixed-stratum conditional increment, not a two-time martingale for
the continuous natural filtration.  It does not assert `thm:main` or `qip`.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk.RealTimeStrongMarkov

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.PoissonRestart
open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk.CompletedArrival

/-- The age of the current holding interval on straddle `a+1`, computed from
exactly the strict gap prefix in `realTimePast a`. -/
def realTimeCurrentAge (s : ℝ) {a : ℕ} (v : ↥(Finset.range (a + 1)) → ℝ) : ℝ :=
  s - ∑ j, v j

lemma measurable_realTimeCurrentAge (s : ℝ) (a : ℕ) :
    Measurable (realTimeCurrentAge s (a := a)) := by
  apply measurable_const.sub
  exact Finset.measurable_sum _ (fun j _ => measurable_pi_apply j)

/-- Age plus residual overshoot is the actual full straddling gap. -/
lemma realTimeCurrentAge_add_overshoot (s : ℝ) (a : ℕ)
    (z : RateTwoClockSpace × (ℕ → Choice)) :
    realTimeCurrentAge s (realTimePast a z).1 +
        quenchedOvershoot s (a + 1) z = z.1 (a + 1) := by
  have hsum : (∑ j : ↥(Finset.range (a +1)), (realTimePast a z).1 j) =
      SquareIce.PoissonRestart.arrival quenchedGap (a + 1) z := by
    rw [show (∑ j : ↥(Finset.range (a + 1)), (realTimePast a z).1 j) =
      ∑ j ∈ Finset.range (a + 1), z.1 j by
        exact Finset.sum_attach (Finset.range (a + 1)) (fun j => z.1 j)]
    rfl
  have hnext : SquareIce.PoissonRestart.arrival quenchedGap (a + 1 + 1) z =
      SquareIce.PoissonRestart.arrival quenchedGap (a + 1) z +
        quenchedGap (a + 1) z :=
    SquareIce.PoissonRestart.arrival_succ quenchedGap (a + 1) z
  unfold realTimeCurrentAge quenchedOvershoot SquareIce.PoissonRestart.overshoot
  rw [hsum, hnext]
  dsimp only [quenchedGap]
  ring

/-- The next raw completed-jump increment as a function of the real-time past
and the residual/choice pair.  It is the negated centred correction together
with the deterministic age shift. -/
def realTimeNextRawInnovation (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s : ℝ) {a : ℕ}
    (q : ((↥(Finset.range (a + 1)) → ℝ) × ((j : ↥(Finset.Iic a)) → Choice)) ×
      (ℝ × Choice)) : ℂ :=
  -realTimeNextCorrection i F ω start q -
    (realTimeCurrentAge s q.1.1 : ℂ) *
      continuousCorrectedDrift i F ω start (prefixChoices q.1.2) (a + 1)

lemma stronglyMeasurable_realTimeNextRawInnovation
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ) {a : ℕ} :
    StronglyMeasurable (realTimeNextRawInnovation i F ω start s (a := a)) := by
  apply StronglyMeasurable.sub
  · exact (stronglyMeasurable_realTimeNextCorrection i F ω start).neg
  · apply StronglyMeasurable.mul
    · exact (Complex.measurable_ofReal.comp
        ((measurable_realTimeCurrentAge s a).comp (by fun_prop))).stronglyMeasurable
    · exact ((measurable_of_countable (fun h : (j : ↥(Finset.Iic a)) → Choice =>
        continuousCorrectedDrift i F ω start (prefixChoices h) (a + 1))).comp
          (by fun_prop : Measurable (fun q :
            ((↥(Finset.range (a + 1)) → ℝ) × ((j : ↥(Finset.Iic a)) → Choice)) ×
              (ℝ × Choice) => q.1.2))).stronglyMeasurable

/-- The functional raw increment is literally the root's raw completed-jump
innovation at index `a+1`. -/
lemma realTimeNextRawInnovation_apply (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s : ℝ) {a : ℕ}
    (z : RateTwoClockSpace × (ℕ → Choice)) :
    realTimeNextRawInnovation i F ω start s
        (realTimePast a z, realTimeNext s a z) =
      rawContinuousDynkinInnovation z.1 i F ω start z.2 (a + 1) := by
  have hage := realTimeCurrentAge_add_overshoot s a z
  unfold realTimeNextRawInnovation
  rw [realTimeNextCorrection_apply]
  unfold unfinishedStraddleCorrection rawContinuousDynkinInnovation
    rateTwoCenteredHolding
  simp only [realTimePast]
  have hw : walkState start (prefixChoices (frestrictLe a z.2)) (a + 1) =
      walkState start z.2 (a + 1) := by
    apply walkState_congr_of_choice_prefix
    intro j hj
    simp [prefixChoices, frestrictLe_apply, Nat.lt_succ_iff.mp hj]
  simp only [continuousCorrectedDrift, environmentSeen, hw]
  change -(-correctedSkeletonInnovation i F ω start z.2 (a + 1) -
    rateTwoCenteredValue (quenchedOvershoot s (a + 1) z) *
      continuousCorrectedDrift i F ω start z.2 (a + 1)) -
    (realTimeCurrentAge s (realTimePast a z).1 : ℂ) *
      continuousCorrectedDrift i F ω start z.2 (a + 1) = _
  rw [← hage]
  unfold rateTwoCenteredValue continuousCorrectedDrift environmentSeen
  push_cast
  ring

/-- Integrability of the centred residual/choice correction against its exact
kernel.  This is separate from its already established zero integral. -/
lemma integrable_realTimeNextCorrection (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) {a : ℕ}
    (p : (↥(Finset.range (a + 1)) → ℝ) × ((j : ↥(Finset.Iic a)) → Choice)) :
    Integrable (fun y => realTimeNextCorrection i F ω start (p, y))
      (realTimeNextKernel ω start a p) := by
  let d : ℂ := continuousCorrectedDrift i F ω start (prefixChoices p.2) (a + 1)
  let J : Choice → ℂ := nextCorrectedIncrement i F ω start p.2
  have hJ : Integrable (fun z : ℝ × Choice => J z.2)
      ((expMeasure (2 : ℝ)).prod (nextChoiceKernel ω start a p.2)) :=
    (Integrable.of_finite : Integrable J (nextChoiceKernel ω start a p.2)).comp_snd
      (expMeasure (2 : ℝ))
  have hHd : Integrable (fun z : ℝ × Choice => rateTwoCenteredValue z.1 * d)
      ((expMeasure (2 : ℝ)).prod (nextChoiceKernel ω start a p.2)) :=
    (integrable_rateTwoCenteredValue.mul_const d).comp_fst
      (nextChoiceKernel ω start a p.2)
  have hK : realTimeNextKernel ω start a p =
      (expMeasure (2 : ℝ)).prod (nextChoiceKernel ω start a p.2) := by
    rw [realTimeNextKernel, Kernel.prod_apply]
    rfl
  rw [hK]
  change Integrable (fun y => -J y.2 - rateTwoCenteredValue y.1 * d)
    ((expMeasure (2 : ℝ)).prod (nextChoiceKernel ω start a p.2))
  exact hJ.neg.sub hHd

/-- Exact conditional-kernel mean of the actual next raw increment. -/
lemma integral_realTimeNextRawInnovation (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (s : ℝ) {a : ℕ}
    (p : (↥(Finset.range (a + 1)) → ℝ) × ((j : ↥(Finset.Iic a)) → Choice)) :
    (∫ y, realTimeNextRawInnovation i F ω start s (p, y)
      ∂realTimeNextKernel ω start a p) =
    -(realTimeCurrentAge s p.1 : ℂ) *
      continuousCorrectedDrift i F ω start (prefixChoices p.2) (a + 1) := by
  have hc := integrable_realTimeNextCorrection i F ω start p
  change (∫ y, -realTimeNextCorrection i F ω start (p, y) -
    (realTimeCurrentAge s p.1 : ℂ) *
      continuousCorrectedDrift i F ω start (prefixChoices p.2) (a + 1)
      ∂realTimeNextKernel ω start a p) = _
  have hneg : Integrable (fun y => -realTimeNextCorrection i F ω start (p, y))
      (realTimeNextKernel ω start a p) := hc.neg
  rw [integral_sub hneg (integrable_const _), integral_neg,
    integral_realTimeNextCorrection, neg_zero, zero_sub,
    integral_const, probReal_univ, one_smul, neg_mul]

/-- Integrability passes from a finite measure to a nonnull conditioning
measure. -/
lemma integrable_cond_of_integrable {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {A : Set Ω} {f : Ω → E}
    (hA : P A ≠ 0) (hf : Integrable f P) : Integrable f (P[|A]) := by
  unfold ProbabilityTheory.cond
  exact (integrable_inv_smul_measure hA (measure_ne_top _ _)).2 hf.restrict

/-- **Real-time conditional increment on a positive-count straddle.**  Given
all gaps through `a` and all choices through `a`, the next raw completed-jump
increment has conditional mean equal to minus the current age times the
current drift.  The straddling gap is `age + Exp(2)`, not a fresh gap. -/
theorem condExp_realTimeRawInnovation_succ
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ} (hs : 0 < s) (a : ℕ) :
    ((independentQuenchedLaw ω start)[|quenchedStraddle s (a + 1)])[
      fun z => rawContinuousDynkinInnovation z.1 i F ω start z.2 (a + 1) |
        MeasurableSpace.comap (realTimePast a) inferInstance] =ᵐ[
      (independentQuenchedLaw ω start)[|quenchedStraddle s (a + 1)]]
      fun z => -(realTimeCurrentAge s (realTimePast a z).1 : ℂ) *
        continuousCorrectedDrift i F ω start (prefixChoices (frestrictLe a z.2)) (a + 1) := by
  let Q := (independentQuenchedLaw ω start)[|quenchedStraddle s (a + 1)]
  let X := realTimePast a
  let Y := realTimeNext s a
  let H := realTimeNextRawInnovation i F ω start s (a := a)
  have hfun : (fun z => rawContinuousDynkinInnovation z.1 i F ω start z.2 (a + 1)) =
      (fun z => H (X z, Y z)) := by
    funext z
    exact (realTimeNextRawInnovation_apply i F ω start s z).symm
  have hfi : Integrable (fun z => H (X z, Y z)) Q := by
    rw [← hfun]
    exact integrable_cond_of_integrable (quenchedStraddle_ne_zero ω start hs (a + 1))
      (integrable_rawContinuousDynkinInnovation i F ω start (a + 1))
  have hcond := condExp_prod_ae_eq_integral_condDistrib
    (μ := Q) (X := X) (Y := Y) (f := H)
    (measurable_realTimePast a) (measurable_realTimeNext s a).aemeasurable
    (stronglyMeasurable_realTimeNextRawInnovation i F ω start s) hfi
  have hdist : condDistrib Y X Q =ᵐ[Q.map X] realTimeNextKernel ω start a :=
    condDistrib_realTimeNext_succ ω start hs a
  have hdist' : ∀ᵐ z ∂Q, condDistrib Y X Q (X z) =
      realTimeNextKernel ω start a (X z) :=
    ae_of_ae_map (measurable_realTimePast a).aemeasurable hdist
  rw [hfun]
  change Q[fun z => H (X z, Y z) | MeasurableSpace.comap X inferInstance] =ᵐ[Q]
    fun z => -(realTimeCurrentAge s (X z).1 : ℂ) *
      continuousCorrectedDrift i F ω start (prefixChoices (X z).2) (a + 1)
  filter_upwards [hcond, hdist'] with z hz hk
  rw [hz, hk]
  exact integral_realTimeNextRawInnovation i F ω start s (X z)

/-- Reindex the literal `range (a+1)` gap past as the completed-prefix `Iic a`. -/
def realTimePastToCompletedPrefix {a : ℕ}
    (p : (↥(Finset.range (a + 1)) → ℝ) × ((j : ↥(Finset.Iic a)) → Choice)) :
    ((j : ↥(Finset.Iic a)) → ℝ) × ((j : ↥(Finset.Iic a)) → Choice) :=
  (fun j => p.1 ⟨j.1, Finset.mem_range.mpr
    (Nat.lt_succ_iff.mpr (Finset.mem_Iic.mp j.2))⟩, p.2)

/-- The prefix reindexing is measurable. -/
lemma measurable_realTimePastToCompletedPrefix (a : ℕ) :
    Measurable (realTimePastToCompletedPrefix (a := a)) := by
  apply Measurable.prodMk
  · exact measurable_pi_lambda _ (fun j => (measurable_pi_apply
      (⟨j.1, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Finset.mem_Iic.mp j.2))⟩ :
        ↥(Finset.range (a + 1)))).comp measurable_fst)
  · exact measurable_snd

/-- The completed-prefix random variable factors through the real-time past. -/
lemma completedJumpPrefix_eq_realTimePastToCompletedPrefix (a : ℕ) :
    completedJumpPrefix a = realTimePastToCompletedPrefix ∘ realTimePast a := by
  funext z
  apply Prod.ext
  · funext j
    rfl
  · rfl

/-- The already completed value is measurable from the real-time pre-jump past. -/
lemma stronglyMeasurable_completedJumpRawProcess_realTimePast (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (a : ℕ) :
    StronglyMeasurable[MeasurableSpace.comap (realTimePast a) inferInstance]
      (completedJumpRawProcess i F ω start (a + 1)) := by
  apply (adapted_completedJumpRawProcess i F ω start (a + 1)).mono
  change ((Filtration.piLE a (X := fun _ : ℕ => ℝ)).prod
    (Filtration.piLE a (X := fun _ : ℕ => Choice))) ≤ _
  rw [completedJumpPast_eq_comap_prefix, completedJumpPrefix_eq_realTimePastToCompletedPrefix]
  exact ((measurable_realTimePastToCompletedPrefix a).comp
    (Measurable.of_comap_le le_rfl)).comap_le

/-- On a good straddle the stopped value is the completed value plus one raw increment. -/
lemma stoppedValue_completedJumpRawProcess_ae_eq_past_add_increment (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) {s : ℝ} (a : ℕ) :
    stoppedValue (completedJumpRawProcess i F ω start) (firstArrivalAfter s) =ᵐ[
      (independentQuenchedLaw ω start)[|quenchedStraddle s (a + 1)]]
    fun z => completedJumpRawProcess i F ω start (a + 1) z +
      rawContinuousDynkinInnovation z.1 i F ω start z.2 (a + 1) := by
  let Q := (independentQuenchedLaw ω start)[|quenchedStraddle s (a + 1)]
  have hgood : ∀ᵐ z ∂Q, GoodRateTwoGaps z.1 :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le (ae_goodRateTwoGaps_quenched ω start)
  filter_upwards [hgood, ae_cond_mem (measurableSet_quenchedStraddle s (a + 1))] with z hg hz
  rw [stoppedValue_completedJumpRawProcess_straddle z hg i F ω start hz]
  simp [completedJumpRawProcess, Finset.sum_range_succ]

/-- **Stopped completed value given the real-time pre-jump past.**  The
conditioning is strictly smaller than the first-arrival past; the explicit
age--drift term is the price of removing the future residual information. -/
theorem condExp_stoppedCompletedJumpRawProcess_succ
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ} (hs : 0 < s) (a : ℕ) :
    ((independentQuenchedLaw ω start)[|quenchedStraddle s (a + 1)])[
      stoppedValue (completedJumpRawProcess i F ω start) (firstArrivalAfter s) |
        MeasurableSpace.comap (realTimePast a) inferInstance] =ᵐ[
      (independentQuenchedLaw ω start)[|quenchedStraddle s (a + 1)]]
      fun z => completedJumpRawProcess i F ω start (a + 1) z -
        (realTimeCurrentAge s (realTimePast a z).1 : ℂ) *
          continuousCorrectedDrift i F ω start (prefixChoices (frestrictLe a z.2)) (a + 1) := by
  let Q := (independentQuenchedLaw ω start)[|quenchedStraddle s (a + 1)]
  let M := completedJumpRawProcess i F ω start
  let J := fun z : RateTwoClockSpace × (ℕ → Choice) =>
    rawContinuousDynkinInnovation z.1 i F ω start z.2 (a + 1)
  have hm : MeasurableSpace.comap (realTimePast a) inferInstance ≤
      (inferInstance : MeasurableSpace (RateTwoClockSpace × (ℕ → Choice))) :=
    (measurable_realTimePast a).comap_le
  have hMint : Integrable (M (a + 1)) Q :=
    integrable_cond_of_integrable (quenchedStraddle_ne_zero ω start hs (a + 1))
      (integrable_completedJumpRawProcess i F ω start (a + 1))
  have hJint : Integrable J Q :=
    integrable_cond_of_integrable (quenchedStraddle_ne_zero ω start hs (a + 1))
      (integrable_rawContinuousDynkinInnovation i F ω start (a + 1))
  have hMself : Q[M (a + 1) | MeasurableSpace.comap (realTimePast a) inferInstance] = M (a + 1) :=
    condExp_of_stronglyMeasurable hm (stronglyMeasurable_completedJumpRawProcess_realTimePast i F ω start a) hMint
  have hsum := condExp_add hMint hJint (MeasurableSpace.comap (realTimePast a) inferInstance)
  have hJcond := condExp_realTimeRawInnovation_succ i F ω start hs a
  have hstop := stoppedValue_completedJumpRawProcess_ae_eq_past_add_increment i F ω start (s := s) a
  have hchange := condExp_congr_ae (m := MeasurableSpace.comap (realTimePast a) inferInstance) hstop
  filter_upwards [hchange, hsum, hJcond] with z hchangez hsumz hJcondz
  simp only [Pi.add_apply] at hsumz
  change Q[fun z => M (a + 1) z + J z |
    MeasurableSpace.comap (realTimePast a) inferInstance] z =
    Q[M (a + 1) | MeasurableSpace.comap (realTimePast a) inferInstance] z +
      Q[J | MeasurableSpace.comap (realTimePast a) inferInstance] z at hsumz
  rw [hchangez, hsumz, hMself]
  rw [hJcondz]
  simp only [neg_mul]
  abel

end

end SquareIce.FullPlaneWalk.RealTimeStrongMarkov
