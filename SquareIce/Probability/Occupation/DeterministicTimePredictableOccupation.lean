import SquareIce.Probability.Occupation.DeterministicTimePhysicalOccupation

set_option maxHeartbeats 1600000

/-!
# Predictable remaining-current occupation at a deterministic time

On each good real-time stratum the remaining-current physical occupation is the
rate-two exponential overshoot times the outgoing physical jump density.  That
density is measurable for the strict pre-jump past.  The residual/choice Markov
kernel therefore gives the exact conditional mean one half times the density.
The initial stratum, the bad-clock totalization and all integrability conditions
are kept explicit.  This is a one-time stratified pre-stopping statement, not a
completed natural-path bracket or a two-time predictable-compensator theorem.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory ComplexConjugate

namespace SquareIce.FullPlaneWalk.DeterministicTimePredictableOccupation

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.RealTimeStrongMarkov
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.PoissonRestart

/-- The physical outgoing density at the totalized real-time stratum. -/
noncomputable def realizedPhysicalJumpBracketDensity
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (z : QuenchedSpace) : ℝ :=
  physicalJumpBracketDensity i F ω start (realTimeStratifiedCount s z) z

/-- The exact predictable conditional-mean candidate for the remaining-current
occupation.  The factor `1/2` is the rate-two exponential mean. -/
noncomputable def predictableCurrentJumpPhysicalBracketOccupation
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (z : QuenchedSpace) : ℝ :=
  (1 / 2 : ℝ) * realizedPhysicalJumpBracketDensity i F ω start s z

lemma realizedPhysicalJumpBracketDensity_eq_of_mem_goodStratum
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} {k : ℕ} {z : QuenchedSpace} (hz : z ∈ goodRealTimeStratum s k) :
    realizedPhysicalJumpBracketDensity i F ω start s z =
      physicalJumpBracketDensity i F ω start k z := by
  unfold realizedPhysicalJumpBracketDensity
  rw [realTimeStratifiedCount_eq_of_mem_goodStratum hz]

lemma predictableCurrentJumpPhysicalBracketOccupation_eq_of_mem_goodStratum
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} {k : ℕ} {z : QuenchedSpace} (hz : z ∈ goodRealTimeStratum s k) :
    predictableCurrentJumpPhysicalBracketOccupation i F ω start s z =
      (1 / 2 : ℝ) * physicalJumpBracketDensity i F ω start k z := by
  unfold predictableCurrentJumpPhysicalBracketOccupation
  rw [realizedPhysicalJumpBracketDensity_eq_of_mem_goodStratum i F ω start hz]

lemma currentJumpPhysicalBracketOccupation_eq_overshoot_mul_density_of_mem_goodStratum
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} {k : ℕ} {z : QuenchedSpace} (hz : z ∈ goodRealTimeStratum s k) :
    currentJumpPhysicalBracketOccupation i F ω start s z =
      quenchedOvershoot (s : ℝ) k z * physicalJumpBracketDensity i F ω start k z :=
  currentJumpPhysicalBracketOccupation_eq_overshoot_straddle z hz.2 i F ω start hz.1

/-- Physical density as a function of the strict real-time past before jump
`a+1`.  It does not use the residual overshoot or the next outgoing choice. -/
def realTimePastPhysicalDensity
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) {a : ℕ}
    (p : (↥(Finset.range (a + 1)) → ℝ) × ((j : ↥(Finset.Iic a)) → Choice)) : ℝ :=
  2 * nextPhysicalJumpSecondMoment i F ω start p.2

lemma measurable_realTimePastPhysicalDensity
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (a : ℕ) :
    Measurable (realTimePastPhysicalDensity i F ω start (a := a)) := by
  exact measurable_const.mul ((measurable_of_countable
    (fun h : (j : ↥(Finset.Iic a)) → Choice =>
      nextPhysicalJumpSecondMoment i F ω start h)).comp measurable_snd)

lemma realTimePastPhysicalDensity_realTimePast
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (a : ℕ) (z : QuenchedSpace) :
    realTimePastPhysicalDensity i F ω start (realTimePast a z) =
      physicalJumpBracketDensity i F ω start (a + 1) z := rfl

/-- The overshoot times physical density, as a function of the strict past and
the immediate residual/choice experiment. -/
def realTimeOvershootDensityProduct
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) {a : ℕ}
    (q : ((↥(Finset.range (a + 1)) → ℝ) × ((j : ↥(Finset.Iic a)) → Choice)) ×
      (ℝ × Choice)) : ℝ :=
  q.2.1 * realTimePastPhysicalDensity i F ω start q.1

lemma stronglyMeasurable_realTimeOvershootDensityProduct
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) {a : ℕ} :
    StronglyMeasurable (realTimeOvershootDensityProduct i F ω start (a := a)) := by
  exact (measurable_snd.fst.mul
    ((measurable_realTimePastPhysicalDensity i F ω start a).comp measurable_fst)).stronglyMeasurable

lemma realTimeOvershootDensityProduct_apply
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ} (a : ℕ) (z : QuenchedSpace) :
    realTimeOvershootDensityProduct i F ω start (realTimePast a z, realTimeNext s a z) =
      quenchedOvershoot s (a + 1) z * physicalJumpBracketDensity i F ω start (a + 1) z := rfl

/-- Exact residual/choice-kernel integral: outgoing choices integrate to one,
and the rate-two residual contributes its mean one half. -/
lemma integral_realTimeOvershootDensityProduct
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) {a : ℕ}
    (p : (↥(Finset.range (a + 1)) → ℝ) × ((j : ↥(Finset.Iic a)) → Choice)) :
    (∫ y, realTimeOvershootDensityProduct i F ω start (p, y)
      ∂realTimeNextKernel ω start a p) =
    (1 / 2 : ℝ) * realTimePastPhysicalDensity i F ω start p := by
  have hK : realTimeNextKernel ω start a p =
      (expMeasure (2 : ℝ)).prod (nextChoiceKernel ω start a p.2) := by
    rw [realTimeNextKernel, Kernel.prod_apply]
    rfl
  rw [hK]
  change (∫ y : ℝ × Choice, y.1 * realTimePastPhysicalDensity i F ω start p
    ∂(expMeasure (2 : ℝ)).prod (nextChoiceKernel ω start a p.2)) = _
  rw [integral_mul_const]
  have hfst : (∫ y : ℝ × Choice, y.1
      ∂(expMeasure (2 : ℝ)).prod (nextChoiceKernel ω start a p.2)) =
      ∫ r, r ∂expMeasure (2 : ℝ) := by
    simpa using (integral_fun_fst (μ := expMeasure (2 : ℝ))
      (ν := nextChoiceKernel ω start a p.2) (fun r : ℝ => r))
  rw [hfst, SquareIce.Probability.integral_id_expMeasure_two]

/-- The physical density is strictly-pre-jump measurable on every fixed stratum. -/
lemma stronglyMeasurable_physicalJumpBracketDensity_stratumPast
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (k : ℕ) :
    StronglyMeasurable[realTimeStratumPast k]
      (physicalJumpBracketDensity i F ω start k) := by
  cases k with
  | zero =>
      change StronglyMeasurable[⊥] (fun _ : QuenchedSpace =>
        2 * initialPhysicalJumpSecondMoment i F ω start)
      exact stronglyMeasurable_const
  | succ a =>
      change StronglyMeasurable[MeasurableSpace.comap (realTimePast a) inferInstance]
        (physicalJumpBracketDensity i F ω start (a + 1))
      have heq : physicalJumpBracketDensity i F ω start (a + 1) =
          realTimePastPhysicalDensity i F ω start ∘ realTimePast a := by
        funext z
        exact (realTimePastPhysicalDensity_realTimePast i F ω start a z).symm
      rw [heq]
      exact ((measurable_realTimePastPhysicalDensity i F ω start a).comp
        (Measurable.of_comap_le le_rfl)).stronglyMeasurable

/-- The totalized realized density is ambient measurable, including bad clocks. -/
lemma measurable_realizedPhysicalJumpBracketDensity
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (s : ℝ≥0) :
    Measurable (realizedPhysicalJumpBracketDensity i F ω start s) := by
  exact (measurable_physicalJumpBracketDensity_uncurried i F ω start).comp
    (measurable_id.prodMk (measurable_realTimeStratifiedCount s))

lemma measurable_predictableCurrentJumpPhysicalBracketOccupation
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (s : ℝ≥0) :
    Measurable (predictableCurrentJumpPhysicalBracketOccupation i F ω start s) :=
  measurable_const.mul (measurable_realizedPhysicalJumpBracketDensity i F ω start s)

/-- Global stratified pre-stopping measurability of the exact candidate. -/
lemma measurable_predictableCurrentJumpPhysicalBracketOccupation_preStopping
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (s : ℝ≥0) :
    Measurable[realTimePreStoppingMeasurableSpace s]
      (predictableCurrentJumpPhysicalBracketOccupation i F ω start s) := by
  intro C hC
  refine ⟨measurable_predictableCurrentJumpPhysicalBracketOccupation i F ω start s hC,
    fun k => ?_⟩
  let B : Set QuenchedSpace :=
    (fun z => (1 / 2 : ℝ) * physicalJumpBracketDensity i F ω start k z) ⁻¹' C
  refine ⟨B, (measurable_const.mul
    (stronglyMeasurable_physicalJumpBracketDensity_stratumPast
      i F ω start k).measurable) hC, ?_⟩
  ext z
  by_cases hz : z ∈ goodRealTimeStratum s k
  · have heq := predictableCurrentJumpPhysicalBracketOccupation_eq_of_mem_goodStratum
      i F ω start hz
    simp [B, hz, heq]
  · simp [B, hz]

lemma realizedPhysicalJumpBracketDensity_nonneg
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (z : QuenchedSpace) :
    0 ≤ realizedPhysicalJumpBracketDensity i F ω start s z :=
  physicalJumpBracketDensity_nonneg i F ω start _ z

lemma norm_realizedPhysicalJumpBracketDensity_le
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (z : QuenchedSpace) :
    ‖realizedPhysicalJumpBracketDensity i F ω start s z‖ ≤
      2 * completedJumpEnergyCap i F ω start := by
  rw [Real.norm_of_nonneg (realizedPhysicalJumpBracketDensity_nonneg i F ω start s z)]
  unfold realizedPhysicalJumpBracketDensity
  rw [physicalJumpBracketDensity_eq_two_completed]
  exact mul_le_mul_of_nonneg_left
    (completedJumpBracketDensity_le_energyCap i F ω start _ z) (by norm_num)

lemma integrable_predictableCurrentJumpPhysicalBracketOccupation
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (s : ℝ≥0) :
    Integrable (predictableCurrentJumpPhysicalBracketOccupation i F ω start s)
      (independentQuenchedLaw ω start) := by
  apply Integrable.of_bound
    (measurable_predictableCurrentJumpPhysicalBracketOccupation
      i F ω start s).aestronglyMeasurable (completedJumpEnergyCap i F ω start)
  filter_upwards with z
  have hD := norm_realizedPhysicalJumpBracketDensity_le i F ω start s z
  unfold predictableCurrentJumpPhysicalBracketOccupation
  have hc : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num [Real.norm_eq_abs]
  rw [norm_mul, hc]
  calc
    _ ≤ (1 / 2 : ℝ) * (2 * completedJumpEnergyCap i F ω start) :=
      mul_le_mul_of_nonneg_left hD (by norm_num)
    _ = completedJumpEnergyCap i F ω start := by ring

/-- Conditional integrability of overshoot times physical density on every
positive-time straddle, transferred from the actual occupation. -/
lemma integrable_overshoot_mul_density_cond
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (k : ℕ) :
    Integrable (fun z => quenchedOvershoot (s : ℝ) k z *
      physicalJumpBracketDensity i F ω start k z)
      ((independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k]) := by
  let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k]
  have hU : Integrable (currentJumpPhysicalBracketOccupation i F ω start s) Q :=
    integrable_cond_of_integrable (quenchedStraddle_ne_zero ω start (s.coe_pos.mpr hs) k)
      (integrable_currentJumpPhysicalBracketOccupation i F ω start s)
  apply hU.congr
  filter_upwards [ProbabilityTheory.cond_absolutelyContinuous.ae_le
    (ae_goodRateTwoGaps_quenched ω start),
    ae_cond_mem (measurableSet_quenchedStraddle (s : ℝ) k)] with z hg hz
  exact currentJumpPhysicalBracketOccupation_eq_overshoot_straddle
    z hg i F ω start hz

/-- Exact fixed-stratum conditional mean of the remaining-current occupation.
The bottom-past initial stratum and all positive-count strata are included. -/
theorem condExp_overshoot_mul_density_stratum
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (k : ℕ) :
    ((independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k])[
      fun z => quenchedOvershoot (s : ℝ) k z * physicalJumpBracketDensity i F ω start k z |
        realTimeStratumPast k] =ᵐ[
      (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k]]
      fun z => (1 / 2 : ℝ) * physicalJumpBracketDensity i F ω start k z := by
  let Q := (independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k]
  let _ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure
    (quenchedStraddle_ne_zero ω start (s.coe_pos.mpr hs) k)
  cases k with
  | zero =>
      have hR := hasLaw_quenchedOvershoot_cond_straddle
        ω start (s.coe_pos.mpr hs) 0
      have hmean : (∫ z, quenchedOvershoot (s : ℝ) 0 z ∂Q) = (1 / 2 : ℝ) := by
        have h := hR.integral_comp (f := fun r : ℝ => r) aestronglyMeasurable_id
        simpa only [Function.comp_def, id_eq,
          SquareIce.Probability.integral_id_expMeasure_two] using h
      change Q[fun z => quenchedOvershoot (s : ℝ) 0 z *
        physicalJumpBracketDensity i F ω start 0 z | ⊥] =ᵐ[Q]
        fun z => (1 / 2 : ℝ) * physicalJumpBracketDensity i F ω start 0 z
      rw [condExp_bot]
      apply ae_of_all
      intro z
      change (∫ z, quenchedOvershoot (s : ℝ) 0 z *
        physicalJumpBracketDensity i F ω start 0 z ∂Q) = _
      change (∫ z, quenchedOvershoot (s : ℝ) 0 z *
        (2 * initialPhysicalJumpSecondMoment i F ω start) ∂Q) =
        (1 / 2 : ℝ) * (2 * initialPhysicalJumpSecondMoment i F ω start)
      rw [integral_mul_const, hmean]
  | succ a =>
      let X := realTimePast a
      let Y := realTimeNext (s : ℝ) a
      let H := realTimeOvershootDensityProduct i F ω start (a := a)
      have hfun : (fun z => quenchedOvershoot (s : ℝ) (a + 1) z *
          physicalJumpBracketDensity i F ω start (a + 1) z) =
          fun z => H (X z, Y z) := by
        funext z
        exact (realTimeOvershootDensityProduct_apply i F ω start a z).symm
      have hfi : Integrable (fun z => H (X z, Y z)) Q := by
        rw [← hfun]
        exact integrable_overshoot_mul_density_cond i F ω start hs (a + 1)
      have hcond := condExp_prod_ae_eq_integral_condDistrib
        (μ := Q) (X := X) (Y := Y) (f := H)
        (measurable_realTimePast a) (measurable_realTimeNext (s : ℝ) a).aemeasurable
        (stronglyMeasurable_realTimeOvershootDensityProduct i F ω start) hfi
      have hdist : condDistrib Y X Q =ᵐ[Q.map X] realTimeNextKernel ω start a :=
        condDistrib_realTimeNext_succ ω start (s.coe_pos.mpr hs) a
      have hdist' : ∀ᵐ z ∂Q, condDistrib Y X Q (X z) =
          realTimeNextKernel ω start a (X z) :=
        ae_of_ae_map (measurable_realTimePast a).aemeasurable hdist
      change Q[fun z => quenchedOvershoot (s : ℝ) (a + 1) z *
        physicalJumpBracketDensity i F ω start (a + 1) z |
          MeasurableSpace.comap X inferInstance] =ᵐ[Q]
        fun z => (1 / 2 : ℝ) * physicalJumpBracketDensity i F ω start (a + 1) z
      rw [hfun]
      filter_upwards [hcond, hdist'] with z hz hk
      rw [hz, hk, integral_realTimeOvershootDensityProduct,
        realTimePastPhysicalDensity_realTimePast]

/-- Real-valued form of the restriction/conditional-measure integral identity. -/
lemma setIntegral_quenchedStraddle_inter_eq_measureReal_mul_cond_real
    (ω : Environment) (start : Lattice) (s : ℝ≥0) (k : ℕ)
    (B : Set QuenchedSpace) (hB : MeasurableSet B) (f : QuenchedSpace → ℝ) :
    (∫ z in quenchedStraddle (s : ℝ) k ∩ B, f z ∂independentQuenchedLaw ω start) =
      (independentQuenchedLaw ω start).real (quenchedStraddle (s : ℝ) k) •
        ∫ z in B, f z ∂((independentQuenchedLaw ω start)[|quenchedStraddle (s : ℝ) k]) := by
  have h := setIntegral_eq_measureReal_mul_cond
    (P := independentQuenchedLaw ω start) (quenchedStraddle (s : ℝ) k) (B.indicator f)
  rw [integral_indicator hB, integral_indicator hB, Measure.restrict_restrict hB] at h
  simpa only [inter_comm] using h

/-- Exact pre-stopping test-set identity on one good stratum. -/
lemma setIntegral_predictable_eq_current_on_goodStratum
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) {A : Set QuenchedSpace}
    (hA : MeasurableSet[realTimePreStoppingMeasurableSpace s] A) (k : ℕ) :
    (∫ z in A ∩ goodRealTimeStratum s k,
      predictableCurrentJumpPhysicalBracketOccupation i F ω start s z
        ∂independentQuenchedLaw ω start) =
    ∫ z in A ∩ goodRealTimeStratum s k,
      currentJumpPhysicalBracketOccupation i F ω start s z
        ∂independentQuenchedLaw ω start := by
  let P := independentQuenchedLaw ω start
  let E := quenchedStraddle (s : ℝ) k
  let G := goodRealTimeStratum s k
  let Q := P[|E]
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
  have hV : (fun z => predictableCurrentJumpPhysicalBracketOccupation i F ω start s z) =ᵐ[
      P.restrict (A ∩ G)] fun z => (1 / 2 : ℝ) * physicalJumpBracketDensity i F ω start k z := by
    filter_upwards [ae_restrict_mem hH] with z hz
    exact predictableCurrentJumpPhysicalBracketOccupation_eq_of_mem_goodStratum
      i F ω start hz.2
  have hU : (fun z => currentJumpPhysicalBracketOccupation i F ω start s z) =ᵐ[
      P.restrict (A ∩ G)] fun z => quenchedOvershoot (s : ℝ) k z *
        physicalJumpBracketDensity i F ω start k z := by
    filter_upwards [ae_restrict_mem hH] with z hz
    exact currentJumpPhysicalBracketOccupation_eq_overshoot_mul_density_of_mem_goodStratum
      i F ω start hz.2
  let _ : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure
    (quenchedStraddle_ne_zero ω start (s.coe_pos.mpr hs) k)
  let _ : IsFiniteMeasure (Q.trim (realTimeStratumPast_le k)) :=
    isFiniteMeasure_trim (realTimeStratumPast_le k)
  let _ : SigmaFinite (Q.trim (realTimeStratumPast_le k)) := inferInstance
  have hprodInt := integrable_overshoot_mul_density_cond i F ω start hs k
  have hcond := condExp_overshoot_mul_density_stratum i F ω start hs k
  have hcondB : (∫ z in B, quenchedOvershoot (s : ℝ) k z *
      physicalJumpBracketDensity i F ω start k z ∂Q) =
      ∫ z in B, (1 / 2 : ℝ) * physicalJumpBracketDensity i F ω start k z ∂Q := by
    calc
      _ = ∫ z in B, Q[fun z => quenchedOvershoot (s : ℝ) k z *
          physicalJumpBracketDensity i F ω start k z | realTimeStratumPast k] z ∂Q := by
        symm
        exact setIntegral_condExp (realTimeStratumPast_le k) hprodInt hBpast
      _ = _ := integral_congr_ae (ae_restrict_of_ae hcond)
  calc
    _ = ∫ z in A ∩ G, (1 / 2 : ℝ) * physicalJumpBracketDensity i F ω start k z ∂P :=
      integral_congr_ae hV
    _ = ∫ z in E ∩ B, (1 / 2 : ℝ) * physicalJumpBracketDensity i F ω start k z ∂P := by
      rw [Measure.restrict_congr_set hsets]
    _ = P.real E • ∫ z in B, (1 / 2 : ℝ) * physicalJumpBracketDensity i F ω start k z ∂Q := by
      exact setIntegral_quenchedStraddle_inter_eq_measureReal_mul_cond_real
        ω start s k B hB (fun z => (1 / 2 : ℝ) * physicalJumpBracketDensity i F ω start k z)
    _ = P.real E • ∫ z in B, quenchedOvershoot (s : ℝ) k z *
        physicalJumpBracketDensity i F ω start k z ∂Q := by
      exact congrArg (P.real E • ·) hcondB.symm
    _ = ∫ z in E ∩ B, quenchedOvershoot (s : ℝ) k z *
        physicalJumpBracketDensity i F ω start k z ∂P := by
      symm
      exact setIntegral_quenchedStraddle_inter_eq_measureReal_mul_cond_real
        ω start s k B hB (fun z => quenchedOvershoot (s : ℝ) k z *
          physicalJumpBracketDensity i F ω start k z)
    _ = ∫ z in A ∩ G, quenchedOvershoot (s : ℝ) k z *
        physicalJumpBracketDensity i F ω start k z ∂P := by
      rw [Measure.restrict_congr_set hsets]
    _ = _ := integral_congr_ae hU.symm

/-- Deconditioning over all good strata gives every global pre-stopping test
set, while the bad-clock totalization contributes only to a null complement. -/
lemma setIntegral_predictable_eq_current_of_preStopping
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) {A : Set QuenchedSpace}
    (hA : MeasurableSet[realTimePreStoppingMeasurableSpace s] A) :
    (∫ z in A, predictableCurrentJumpPhysicalBracketOccupation i F ω start s z
      ∂independentQuenchedLaw ω start) =
    ∫ z in A, currentJumpPhysicalBracketOccupation i F ω start s z
      ∂independentQuenchedLaw ω start := by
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
  have hVint := integrable_predictableCurrentJumpPhysicalBracketOccupation i F ω start s
  have hUint := integrable_currentJumpPhysicalBracketOccupation i F ω start s
  have hVunion : (∫ z in A, predictableCurrentJumpPhysicalBracketOccupation i F ω start s z ∂P) =
      ∑' k, ∫ z in H k, predictableCurrentJumpPhysicalBracketOccupation i F ω start s z ∂P := by
    calc
      _ = ∫ z in ⋃ k, H k, predictableCurrentJumpPhysicalBracketOccupation i F ω start s z ∂P := by
        rw [Measure.restrict_congr_set hcover]
      _ = _ := integral_iUnion_ae hHm hdisj hVint.integrableOn
  have hUunion : (∫ z in A, currentJumpPhysicalBracketOccupation i F ω start s z ∂P) =
      ∑' k, ∫ z in H k, currentJumpPhysicalBracketOccupation i F ω start s z ∂P := by
    calc
      _ = ∫ z in ⋃ k, H k, currentJumpPhysicalBracketOccupation i F ω start s z ∂P := by
        rw [Measure.restrict_congr_set hcover]
      _ = _ := integral_iUnion_ae hHm hdisj hUint.integrableOn
  calc
    _ = ∑' k, ∫ z in H k, predictableCurrentJumpPhysicalBracketOccupation i F ω start s z ∂P :=
      hVunion
    _ = ∑' k, ∫ z in H k, currentJumpPhysicalBracketOccupation i F ω start s z ∂P := by
      apply tsum_congr
      intro k
      exact setIntegral_predictable_eq_current_on_goodStratum i F ω start hs hA k
    _ = _ := hUunion.symm

/-- **One-time predictable remaining-current occupation.**  Given the actual
stratified pre-stopping past, the remaining-current physical occupation has
conditional mean one half times the current outgoing physical density. -/
theorem condExp_currentJumpPhysicalBracketOccupation_preStopping
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    (independentQuenchedLaw ω start)[currentJumpPhysicalBracketOccupation i F ω start s |
      realTimePreStoppingMeasurableSpace s] =ᵐ[independentQuenchedLaw ω start]
      predictableCurrentJumpPhysicalBracketOccupation i F ω start s := by
  let P := independentQuenchedLaw ω start
  have hm : realTimePreStoppingMeasurableSpace s ≤
      (inferInstance : MeasurableSpace QuenchedSpace) :=
    realTimePreStoppingMeasurableSpace_le s
  let _ : IsProbabilityMeasure P := inferInstance
  let _ : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  let _ : SigmaFinite (P.trim hm) := inferInstance
  have hUint := integrable_currentJumpPhysicalBracketOccupation i F ω start s
  have hVint := integrable_predictableCurrentJumpPhysicalBracketOccupation i F ω start s
  have hmain : predictableCurrentJumpPhysicalBracketOccupation i F ω start s =ᵐ[P]
      P[currentJumpPhysicalBracketOccupation i F ω start s |
        realTimePreStoppingMeasurableSpace s] := by
    apply ae_eq_condExp_of_forall_setIntegral_eq hm hUint
    · intro A hA hμ
      exact hVint.integrableOn
    · intro A hA hμ
      exact setIntegral_predictable_eq_current_of_preStopping i F ω start hs hA
    · exact (measurable_predictableCurrentJumpPhysicalBracketOccupation_preStopping
        i F ω start s).aestronglyMeasurable
  exact hmain.symm

/-- Arbitrary deterministic time/space normalization preserves the conditional
one-time bridge.  No choice of normalization is used to hide the defect. -/
theorem condExp_const_mul_currentJumpPhysicalBracketOccupation_preStopping
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) (c : ℝ) :
    (independentQuenchedLaw ω start)[
      fun z => c * currentJumpPhysicalBracketOccupation i F ω start s z |
        realTimePreStoppingMeasurableSpace s] =ᵐ[independentQuenchedLaw ω start]
      fun z => c * predictableCurrentJumpPhysicalBracketOccupation i F ω start s z := by
  let P := independentQuenchedLaw ω start
  have h := condExp_currentJumpPhysicalBracketOccupation_preStopping i F ω start hs
  have hc := condExp_smul c (currentJumpPhysicalBracketOccupation i F ω start s)
    (realTimePreStoppingMeasurableSpace s) (μ := P)
  change P[c • currentJumpPhysicalBracketOccupation i F ω start s |
    realTimePreStoppingMeasurableSpace s] =ᵐ[P]
    c • predictableCurrentJumpPhysicalBracketOccupation i F ω start s
  filter_upwards [hc, h] with z hcz hz
  simp only [Pi.smul_apply, smul_eq_mul] at hcz ⊢
  rw [hcz, hz]

/-- The pathwise overshoot fluctuation left after subtracting its predictable
conditional mean.  It is retained explicitly rather than set to zero. -/
noncomputable def currentJumpPhysicalBracketOccupationConditionalDefect
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (z : QuenchedSpace) : ℝ :=
  currentJumpPhysicalBracketOccupation i F ω start s z -
    predictableCurrentJumpPhysicalBracketOccupation i F ω start s z

/-- The retained overshoot defect has exactly zero conditional mean for the
same stratified pre-stopping past. -/
theorem condExp_currentJumpPhysicalBracketOccupationConditionalDefect
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    (independentQuenchedLaw ω start)[
      currentJumpPhysicalBracketOccupationConditionalDefect i F ω start s |
        realTimePreStoppingMeasurableSpace s] =ᵐ[independentQuenchedLaw ω start] 0 := by
  let P := independentQuenchedLaw ω start
  have hm : realTimePreStoppingMeasurableSpace s ≤
      (inferInstance : MeasurableSpace QuenchedSpace) :=
    realTimePreStoppingMeasurableSpace_le s
  let _ : IsProbabilityMeasure P := inferInstance
  let _ : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  let _ : SigmaFinite (P.trim hm) := inferInstance
  have hUint := integrable_currentJumpPhysicalBracketOccupation i F ω start s
  have hVint := integrable_predictableCurrentJumpPhysicalBracketOccupation i F ω start s
  have hsub := condExp_sub hUint hVint (realTimePreStoppingMeasurableSpace s) (μ := P)
  have hU := condExp_currentJumpPhysicalBracketOccupation_preStopping i F ω start hs
  have hVself : P[predictableCurrentJumpPhysicalBracketOccupation i F ω start s |
      realTimePreStoppingMeasurableSpace s] =
      predictableCurrentJumpPhysicalBracketOccupation i F ω start s :=
    condExp_of_stronglyMeasurable hm
      (measurable_predictableCurrentJumpPhysicalBracketOccupation_preStopping
        i F ω start s).stronglyMeasurable hVint
  change P[currentJumpPhysicalBracketOccupation i F ω start s -
    predictableCurrentJumpPhysicalBracketOccupation i F ω start s |
      realTimePreStoppingMeasurableSpace s] =ᵐ[P] 0
  filter_upwards [hsub, hU] with z hsubz hUz
  have hVz := congrFun hVself z
  simp only [Pi.sub_apply, Pi.zero_apply] at hsubz ⊢
  rw [hsubz, hUz, hVz]
  exact sub_self _

/-- Integrated one-time identity; this is also the direct `Set.univ` case of
the test-set theorem and does not discard any pathwise overshoot term. -/
theorem integral_currentJumpPhysicalBracketOccupation_eq_predictable
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    (∫ z, currentJumpPhysicalBracketOccupation i F ω start s z
      ∂independentQuenchedLaw ω start) =
    ∫ z, predictableCurrentJumpPhysicalBracketOccupation i F ω start s z
      ∂independentQuenchedLaw ω start := by
  have h := setIntegral_predictable_eq_current_of_preStopping (A := Set.univ)
    i F ω start hs (@MeasurableSet.univ QuenchedSpace (realTimePreStoppingMeasurableSpace s))
  simpa only [Measure.restrict_univ] using h.symm

lemma integral_predictableCurrentJumpPhysicalBracketOccupation_eq_half_density
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (s : ℝ≥0) :
    (∫ z, predictableCurrentJumpPhysicalBracketOccupation i F ω start s z
      ∂independentQuenchedLaw ω start) =
    (1 / 2 : ℝ) * ∫ z, realizedPhysicalJumpBracketDensity i F ω start s z
      ∂independentQuenchedLaw ω start := by
  unfold predictableCurrentJumpPhysicalBracketOccupation
  exact integral_const_mul _ _

/-- Exact fixed-time second-moment bridge after conditional overshoot
integration.  The original unfinished self/cross residue remains unchanged. -/
theorem integral_normSq_realizedContinuousCorrectedProcess_eq_fixedTime_occupation_add_predictable_add_residue
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    (∫ z, Complex.normSq (continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (s : ℝ)) ∂independentQuenchedLaw ω start) =
    (∫ z, fixedTimePhysicalBracketOccupation i F ω start s z
      ∂independentQuenchedLaw ω start) +
    (∫ z, predictableCurrentJumpPhysicalBracketOccupation i F ω start s z
      ∂independentQuenchedLaw ω start) +
    ∫ z, unfinishedSecondMomentResidue
      (stoppedValue (completedJumpRawProcess i F ω start)
        (firstArrivalAfter (s : ℝ)) z)
      (realizedUnfinishedCorrection i F ω start s z)
      ∂independentQuenchedLaw ω start := by
  rw [integral_normSq_realizedContinuousCorrectedProcess_eq_fixedTime_occupation_add_current_add_residue,
    integral_currentJumpPhysicalBracketOccupation_eq_predictable i F ω start hs]

/-- The same moment identity with the rate-two exponential normalization
written explicitly as one half of the realized outgoing physical density. -/
theorem integral_normSq_realizedContinuousCorrectedProcess_eq_fixedTime_occupation_add_half_density_add_residue
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {s : ℝ≥0} (hs : 0 < s) :
    (∫ z, Complex.normSq (continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (s : ℝ)) ∂independentQuenchedLaw ω start) =
    (∫ z, fixedTimePhysicalBracketOccupation i F ω start s z
      ∂independentQuenchedLaw ω start) +
    (1 / 2 : ℝ) * (∫ z, realizedPhysicalJumpBracketDensity i F ω start s z
      ∂independentQuenchedLaw ω start) +
    ∫ z, unfinishedSecondMomentResidue
      (stoppedValue (completedJumpRawProcess i F ω start)
        (firstArrivalAfter (s : ℝ)) z)
      (realizedUnfinishedCorrection i F ω start s z)
      ∂independentQuenchedLaw ω start := by
  rw [integral_normSq_realizedContinuousCorrectedProcess_eq_fixedTime_occupation_add_predictable_add_residue
    i F ω start hs, integral_predictableCurrentJumpPhysicalBracketOccupation_eq_half_density]

end

end SquareIce.FullPlaneWalk.DeterministicTimePredictableOccupation
