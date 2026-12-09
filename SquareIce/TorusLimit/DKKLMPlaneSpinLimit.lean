import SquareIce.TorusLimit.DKKLME8ArrowLimitClient

set_option autoImplicit false

/-!
# The full spin limit at square ice

The original and zero-winding E8 laws at weight one both have a uniform
gauge independent of the arrows. Their plane laws converge to the same
product law. We keep the gauge in order to take limits of the events in
DKKLM Lemma 19.1 and Theorem 19.7 with their prescribed orientations.
-/

open scoped ENNReal
open Filter MeasureTheory ProbabilityTheory Set Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior.Client

open InfiniteVolume EnvironmentCompact Entropy M7 CommonLimitConstruction

noncomputable section

private instance e8Nonempty (L : ℕ) [NeZero L] [Nonempty (ZeroWindingEnvironment L)] :
    Nonempty (E8Environment L) :=
  Nonempty.map ofZeroWinding inferInstance

private def uniformGauge : ProbabilityMeasure Bool :=
  ⟨(PMF.uniformOfFintype Bool).toMeasure, inferInstance⟩

/-- The unpinned square-ice plane law associated with an arrow probability. -/
def planeSpinLaw (π : ProbabilityMeasure Environment) : ProbabilityMeasure PlaneSpinState :=
  π.prod uniformGauge

private lemma uniform_prod {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] :
    (PMF.uniformOfFintype (α × β)).toMeasure =
      (PMF.uniformOfFintype α).toMeasure.prod (PMF.uniformOfFintype β).toMeasure := by
  apply Measure.ext_of_singleton
  rintro ⟨a, b⟩
  rw [← singleton_prod_singleton, Measure.prod_prod, singleton_prod_singleton]
  simp only [PMF.toMeasure_apply_singleton, measurableSet_singleton, PMF.uniformOfFintype_apply,
    Fintype.card_prod, Nat.cast_mul]
  exact ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))

/-- The actual original E8 plane law at square ice is the product of its
arrow marginal with a uniform gauge. -/
theorem e8PlaneProbability_one_eq_planeSpinLaw (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] :
    e8PlaneProbability L 1 le_rfl = planeSpinLaw (e8ArrowProbability L) := by
  apply ProbabilityMeasure.toMeasure_injective
  let f : E8Environment L → Environment := fun ω => periodicLift ω.1
  have hf : Measurable f := (measurable_periodicLift L).comp Measurable.of_discrete
  have hproj : (planeOfState (L := L)) = Prod.map f id ∘ Prod.fst := rfl
  rw [e8PlaneProbability_toMeasure, e8PlanePMF, hproj, ← PMF.map_comp,
    e8PMF_one_map_fst, ← PMF.toMeasure_map _ _ (hf.prodMap measurable_id), uniform_prod,
    ← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id]
  rfl

/-- The plane representative of a state in the actual zero-winding ensemble. -/
def zeroWindingPlaneOfState {L : ℕ} [NeZero L] (a : ZeroWindingState L) : PlaneSpinState :=
  (periodicLift a.1.1.1, a.1.2)

/-- The actual zero-winding auxiliary law lifted to the plane. -/
def zeroWindingPlaneProbability (L : ℕ) [NeZero L] [Nonempty (ZeroWindingEnvironment L)] :
    ProbabilityMeasure PlaneSpinState :=
  ⟨((zeroWindingPMF L 1 le_rfl).map zeroWindingPlaneOfState).toMeasure, inferInstance⟩

/-- Square-ice plane laws along the positive-even zero-winding sequence. -/
def zeroWindingPlaneSequence (k : ℕ) : ProbabilityMeasure PlaneSpinState :=
  zeroWindingPlaneProbability (2 * (k + 1))

/-- The zero-winding auxiliary law gives the same independent uniform gauge
on its own arrow marginal. -/
theorem zeroWindingPlaneSequence_eq_planeSpinLaw (k : ℕ) :
    zeroWindingPlaneSequence k = planeSpinLaw (zeroWindingProbability k) := by
  apply ProbabilityMeasure.toMeasure_injective
  let L := 2 * (k + 1)
  let f : ZeroWindingEnvironment L → Environment := fun ω => periodicLift ω.1
  have hf : Measurable f := measurable_zeroWindingLift L
  change ((zeroWindingPMF L 1 le_rfl).map (Prod.map f id ∘ Prod.fst)).toMeasure = _
  rw [← PMF.map_comp, zeroWindingPMF_one_map_fst,
    ← PMF.toMeasure_map _ _ (hf.prodMap measurable_id), uniform_prod,
    ← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id]
  rfl

private lemma continuous_planeSpinLaw : Continuous planeSpinLaw :=
  ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_const)

/-- The full original E8 sequence converges weakly with its gauge retained. -/
theorem tendsto_e8Sequence_planeSpinLaw (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy) :
    Tendsto e8Sequence atTop (𝓝 (planeSpinLaw H.law)) := by
  have h := continuous_planeSpinLaw.continuousAt.tendsto.comp (tendsto_e8ArrowSequence H U)
  exact h.congr (fun k => (e8PlaneProbability_one_eq_planeSpinLaw (2 * (k + 1))).symm)

/-- The zero-winding sequence converges weakly to exactly the same spin law. -/
theorem tendsto_zeroWindingPlaneSequence (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy) :
    Tendsto zeroWindingPlaneSequence atTop (𝓝 (planeSpinLaw H.law)) := by
  have h := continuous_planeSpinLaw.continuousAt.tendsto.comp
    ((balanced_zeroWinding_tendsto_of_evenTorus H.evenTorus_tendsto U).2)
  exact h.congr (fun k => (zeroWindingPlaneSequence_eq_planeSpinLaw k).symm)

/-- Forgetting the plane gauge recovers the original arrow law. -/
theorem map_fst_planeSpinLaw (π : ProbabilityMeasure Environment) :
    Measure.map Prod.fst (planeSpinLaw π : Measure PlaneSpinState) = (π : Measure Environment) := by
  change Measure.map Prod.fst ((π : Measure Environment).prod (uniformGauge : Measure Bool)) = _
  rw [Measure.map_fst_prod, measure_univ, one_smul]

/-- The product spin law is invariant under reversal of the gauge. -/
theorem measurePreserving_planeGaugeFlip_planeSpinLaw (π : ProbabilityMeasure Environment) :
    MeasurePreserving planeGaugeFlip (planeSpinLaw π : Measure PlaneSpinState)
      (planeSpinLaw π : Measure PlaneSpinState) where
  measurable := continuous_planeGaugeFlip.measurable
  map_eq := by
    change Measure.map (Prod.map id Bool.not)
      ((π : Measure Environment).prod (uniformGauge : Measure Bool)) = _
    rw [← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id]
    exact congrArg ((π : Measure Environment).prod) (uniformPmfMeasure_map_equiv Equiv.boolNot)

end

end SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior.Client
