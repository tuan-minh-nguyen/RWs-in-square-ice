/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Native proof development; no external proof artifacts.
-/
import SquareIce.Probability.CorrectedNaturalInitialNullObstruction

/-!
# Null-completed natural filtrations and projected real covariation

The null-completed measurable space is the eventually-measurable space for the
almost-everywhere filter, with the completed measure on that space. Completing
only a past sigma-algebra inside the old ambient space would not be a
filtration; the ambient space and law are completed together here. An
eventually-measurable past event has an actual representative from the old
past, so conditional expectations and martingales transfer by their set
integral characterizations.

On the completed joint corrected-natural filtration we retain the existing
fixed-time projected physical occupation. Its symmetrized inverse-square real
part compensates the actual real product, with no prefix-reconstruction or
null-visibility premise. The covariation remains a fixed-time projected
version: no common continuous or predictable path, local bounded variation,
literal-occupation adaptedness, bracket limit, or QIP conclusion is claimed.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalNullCompletedCovariation

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel InfiniteVolume.StationaryCellTrial
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.CorrectedNaturalPhysicalHermitianBridge
open SquareIce.FullPlaneWalk.CorrectedNaturalInitialNullObstruction
open SquareIce.FullPlaneWalk.CorrectedNaturalProjectedHermitianCompensator
open SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridHermitian
open SquareIce.FullPlaneWalk.CorrectedNaturalHermitianCompensator
open SquareIce.FullPlaneWalk.CorrectedNaturalRealCovariation
open SquareIce.FullPlaneWalk.CorrectedNaturalTiledRealCovariation
open SquareIce.FullPlaneWalk.CorrectedNaturalCommonOptionalRepresentative

set_option autoImplicit false

variable {Ω ι E : Type*} [Preorder ι]
variable {m0 : MeasurableSpace Ω}

set_option warn.classDefReducibility false in
/-- The ambient measurable space in which every ambient null-measurable set is
visible. It is not asserted to be below the original ambient space. -/
noncomputable def completedSpace (μ : Measure Ω) : MeasurableSpace Ω :=
  eventuallyMeasurableSpace m0 (ae μ)

noncomputable def completedMeasure (μ : Measure Ω) : @Measure Ω (completedSpace μ) :=
  μ.completion

lemma completed_id_measurable (μ : Measure Ω) :
    @Measurable Ω Ω (completedSpace μ) m0 id := by
  intro s hs
  exact ⟨s, hs, EventuallyEq.refl _ _⟩

lemma completed_map_id (μ : Measure Ω) :
    @Measure.map Ω Ω (completedSpace μ) m0 id (completedMeasure μ) = μ := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (completed_id_measurable μ) hs]
  rfl

lemma completed_measurePreserving (μ : Measure Ω) :
    @MeasurePreserving Ω Ω (completedSpace μ) m0 id (completedMeasure μ) μ :=
  @MeasurePreserving.mk Ω Ω (completedSpace μ) m0 id (completedMeasure μ) μ
    (completed_id_measurable μ) (completed_map_id μ)

theorem integrable_completedMeasure [NormedAddCommGroup E] [TopologicalSpace E]
    [ContinuousENorm E] (μ : Measure Ω) (f : Ω → E) (hf : Integrable f μ) :
    Integrable f (completedMeasure μ) := by
  exact (completed_measurePreserving μ).integrable_comp hf.1 |>.2 hf

theorem integral_completedMeasure [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (f : Ω → E) (hf : Integrable f μ) :
    (∫ x, f x ∂completedMeasure μ) = ∫ x, f x ∂μ := by
  have hfm : AEStronglyMeasurable f
      (@Measure.map Ω Ω (completedSpace μ) m0 id (completedMeasure μ)) := by
    rw [completed_map_id μ]
    exact hf.1
  calc
    (∫ x, f x ∂completedMeasure μ) =
        ∫ x, f x ∂(@Measure.map Ω Ω (completedSpace μ) m0 id
          (completedMeasure μ)) := by
      symm
      exact integral_map (completed_id_measurable μ).aemeasurable hfm
    _ = ∫ x, f x ∂μ := by rw [completed_map_id μ]

theorem setIntegral_completedMeasure [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (t : Set Ω) (ht : MeasurableSet t)
    (f : Ω → E) (hf : Integrable f μ) :
    (∫ x in t, f x ∂completedMeasure μ) = ∫ x in t, f x ∂μ := by
  have ht' : MeasurableSet[completedSpace μ] t := ht.eventuallyMeasurableSet
  rw [← integral_indicator ht', ← integral_indicator ht]
  exact integral_completedMeasure μ (t.indicator f) (hf.indicator ht)

noncomputable def completedFiltration (ℱ : Filtration ι m0) (μ : Measure Ω) :
    @Filtration Ω ι _ (completedSpace μ) where
  seq i := eventuallyMeasurableSpace (ℱ i) (ae μ)
  mono' := by
    intro i j hij s hs
    rcases hs with ⟨t, ht, hst⟩
    exact ⟨t, ℱ.mono hij t ht, hst⟩
  le' i := by
    intro s hs
    rcases hs with ⟨t, ht, hst⟩
    exact ⟨t, ℱ.le i t ht, hst⟩

lemma completedFiltration_le (ℱ : Filtration ι m0) (μ : Measure Ω) (i : ι) :
    completedFiltration ℱ μ i ≤ completedSpace μ := (completedFiltration ℱ μ).le i

lemma le_completedFiltration (ℱ : Filtration ι m0) (μ : Measure Ω) (i : ι) :
    ℱ i ≤ completedFiltration ℱ μ i := le_eventuallyMeasurableSpace

instance completedMeasure_isProbability (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (completedMeasure μ) where
  measure_univ := by
    change μ Set.univ = 1
    exact measure_univ

theorem condExp_completedFiltration [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (ℱ : Filtration ι m0) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (i : ι) (f : Ω → E) (hf : Integrable f μ) :
    (completedMeasure μ)[f | completedFiltration ℱ μ i] =ᵐ[completedMeasure μ] μ[f | ℱ i] := by
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (completedFiltration_le ℱ μ i)
    (integrable_completedMeasure μ f hf)
  · intro s _hs _hfin
    exact (integrable_completedMeasure μ (μ[f | ℱ i]) integrable_condExp).integrableOn
  · intro s hs _hfin
    rcases hs with ⟨t, ht, hst⟩
    have hstc : s =ᵐ[completedMeasure μ] t := hst
    rw [Measure.restrict_congr_set hstc]
    rw [setIntegral_completedMeasure μ t (ℱ.le i t ht) _ integrable_condExp,
      setIntegral_completedMeasure μ t (ℱ.le i t ht) _ hf]
    exact setIntegral_condExp (ℱ.le i) hf ht
  · exact (stronglyMeasurable_condExp.mono
      (le_completedFiltration ℱ μ i)).aestronglyMeasurable

theorem martingale_completedFiltration [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (ℱ : Filtration ι m0) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : ι → Ω → E) (hf : Martingale f ℱ μ) :
    Martingale f (completedFiltration ℱ μ) (completedMeasure μ) := by
  refine ⟨fun i => (hf.stronglyAdapted i).mono (le_completedFiltration ℱ μ i), ?_⟩
  intro i j hij
  have h := hf.condExp_ae_eq hij
  have hc := condExp_completedFiltration ℱ μ i (f j) (hf.integrable j)
  exact hc.trans h

/-- Strong adaptedness is preserved by null completion. -/
theorem stronglyAdapted_completedFiltration {β : ι → Type*}
    [∀ i, TopologicalSpace (β i)] (ℱ : Filtration ι m0) (μ : Measure Ω)
    (f : ∀ i, Ω → β i) (hf : StronglyAdapted ℱ f) :
    StronglyAdapted (completedFiltration ℱ μ) f := by
  intro i
  exact (hf i).mono (le_completedFiltration ℱ μ i)

/-- Old stopping times remain stopping times after null completion. -/
theorem isStoppingTime_completedFiltration (ℱ : Filtration ι m0) (μ : Measure Ω)
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime ℱ τ) :
    IsStoppingTime (completedFiltration ℱ μ) τ := by
  intro i
  exact (hτ i).eventuallyMeasurableSet

/-- The completed native independent quenched law. -/
noncomputable def completedIndependentQuenchedLaw (ω : Environment) (start : Lattice) :
    @Measure QuenchedSpace (completedSpace (independentQuenchedLaw ω start)) :=
  completedMeasure (independentQuenchedLaw ω start)

/-- The completed coordinate corrected-natural filtration. -/
noncomputable def completedCorrectedNaturalFiltration
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    @Filtration QuenchedSpace ℝ≥0 _
      (completedSpace (independentQuenchedLaw ω start)) :=
  completedFiltration (correctedNaturalFiltration i F ω start)
    (independentQuenchedLaw ω start)

/-- The completed joint corrected-natural filtration. -/
noncomputable def completedJointCorrectedNaturalFiltration
    (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    @Filtration QuenchedSpace ℝ≥0 _
      (completedSpace (independentQuenchedLaw ω start)) :=
  completedFiltration (jointCorrectedNaturalFiltration F ω start)
    (independentQuenchedLaw ω start)

/-- Every native quenched null set is visible at every completed coordinate
past, including the bottom time. -/
theorem measurableSet_null_completedCorrectedNatural
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (A : Set QuenchedSpace) (hA : independentQuenchedLaw ω start A = 0) :
    MeasurableSet[completedCorrectedNaturalFiltration i F ω start s] A := by
  change @MeasurableSet QuenchedSpace
    (eventuallyMeasurableSpace (correctedNaturalFiltration i F ω start s)
      (ae (independentQuenchedLaw ω start))) A
  exact ⟨∅, @MeasurableSet.empty QuenchedSpace
    (correctedNaturalFiltration i F ω start s), ae_eq_empty.2 hA⟩

/-- Every native quenched null set is visible at every completed joint past. -/
theorem measurableSet_null_completedJointCorrectedNatural
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (A : Set QuenchedSpace) (hA : independentQuenchedLaw ω start A = 0) :
    MeasurableSet[completedJointCorrectedNaturalFiltration F ω start s] A := by
  change @MeasurableSet QuenchedSpace
    (eventuallyMeasurableSpace (jointCorrectedNaturalFiltration F ω start s)
      (ae (independentQuenchedLaw ω start))) A
  exact ⟨∅, @MeasurableSet.empty QuenchedSpace
    (jointCorrectedNaturalFiltration F ω start s), ae_eq_empty.2 hA⟩

/-- The published null bad-clock fibre is visible at completed coordinate
time zero. -/
theorem badClockFibre_measurable_completedCorrectedNatural_zero
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    MeasurableSet[completedCorrectedNaturalFiltration i F ω start 0]
      {z : QuenchedSpace | ¬ GoodRateTwoGaps z.1} := by
  exact measurableSet_null_completedCorrectedNatural i F ω start 0 _
    (badClockFibre_null ω start)

/-- The same fibre is visible at completed joint time zero. -/
theorem badClockFibre_measurable_completedJointCorrectedNatural_zero
    (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    MeasurableSet[completedJointCorrectedNaturalFiltration F ω start 0]
      {z : QuenchedSpace | ¬ GoodRateTwoGaps z.1} := by
  exact measurableSet_null_completedJointCorrectedNatural F ω start 0 _
    (badClockFibre_null ω start)

/-- The good-clock event has full measure under the completed law. -/
theorem ae_goodRateTwoGaps_completed (ω : Environment) (start : Lattice) :
    ∀ᵐ z ∂completedIndependentQuenchedLaw ω start, GoodRateTwoGaps z.1 := by
  change ∀ᵐ z ∂independentQuenchedLaw ω start, GoodRateTwoGaps z.1
  exact Measure.quasiMeasurePreserving_fst.ae ClockBridge.ae_goodRateTwoGaps

/-- The old projected occupation is a version of conditional expectation on
the completed joint past. -/
theorem condExp_occupation_completedJoint_eq_original
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (t : ℝ≥0) :
    (completedIndependentQuenchedLaw ω start)[
      fixedTimeHermitianOccupation i j F ω start t |
        completedJointCorrectedNaturalFiltration F ω start t] =ᵐ[
      completedIndependentQuenchedLaw ω start]
    jointNaturalHermitianOccupationProjection i j F ω start t := by
  exact condExp_completedFiltration (jointCorrectedNaturalFiltration F ω start)
    (independentQuenchedLaw ω start) t (fixedTimeHermitianOccupation i j F ω start t)
    (integrable_fixedTimeHermitianOccupation i j F ω start t)

/-- The actual mixed product compensated by its projected occupation is a
martingale on the completed joint natural filtration. -/
theorem martingale_hermitianProduct_sub_projectedOccupation_completed
    (i j : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    Martingale (fun (t : ℝ≥0) z => realizedCorrectedVectorProcess F ω start t z i *
      conj (realizedCorrectedVectorProcess F ω start t z j) -
      jointNaturalHermitianOccupationProjection i j F ω start t z)
      (completedJointCorrectedNaturalFiltration F ω start)
      (completedIndependentQuenchedLaw ω start) := by
  exact martingale_completedFiltration (jointCorrectedNaturalFiltration F ω start)
    (independentQuenchedLaw ω start) _
    (martingale_hermitianProduct_sub_occupationProjection i j F ω start)

/-- One common full-measure event carries the good-clock all-time cadlag
representative and exact decomposition for every ordered pair of axes. -/
theorem ae_completed_cadlag_and_realizedHermitianProduct_decomposition
    (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    ∀ᵐ z ∂completedIndependentQuenchedLaw ω start, ∀ i j : Axis,
      JumpClock.IsCadlagPath
        (fun s => hermitianCompletedHoldingResidualReal i j F ω start s z) ∧
      ∀ s : ℝ≥0,
        realizedCorrectedVectorProcess F ω start s z i *
            conj (realizedCorrectedVectorProcess F ω start s z j) =
          fixedTimeHermitianOccupation i j F ω start s z +
            hermitianCurrentResidueCorrection i j F ω start s z +
            hermitianCompletedHoldingResidual i j F ω start s z := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  change ∀ᵐ z ∂independentQuenchedLaw ω start, _
  exact ae_cadlag_and_realizedHermitianProduct_decomposition i j F ω start

/-- The symmetric inverse-square normalized real covariation obtained from
projected, rather than literal, Hermitian occupation. -/
noncomputable def normalizedProjectedRealCovariation
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) : ℝ≥0 → QuenchedSpace → ℝ :=
  fun t z => (1 / 2 : ℝ) •
    (normalizedRealPartMap a (jointNaturalHermitianOccupationProjection
        i j F ω start t z) +
      normalizedRealPartMap a (jointNaturalHermitianOccupationProjection
        j i F ω start t z))

/-- Projected real covariation is symmetric on every fibre and at every time. -/
theorem normalizedProjectedRealCovariation_swap
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (t : ℝ≥0) (z : QuenchedSpace) :
    normalizedProjectedRealCovariation a i j F ω start t z =
      normalizedProjectedRealCovariation a j i F ω start t z := by
  unfold normalizedProjectedRealCovariation
  rw [add_comm]

/-- Projected real covariation starts at zero pointwise. -/
@[simp] theorem normalizedProjectedRealCovariation_zero
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (z : QuenchedSpace) :
    normalizedProjectedRealCovariation a i j F ω start 0 z = 0 := by
  simp [normalizedProjectedRealCovariation]

/-- The projected real covariation is integrable at each deterministic time
under the completed law. -/
theorem integrable_normalizedProjectedRealCovariation_completed
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) (t : ℝ≥0) :
    Integrable (normalizedProjectedRealCovariation a i j F ω start t)
      (completedIndependentQuenchedLaw ω start) := by
  have hij := (normalizedRealPartMap a).integrable_comp
    (integrable_completedMeasure (independentQuenchedLaw ω start) _
      (integrable_jointNaturalHermitianOccupationProjection i j F ω start t))
  have hji := (normalizedRealPartMap a).integrable_comp
    (integrable_completedMeasure (independentQuenchedLaw ω start) _
      (integrable_jointNaturalHermitianOccupationProjection j i F ω start t))
  exact (hij.add hji).smul (1 / 2 : ℝ)

/-- The projected real covariation is strongly adapted to the completed joint
natural filtration at every deterministic time. -/
theorem stronglyAdapted_normalizedProjectedRealCovariation_completed
    (a : ℝ) (i j : Axis) (F : BoundedObservable) (ω : Environment)
    (start : Lattice) :
    StronglyAdapted (completedJointCorrectedNaturalFiltration F ω start)
      (normalizedProjectedRealCovariation a i j F ω start) := by
  have hproj (k l : Axis) :
      StronglyAdapted (completedJointCorrectedNaturalFiltration F ω start)
        (jointNaturalHermitianOccupationProjection k l F ω start) := by
    exact stronglyAdapted_completedFiltration
      (jointCorrectedNaturalFiltration F ω start) (independentQuenchedLaw ω start) _
      (stronglyAdapted_jointNaturalHermitianOccupationProjection k l F ω start)
  intro t
  exact (((normalizedRealPartMap a).continuous.comp_stronglyMeasurable
      (hproj i j t)).add ((normalizedRealPartMap a).continuous.comp_stronglyMeasurable
      (hproj j i t))).const_smul (1 / 2 : ℝ)

/-- For pointwise-real corrected coordinates, projected real covariation
compensates their normalized real product on the completed joint natural
filtration. This theorem has neither prefix-reconstruction nor null-visibility
premises. -/
theorem martingale_normalizedProjectedRealCovariation_completed
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (a : ℝ) (i j : Axis)
    (hreal : ∀ (t : ℝ≥0) (z : QuenchedSpace) (k : Axis),
      (realizedCorrectedVectorProcess F ω start t z k).im = 0) :
    Martingale (fun (t : ℝ≥0) z =>
      (a⁻¹ * (realizedCorrectedVectorProcess F ω start t z i).re) *
        (a⁻¹ * (realizedCorrectedVectorProcess F ω start t z j).re) -
      normalizedProjectedRealCovariation a i j F ω start t z)
      (completedJointCorrectedNaturalFiltration F ω start)
      (completedIndependentQuenchedLaw ω start) := by
  have hY (k : Axis) (t : ℝ≥0) :
      StronglyMeasurable[completedFiltration (jointCorrectedNaturalFiltration F ω start)
        (independentQuenchedLaw ω start) t]
        (fun z => a⁻¹ * (realizedCorrectedVectorProcess F ω start t z k).re) := by
    have hm := (stronglyAdapted_realizedContinuousCorrectedProcess_joint
      k F ω start t).mono (le_completedFiltration
        (jointCorrectedNaturalFiltration F ω start)
        (independentQuenchedLaw ω start) t)
    simpa only [realizedCorrectedVectorProcess,
      completedJointCorrectedNaturalFiltration] using
      (Complex.continuous_re.comp_stronglyMeasurable hm).const_mul a⁻¹
  have hmap {X : ℝ≥0 → QuenchedSpace → ℂ}
      (hX : Martingale X (completedJointCorrectedNaturalFiltration F ω start)
        (completedIndependentQuenchedLaw ω start)) :
      Martingale (fun t z => normalizedRealPartMap a (X t z))
        (completedJointCorrectedNaturalFiltration F ω start)
        (completedIndependentQuenchedLaw ω start) := by
    refine ⟨fun t => (normalizedRealPartMap a).continuous.comp_stronglyMeasurable
      (hX.stronglyAdapted t), ?_⟩
    intro s t hst
    have hcomm := (normalizedRealPartMap a).comp_condExp_comm
      (μ := completedIndependentQuenchedLaw ω start)
      (m := completedJointCorrectedNaturalFiltration F ω start s) (hX.integrable t)
    have hm := hX.condExp_ae_eq hst
    change (completedIndependentQuenchedLaw ω start)[(normalizedRealPartMap a) ∘ X t |
      completedJointCorrectedNaturalFiltration F ω start s] =ᵐ[
        completedIndependentQuenchedLaw ω start]
      (normalizedRealPartMap a) ∘ X s
    filter_upwards [hcomm, hm] with z hz hzm
    simp only [Function.comp_apply] at hz ⊢
    rw [← hz, hzm]
  have hproj (k l : Axis) :
      StronglyAdapted (completedJointCorrectedNaturalFiltration F ω start)
        (jointNaturalHermitianOccupationProjection k l F ω start) :=
    stronglyAdapted_completedFiltration
      (jointCorrectedNaturalFiltration F ω start) (independentQuenchedLaw ω start) _
      (stronglyAdapted_jointNaturalHermitianOccupationProjection k l F ω start)
  have hrawReal (k l : Axis) :
      Martingale (fun (t : ℝ≥0) z =>
        (a⁻¹ * (realizedCorrectedVectorProcess F ω start t z k).re) *
          (a⁻¹ * (realizedCorrectedVectorProcess F ω start t z l).re) -
        normalizedRealPartMap a (jointNaturalHermitianOccupationProjection
          k l F ω start t z))
        (completedJointCorrectedNaturalFiltration F ω start)
        (completedIndependentQuenchedLaw ω start) := by
    refine (hmap (martingale_hermitianProduct_sub_projectedOccupation_completed
      k l F ω start)).congr ?_ ?_
    · intro t
      exact ((hY k t).mul (hY l t)).sub
        ((normalizedRealPartMap a).continuous.comp_stronglyMeasurable
          (hproj k l t))
    · intro t
      filter_upwards with z
      simp only [normalizedRealPartMap, _root_.smul_apply,
        Complex.reCLM_apply, smul_eq_mul, map_sub,
        Complex.mul_re, Complex.conj_re, Complex.conj_im,
        hreal t z k, hreal t z l]
      rw [← inv_pow]
      ring
  have htarget : StronglyAdapted
      (completedJointCorrectedNaturalFiltration F ω start)
      (fun (t : ℝ≥0) z =>
        (a⁻¹ * (realizedCorrectedVectorProcess F ω start t z i).re) *
          (a⁻¹ * (realizedCorrectedVectorProcess F ω start t z j).re) -
        normalizedProjectedRealCovariation a i j F ω start t z) := by
    intro t
    exact ((hY i t).mul (hY j t)).sub
      (stronglyAdapted_normalizedProjectedRealCovariation_completed
        a i j F ω start t)
  refine (((hrawReal i j).add (hrawReal j i)).smul (1 / 2 : ℝ)).congr htarget ?_
  intro t
  filter_upwards with z
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    normalizedProjectedRealCovariation]
  ring

/-- Native joint-natural stopping times remain stopping times on the completed
joint filtration. -/
theorem isStoppingTime_completedJointCorrectedNatural
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : QuenchedSpace → WithTop ℝ≥0}
    (hτ : IsStoppingTime (jointCorrectedNaturalFiltration F ω start) τ) :
    IsStoppingTime (completedJointCorrectedNaturalFiltration F ω start) τ := by
  exact isStoppingTime_completedFiltration (jointCorrectedNaturalFiltration F ω start)
    (independentQuenchedLaw ω start) hτ

/-- The actual fixed-cutoff tiled-cell corrected product is compensated by its
projected normalized real covariation on the completed joint natural
filtration. Reality is proved from the real tiled potential; no reconstruction
or null-visibility premise remains. -/
theorem martingale_tiledTrialNormalizedProjectedRealCovariation_completed
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (P : FiniteCell.Datum2)
    (ω : Environment) (start : Lattice) (a : ℝ) (i j : Axis) :
    Martingale (fun (t : ℝ≥0) z =>
      (a⁻¹ * (realizedCorrectedVectorProcess
        (tiledTrialObservable D G U ν hν P) ω start t z i).re) *
        (a⁻¹ * (realizedCorrectedVectorProcess
          (tiledTrialObservable D G U ν hν P) ω start t z j).re) -
      normalizedProjectedRealCovariation a i j
        (tiledTrialObservable D G U ν hν P) ω start t z)
      (completedJointCorrectedNaturalFiltration
        (tiledTrialObservable D G U ν hν P) ω start)
      (completedIndependentQuenchedLaw ω start) := by
  exact martingale_normalizedProjectedRealCovariation_completed
    (tiledTrialObservable D G U ν hν P) ω start a i j
    (im_tiledTrialRealizedCorrectedVectorProcess D G U ν hν P ω start)

end

end SquareIce.FullPlaneWalk.CorrectedNaturalNullCompletedCovariation
