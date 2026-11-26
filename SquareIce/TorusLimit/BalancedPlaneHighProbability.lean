import SquareIce.TorusLimit.BalancedPlaneE1
import SquareIce.TorusLimit.ConditionalCylinderMixing

/-!
# Balanced torus limits from a high-probability conditioning event

The one-axis reflection preserves the horizontal arrows used in the definition
of the balanced sector, so every actual balanced finite-volume law is reflection
invariant. Consequently reflection need not be a separate premise of
`BalancedPlaneLimit`.

For the convergence field, conditioning on an event of probability tending to
one preserves every fixed-cylinder limit. No asymptotic independence or mixing
assumption is required: the error on a fixed cylinder is bounded by the
probability of the complementary winding event. Applied to DKKLM balancedness,
a full unconditioned even-square torus limit and
`evenTorusVerticalPeriodProbability → 1` therefore give the full balanced
limit. The unconditioned limit also supplies transposition and reflection.

The remaining full-torus-limit and high-probability premises are kept explicit.
They are not asserted here, and a weak balanced cluster is not promoted to a
full balanced limit.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact
open SquareIce.CelisoReflection

noncomputable section

/-- The oriented one-axis reflection preserves DKKLM balancedness. Unlike
transposition, it leaves every horizontal arrow and its orientation unchanged. -/
lemma balanced_reflect {n : ℕ} [NeZero n] (ω : IceEnvironment n)
    (hω : Balanced ω) : Balanced (reflect ω) := by
  intro a
  have h := hω (-a)
  simpa only [reflect_arrow_zero, reflectVertex] using h

/-- Reflection as an involutive equivalence of the actual balanced sector. -/
def balancedReflectEquiv (n : ℕ) [NeZero n] :
    BalancedEnvironment n ≃ BalancedEnvironment n where
  toFun ω := ⟨reflect ω.1, balanced_reflect ω.1 ω.2⟩
  invFun ω := ⟨reflect ω.1, balanced_reflect ω.1 ω.2⟩
  left_inv ω := by apply Subtype.ext; exact reflect_involutive ω.1
  right_inv ω := by apply Subtype.ext; exact reflect_involutive ω.1

/-- The normalized uniform balanced law is exactly reflection invariant at
finite volume. -/
lemma balancedMeasure_reflect (n : ℕ) [NeZero n]
    [Nonempty (BalancedEnvironment n)] :
    Measure.map (balancedReflectEquiv n) (balancedMeasure n) =
      balancedMeasure n :=
  uniformPmfMeasure_map_equiv (balancedReflectEquiv n)

@[simp] lemma periodicLift_balancedReflectEquiv {n : ℕ} [NeZero n]
    (ω : BalancedEnvironment n) :
    periodicLift (balancedReflectEquiv n ω).1 =
      reflectEnvironment (periodicLift ω.1) := by
  exact periodicLift_reflect ω.1

/-- Reflection invariance after the literal periodic lift of the balanced
finite-volume law to full-plane cylinder space. -/
lemma balancedFiniteVolumeMeasure_reflect (n : ℕ) [NeZero n]
    [Nonempty (BalancedEnvironment n)] :
    Measure.map reflectEnvironment (balancedFiniteVolumeMeasure n) =
      balancedFiniteVolumeMeasure n := by
  unfold balancedFiniteVolumeMeasure
  rw [Measure.map_map measurable_reflectEnvironment (measurable_balancedLift n)]
  simp only [Function.comp_def]
  simp_rw [← periodicLift_balancedReflectEquiv]
  calc
    Measure.map (fun ω : BalancedEnvironment n =>
        periodicLift (balancedReflectEquiv n ω).1) (balancedMeasure n) =
      Measure.map (fun ω : BalancedEnvironment n => periodicLift ω.1)
        (Measure.map (balancedReflectEquiv n) (balancedMeasure n)) := by
      rw [Measure.map_map (measurable_balancedLift n) Measurable.of_discrete]
      rfl
    _ = _ := by rw [balancedMeasure_reflect]

/-- Reflection is measure preserving for every actual balanced finite torus. -/
lemma measurePreserving_reflect_balancedFiniteVolume (n : ℕ) [NeZero n]
    [Nonempty (BalancedEnvironment n)] :
    MeasurePreserving reflectEnvironment (balancedFiniteVolumeMeasure n)
      (balancedFiniteVolumeMeasure n) :=
  ⟨measurable_reflectEnvironment, balancedFiniteVolumeMeasure_reflect n⟩

@[simp] lemma balancedProbability_map_reflect (k : ℕ) :
    (balancedProbability k).map continuous_reflectEnvironment.measurable.aemeasurable =
      balancedProbability k := by
  apply ProbabilityMeasure.toMeasure_injective
  exact balancedFiniteVolumeMeasure_reflect (2 * (k + 1))

/-- Reflection invariance passes to every balanced weak cluster point, and in
particular to a full balanced limit when one is supplied. -/
theorem measurePreserving_reflect_of_balanced_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Tendsto (balancedProbability ∘ φ) atTop (𝓝 π)) :
    MeasurePreserving reflectEnvironment (π : Measure Environment)
      (π : Measure Environment) := by
  refine ⟨measurable_reflectEnvironment, ?_⟩
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (balancedProbability ∘ φ) π hlim continuous_reflectEnvironment
  have hm' : Tendsto (balancedProbability ∘ φ) atTop
      (𝓝 (π.map continuous_reflectEnvironment.measurable.aemeasurable)) := by
    simpa only [Function.comp_def, balancedProbability_map_reflect] using hm
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hm' hlim)

/-- A realized balanced weak cluster with translation, arrow-reversal, and
one-axis reflection invariance. This is still only a weak cluster theorem. -/
theorem exists_stationary_reversal_reflect_invariant_balanced_cluster :
    ∃ D : StationaryModel, ∃ π : ProbabilityMeasure Environment, ∃ φ : ℕ → ℕ,
      D.π = (π : Measure Environment) ∧ StrictMono φ ∧
      Tendsto (balancedProbability ∘ φ) atTop (𝓝 π) ∧
      MeasurePreserving SquareIce.reverse D.π D.π ∧
      MeasurePreserving reflectEnvironment D.π D.π := by
  obtain ⟨π, φ, hφ, hlim⟩ := exists_balanced_cluster
  let D := stationaryModelOfBalancedCluster π φ hlim
  refine ⟨D, π, φ, rfl, hφ, hlim, ?_, ?_⟩
  · exact measurePreserving_reverse_of_balanced_cluster hlim
  · exact measurePreserving_reflect_of_balanced_cluster hlim

/-- On a fixed finite arrow cylinder, the charged balanced intersection has the
same limit as the unconditioned probability when balancedness has probability
tending to one. The proof bounds the exceptional mass by `1 - qₖ`. -/
theorem tendsto_evenTorusVerticalPeriodIntersectionProbability_of_probability_tendsto_one
    {π : ProbabilityMeasure Environment}
    (heven : Tendsto evenTorusProbability atTop (𝓝 π))
    (hq : Tendsto evenTorusVerticalPeriodProbability atTop (𝓝 1))
    {C : Set Environment} (hC : C ∈ finiteArrowCylinders) :
    Tendsto (fun k => evenTorusVerticalPeriodIntersectionProbability k C) atTop
      (𝓝 ((π : Measure Environment).real C)) := by
  let B : ℕ → Set Environment := fun k => verticalPeriodZero (2 * (k + 1))
  let e : ℕ → ℝ := fun k =>
    (evenTorusProbability k : Measure Environment).real (C \ B k)
  have hB (k : ℕ) : MeasurableSet (B k) :=
    measurableSet_verticalPeriodZero (2 * (k + 1))
  have hcomp : Tendsto (fun k => 1 - evenTorusVerticalPeriodProbability k) atTop
      (𝓝 0) := by
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa using hone.sub hq
  have he : Tendsto e atTop (𝓝 0) := by
    apply squeeze_zero (fun k => measureReal_nonneg)
    · intro k
      calc
        e k ≤ (evenTorusProbability k : Measure Environment).real (B k)ᶜ :=
          measureReal_mono (fun _ hx => hx.2)
        _ = 1 - evenTorusVerticalPeriodProbability k := by
          rw [measureReal_compl (hB k), probReal_univ]
          rfl
    · exact hcomp
  have hdecomp (k : ℕ) :
      evenTorusVerticalPeriodIntersectionProbability k C =
        (evenTorusProbability k : Measure Environment).real C - e k := by
    have hadd := measureReal_inter_add_sdiff
      (μ := (evenTorusProbability k : Measure Environment)) (s := C) (hB k)
    change (evenTorusProbability k : Measure Environment).real (B k ∩ C) = _
    rw [Set.inter_comm]
    dsimp only [e]
    linarith
  have hCylim := tendsto_probability_real_of_mem_finiteArrowCylinders heven hC
  have hsub := hCylim.sub he
  simp only [sub_zero] at hsub
  exact hsub.congr' (Eventually.of_forall fun k => (hdecomp k).symm)

/-- Fixed-cylinder form of high-probability conditioning for the actual
balanced positive-even torus laws, with no asymptotic-independence premise. -/
theorem tendsto_balancedProbability_real_of_evenTorus_probability_tendsto_one
    {π : ProbabilityMeasure Environment}
    (heven : Tendsto evenTorusProbability atTop (𝓝 π))
    (hq : Tendsto evenTorusVerticalPeriodProbability atTop (𝓝 1))
    {C : Set Environment} (hC : C ∈ finiteArrowCylinders) :
    Tendsto (fun k => (balancedProbability k : Measure Environment).real C) atTop
      (𝓝 ((π : Measure Environment).real C)) := by
  have hinter :=
    tendsto_evenTorusVerticalPeriodIntersectionProbability_of_probability_tendsto_one
      heven hq hC
  have hquot := hinter.div hq one_ne_zero
  simp only [div_one] at hquot
  exact Filter.Tendsto.congr (fun k => (balancedProbability_real_apply k C).symm) hquot

/-- A full unconditioned even-square limit and balanced probability tending to
one imply the full weak limit of the actual balanced positive-even sequence. -/
theorem balanced_tendsto_of_evenTorus_probability_tendsto_one
    (π : ProbabilityMeasure Environment)
    (heven : Tendsto evenTorusProbability atTop (𝓝 π))
    (hq : Tendsto evenTorusVerticalPeriodProbability atTop (𝓝 1)) :
    Tendsto balancedProbability atTop (𝓝 π) := by
  apply balanced_tendsto_of_finiteArrowCylinder_tendsto π
  intro C hC
  exact tendsto_balancedProbability_real_of_evenTorus_probability_tendsto_one heven hq hC

/-- Formulation using the original full unconditioned square-torus sequence. -/
theorem balanced_tendsto_of_fullTorusLimit_of_probability_tendsto_one
    (π : ProbabilityMeasure Environment)
    (hfull : Tendsto torusProbability atTop (𝓝 π))
    (hq : Tendsto evenTorusVerticalPeriodProbability atTop (𝓝 1)) :
    Tendsto balancedProbability atTop (𝓝 π) :=
  balanced_tendsto_of_evenTorus_probability_tendsto_one π
    (tendsto_evenTorusProbability hfull) hq

end
end SquareIce.TorusLimit

namespace SquareIce.TorusLimit.E1.BalancedPlaneLimit

open InfiniteVolume EnvironmentCompact SquareIce.CelisoReflection

/-- A full balanced limit and transposition suffice for the complete existing
E1 record: reflection and reversal are now derived, not supplied separately. -/
def of_balancedLimit_and_transpose (π : ProbabilityMeasure Environment)
    (hbal : Tendsto balancedProbability atTop (𝓝 π))
    (htranspose : MeasurePreserving transposeEnvironment
      (π : Measure Environment) (π : Measure Environment)) :
    BalancedPlaneLimit where
  law := π
  limit := hbal
  transpose_invariant := htranspose
  reflect_invariant := by
    apply measurePreserving_reflect_of_balanced_cluster (φ := id)
    simpa only [Function.comp_id] using hbal

/-- Construct the existing full E1 record from a full unconditioned torus
limit and the single remaining high-probability balancedness input. The
unconditioned sequence supplies transposition; the conditioning theorem above
supplies the full balanced limit; reflection is automatic. -/
def of_fullTorusLimit_of_probability_tendsto_one
    (π : ProbabilityMeasure Environment)
    (hfull : Tendsto torusProbability atTop (𝓝 π))
    (hq : Tendsto evenTorusVerticalPeriodProbability atTop (𝓝 1)) :
    BalancedPlaneLimit := by
  apply of_balancedLimit_and_transpose π
    (balanced_tendsto_of_fullTorusLimit_of_probability_tendsto_one π hfull hq)
  apply measurePreserving_transpose_of_torus_cluster (φ := id)
  simpa only [Function.comp_id] using hfull

end SquareIce.TorusLimit.E1.BalancedPlaneLimit
