import SquareIce.TorusLimit.CountableMaxEntropyComponents
import SquareIce.TorusLimit.ConditionedEquivariance

set_option autoImplicit false
set_option warningAsError true

/-!
# Maximal entropy after conditioning on a translation-invariant event

A nontrivial measurable event gives two exact conditional probability laws.
When the event and its complement are fixed by every native lattice
translation, stationarity passes to both conditionals. Their weights are the
actual event masses, and their binary mixture reconstructs the original law.
The checked binary component-affinity theorem therefore proves maximality of
both conditionals of a maximal proper-colouring law.

This is an invariant-event result, not an ergodic-decomposition theorem. The
last corollary assumes the existing stationary extremality predicate and only
then derives the zero-one law for translation-invariant measurable events.
-/

open scoped BigOperators ENNReal NNReal ProbabilityTheory unitInterval Classical
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment
open unitInterval

namespace SquareIce.TorusLimit.M7.InvariantConditioning

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy

noncomputable section

/-- Exact conditioning of a probability law on an event of nonzero mass. The
proof argument records that the denominator really is nonzero; there is no
zero-denominator probability convention hidden in this constructor. -/
noncomputable def probabilityCond {α : Type*} [MeasurableSpace α]
    (μ : ProbabilityMeasure α) (s : Set α) (hs : (μ : Measure α) s ≠ 0) :
    ProbabilityMeasure α :=
  ⟨μ[|s], ProbabilityTheory.cond_isProbabilityMeasure hs⟩

@[simp] lemma coe_probabilityCond {α : Type*} [MeasurableSpace α]
    (μ : ProbabilityMeasure α) (s : Set α) (hs : (μ : Measure α) s ≠ 0) :
    (probabilityCond μ s hs : Measure α) = μ[|s] := rfl

/-- The actual mass of an event, viewed as a unit-interval mixture weight. -/
noncomputable def massUnitInterval {α : Type*} [MeasurableSpace α]
    (μ : ProbabilityMeasure α) (s : Set α) : I :=
  ⟨((μ s : ℝ≥0) : ℝ), (μ s).coe_nonneg, by
    rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn]
    exact measureReal_le_one⟩

@[simp] lemma toNNReal_massUnitInterval {α : Type*} [MeasurableSpace α]
    (μ : ProbabilityMeasure α) (s : Set α) :
    toNNReal (massUnitInterval μ s) = μ s := by
  apply NNReal.eq
  simp [massUnitInterval]

/-- The complementary unit-interval weight is exactly the complementary
probability mass, not merely a real-number approximation to it. -/
@[simp] lemma toNNReal_symm_massUnitInterval {α : Type*} [MeasurableSpace α]
    (μ : ProbabilityMeasure α) {s : Set α} (hs : MeasurableSet s) :
    toNNReal (σ (massUnitInterval μ s)) = μ sᶜ := by
  apply NNReal.eq
  have hsum := probReal_add_probReal_compl (μ := (μ : Measure α)) hs
  simp only [ProbabilityMeasure.measureReal_eq_coe_coeFn] at hsum
  simp only [unitInterval.coe_symm_eq, unitInterval.coe_toNNReal, massUnitInterval]
  linarith

/-- **Exact total-probability reconstruction.** Both conditional measures
are normalized by their own strictly nonzero denominators and are recombined
with the literal masses of the event and its complement. -/
theorem probabilityMix_probabilityCond {α : Type*} [MeasurableSpace α]
    (μ : ProbabilityMeasure α) {s : Set α} (hs : MeasurableSet s)
    (hs₀ : (μ : Measure α) s ≠ 0) (hsc₀ : (μ : Measure α) sᶜ ≠ 0) :
    probabilityMix (massUnitInterval μ s) (probabilityCond μ s hs₀)
      (probabilityCond μ sᶜ hsc₀) = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext
  intro t ht
  change (toNNReal (massUnitInterval μ s) • μ[|s] +
    toNNReal (σ (massUnitInterval μ s)) • μ[|sᶜ]) t = (μ : Measure α) t
  simp only [Measure.add_apply, Measure.smul_apply, toNNReal_massUnitInterval,
    toNNReal_symm_massUnitInterval μ hs, ENNReal.smul_def, smul_eq_mul]
  rw [show ((μ s : ℝ≥0) : ℝ≥0∞) = (μ : Measure α) s from
      ENNReal.coe_toNNReal (measure_ne_top _ _),
    show ((μ sᶜ : ℝ≥0) : ℝ≥0∞) = (μ : Measure α) sᶜ from
      ENNReal.coe_toNNReal (measure_ne_top _ _)]
  calc
    (μ : Measure α) s * μ[t | s] + (μ : Measure α) sᶜ * μ[t | sᶜ] =
        μ[t | s] * (μ : Measure α) s + μ[t | sᶜ] * (μ : Measure α) sᶜ := by
          rw [mul_comm ((μ : Measure α) s), mul_comm ((μ : Measure α) sᶜ)]
    _ = (μ : Measure α) t := ProbabilityTheory.cond_add_cond_compl_eq hs _

/-- An event fixed by every raw lattice translation of proper colourings. -/
def IsTranslationInvariantEvent (s : Set ProperColoring) : Prop :=
  ∀ z : Lattice, nativeColorTranslate z ⁻¹' s = s

/-- Stationarity passes to the exactly normalized conditional law on an
invariant event. -/
theorem measurePreserving_nativeColorTranslate_probabilityCond
    {μ : ProbabilityMeasure ProperColoring}
    (hμ : ∀ z, MeasurePreserving (nativeColorTranslate z)
      (μ : Measure ProperColoring) (μ : Measure ProperColoring))
    {s : Set ProperColoring} (hs : MeasurableSet s)
    (hinv : IsTranslationInvariantEvent s)
    (hs₀ : (μ : Measure ProperColoring) s ≠ 0) (z : Lattice) :
    MeasurePreserving (nativeColorTranslate z)
      (probabilityCond μ s hs₀ : Measure ProperColoring)
      (probabilityCond μ s hs₀ : Measure ProperColoring) := by
  refine ⟨measurable_nativeColorTranslate z, ?_⟩
  exact SquareIce.TorusLimit.ConditionedEquivariance.map_cond_invariant
    (μ : Measure ProperColoring) (nativeColorTranslate z)
    (measurable_nativeColorTranslate z) (hμ z).map_eq hs (hinv z)

/-- Both invariant-event conditionals of a maximal stationary proper-colouring
law are maximal. In particular, their box-entropy densities converge to the
actual box topological entropy; no extremality or uniqueness is assumed. -/
theorem isMaxEntropyColoringLaw_probabilityCond_pair
    {μ : ProbabilityMeasure ProperColoring}
    (hμ : IsMaxEntropyColoringLaw boxTopologicalEntropy μ)
    {s : Set ProperColoring} (hs : MeasurableSet s)
    (hinv : IsTranslationInvariantEvent s)
    (hs₀ : (μ : Measure ProperColoring) s ≠ 0)
    (hsc₀ : (μ : Measure ProperColoring) sᶜ ≠ 0) :
    IsMaxEntropyColoringLaw boxTopologicalEntropy (probabilityCond μ s hs₀) ∧
      IsMaxEntropyColoringLaw boxTopologicalEntropy (probabilityCond μ sᶜ hsc₀) := by
  have hinvcompl : IsTranslationInvariantEvent sᶜ := by
    intro z
    rw [Set.preimage_compl, hinv z]
  have hstat := measurePreserving_nativeColorTranslate_probabilityCond
    hμ.1 hs hinv hs₀
  have hstatc := measurePreserving_nativeColorTranslate_probabilityCond
    hμ.1 hs.compl hinvcompl hsc₀
  have hp₀ : 0 < (massUnitInterval μ s : ℝ) := by
    change 0 < ((μ s : ℝ≥0) : ℝ)
    rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn]
    exact ENNReal.toReal_pos hs₀ (measure_ne_top _ _)
  have hqc : 0 < ((μ sᶜ : ℝ≥0) : ℝ) := by
    rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn]
    exact ENNReal.toReal_pos hsc₀ (measure_ne_top _ _)
  have hp₁ : (massUnitInterval μ s : ℝ) < 1 := by
    have hsum := probReal_add_probReal_compl (μ := (μ : Measure ProperColoring)) hs
    simp only [ProbabilityMeasure.measureReal_eq_coe_coeFn] at hsum
    change ((μ s : ℝ≥0) : ℝ) < 1
    linarith
  apply maximalStationaryMixtureComponents_boxTopologicalEntropy
    hstat hstatc (massUnitInterval μ s) hp₀ hp₁
  rw [probabilityMix_probabilityCond μ hs hs₀ hsc₀]
  exact hμ

/-- Entropy-rate form of invariant-event component maximality. -/
theorem tendsto_boxEntropyDensity_probabilityCond_pair
    {μ : ProbabilityMeasure ProperColoring}
    (hμ : IsMaxEntropyColoringLaw boxTopologicalEntropy μ)
    {s : Set ProperColoring} (hs : MeasurableSet s)
    (hinv : IsTranslationInvariantEvent s)
    (hs₀ : (μ : Measure ProperColoring) s ≠ 0)
    (hsc₀ : (μ : Measure ProperColoring) sᶜ ≠ 0) :
    (Tendsto (fun m => probabilityEntropy (boxLaw (probabilityCond μ s hs₀) m) /
        (((m + 1 : ℕ) : ℝ)) ^ 2) atTop (𝓝 boxTopologicalEntropy)) ∧
      (Tendsto (fun m => probabilityEntropy (boxLaw (probabilityCond μ sᶜ hsc₀) m) /
        (((m + 1 : ℕ) : ℝ)) ^ 2) atTop (𝓝 boxTopologicalEntropy)) := by
  obtain ⟨hpos, hneg⟩ := isMaxEntropyColoringLaw_probabilityCond_pair
    hμ hs hinv hs₀ hsc₀
  exact ⟨tendsto_boxEntropyDensity_of_isMaxEntropyColoringLaw hpos,
    tendsto_boxEntropyDensity_of_isMaxEntropyColoringLaw hneg⟩

/-- **Conditional invariant zero-one law.** If a maximal law is extremal in
the existing stationary convex-decomposition sense, every measurable event
fixed by all native translations has probability zero or one. Extremality is
an explicit premise here, not a new assertion about maximal laws. -/
theorem measureReal_eq_zero_or_one_of_isExtremalStationaryColoringLaw
    {μ : ProbabilityMeasure ProperColoring}
    (hμ : IsMaxEntropyColoringLaw boxTopologicalEntropy μ)
    (hext : IsExtremalStationaryColoringLaw μ)
    {s : Set ProperColoring} (hs : MeasurableSet s)
    (hinv : IsTranslationInvariantEvent s) :
    (μ : Measure ProperColoring).real s = 0 ∨
      (μ : Measure ProperColoring).real s = 1 := by
  by_cases hszero : (μ : Measure ProperColoring) s = 0
  · exact Or.inl (by simp [Measure.real_def, hszero])
  by_cases hsczero : (μ : Measure ProperColoring) sᶜ = 0
  · have hsone : (μ : Measure ProperColoring) s = 1 :=
      (prob_compl_eq_zero_iff hs).mp hsczero
    exact Or.inr (by simp [Measure.real_def, hsone])
  exfalso
  have hinvcompl : IsTranslationInvariantEvent sᶜ := by
    intro z
    rw [Set.preimage_compl, hinv z]
  have hstat := measurePreserving_nativeColorTranslate_probabilityCond
    hμ.1 hs hinv hszero
  have hstatc := measurePreserving_nativeColorTranslate_probabilityCond
    hμ.1 hs.compl hinvcompl hsczero
  have hp₀ : 0 < (massUnitInterval μ s : ℝ) := by
    change 0 < ((μ s : ℝ≥0) : ℝ)
    rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn]
    exact ENNReal.toReal_pos hszero (measure_ne_top _ _)
  have hqc : 0 < ((μ sᶜ : ℝ≥0) : ℝ) := by
    rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn]
    exact ENNReal.toReal_pos hsczero (measure_ne_top _ _)
  have hp₁ : (massUnitInterval μ s : ℝ) < 1 := by
    have hsum := probReal_add_probReal_compl (μ := (μ : Measure ProperColoring)) hs
    simp only [ProbabilityMeasure.measureReal_eq_coe_coeFn] at hsum
    change ((μ s : ℝ≥0) : ℝ) < 1
    linarith
  have heq := hext.2 hstat hstatc (massUnitInterval μ s) hp₀ hp₁
    (probabilityMix_probabilityCond μ hs hszero hsczero)
  have heval := congrArg (fun ν : ProbabilityMeasure ProperColoring =>
    (ν : Measure ProperColoring) s) heq.1
  change μ[s | s] = (μ : Measure ProperColoring) s at heval
  rw [ProbabilityTheory.cond_apply_self hszero (measure_ne_top _ _)] at heval
  exact hsczero ((prob_compl_eq_zero_iff hs).mpr heval.symm)

end
end SquareIce.TorusLimit.M7.InvariantConditioning
