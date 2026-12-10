import SquareIce.TorusLimit.Entropy.FiniteBox
import SquareIce.TorusLimit.CommonLimit.FiniteEntropy
import SquareIce.TorusLimit.SquareIceNativeColoringTranslation

/-!
# Finite-box entropy of shifted square-ice colourings

This module uses the finite-box type from Direction A without redefining it.
`BoxColoring n` lives on `{0, ..., n}^2`, hence has side length `n + 1`.
The finite discrete topology/measurable space make its probability measures
an actual weak finite simplex.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment

namespace SquareIce.TorusLimit.M7

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy
open SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinkaFiniteRectangles

noncomputable section

/-- The induced finite-cylinder topology on a finite box colouring type. -/
instance boxColoringTopologicalSpace (n : ℕ) : TopologicalSpace (BoxColoring n) := by
  unfold BoxColoring
  infer_instance

/-- The induced finite-cylinder sigma-algebra on a finite box colouring type. -/
instance boxColoringMeasurableSpace (n : ℕ) : MeasurableSpace (BoxColoring n) := by
  unfold BoxColoring
  infer_instance

instance boxColoringBorelSpace (n : ℕ) : BorelSpace (BoxColoring n) := by
  unfold BoxColoring
  infer_instance

instance boxColoringDiscreteTopology (n : ℕ) : DiscreteTopology (BoxColoring n) := by
  exact @Finite.instDiscreteTopology (BoxColoring n) (boxColoringTopologicalSpace n)
    (by unfold BoxColoring; infer_instance) (by infer_instance)

instance boxColoringDiscreteMeasurableSpace (n : ℕ) :
    DiscreteMeasurableSpace (BoxColoring n) := by infer_instance

/-- Restrict a full-plane proper colouring to A's exact finite proper-box type. -/
def boxRestriction (n : ℕ) (c : ProperColoring) : BoxColoring n where
  val v := c.1 v
  property := by
    intro v w hvw
    exact (isProperColoring_iff_adjacent c.1).mp c.2 v w hvw

lemma measurable_boxRestriction (n : ℕ) : Measurable (boxRestriction n) := by
  apply Measurable.subtype_mk
  apply measurable_pi_lambda
  intro v
  exact (measurable_pi_apply (v : Lattice)).comp measurable_subtype_coe

lemma continuous_boxRestriction (n : ℕ) : Continuous (boxRestriction n) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro v
  exact (continuous_apply (v : Lattice)).comp continuous_subtype_val

/-- The finite-box marginal of an arbitrary proper-colouring law. -/
noncomputable def boxLaw (μ : ProbabilityMeasure ProperColoring) (n : ℕ) :
    ProbabilityMeasure (BoxColoring n) :=
  μ.map (measurable_boxRestriction n).aemeasurable

lemma boxLaw_toMeasure (μ : ProbabilityMeasure ProperColoring) (n : ℕ) :
    (boxLaw μ n : Measure (BoxColoring n)) =
      Measure.map (boxRestriction n) (μ : Measure ProperColoring) := rfl

lemma continuous_boxLaw (n : ℕ) :
    Continuous (fun μ : ProbabilityMeasure ProperColoring => boxLaw μ n) :=
  ProbabilityMeasure.continuous_map (continuous_boxRestriction n)

lemma tendsto_boxLaw {ι : Type*} {F : Filter ι}
    {μs : ι → ProbabilityMeasure ProperColoring} {μ : ProbabilityMeasure ProperColoring}
    (hlim : Tendsto μs F (𝓝 μ)) (n : ℕ) :
    Tendsto (fun i => boxLaw (μs i) n) F (𝓝 (boxLaw μ n)) :=
  (continuous_boxLaw n).continuousAt.tendsto.comp hlim

/-- Weak convergence identifies every finite-box probability vector and its
Shannon entropy, including atoms with probability zero. -/
lemma tendsto_probabilityEntropy_boxLaw {ι : Type*} {F : Filter ι}
    {μs : ι → ProbabilityMeasure ProperColoring} {μ : ProbabilityMeasure ProperColoring}
    (hlim : Tendsto μs F (𝓝 μ)) (n : ℕ) :
    Tendsto (fun i => probabilityEntropy (boxLaw (μs i) n)) F
      (𝓝 (probabilityEntropy (boxLaw μ n))) :=
  tendsto_probabilityEntropy (tendsto_boxLaw hlim n)

/-- The marginal on the `n`-box translated by `z`, represented on the same
finite type as `boxLaw μ n`. -/
noncomputable def translatedBoxLaw (μ : ProbabilityMeasure ProperColoring)
    (n : ℕ) (z : Lattice) : ProbabilityMeasure (BoxColoring n) :=
  μ.map (((measurable_boxRestriction n).comp
    (measurable_nativeColorTranslate z)).aemeasurable)

lemma translatedBoxLaw_toMeasure (μ : ProbabilityMeasure ProperColoring)
    (n : ℕ) (z : Lattice) :
    (translatedBoxLaw μ n z : Measure (BoxColoring n)) =
      Measure.map (boxRestriction n ∘ nativeColorTranslate z)
        (μ : Measure ProperColoring) := rfl

/-- Native stationarity says exactly that all translated finite-box marginals
have the same law. -/
lemma translatedBoxLaw_eq_boxLaw_of_measurePreserving
    {μ : ProbabilityMeasure ProperColoring} (z : Lattice)
    (hstat : MeasurePreserving (nativeColorTranslate z)
      (μ : Measure ProperColoring) (μ : Measure ProperColoring)) (n : ℕ) :
    translatedBoxLaw μ n z = boxLaw μ n := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [translatedBoxLaw_toMeasure, boxLaw_toMeasure,
    ← Measure.map_map (measurable_boxRestriction n) (measurable_nativeColorTranslate z),
    hstat.map_eq]

lemma translatedBoxLaw_eq_boxLaw_shiftedColoringLaw
    (π : ProbabilityMeasure Environment) (z : Lattice)
    (hstat : MeasurePreserving (translate z)
      (π : Measure Environment) (π : Measure Environment)) (n : ℕ) :
    translatedBoxLaw (shiftedColoringLaw π) n z = boxLaw (shiftedColoringLaw π) n :=
  translatedBoxLaw_eq_boxLaw_of_measurePreserving z
    (measurePreserving_nativeColorTranslate_shiftedColoringLaw π z hstat) n

/-- The support-cardinality bound in the exact `C_{n+1}` normalization used by
Direction A: every finite-box entropy is at most `log card (BoxColoring n)`. -/
lemma probabilityEntropy_boxLaw_le_log_card (μ : ProbabilityMeasure ProperColoring)
    (n : ℕ) : probabilityEntropy (boxLaw μ n) ≤ Real.log (Fintype.card (BoxColoring n)) :=
  probabilityEntropy_le_log_card (boxLaw μ n)

end
end SquareIce.TorusLimit.M7
