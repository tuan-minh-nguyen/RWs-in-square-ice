import Mathlib.Probability.ProbabilityMassFunction.Integrals
import SquareIce.TorusLimit.ZeroWindingWeakLimit

/-!
# Exact finite sums for torus height observables

These identities expose the finite-volume objects on which the remaining
DCHLRR logarithmic second-moment theorem must be supplied.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact

noncomputable section

/-- Bochner integration against uniform finite PMF measure is exactly the
ordinary normalized finite sum. -/
lemma integral_uniformPmfMeasure {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (f : α → ℝ) :
    ∫ x, f x ∂(PMF.uniformOfFintype α).toMeasure =
      (∑ x, f x) / Fintype.card α := by
  rw [PMF.integral_eq_sum]
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul]
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  ring

/-- Expectation under the actual unconditioned uniform torus measure, after
periodic lifting, is the normalized sum over six-vertex configurations. -/
lemma integral_finiteVolumeMeasure_eq_average (n : ℕ) [NeZero n]
    (f : Environment → ℝ) (hf : Measurable f) :
    ∫ ω, f ω ∂finiteVolumeMeasure n =
      (∑ ω : IceEnvironment n, f (periodicLift ω)) / Fintype.card (IceEnvironment n) := by
  rw [finiteVolumeMeasure,
    integral_map (measurable_periodicLift n).aemeasurable hf.aestronglyMeasurable]
  exact integral_uniformPmfMeasure _

/-- The corresponding exact finite sum on the zero-winding sector. -/
lemma integral_zeroWindingFiniteVolumeMeasure_eq_average (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)]
    (f : Environment → ℝ) (hf : Measurable f) :
    ∫ ω, f ω ∂zeroWindingFiniteVolumeMeasure n =
      (∑ ω : ZeroWindingEnvironment n, f (periodicLift ω.1)) /
        Fintype.card (ZeroWindingEnvironment n) := by
  rw [zeroWindingFiniteVolumeMeasure,
    integral_map (measurable_zeroWindingLift n).aemeasurable hf.aestronglyMeasurable]
  exact integral_uniformPmfMeasure _

/-- The unconditioned torus height moment as a finite combinatorial sum. -/
lemma torusHeightSecondMoment_eq_average (k : ℕ) (x y : Lattice) :
    torusHeightSecondMoment k x y =
      (∑ ω : IceEnvironment (k + 1), heightSecondFunction x y (periodicLift ω)) /
        Fintype.card (IceEnvironment (k + 1)) := by
  rw [torusHeightSecondMoment, heightSecondMoment, torusProbability_toMeasure]
  exact integral_finiteVolumeMeasure_eq_average (k + 1) _
    (continuous_heightSecondFunction x y).measurable

/-- The zero-winding torus height moment as a finite combinatorial sum. -/
lemma zeroWindingHeightSecondMoment_eq_average (k : ℕ) (x y : Lattice) :
    zeroWindingHeightSecondMoment k x y =
      (∑ ω : ZeroWindingEnvironment (2 * (k + 1)),
        heightSecondFunction x y (periodicLift ω.1)) /
        Fintype.card (ZeroWindingEnvironment (2 * (k + 1))) := by
  rw [zeroWindingHeightSecondMoment, heightSecondMoment, zeroWindingProbability]
  exact integral_zeroWindingFiniteVolumeMeasure_eq_average (2 * (k + 1)) _
    (continuous_heightSecondFunction x y).measurable

end
end SquareIce.TorusLimit
