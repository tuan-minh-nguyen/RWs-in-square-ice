import SquareIce.Analysis.Resolvent.FiniteResolvent
import SquareIce.Analysis.Resolvent.OperatorBounds

open scoped BigOperators

namespace FiniteGreenKubo

open SquareIce.Analysis

/-- For a positive real mass, the bounded contraction-generator construction
supplies exactly the unit premise of the resolvent-Hessian development. -/
lemma isUnit_algebraMap_sub_generator_of_boundedContractionGenerator
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (𝒢 : BoundedContractionGenerator E) {lambda : ℝ} (hlambda : 0 < lambda) :
    IsUnit (algebraMap ℂ (E →L[ℂ] E) (lambda : ℂ) - 𝒢.generator) := by
  apply isUnit_algebraMap_sub_of_bijective
  simpa [SquareIce.Analysis.resolventOperator, Algebra.algebraMap_eq_smul_one] using
    resolventOperator_bijective 𝒢.generator hlambda 𝒢.semigroup_contractive

end FiniteGreenKubo
