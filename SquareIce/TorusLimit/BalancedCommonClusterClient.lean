import SquareIce.TorusLimit.BalancedCommonCluster
import SquareIce.TorusLimit.BalancedCenteredDensityComparisonClient

/-!
# Nonzero two-torus client for common-cluster integrals

The general bounded-continuous integral interface is checked on the literal
antipodal height-square observable.  Its charged value is nonzero.  The
complementary-winding integral is retained explicitly in the balanced-moment
identity, rather than being discarded or assigned a fictitious value.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact

noncomputable section

/-- The antipodal height square, packaged as the exact bounded continuous
observable consumed by the common-cluster integral theorems. -/
noncomputable abbrev twoTorusAntipodalHeightObservable :
    BoundedContinuousFunction Environment ℝ :=
  heightSecondObservable (0, 0) (1, 1)

/-- Nonzero native evaluation of the general charged-integral definition. -/
theorem twoTorusAntipodalChargedHeightObservableIntegral :
    balancedHorizontalPeriodChargedIntegral 0 twoTorusAntipodalHeightObservable = 4 / 5 := by
  change balancedHorizontalPeriodChargedSecondMoment 0 (0, 0) (1, 1) = 4 / 5
  exact twoTorusAntipodalChargedSecondMoment

/-- The same value follows from the literal conditioning normalizer `3/5`
and the both-zero-winding moment `4/3`. -/
theorem twoTorusAntipodalChargedHeightObservableIntegral_via_density :
    balancedHorizontalPeriodProbability 0 *
        ∫ ω, twoTorusAntipodalHeightObservable ω
          ∂(zeroWindingProbability 0 : Measure Environment) = 4 / 5 := by
  rw [balancedHorizontalPeriodProbability_mul_integral_eq_chargedIntegral]
  exact twoTorusAntipodalChargedHeightObservableIntegral

/-- Exact nonzero finite client of the general charged-plus-complement
identity.  The final term is the full integral on complementary winding. -/
theorem twoTorusAntipodalBalancedSecondMoment_generalComplement_gap :
    balancedHeightSecondMoment 0 (0, 0) (1, 1) =
      4 / 5 + balancedHorizontalPeriodComplementIntegral 0
        twoTorusAntipodalHeightObservable := by
  change (∫ ω, twoTorusAntipodalHeightObservable ω
      ∂(balancedProbability 0 : Measure Environment)) = _
  rw [integral_balancedProbability_eq_chargedIntegral_add_complementIntegral,
    twoTorusAntipodalChargedHeightObservableIntegral]

/-- The retained native complementary contribution is nonnegative. -/
theorem twoTorusAntipodalGeneralComplementIntegral_nonneg :
    0 ≤ balancedHorizontalPeriodComplementIntegral 0
      twoTorusAntipodalHeightObservable := by
  apply balancedHorizontalPeriodComplementIntegral_nonneg
  intro ω
  exact sq_nonneg _

end
end SquareIce.TorusLimit
