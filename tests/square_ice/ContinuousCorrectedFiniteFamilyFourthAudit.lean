import SquareIce.Probability.ContinuousCorrectedFiniteFamilyFourth

open Filter Function MeasurableSpace MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal NNReal ProbabilityTheory

namespace SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ClockBridge
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.QuenchedJ1

#check @continuousCorrectedFourthMomentBudget
#print axioms continuousCorrectedFourthMomentBudget
#check @continuousCorrectedFiniteFamilyMaxNorm
#print axioms continuousCorrectedFiniteFamilyMaxNorm
#check @norm_realizedContinuousCorrectedProcess_pow_four_le_terminal_of_le
#print axioms norm_realizedContinuousCorrectedProcess_pow_four_le_terminal_of_le
#check @measurable_continuousCorrectedFiniteFamilyMaxNorm
#print axioms measurable_continuousCorrectedFiniteFamilyMaxNorm
#check @continuousCorrectedFiniteFamilyMaxNorm_pow_four_le_terminal
#print axioms continuousCorrectedFiniteFamilyMaxNorm_pow_four_le_terminal
#check @integrable_continuousCorrectedFiniteFamilyMaxNorm_fourth
#print axioms integrable_continuousCorrectedFiniteFamilyMaxNorm_fourth
#check @integral_continuousCorrectedFiniteFamilyMaxNorm_fourth_le
#print axioms integral_continuousCorrectedFiniteFamilyMaxNorm_fourth_le
#check @integral_continuousCorrectedFiniteFamilyMaxNorm_fourth_div_le
#print axioms integral_continuousCorrectedFiniteFamilyMaxNorm_fourth_div_le

/-- Direct client on the literal two-time family `{0,T}`. -/
example (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (T : ℝ≥0) :
    (∫ z, (continuousCorrectedFiniteFamilyMaxNorm i F ω start {0, T} (by simp) z) ^ 4
      ∂independentQuenchedLaw ω start) ≤
      continuousCorrectedFourthMomentBudget F T := by
  exact integral_continuousCorrectedFiniteFamilyMaxNorm_fourth_le
    (s := {0, T}) i F ω start (by simp) (by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> simp)

end SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
