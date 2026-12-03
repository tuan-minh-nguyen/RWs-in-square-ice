import SquareIce
import SquareIce.Probability.RaySpinkaCor43GenuineProbabilityClient

set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.Cor43GenuineProbability
open SquareIce.RaySpinka.Cor43GenuineProbability.Client

#check @survivingUniformLaw_history_mul_prefixSignCylinder
#check @survivingUniformLaw_history_mul_prefixWalkReturn
#check @probability_good_exactZeroFirstInside_mul_lower
#check @probability_boundedGood_exactZeroFirstInside_uniform_lower
#check @probability_boundedGood_exactZeroFirstInside_pos
#check @exists_commonZeroHeightPair_target_of_exactZeroFirstInside
#check @tent_commonZeroSplice_native

/-- The umbrella and the new native client coexist in one actual consumer. -/
theorem cor43_assignedBaseAggregate_consumer :
    let new := essentialZeroAdaptiveState tentOriginDatum
    let p := commonZeroHeightPair new tentHeight reflectedTentHeight
    IsHeight p.1 ∧ IsHeight p.2 ∧ p.1 0 = p.2 0 := by
  obtain ⟨_, hp1, hp2, htarget, _⟩ := tent_commonZeroSplice_native
  exact ⟨hp1, hp2, htarget⟩

#print axioms cor43_assignedBaseAggregate_consumer
