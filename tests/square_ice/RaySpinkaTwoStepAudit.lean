import SquareIce.Probability.RaySpinkaTwoStep

open SquareIce.RaySpinka

#print axioms outerDiamondGeometry
#print axioms coneHeight_isHeight
#print axioms signedConeHeight_isHeight
#print axioms cone_outerDiamondCircuit_adjacency_free
#print axioms cone_middleDiamondCircuit_adjacency_free
#print axioms outermostEssentialGeometry?_enclosed_eq_of_maximum
#print axioms genuineOutermostEssentialGeometry?_enclosed_eq_of_maximum
#print axioms middle_child_signed
#print axioms centre_child_signed
#print axioms first_eligible_enclosed_subset
#print axioms second_eligible_enclosed_singleton
#print axioms signedCone_genuineEssentialTrace_two
#print axioms signedCone_genuineDomainTrace_two
#print axioms singleton_ssubset_diamond_two
#print axioms enclosedDyadicExponent_diamond_two
#print axioms enclosedDyadicExponent_singleton_zero
#print axioms twoStepHeight_isHeight
#print axioms twoStepHeight_reflected
#print axioms twoStep_genuineEssentialTrace
#print axioms twoStep_children_spec
#print axioms twoStepGenuineHistory_reflected
#print axioms twoStepFirstSign_reflected
#print axioms twoStepSecondSign_reflected
#print axioms twoStepSecondSign_eq_first
#print axioms twoStep_genuine_first_history_factorization
#print axioms twoStep_genuine_second_history_factorization
#print axioms twoStepUniformLaw_first_history_factorization
#print axioms twoStepUniformLaw_second_history_factorization

#check signedCone_genuineEssentialTrace_two
#check signedCone_genuineDomainTrace_two
#check twoStep_genuine_first_history_factorization
#check twoStepUniformLaw_second_history_factorization

-- Concrete downstream use: full history is not just an opaque type declaration.
example (B : Finset (ℤ × ℤ)) :
    (twoStepGenuineHistory B true).domains = [diamond 2, {0}] := by
  exact twoStepGenuineHistory_domains B true

example : twoStepFirstSign true = true ∧ twoStepFirstSign false = false := by
  constructor <;> norm_num [twoStepFirstSign_value, twoStepSign]

example : twoStepSecondSign true = true ∧ twoStepSecondSign false = false := by
  constructor <;> norm_num [twoStepSecondSign_value, twoStepSign]
