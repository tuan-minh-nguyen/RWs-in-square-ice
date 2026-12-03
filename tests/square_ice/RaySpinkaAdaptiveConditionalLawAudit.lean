import SquareIce.Probability.RaySpinkaAdaptiveConditionalLawClient

set_option warningAsError true

open SquareIce.RaySpinka.AdaptiveConditionalLaw
open SquareIce.RaySpinka.AdaptiveConditionalLaw.Client

#check @pmfProduct_pure_left
#print axioms pmfProduct_pure_left
#check @map_pair_left_eq_product
#print axioms map_pair_left_eq_product
#check @stoppedReferenceExterior
#print axioms stoppedReferenceExterior
#check @stoppedNextState_retainedExterior_eq_reference
#print axioms stoppedNextState_retainedExterior_eq_reference
#check @stoppedNextState_currentHeight_eq_splice
#print axioms stoppedNextState_currentHeight_eq_splice
#check @stoppedConditionalObservationLaw
#print axioms stoppedConditionalObservationLaw
#check @stoppedConditionalObservationLaw_eq_product
#print axioms stoppedConditionalObservationLaw_eq_product
#check @stoppedConditionalObservationLaw_map_exterior
#print axioms stoppedConditionalObservationLaw_map_exterior
#check @stoppedConditionalObservationLaw_map_interior
#print axioms stoppedConditionalObservationLaw_map_interior
#check @sourceSimpleObservation_stable_of_allowedInteriorResampling
#print axioms sourceSimpleObservation_stable_of_allowedInteriorResampling

#check @fourConditionalZeroInteriorFintype
#print axioms fourConditionalZeroInteriorFintype
#check @fourConditionalZeroInteriorNonempty
#print axioms fourConditionalZeroInteriorNonempty
#check @sixConditionalReferenceExterior
#print axioms sixConditionalReferenceExterior
#check @sixConditionalObservationLaw
#print axioms sixConditionalObservationLaw
#check @sixConditionalObservationLaw_eq_product
#print axioms sixConditionalObservationLaw_eq_product
#check @sixConditionalObservationLaw_map_exterior
#print axioms sixConditionalObservationLaw_map_exterior
#check @sixConditionalObservationLaw_map_interior
#print axioms sixConditionalObservationLaw_map_interior
#check @sixStoppedNextState_currentHeight_eq_splice
#print axioms sixStoppedNextState_currentHeight_eq_splice
#check @closedFour_sourceSimpleObservation_stable
#print axioms closedFour_sourceSimpleObservation_stable


/- Namespace-prefix audit: include public and any compiler-generated names,
not merely the hand-written declarations above. -/
open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let names := env.constants.toList.map Prod.fst
  let selected := names.filter fun n =>
    (`SquareIce.RaySpinka.AdaptiveConditionalLaw).isPrefixOf n
  for n in selected do
    let some ci := env.find? n | continue
    let axioms ← collectAxioms n
    logInfo m!"DECL {n}\nFULL_SIGNATURE_AT {ci.type}\nCOLLECT_AXIOMS {axioms}"
  logInfo m!"DECLARATION_COUNT {selected.length}"
