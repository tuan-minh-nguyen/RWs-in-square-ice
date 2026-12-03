import SquareIce.Probability.RaySpinkaAdaptiveConditionalLawClient
import SquareIce.Probability.RaySpinkaPairedAdaptiveRecursionClient

set_option warningAsError true
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

/-!
# Compatibility with the accepted paired stopped recursion

The new retained-history coordinate is not a second, differently normalized
exterior: it is exactly the deterministic exterior already identified by the
paired adaptive recursion client.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.AdaptiveConditionalLaw.DownstreamClient

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.InitialLoopPosterior
open SquareIce.RaySpinka.InitialLoopPosterior.Client
open SquareIce.RaySpinka.SimpleDiagonalGeometry
open SquareIce.RaySpinka.SourceSimpleRecursion
open SquareIce.RaySpinka.SourceSimpleRecursion.NextLaw
open SquareIce.RaySpinka.SourceSimpleRecursion.NextLaw.Client
open SquareIce.RaySpinka.PairedAdaptiveRecursion
open SquareIce.RaySpinka.PairedAdaptiveRecursion.Client
open SquareIce.RaySpinka.AdaptiveConditionalLaw
open SquareIce.RaySpinka.AdaptiveConditionalLaw.Client
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- The new fixed retained exterior agrees pointwise with the exterior proved
from the actual stopped sample in the accepted paired-recursion client. -/
theorem sixConditionalReferenceExterior_eq_pairedReference :
    sixConditionalReferenceExterior = sixRetainedExteriorReference := by
  funext z
  let h : SixRevealedFiber := Classical.choice inferInstance
  have hnew := congrFun
    (stoppedNextState_retainedExterior_eq_reference closedSixGeometry
      closedFourGeometry outerSixAnchor outerSixAnchor_circuit
      outerSix_initialBoundaryCircuit sixConeInitialHeight closedFour_child_initial
      closedFourAnchor closedFourAnchor_circuit outerSixAnchor_not_mem_closedFour
      outerSix_circuit_avoids_closedFour closedFour_revealedFiberStable
      closedFour_simpleDiagonalLoop h) z
  have hold := congrFun (sixStoppedNextState_retainedExterior_eq_reference h) z
  exact hnew.symm.trans hold

/-- Consequently the retained-exterior input used by the paired recursion is
exactly the point mass appearing in the new conditional disintegration. -/
theorem sixStoppedNextStateLaw_retainedExterior_eq_conditionalPure :
    sixStoppedNextStateLaw.map
      (retainedExterior closedFourGeometry closedFourAnchor) =
      PMF.pure sixConditionalReferenceExterior := by
  rw [sixConditionalReferenceExterior_eq_pairedReference]
  exact sixStoppedNextStateLaw_retainedExterior_eq_pure

#check @sixConditionalReferenceExterior_eq_pairedReference
#print axioms sixConditionalReferenceExterior_eq_pairedReference
#check @sixStoppedNextStateLaw_retainedExterior_eq_conditionalPure
#print axioms sixStoppedNextStateLaw_retainedExterior_eq_conditionalPure

end
end SquareIce.RaySpinka.AdaptiveConditionalLaw.DownstreamClient

open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let names := env.constants.toList.map Prod.fst
  let selected := names.filter fun n =>
    (`SquareIce.RaySpinka.AdaptiveConditionalLaw.DownstreamClient).isPrefixOf n
  for n in selected do
    let some ci := env.find? n | continue
    let axioms ← collectAxioms n
    logInfo m!"DECL {n}\nFULL_SIGNATURE_AT {ci.type}\nCOLLECT_AXIOMS {axioms}"
  logInfo m!"DECLARATION_COUNT {selected.length}"
