import SquareIce.Probability.RaySpinkaAdaptiveConditionalLaw
import SquareIce.Probability.RaySpinkaSourceSimpleNextLawClient

set_option warningAsError true
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

/-!
# Literal radius-six/radius-four conditional disintegration client

This is a downstream client of `stoppedConditionalObservationLaw_eq_product`
on the actual stopped next-state law from the verified source client.  It also
checks allowed-interior stability with the concrete raw-outermost certificate.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.AdaptiveConditionalLaw.Client

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.InitialLoopPosterior
open SquareIce.RaySpinka.InitialLoopPosterior.Client
open SquareIce.RaySpinka.SimpleDiagonalGeometry
open SquareIce.RaySpinka.SourceSimpleCatalogue
open SquareIce.RaySpinka.SourceSimpleCatalogue.Client
open SquareIce.RaySpinka.SourceSimpleRecursion
open SquareIce.RaySpinka.SourceSimpleRecursion.NextLaw
open SquareIce.RaySpinka.SourceSimpleRecursion.NextLaw.Client
open SquareIce.RaySpinka.PairedAdaptiveRecursion
open SquareIce.RaySpinka.AdaptiveConditionalLaw
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Finite zero-boundary radius-four interior, transported from the literal
child fibre used by the stopped next-state client. -/
noncomputable instance fourConditionalZeroInteriorFintype :
    Fintype (InteriorExtension closedFourGeometry closedFourAnchor 0) := by
  classical
  exact Fintype.ofEquiv SixChildInterior (interiorNormalizeEquiv closedFourGeometry
    closedFourAnchor (childLevel closedSixGeometry closedFourGeometry zero_even
      (initialInteriorEquiv closedSixGeometry outerSixAnchor outerSixAnchor_circuit
        outerSix_initialBoundaryCircuit sixConeInitialHeight) closedFour_child_initial))

/-- Nonemptiness uses the same normalization equivalence as the existing
uniform-law theorem, rather than a witness in a different boundary fibre. -/
noncomputable instance fourConditionalZeroInteriorNonempty :
    Nonempty (InteriorExtension closedFourGeometry closedFourAnchor 0) := by
  classical
  exact Nonempty.map (interiorNormalizeEquiv closedFourGeometry
    closedFourAnchor (childLevel closedSixGeometry closedFourGeometry zero_even
      (initialInteriorEquiv closedSixGeometry outerSixAnchor outerSixAnchor_circuit
        outerSix_initialBoundaryCircuit sixConeInitialHeight) closedFour_child_initial))
    inferInstance

/-- The fixed normalized complement revealed by the actual radius-four stop. -/
noncomputable def sixConditionalReferenceExterior :
    {z : ℤ × ℤ // z ∉ closedFourGeometry.enclosed} → ℤ :=
  stoppedReferenceExterior closedSixGeometry closedFourGeometry outerSixAnchor
    outerSixAnchor_circuit outerSix_initialBoundaryCircuit sixConeInitialHeight
    closedFour_child_initial

/-- Joint retained-history/unexplored-interior law of the actual stopped next
state.  Its first coordinate is the full complement of the radius-four domain. -/
noncomputable def sixConditionalObservationLaw :
    PMF (({z : ℤ × ℤ // z ∉ closedFourGeometry.enclosed} → ℤ) ×
      InteriorExtension closedFourGeometry closedFourAnchor 0) :=
  sixStoppedNextStateLaw.map
    (fun s => (retainedExterior closedFourGeometry closedFourAnchor s, s.interior))

/-- Literal product disintegration on the actual source law. -/
theorem sixConditionalObservationLaw_eq_product :
    sixConditionalObservationLaw =
      pmfProduct (PMF.pure sixConditionalReferenceExterior)
        (interiorUniformLaw closedFourGeometry closedFourAnchor 0) := by
  exact stoppedConditionalObservationLaw_eq_product closedSixGeometry
    closedFourGeometry outerSixAnchor outerSixAnchor_circuit
    outerSix_initialBoundaryCircuit sixConeInitialHeight closedFour_child_initial
    closedFourAnchor closedFourAnchor_circuit outerSixAnchor_not_mem_closedFour
    outerSix_circuit_avoids_closedFour closedFour_revealedFiberStable
    closedFour_simpleDiagonalLoop

/-- The marginal on the full retained radius-four complement is exactly the
fixed observed exterior. -/
@[simp] theorem sixConditionalObservationLaw_map_exterior :
    sixConditionalObservationLaw.map Prod.fst =
      PMF.pure sixConditionalReferenceExterior := by
  rw [sixConditionalObservationLaw_eq_product, pmfProduct_map_fst]

/-- The fresh zero-boundary radius-four interior has the literal uniform law. -/
@[simp] theorem sixConditionalObservationLaw_map_interior :
    sixConditionalObservationLaw.map Prod.snd =
      interiorUniformLaw closedFourGeometry closedFourAnchor 0 := by
  rw [sixConditionalObservationLaw_eq_product, pmfProduct_map_snd]

/-- Every actual stopped sample has the shifted-height splice determined by
those two coordinates. -/
theorem sixStoppedNextState_currentHeight_eq_splice (h : SixRevealedFiber)
    (z : ℤ × ℤ) :
    (stoppedNextStateOnRevealedFiber closedSixGeometry closedFourGeometry
      outerSixAnchor outerSixAnchor_circuit outerSix_initialBoundaryCircuit
      sixConeInitialHeight closedFour_child_initial closedFourAnchor
      closedFourAnchor_circuit outerSixAnchor_not_mem_closedFour
      outerSix_circuit_avoids_closedFour closedFour_revealedFiberStable
      closedFour_simpleDiagonalLoop h).current.currentHeight z =
    if hz : z ∈ closedFourGeometry.enclosed then
      (stoppedNextStateOnRevealedFiber closedSixGeometry closedFourGeometry
        outerSixAnchor outerSixAnchor_circuit outerSix_initialBoundaryCircuit
        sixConeInitialHeight closedFour_child_initial closedFourAnchor
        closedFourAnchor_circuit outerSixAnchor_not_mem_closedFour
        outerSix_circuit_avoids_closedFour closedFour_revealedFiberStable
        closedFour_simpleDiagonalLoop h).interior.1.1 ⟨z, hz⟩
    else sixConditionalReferenceExterior ⟨z, hz⟩ := by
  exact stoppedNextState_currentHeight_eq_splice closedSixGeometry
    closedFourGeometry outerSixAnchor outerSixAnchor_circuit
    outerSix_initialBoundaryCircuit sixConeInitialHeight closedFour_child_initial
    closedFourAnchor closedFourAnchor_circuit outerSixAnchor_not_mem_closedFour
    outerSix_circuit_avoids_closedFour closedFour_revealedFiberStable
    closedFour_simpleDiagonalLoop h z

/-- Concrete allowed-interior stability: on every admissible radius-four shell
resampling, the radius-four circuit remains source-simple outermost at level
two. -/
theorem closedFour_sourceSimpleObservation_stable
    (h : ShellFiber closedSixGeometry closedFourGeometry outerSixAnchor
      0 zero_even (initialInteriorEquiv closedSixGeometry outerSixAnchor
        outerSixAnchor_circuit outerSix_initialBoundaryCircuit sixConeInitialHeight)
      closedFour_child_initial) :
    SourceSimpleOutermostChild closedFourGeometry
        (interiorRoot closedSixGeometry outerSixAnchor 0 zero_even h.1) ∧
      circuitHeight closedFourGeometry (extendedHeight closedSixGeometry h.1) = 2 := by
  have hs := sourceSimpleObservation_stable_of_allowedInteriorResampling
    closedSixGeometry closedFourGeometry outerSixAnchor
    (initialInteriorEquiv closedSixGeometry outerSixAnchor outerSixAnchor_circuit
      outerSix_initialBoundaryCircuit sixConeInitialHeight)
    closedFour_initial_rawOutermost closedFour_simpleDiagonalLoop h
  exact ⟨hs.1, hs.2.trans closedFour_circuitHeight_reference⟩

end
end SquareIce.RaySpinka.AdaptiveConditionalLaw.Client
