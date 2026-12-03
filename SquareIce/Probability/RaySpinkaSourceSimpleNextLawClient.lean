import SquareIce.Probability.RaySpinkaSourceSimpleNextLaw
import SquareIce.Probability.RaySpinkaSourceSimpleCatalogueClient

set_option maxHeartbeats 800000
set_option maxRecDepth 10000

/-!
# Executable source-simple stopped next-step client

This instantiates the general full next-state construction on the already
verified radius-six/radius-four revealed source law.  Its normalized interior
marginal is a literal uniform `InteriorExtension` law, and its full state is
computed by the source-simple selector rather than by a supplied splice
candidate.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.SourceSimpleRecursion.NextLaw.Client

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.InitialLoopPosterior
open SquareIce.RaySpinka.InitialLoopPosterior.Client
open SquareIce.RaySpinka.SimpleDiagonalGeometry
open SquareIce.RaySpinka.SourceSimpleCatalogue
open SquareIce.RaySpinka.SourceSimpleRecursion
open SquareIce.RaySpinka.SourceSimpleRecursion.NextLaw
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Zero-height finite carrier transported from the verified level-two child. -/
local instance sixZeroChildFintype :
    Fintype (InteriorExtension closedFourGeometry closedFourAnchor 0) := by
  classical
  exact Fintype.ofEquiv SixChildInterior (interiorNormalizeEquiv closedFourGeometry
    closedFourAnchor (childLevel closedSixGeometry closedFourGeometry zero_even
      (initialInteriorEquiv closedSixGeometry outerSixAnchor outerSixAnchor_circuit
        outerSix_initialBoundaryCircuit sixConeInitialHeight) closedFour_child_initial))

local instance sixZeroChildNonempty :
    Nonempty (InteriorExtension closedFourGeometry closedFourAnchor 0) := by
  classical
  exact Nonempty.map (interiorNormalizeEquiv closedFourGeometry closedFourAnchor
    (childLevel closedSixGeometry closedFourGeometry zero_even
      (initialInteriorEquiv closedSixGeometry outerSixAnchor outerSixAnchor_circuit
        outerSix_initialBoundaryCircuit sixConeInitialHeight) closedFour_child_initial))
    inferInstance

/-- The actual stopped next state on the full radius-four observation fibre. -/
noncomputable def sixStoppedNextStateLaw :
    PMF (ShiftedCurrentWithInterior closedFourGeometry closedFourAnchor) :=
  stoppedNextStateLaw closedSixGeometry closedFourGeometry outerSixAnchor
    outerSixAnchor_circuit outerSix_initialBoundaryCircuit sixConeInitialHeight
    closedFour_child_initial closedFourAnchor closedFourAnchor_circuit
    outerSixAnchor_not_mem_closedFour outerSix_circuit_avoids_closedFour
    closedFour_revealedFiberStable closedFour_simpleDiagonalLoop

/-- Every realized next state is the source-simple selector's `some` output. -/
theorem sixStoppedNextState_selector (h : SixRevealedFiber) :
    sourceSimpleNext? (initialSourceCurrent closedSixGeometry outerSixAnchor
      outerSixAnchor_circuit outerSix_initialBoundaryCircuit h.1) =
    some (stoppedNextStateOnRevealedFiber closedSixGeometry closedFourGeometry
      outerSixAnchor outerSixAnchor_circuit outerSix_initialBoundaryCircuit
      sixConeInitialHeight closedFour_child_initial closedFourAnchor
      closedFourAnchor_circuit outerSixAnchor_not_mem_closedFour
      outerSix_circuit_avoids_closedFour closedFour_revealedFiberStable
      closedFour_simpleDiagonalLoop h).current := by
  exact sourceSimpleNext?_onRevealedFiber closedSixGeometry closedFourGeometry
    outerSixAnchor outerSixAnchor_circuit outerSix_initialBoundaryCircuit
    sixConeInitialHeight closedFour_child_initial closedFourAnchor
    closedFourAnchor_circuit outerSixAnchor_not_mem_closedFour
    outerSix_circuit_avoids_closedFour closedFour_revealedFiberStable
    closedFour_simpleDiagonalLoop h

/-- Literal nonterminal next-step marginal on the actual source law. -/
theorem sixStoppedNextStateLaw_interior_eq_uniform :
    sixStoppedNextStateLaw.map ShiftedCurrentWithInterior.interior =
      interiorUniformLaw closedFourGeometry closedFourAnchor 0 := by
  exact stoppedNextStateLaw_interior_eq_uniform closedSixGeometry closedFourGeometry
    outerSixAnchor outerSixAnchor_circuit outerSix_initialBoundaryCircuit
    sixConeInitialHeight closedFour_child_initial closedFourAnchor
    closedFourAnchor_circuit outerSixAnchor_not_mem_closedFour
    outerSix_circuit_avoids_closedFour closedFour_revealedFiberStable
    closedFour_simpleDiagonalLoop

/-- The exact selected domain in every realized state is the radius-four
unexplored domain. -/
theorem sixStoppedNextState_domain (h : SixRevealedFiber) :
    (stoppedNextStateOnRevealedFiber closedSixGeometry closedFourGeometry
      outerSixAnchor outerSixAnchor_circuit outerSix_initialBoundaryCircuit
      sixConeInitialHeight closedFour_child_initial closedFourAnchor
      closedFourAnchor_circuit outerSixAnchor_not_mem_closedFour
      outerSix_circuit_avoids_closedFour closedFour_revealedFiberStable
      closedFour_simpleDiagonalLoop h).current.root.certificate.enclosed =
        diamond 4 :=
  (stoppedNextStateOnRevealedFiber closedSixGeometry closedFourGeometry
    outerSixAnchor outerSixAnchor_circuit outerSix_initialBoundaryCircuit
    sixConeInitialHeight closedFour_child_initial closedFourAnchor
    closedFourAnchor_circuit outerSixAnchor_not_mem_closedFour
    outerSix_circuit_avoids_closedFour closedFour_revealedFiberStable
    closedFour_simpleDiagonalLoop h).domain

end
end SquareIce.RaySpinka.SourceSimpleRecursion.NextLaw.Client
