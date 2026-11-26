import SquareIce.Probability.RaySpinkaSourceLoopCatalogueObstruction
import SquareIce.Probability.RaySpinkaInitialLoopPosteriorClient

/-!
# Actual initial-parent instance of the raw-list catalogue obstruction

The existing radius-six/radius-four client supplies a genuine simple source
loop which is eligible and outermost for the actual initial parent.  This file
checks that its duplicated representative remains eligible but is not simple,
and that the old outermost shell nevertheless cannot coexist with
`SimpleDiagonalChildrenOnly` in the current raw-list encoding.
-/

namespace SquareIce.RaySpinka.SourceLoopCatalogueObstruction.Client

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.InitialLoopPosterior
open SquareIce.RaySpinka.InitialLoopPosterior.Client
open SquareIce.RaySpinka.SimpleDiagonalGeometry
open SquareIce.RaySpinka.SourceLoopCatalogueObstruction

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- The duplicated radius-four circuit is still an exact level-two eligible
child of the actual initial alternating-law parent. -/
theorem duplicated_closedFour_initial_eligible :
    EssentialChildGeometry (duplicateHeadGeometry closedFourGeometry)
      (initialParent closedSixGeometry outerSixAnchor outerSixAnchor_circuit
        outerSix_initialBoundaryCircuit sixConeInitialHeight) :=
  duplicateHead_eligible closedFour_child_initial

/-- That eligible representative is genuinely outside the source simple-loop
class, although its geometric fill and all probability-bearing heights are
unchanged. -/
theorem duplicated_closedFour_not_simpleDiagonalLoop :
    ¬ SimpleDiagonalLoop (duplicateHeadGeometry closedFourGeometry) :=
  not_simpleDiagonalLoop_duplicateHead closedFour_simpleDiagonalLoop

/-- The actual initial radius-four reference is source outermost already,
using the independently proved concrete fibre-stability theorem on its own
reference shell. -/
theorem closedFour_initial_sourceOutermost :
    SourceOutermostChild closedFourGeometry
      (initialParent closedSixGeometry outerSixAnchor outerSixAnchor_circuit
        outerSix_initialBoundaryCircuit sixConeInitialHeight) :=
  sourceOutermostChild_of_revealedFiberStable _ _ _ _ _ _ _
    closedFour_revealedFiberStable

/-- The actual initial parent does not stop: its domain-complete selector
cannot be `none`, since the radius-four child is eligible. -/
theorem closedFour_initial_genuineOutermost_ne_none :
    genuineOutermostEssentialGeometry?
      (initialParent closedSixGeometry outerSixAnchor outerSixAnchor_circuit
        outerSix_initialBoundaryCircuit sixConeInitialHeight) ≠ none := by
  intro hnone
  exact (genuineOutermostEssentialGeometry?_none_iff _).mp hnone
    closedFourGeometry closedFour_child_initial

/-- The precise non-vacuous obstruction at the actual source client: an old
outermost child and a non-stopping genuine selector coexist, but the existing
raw-list `SimpleDiagonalChildrenOnly` predicate is false. -/
theorem closedFour_initial_faithful_obstruction :
    SourceOutermostChild closedFourGeometry
      (initialParent closedSixGeometry outerSixAnchor outerSixAnchor_circuit
        outerSix_initialBoundaryCircuit sixConeInitialHeight) ∧
    genuineOutermostEssentialGeometry?
      (initialParent closedSixGeometry outerSixAnchor outerSixAnchor_circuit
        outerSix_initialBoundaryCircuit sixConeInitialHeight) ≠ none ∧
    ¬ SimpleDiagonalChildrenOnly
      (initialParent closedSixGeometry outerSixAnchor outerSixAnchor_circuit
        outerSix_initialBoundaryCircuit sixConeInitialHeight) := by
  exact ⟨closedFour_initial_sourceOutermost,
    closedFour_initial_genuineOutermost_ne_none,
    not_simpleDiagonalChildrenOnly_of_eligible closedFour_child_initial⟩

end
end SquareIce.RaySpinka.SourceLoopCatalogueObstruction.Client
