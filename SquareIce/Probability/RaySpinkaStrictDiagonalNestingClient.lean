import SquareIce.Probability.RaySpinkaStrictDiagonalNesting
import SquareIce.Probability.RaySpinkaInitialLoopPosteriorClient

/-!
# Concrete source-loop client for strict nesting and the raw-list obstruction

The two declarations below act on the actual closed radius-six and radius-four
simple even diagonal loops used by the integrated initial-loop posterior.
Circuit disjointness follows from their exact essential levels. Strict
nesting then follows from the new planar proof, not from a lattice-radius
computation or an added strict-interior hypothesis. The same nonterminal
parent also certifies the raw-list obstruction, with no member imports.
-/

open scoped BigOperators

namespace SquareIce.RaySpinka.StrictNesting.Client

open SquareIce SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinka.SimpleDiagonalGeometry
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.InitialLoopPosterior
open SquareIce.RaySpinka.InitialLoopPosterior.Client
open SquareIce.RaySpinka.StrictNesting
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- The actual parent in the integrated radius-six initial experiment. -/
abbrev initialSixParent := initialParent closedSixGeometry outerSixAnchor
  outerSixAnchor_circuit outerSix_initialBoundaryCircuit sixConeInitialHeight

/-- Eligible exact levels force the two concrete source circuits to be
vertex-disjoint. -/
theorem closedSix_closedFour_circuits_disjoint :
    closedSixGeometry.circuit.Disjoint closedFourGeometry.circuit :=
  essentialChild_circuits_disjoint initialSixParent closedFourGeometry
    closedFour_child_initial

/-- **Concrete strict nesting.** Every vertex of the actual radius-six source
circuit is outside the radius-four fill.  The proof uses the new general
nested-simple-diagonal theorem on the same certified domains. -/
theorem closedSix_circuit_not_mem_closedFour_enclosed :
    ∀ z ∈ closedSixGeometry.circuit, z ∉ closedFourGeometry.enclosed := by
  have hsub : closedFourGeometry.enclosed ⊆ closedSixGeometry.enclosed :=
    closedFour_child_initial.1
  have hout := outer_circuit_not_mem_inner_enclosed closedSixGeometry
    closedFourGeometry closedSix_simpleDiagonalLoop closedFour_simpleDiagonalLoop
    hsub closedSix_closedFour_circuits_disjoint
  exact hout

/-- The same strict fact on the literal recertified `interiorRoot`, preserving
its actual ambient height and exact initial law data. -/
theorem initialSixParent_circuit_not_mem_closedFour_enclosed :
    ∀ z ∈ initialSixParent.certificate.circuit,
      z ∉ closedFourGeometry.enclosed := by
  have hPs : SimpleDiagonalLoop (shape initialSixParent.certificate) :=
    { even := closedSix_simpleDiagonalLoop.even,
      chain := closedSix_simpleDiagonalLoop.chain,
      closed := closedSix_simpleDiagonalLoop.closed,
      simple := closedSix_simpleDiagonalLoop.simple,
      nontrivial := closedSix_simpleDiagonalLoop.nontrivial }
  exact essentialChild_parent_circuit_not_mem_enclosed initialSixParent
    closedFourGeometry closedFour_child_initial hPs closedFour_simpleDiagonalLoop

/-- A concrete non-vacuous boundary point is fixed by every deeper resampling:
the radius-six anchor does not belong to the radius-four unexplored region. -/
theorem outerSixAnchor_not_mem_closedFour_enclosed_strict :
    outerSixAnchor.1 ∉ closedFourGeometry.enclosed :=
  closedSix_circuit_not_mem_closedFour_enclosed outerSixAnchor.1
    outerSixAnchor_circuit

end
end SquareIce.RaySpinka.StrictNesting.Client
