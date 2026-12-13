import SquareIce.Components.Geometry.ExternalBoundaryNesting
import SquareIce.Components.Geometry.NestedTent

/-!
# Nested agreement circuits with opposite signs

For the radial height in `NestedTent`, we identify the two agreement
circuits of radii four and six. We check that the two component potentials
are nonzero at the same odd face and compute the spins on both circuits.
-/

open scoped BigOperators ENNReal Topology
open Finset MeasureTheory ProbabilityTheory Filter Classical

namespace SquareIce
namespace NestedTent

open Components ComponentBandBridge InfiniteVolume

/-- The selected-face diamond of Manhattan radius four, closed by repeating
its first vertex. -/
def innerExternalCircuit : List Lattice :=
  [(4,0),(3,1),(2,2),(1,3),(0,4),(-1,3),(-2,2),(-3,1),(-4,0),
    (-3,-1),(-2,-2),(-1,-3),(0,-4),(1,-3),(2,-2),(3,-1),(4,0)]

/-- The selected-face diamond of Manhattan radius six. -/
def childExternalCircuit : List Lattice :=
  [(6,0),(5,1),(4,2),(3,3),(2,4),(1,5),(0,6),(-1,5),(-2,4),(-3,3),
    (-4,2),(-5,1),(-6,0),(-5,-1),(-4,-2),(-3,-3),(-2,-4),(-1,-5),
    (0,-6),(1,-5),(2,-4),(3,-3),(4,-2),(5,-1),(6,0)]

/-- The radius-four diamond is an actual selected-spin-positive agreement
circuit of the radial full-plane height. -/
theorem signedCircuit_innerExternalCircuit :
    SignedAgreementCircuit height 1 innerExternalCircuit := by
  norm_num [SignedAgreementCircuit, SignedAgreementPath, innerExternalCircuit,
    AgreementDiagonal, height, profile, radius, evenSpin, signPow,
    DiagonalAdjacent, EvenFace, Int.even_iff]

/-- The radius-six diamond is an actual selected-spin-negative agreement
circuit of the radial full-plane height. -/
theorem signedCircuit_childExternalCircuit :
    SignedAgreementCircuit height (-1) childExternalCircuit := by
  norm_num [SignedAgreementCircuit, SignedAgreementPath, childExternalCircuit,
    AgreementDiagonal, height, profile, radius, evenSpin, signPow,
    DiagonalAdjacent, EvenFace, Int.even_iff]

/-- Opposite actual selected signs force disjoint circuit vertices. -/
theorem innerExternalCircuit_disjoint_childExternalCircuit :
    innerExternalCircuit.Disjoint childExternalCircuit :=
  disjoint_signedAgreementCircuit_one_neg_one
    signedCircuit_innerExternalCircuit signedCircuit_childExternalCircuit

/-- The radius-three component has nonzero actual potential at its odd seed. -/
theorem inner_active_at_seedInner :
    componentPotential height seedInner finite_inner seedInner ≠ 0 := by
  change componentPotential height seedInner finite_inner (3, 0) ≠ 0
  rw [potential_inner_axis.2.1]
  norm_num

/-- The radius-five component also has nonzero actual potential at the same
radius-three odd face. -/
theorem child_active_at_seedInner :
    componentPotential height seedChild finite_child seedInner ≠ 0 := by
  change componentPotential height seedChild finite_child (3, 0) ≠ 0
  rw [potential_child_axis.2.1]
  norm_num

/-- The two odd faces marking the nested components. -/
def pairSeed : Fin 2 → Lattice := ![seedInner, seedChild]

lemma pairFinite (i : Fin 2) :
    (complementComponent height (pairSeed i)).Finite := by
  fin_cases i
  · exact finite_inner
  · exact finite_child

/-- The spins at the first vertices of the two circuits are opposite. -/
theorem externalCircuit_signs :
    evenSpin height (4, 0) = 1 ∧ evenSpin height (6, 0) = -1 :=
  parent_child_exterior_sign_alternation

end NestedTent
end SquareIce
