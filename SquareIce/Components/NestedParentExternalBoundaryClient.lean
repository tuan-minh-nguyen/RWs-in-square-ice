import SquareIce.Components.NestedParentExternalBoundary

/-!
# Nonempty nested parent/external-boundary client

This client keeps the source-simple signed circuits, physical component
nondegeneracy, actual Jordan parent order, exterior sign reversal, and oriented
potential values on one common face.  It is a deterministic finite test family,
not a construction of the full-plane E4 interface.
-/

open scoped BigOperators Topology
open Set Filter Classical

namespace SquareIce
namespace NestedParentExternalBoundary

/-- A nonempty, source-simple, genuinely nested physical-component family.
Both agreement circuits are actual, their physical components are disjoint,
both affect the inner face, and the consecutive exterior signs reverse. -/
theorem nonempty_nested_parent_externalBoundary_family :
    SignedAgreementCircuit NestedTent.height 1 NestedTent.innerExternalCircuit ∧
    SignedAgreementCircuit NestedTent.height (-1) NestedTent.childExternalCircuit ∧
    Disjoint (complementComponent NestedTent.height NestedTent.seedInner)
      (complementComponent NestedTent.height NestedTent.seedChild) ∧
    actualNestedGeometry.ConsecutiveAt NestedTent.seedInner 0 1 ∧
    actualNestedGeometry.boundarySign 1 = -actualNestedGeometry.boundarySign 0 ∧
    innerPaperPotential (3, 0) = 1 ∧ childPaperPotential (3, 0) = 2 := by
  refine ⟨NestedTent.signedCircuit_innerExternalCircuit,
    NestedTent.signedCircuit_childExternalCircuit, NestedTent.inner_child_disjoint,
    actualNestedGeometry_consecutive_and_sign_reversal.1,
    actualNestedGeometry_consecutive_and_sign_reversal.2,
    innerPaperPotential_axis.2.1, childPaperPotential_axis.2.1⟩

/-- A numerical check of `potential.dif` at the child seed. -/
theorem child_source_potential_dif_at_seed :
    NestedTent.height NestedTent.seedChild -
        uncenteredComponentFlip NestedTent.height NestedTent.seedChild
          NestedTent.finite_child NestedTent.seedChild = 2 ∧
      childPaperPotential NestedTent.seedChild = 1 := by
  rw [child_source_potential_dif]
  change 2 * childPaperPotential (5, 0) = 2 ∧ childPaperPotential (5, 0) = 1
  rw [childPaperPotential_axis.2.2.2.1]
  norm_num

/-- The origin-normalized form at the child seed retains `χ(0)=2`. -/
theorem child_normalized_potential_dif_at_seed :
    NestedTent.height NestedTent.seedChild -
        componentFlip NestedTent.height NestedTent.seedChild NestedTent.finite_child
          NestedTent.seedChild = -2 := by
  rw [child_normalized_potential_dif]
  change 2 * (childPaperPotential (5, 0) - childPaperPotential 0) = -2
  rw [childPaperPotential_axis.2.2.2.1]
  have hzero : (0 : ℤ × ℤ) = (0, 0) := by ext <;> norm_num
  rw [hzero, childPaperPotential_axis.1]
  norm_num

end NestedParentExternalBoundary
end SquareIce
