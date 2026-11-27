import SquareIce.Components.FiniteParentExternalBoundaryTriple
import SquareIce.Components.ActualProtectiveCircuitOrientationClient

/-!
# Nonempty actual client of finite source-simple parenthood

The actual ice environment of `NestedTent.height` belongs to the measurable
three-circuit event.  The example has three pairwise-disjoint physical
components, two computed immediate-parent edges, alternating signs and
nonzero raw origin gauge.  It is a deterministic finite construction, not a
positive-probability or infinite-plane E4 assertion.
-/

open scoped BigOperators Topology
open Set Filter Classical

namespace SquareIce
namespace FiniteParentExternalBoundary

open Components ComponentBandBridge InfiniteVolume
open NestedParentExternalBoundary

noncomputable section

/-- An actual full-plane ice environment realizing the three-circuit record. -/
noncomputable def actualTripleEnvironment : Environment :=
  ActualProtectiveCircuitOrientationClient.nestedTentEnvironment

@[simp] theorem normalizedHeight_actualTripleEnvironment :
    normalizedHeight actualTripleEnvironment = NestedTent.height := by
  exact ActualProtectiveCircuitOrientationClient.normalizedHeight_nestedTentEnvironment

/-- The computed radial circuits are literal circuits of this real environment. -/
theorem actualTripleEnvironment_mem_circuitEvent :
    actualTripleEnvironment ∈ tripleCircuitEvent := by
  change SignedAgreementCircuit (normalizedHeight actualTripleEnvironment) (-1)
      innermostExternalCircuit ∧
    SignedAgreementCircuit (normalizedHeight actualTripleEnvironment) 1
      NestedTent.innerExternalCircuit ∧
    SignedAgreementCircuit (normalizedHeight actualTripleEnvironment) (-1)
      NestedTent.childExternalCircuit
  rw [normalizedHeight_actualTripleEnvironment]
  exact ⟨signedCircuit_innermostExternalCircuit,
    NestedTent.signedCircuit_innerExternalCircuit,
    NestedTent.signedCircuit_childExternalCircuit⟩

/-- The fixed finite circuit record is therefore nonempty, in addition to
being arrow-cylinder measurable. -/
theorem tripleCircuitEvent_nonempty : tripleCircuitEvent.Nonempty :=
  ⟨actualTripleEnvironment, actualTripleEnvironment_mem_circuitEvent⟩

lemma radius_eq_one_of_mem_innermost {z : Lattice}
    (hz : z ∈ complementComponent NestedTent.height innermostSeed) :
    NestedTent.radius z = 1 := by
  calc
    NestedTent.radius z = NestedTent.radius innermostSeed :=
      NestedTent.radius_eq_of_mem_complementComponent hz
    _ = 1 := by norm_num [NestedTent.radius, innermostSeed]

theorem innermost_inner_disjoint :
    Disjoint (complementComponent NestedTent.height innermostSeed)
      (complementComponent NestedTent.height NestedTent.seedInner) := by
  rw [Set.disjoint_left]
  intro z hz0 hz1
  have h0 := radius_eq_one_of_mem_innermost hz0
  have h1 := NestedTent.mem_inner_of_radius_three hz1
  omega

theorem innermost_child_disjoint :
    Disjoint (complementComponent NestedTent.height innermostSeed)
      (complementComponent NestedTent.height NestedTent.seedChild) := by
  rw [Set.disjoint_left]
  intro z hz0 hz1
  have h0 := radius_eq_one_of_mem_innermost hz0
  have h1 := NestedTent.mem_child_of_radius_five hz1
  omega

/-- The three marked agreement components are genuinely pairwise disjoint. -/
theorem triple_components_pairwise_disjoint {c d : Fin 3} (hcd : c ≠ d) :
    Disjoint (complementComponent NestedTent.height (tripleSeed c))
      (complementComponent NestedTent.height (tripleSeed d)) := by
  fin_cases c <;> fin_cases d
  · exact False.elim (hcd rfl)
  · exact innermost_inner_disjoint
  · exact innermost_child_disjoint
  · exact innermost_inner_disjoint.symm
  · exact False.elim (hcd rfl)
  · exact NestedTent.inner_child_disjoint
  · exact innermost_child_disjoint.symm
  · exact NestedTent.inner_child_disjoint.symm
  · exact False.elim (hcd rfl)

/-- One joined nonvacuity statement: a real environment, three claimed active
potentials, both actual parent evaluations and the sign chain. -/
theorem nonempty_three_parent_client :
    actualTripleEnvironment ∈ tripleCircuitEvent ∧
      MeasurableSet tripleCircuitEvent ∧
      (∀ i, tripleGeometry.Active i innermostSeed) ∧
      (∀ i, tripleGeometry.toAmbient innermostSeed ∈ tripleGeometry.interior i) ∧
      finiteParentEntry tripleGeometry innermostSeed tripleNestingInput 0 tripleCard_zero = 1 ∧
      finiteParentEntry tripleGeometry innermostSeed tripleNestingInput 1 tripleCard_one = 2 ∧
      tripleGeometry.boundarySign 1 = -tripleGeometry.boundarySign 0 ∧
      tripleGeometry.boundarySign 2 = -tripleGeometry.boundarySign 1 := by
  exact ⟨actualTripleEnvironment_mem_circuitEvent, measurableSet_tripleCircuitEvent,
    tripleActive, tripleCommonFace_mem_interior, triple_parent_zero, triple_parent_one,
    triple_parent_signs⟩

/-- The same client also records the exact raw-versus-normalized gauge values;
these do not silently rename the uncentred source potential. -/
theorem nonzero_gauge_client :
    innermostPaperPotential (0, 0) = 2 ∧
      innermostPaperPotential (1, 0) = 1 ∧
      innermostPaperPotential (2, 0) = 0 ∧
      uncenteredComponentFlip NestedTent.height innermostSeed finite_innermost 0 -
        NestedTent.height 0 = 4 ∧
      componentFlip NestedTent.height innermostSeed finite_innermost 0 -
        NestedTent.height 0 = 0 ∧
      componentFlip NestedTent.height innermostSeed finite_innermost (2, 0) -
        NestedTent.height (2, 0) = -4 := by
  exact ⟨innermostPaperPotential_axis.1, innermostPaperPotential_axis.2.1,
    innermostPaperPotential_axis.2.2, innermost_origin_gauge.1,
    innermost_origin_gauge.2, innermost_normalized_at_two⟩

end
end FiniteParentExternalBoundary
end SquareIce
