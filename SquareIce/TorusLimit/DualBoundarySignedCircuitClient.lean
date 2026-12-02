import SquareIce.TorusLimit.DualBoundarySignedCircuit
import SquareIce.TorusLimit.PlanarExternalBoundaryLocality
import SquareIce.TorusLimit.PlanarExternalBoundaryRadiusThreeIdentification

/-! # An actual exterior client of the dual-cycle circuit conversion

The radius-three radius-four outer cycle has already been identified with the
literal planar external boundary.  Here it is promoted from a graph walk to a
native signed agreement circuit and hence to a simple Jordan polygon.  The
inner interface remains a hole and is not classified as external.
-/

set_option warningAsError true

open Set
namespace SquareIce.TorusLimit

open InfiniteVolume
open FiniteParentExternalBoundary

/-- The radius-three physical component on the canonical bounded-component
index. -/
def radiusThreeBoundedOddComponent : BoundedOddComponent NestedTent.height :=
  BoundedOddComponent.ofSeed NestedTent.seedInner NestedTent.oddFace_seedInner
    NestedTent.finite_inner

/-- The actual outer graph cycle is an ordered native signed agreement circuit
on that bounded-component index. -/
theorem radiusThreeOuterCycle_signedAgreementCircuit :
    SignedAgreementCircuit NestedTent.height (evenSpin NestedTent.height (4, 0))
      radiusThreeOuterCycle.support := by
  exact signedAgreementCircuit_support_of_dualBoundaryCycle
    radiusThreeBoundedOddComponent radiusThreeOuterCycle_isCycle

/-- Its external sign is the literal positive exterior sign already carried by
the radius-four circuit. -/
theorem radiusThreeOuterCycle_rootSign : evenSpin NestedTent.height (4, 0) = 1 := by
  norm_num [evenSpin, signPow, NestedTent.height, NestedTent.profile, NestedTent.radius]

/-- The external sign in the previous theorem can therefore be written `1`
without introducing a separate sign assignment. -/
theorem radiusThreeOuterCycle_signedAgreementCircuit_positive :
    SignedAgreementCircuit NestedTent.height 1 radiusThreeOuterCycle.support := by
  rw [← radiusThreeOuterCycle_rootSign]
  exact radiusThreeOuterCycle_signedAgreementCircuit

/-- Every oriented edge of that native circuit belongs to the literal planar
external boundary.  This uses the established annulus/exterior identification,
not the general (and still open) claim that every dual-interface cycle is
external. -/
theorem radiusThreeOuterCycle_edges_mem_planarExternalBoundary {u z : Lattice}
    (he : s(u, z) ∈ radiusThreeOuterCycle.edges) :
    (u, z) ∈ planarExternalBoundaryEdges NestedTent.height
      (connectedComponentIn (embeddedAgreementEdges NestedTent.height)ᶜ
        (Pick.toReal NestedTent.seedInner)) :=
  (radiusThree_externalBoundaryCircuit_unique radiusThreeOuterCycle_isCycle).mp he

/-- The same native circuit is immediately a simple Jordan polygon, the
carrier consumed by the finite-parent geometry. -/
theorem radiusThreeOuterCycle_agreementCircuitPolygon_isSimple :
    (agreementCircuitPolygon radiusThreeOuterCycle_signedAgreementCircuit_positive).IsSimple :=
  agreementCircuitPolygon_isSimple radiusThreeOuterCycle_signedAgreementCircuit_positive


/-- The radius-one external circuit is a concrete certified external boundary
in the sense of the finite-record theorem. -/
theorem innermost_certifiedPlanarExternalBoundary :
    CertifiedPlanarExternalBoundary NestedTent.height innermostSeed (-1)
      innermostExternalCircuit 0 3 innermostOrientedExternalEdges := by
  refine ⟨signedCircuit_innermostExternalCircuit, ?_, innermost_seed_mem_jordan, ?_⟩
  · norm_num [CircuitInAnnulus, innermostExternalCircuit, centeredFaceBox,
      latticeRadius, innermostSeed]
  · exact innermost_planarExternalBoundaryEdges_eq_oriented

/-- The exact radius-one external-boundary cylinder is therefore measurable
in the arrow environment. -/
theorem measurableSet_innermost_certifiedPlanarExternalBoundary :
    MeasurableSet {ω : Environment | CertifiedPlanarExternalBoundary
      (normalizedHeight ω) innermostSeed (-1) innermostExternalCircuit 0 3
        innermostOrientedExternalEdges} :=
  measurableSet_certifiedPlanarExternalBoundary innermostSeed oddFace_innermostSeed
    (-1) innermostExternalCircuit 0 3 innermostOrientedExternalEdges

end SquareIce.TorusLimit
