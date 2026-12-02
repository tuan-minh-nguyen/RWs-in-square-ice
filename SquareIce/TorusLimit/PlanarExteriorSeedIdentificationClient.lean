import SquareIce.TorusLimit.PlanarExteriorSeedIdentification
import SquareIce.TorusLimit.ExteriorBoundarySeedMeasurability

/-! # Finite-record and potential clients of the planar exterior seed -/

set_option warningAsError true
set_option maxHeartbeats 2000000

open Set
namespace SquareIce.TorusLimit

open InfiniteVolume ComponentBandBridge

/-- A rooted finite component together with an exterior interface whose
outside cell is genuinely unbounded and whose even edge is externally visible
in the recovered planar component. -/
def RootedPlanarExternalInterfaceCertificate (h : Lattice → ℤ) (seed : Lattice)
    (hs : OddFace seed) : Prop :=
  ∃ hC : (complementComponent h seed).Finite,
    ∃ S : ExteriorInterfaceSeed (BoundedOddComponent.ofSeed seed hs hC),
      Pick.toReal S.w ∈ (filledPlanarRegion
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ
          (Pick.toReal (BoundedOddComponent.ofSeed seed hs hC).representative)))ᶜ ∧
      (S.u, S.z) ∈ planarExternalBoundaryEdges h
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ
          (Pick.toReal (BoundedOddComponent.ofSeed seed hs hC).representative))

/-- The strengthened planar certificate exists on exactly the literal finite
component event. -/
theorem rootedPlanarExternalInterfaceCertificate_iff_finite
    (h : Lattice → ℤ) (seed : Lattice) (hs : OddFace seed) :
    RootedPlanarExternalInterfaceCertificate h seed hs ↔
      (complementComponent h seed).Finite := by
  constructor
  · rintro ⟨hC, _S, _hwU, _he⟩
    exact hC
  · intro hC
    obtain ⟨S, hwU, he⟩ := exists_planarExternalInterfaceSeed_boundedOddComponent
      (BoundedOddComponent.ofSeed seed hs hC)
    exact ⟨hC, S, hwU, he⟩

/-- Consequently the genuinely planar external-interface event is
arrow-cylinder measurable on the same finite record as component finiteness. -/
theorem measurableSet_rootedPlanarExternalInterfaceCertificate
    (seed : Lattice) (hs : OddFace seed) :
    MeasurableSet {ω : Environment |
      RootedPlanarExternalInterfaceCertificate (normalizedHeight ω) seed hs} := by
  have heq : {ω : Environment |
      RootedPlanarExternalInterfaceCertificate (normalizedHeight ω) seed hs} =
      {ω : Environment | FiniteComponentAt seed ω} := by
    ext ω
    exact rootedPlanarExternalInterfaceCertificate_iff_finite
      (normalizedHeight ω) seed hs
  rw [heq]
  exact measurableSet_finiteComponentAt seed

/-- The rooted certificate has a native nonconstant potential consumer with
all geometry reconstructed on the same seed. -/
theorem rooted_planar_exterior_potential_reconstruction
    (h : Lattice → ℤ) (seed : Lattice) (hs : OddFace seed)
    (hcert : RootedPlanarExternalInterfaceCertificate h seed hs) :
    ∃ hC : (complementComponent h seed).Finite,
      ∃ S : ExteriorInterfaceSeed (BoundedOddComponent.ofSeed seed hs hC),
        (S.u, S.z) ∈ planarExternalBoundaryEdges h
          (connectedComponentIn (embeddedAgreementEdges h)ᶜ
            (Pick.toReal (BoundedOddComponent.ofSeed seed hs hC).representative)) ∧
        (dualBoundaryGraph (complementComponent h seed)).Adj S.u S.z ∧
        componentPotential h seed hC S.u = 0 ∧
        componentPotential h seed hC S.z = 0 ∧
        S.v ∈ complementComponent h seed ∧
        componentPotential h seed hC S.v = evenSpin h S.u ∧
        componentPotential h seed hC S.v ≠ 0 := by
  obtain ⟨hC, S, _hwU, he⟩ := hcert
  refine ⟨hC, S, he, S.graphAdj, ?_, ?_, S.inside, ?_, ?_⟩
  · simpa only [BoundedOddComponent.potential_ofSeed] using S.potential_u
  · simpa only [BoundedOddComponent.potential_ofSeed] using S.potential_z
  · simpa only [BoundedOddComponent.potential_ofSeed] using S.potential_v
  · have hn : (BoundedOddComponent.ofSeed seed hs hC).potential S.v ≠ 0 :=
      S.potential_v_ne_zero
    simpa only [BoundedOddComponent.potential_ofSeed] using hn

end SquareIce.TorusLimit
