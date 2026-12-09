import SquareIce.Probability.DKKLMSquareEnclosure
import SquareIce.TorusLimit.E8PlanarHeightFibre
import SquareIce.TorusLimit.ScarFreeHomogeneousPolar
import SquareIce.TorusLimit.E8GeometricCircuitComparison

set_option autoImplicit false

/-! # The canonical square as a periodic domain -/

open SquareIce Environment.Torus Set

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

open InfiniteVolume TorusLimit TorusLimit.DKKLMAuxiliary TorusLimit.DKKLMPolarExplored
open TorusLimit.DKKLMAuxiliary.GeometricPartialCircuit

/-- A canonical even square strictly inside the fundamental square gives a
periodic domain with the same interior faces. -/
theorem exists_squareEvenBoundary_polarWindow {L : ℕ} [NeZero L] (hL : Even L)
    {a : ℤ} {n : ℕ} (hn : Odd n) {h : Lattice → ℤ}
    (C : SignedAgreementCircuit h 1 (squareEvenBoundaryWalk a n))
    (hbox : ∀ z ∈ squareEvenDomainFaces a (n : ℤ),
      1 ≤ z.1 ∧ z.1 ≤ (L : ℤ) - 2 ∧ 1 ≤ z.2 ∧ z.2 ≤ (L : ℤ) - 2) :
    ∃ D : PolarDomain L, InteriorInFundamentalSquare D ∧
      CircuitBoundaryGeometry D (squareEvenBoundaryWalk a n) ∧
      planarInterior D = squareEvenDomainFaces a (n : ℤ) \ squareEvenBoundary a (n : ℤ) := by
  classical
  let γ := squareEvenBoundaryWalk a n
  have hlen : 5 ≤ (squareEvenBoundaryWalk a n).length := C.2.2.2
  have hlen' : 5 ≤ γ.length := hlen
  let m := γ[0]'(by omega)
  let p := γ[1]'(by omega)
  have hmp : DiagonalAdjacent m p := (List.isChain_iff_getElem.mp C.path.2 0 (by omega)).1
  have hne : p ≠ m := by
    intro e
    rw [e, diagonalAdjacent_iff_coords] at hmp
    omega
  let plus := γ.filter fun z => decide (z ≠ m)
  let minus := [m]
  have hplus : plus ⊆ γ := fun _ hz => (List.mem_filter.mp hz).1
  have hminus : minus ⊆ γ := by
    intro z hz
    have he : z = m := by simpa [minus] using hz
    subst z
    exact List.getElem_mem _
  have hcover (z : Lattice) (hz : z ∈ γ) : z ∈ plus ∨ z ∈ minus := by
    by_cases hz' : z = m
    · exact Or.inr (by simp [minus, hz'])
    · exact Or.inl (by simp [plus, hz, hz'])
  have hp : p ∈ plus := by simp [plus, hne, show p ∈ γ from List.getElem_mem _]
  have hm : m ∈ minus := by simp [minus]
  have hmNotPlus : m ∉ plus := by simp [plus]
  have hγ (z : Lattice) (hz : z ∈ γ) :
      1 ≤ z.1 ∧ z.1 ≤ (L : ℤ) - 2 ∧ 1 ≤ z.2 ∧ z.2 ≤ (L : ℤ) - 2 :=
    hbox z (squareEvenBoundary_subset_squareEvenDomainFaces a (n : ℤ)
      ((mem_squareEvenBoundaryWalk_iff a n hn z).mp hz))
  let D := geometricPolarDomainOfCircuitWindow L hL C plus minus
    hplus hminus hcover p m hp hm hmNotPlus hγ
  obtain ⟨hD, G⟩ := circuitBoundaryGeometry_geometricPolarDomainOfCircuitWindow hL C
    hplus hminus hcover p m hp hm hmNotPlus hγ
  refine ⟨D, hD, G, ?_⟩
  ext z
  constructor
  · rintro ⟨hz, hrep⟩
    apply (squareEvenBoundary_signedCircuit_interior_iff hn C).mp
    change Pick.toReal (vertexRep L (vertexMod L z)) ∈
      boundedComplementInterior (agreementCircuitPolygon C) at hz
    rwa [hrep] at hz
  · intro hz
    have ⟨h₁, h₂, h₃, h₄⟩ := hbox z hz.1
    have hrep : vertexRep L (vertexMod L z) = z :=
      vertexRep_vertexMod_of_coords L (by omega) (by omega) (by omega) (by omega)
    refine ⟨?_, hrep⟩
    change Pick.toReal (vertexRep L (vertexMod L z)) ∈
      boundedComplementInterior (agreementCircuitPolygon C)
    rw [hrep]
    exact (squareEvenBoundary_signedCircuit_interior_iff hn C).mpr hz

end SquareIce.RaySpinka.DCKMOBoundaryPushing
