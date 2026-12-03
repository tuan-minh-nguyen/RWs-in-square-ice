import SquareIce.Probability.DKKLMSquareLowCircuit

set_option warningAsError true

/-!
# Agreement-polygon surrounds for the exact square low circuit

The exact level-zero circuit was previously enclosed only in the face-centre
`diagonalWalkTrace` coordinates.  The bridge in `DKKLMSquareEnclosure` identifies
that polygon with `agreementCircuitPolygon`.  This module exposes the resulting
literal `boundedComplementInterior` premise used by
`IntermediateLevelCircuitFamily.surrounds`.

This is a deterministic enclosure bridge only.  It does not construct any of
the forty-four intermediate-level circuits and gives no probability or count.
-/

open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinka SquareIce.RaySpinkaPlanarFKG
open SquareIce.DKKLMIntermediateLevelGeometry

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing.LowCircuit.AgreementSurrounds

open SquareIce.RaySpinka.DCKMOBoundaryPushing
open SquareIce.RaySpinka.DCKMOBoundaryPushing.LowCircuit

/-- At any strictly interior integer seed, the existing exact level-zero
circuit satisfies the literal agreement-polygon `surrounds` condition. -/
theorem exactLowCircuit_surrounds_of_mem_openSquare {a : ℤ} {m : ℕ} (hm : Odd m)
    (f : Lattice → ℤ) (g : SignedHom (squareEvenZeroBoundary a (m : ℤ)).data)
    (hfg : ∀ z (hz : z ∈ squareEvenDomainFaces a (m : ℤ)),
      f z = g.1.1 ⟨z, hz⟩) {seed : Lattice}
    (hseed : Pick.toReal seed ∈
      Set.Ioo (a : ℝ) (a + (m : ℝ)) ×ˢ Set.Ioo (a : ℝ) (a + (m : ℝ))) :
    Pick.toReal seed ∈ boundedComplementInterior (agreementCircuitPolygon
      (exactLevelAgreementCircuit_squareEvenBoundaryWalk_zero hm f g hfg).1) := by
  obtain ⟨u, p, hp, hsupport⟩ := exists_squareEvenBoundaryDiagonalCycle a m hm
  exact squareEvenBoundary_signedCircuit_surrounds_of_mem_openSquare hm
    (exactLevelAgreementCircuit_squareEvenBoundaryWalk_zero hm f g hfg).1
    p hp hsupport hseed

/-- The canonical interior seed `(a+1,a+1)` likewise lies in the exact low
circuit's agreement-polygon interior whenever `1 < m`. -/
theorem exactLowCircuit_surrounds_add_one {a : ℤ} {m : ℕ} (hm : Odd m)
    (hmone : 1 < m) (f : Lattice → ℤ)
    (g : SignedHom (squareEvenZeroBoundary a (m : ℤ)).data)
    (hfg : ∀ z (hz : z ∈ squareEvenDomainFaces a (m : ℤ)),
      f z = g.1.1 ⟨z, hz⟩) :
    Pick.toReal ((a + 1, a + 1) : Lattice) ∈
      boundedComplementInterior (agreementCircuitPolygon
        (exactLevelAgreementCircuit_squareEvenBoundaryWalk_zero hm f g hfg).1) := by
  apply exactLowCircuit_surrounds_of_mem_openSquare hm f g hfg
  have hmoneR : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hmone
  simp only [Pick.toReal, Int.cast_add, Int.cast_one, Set.mem_prod, Set.mem_Ioo]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end SquareIce.RaySpinka.DCKMOBoundaryPushing.LowCircuit.AgreementSurrounds
