import SquareIce.Probability.DKKLMSquareLowIntermediateBridge
import SquareIce.Probability.DKKLMSquareLowCircuitClient

set_option warningAsError true

/-!
# Native first-scale client for agreement-polygon surrounds

The existing global parity height and square zero reference instantiate the
new bridge at `(a,m)=(-3,5)`.  The integer seed `(-2,-2)` is genuinely inside
the open square `(-3,2)²`; no half-integer point is substituted for it.
-/

open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinka SquareIce.RaySpinkaPlanarFKG
open SquareIce.DKKLMIntermediateLevelGeometry

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing.LowCircuit.AgreementSurrounds.Client

open SquareIce.RaySpinka.DCKMOBoundaryPushing
open SquareIce.RaySpinka.DCKMOBoundaryPushing.LowCircuit
open SquareIce.RaySpinka.DCKMOBoundaryPushing.LowCircuit.Client
open SquareIce.RaySpinka.DCKMOBoundaryPushing.LowCircuit.AgreementSurrounds

/-- The first-scale exact low circuit has the literal
`IntermediateLevelCircuitFamily.surrounds` form at `(-2,-2)`. -/
theorem client_exactLowCircuit_agreementSurrounds :
    Pick.toReal ((-2, -2) : Lattice) ∈
      boundedComplementInterior (agreementCircuitPolygon
        (exactLevelAgreementCircuit_squareEvenBoundaryWalk_zero
          (a := (-3 : ℤ)) (m := 5) (by decide) globalParityHeight
          (squareEvenZeroReference (-3 : ℤ) (5 : ℤ))
          (globalParityHeight_agrees_squareZeroReference (-3 : ℤ) (5 : ℤ))).1) := by
  exact exactLowCircuit_surrounds_add_one (a := (-3 : ℤ)) (m := 5)
    (by decide) (by decide) globalParityHeight
    (squareEvenZeroReference (-3 : ℤ) (5 : ℤ))
    (globalParityHeight_agrees_squareZeroReference (-3 : ℤ) (5 : ℤ))

end SquareIce.RaySpinka.DCKMOBoundaryPushing.LowCircuit.AgreementSurrounds.Client
