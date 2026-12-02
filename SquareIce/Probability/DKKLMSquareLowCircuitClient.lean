import SquareIce.Probability.DKKLMSquareLowCircuit

set_option warningAsError true

/-!
# Native client for the exact square low circuit

The canonical global `0,1` parity height agrees with the existing square zero
reference configuration on the whole finite domain.  At the first DKKLM scale
`n=1`, the new theorem therefore yields both the exact level-zero agreement
circuit and its Jordan enclosure.  This is a geometric nonvacuity client, not
an intermediate 44-level family or a probability estimate.
-/

open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinka SquareIce.RaySpinkaPlanarFKG
open SquareIce.DKKLMIntermediateLevelGeometry

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing.LowCircuit.Client

open SquareIce.RaySpinka.DCKMOBoundaryPushing
open SquareIce.RaySpinka.DCKMOBoundaryPushing.LowCircuit

/-- The globally defined parity-correct `0,1` height.  It is not an arbitrary
extension chosen off the finite domain: its value is determined at every
lattice face by the ordinary face parity. -/
noncomputable def globalParityHeight (z : Lattice) : ℤ :=
  levelFloorValue (D := Set.univ) 0 ⟨z, Set.mem_univ z⟩

/-- The canonical global parity height restricts to the existing square zero
reference definition, including odd interior faces. -/
lemma globalParityHeight_agrees_squareZeroReference (a m : ℤ)
    (z : Lattice) (hz : z ∈ squareEvenDomainFaces a m) :
    globalParityHeight z = (squareEvenZeroReference a m).1.1 ⟨z, hz⟩ := by
  rfl

/-- The first DKKLM square `(a,m)=(-3,5)` has a genuine exact level-zero
circuit on the canonical global parity height. -/
theorem client_n_one_exactLowCircuit :
    ExactLevelAgreementCircuit globalParityHeight 0
      (squareEvenBoundaryWalk (-3 : ℤ) 5) := by
  exact exactLevelAgreementCircuit_squareEvenBoundaryWalk_zero (by decide)
    globalParityHeight (squareEvenZeroReference (-3 : ℤ) (5 : ℤ))
    (globalParityHeight_agrees_squareZeroReference (-3 : ℤ) (5 : ℤ))

/-- The same first-scale circuit has the established bounded Jordan region at
`(-2,-2)`, with no replacement polygon or support-only enclosure. -/
theorem client_n_one_enclosure :
    ∃ (u : squareEvenBoundary (-3 : ℤ) (5 : ℤ))
      (p : (squareEvenBoundaryDiagonalGraph (-3 : ℤ) (5 : ℤ)).Walk u u),
      p.IsCycle ∧ p.support.map Subtype.val = squareEvenBoundaryWalk (-3 : ℤ) 5 ∧
      ((-2 : ℝ), (-2 : ℝ)) ∈ boundedComplement (diagonalWalkTrace p) := by
  obtain ⟨u, p, hp, hs, _hC, hr⟩ :=
    exists_squareEvenBoundary_zeroCircuit_enclosure (a := (-3 : ℤ)) (m := 5)
      (by decide) globalParityHeight (squareEvenZeroReference (-3 : ℤ) (5 : ℤ))
      (globalParityHeight_agrees_squareZeroReference (-3 : ℤ) (5 : ℤ))
  refine ⟨u, p, hp, hs, ?_⟩
  norm_num at hr ⊢
  exact hr

/-- The finite witness really has the expected `4m+3 = 23` entries. -/
lemma client_n_one_length : (squareEvenBoundaryWalk (-3 : ℤ) 5).length = 23 := by
  decide

end SquareIce.RaySpinka.DCKMOBoundaryPushing.LowCircuit.Client
