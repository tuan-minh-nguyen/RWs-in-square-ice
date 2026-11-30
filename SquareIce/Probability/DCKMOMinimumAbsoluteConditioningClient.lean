import SquareIce.Probability.DCKMOMinimumAbsoluteConditioning
import SquareIce.Probability.DCKMOLevelRaisedMinimumClient

set_option warningAsError true

open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinka
open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.AbsoluteCrossingSelection
open SquareIce.RaySpinka.DCKMOBoundaryPushing.NonnegativeExactBoundary

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing.Client

noncomputable section

local instance exactTwoAdmissible_for_conditioning : Admissible exactTwo.data where
  finite := Finite.of_injective (fun _ : SignedHom exactTwo.data => ())
    (fun _ _ _ => Subsingleton.elim _ _)
  nonempty := ⟨frozenTwo⟩

/-- The actual boundary-conditioned event has positive probability. -/
theorem frozen_minimumAbsoluteEvent_pos :
    0 < absoluteProbability exactTwo.data (minimumAbsoluteEvent exactTwo Set.univ) :=
  minimumAbsoluteEvent_probability_pos exactTwo Set.univ

/-- The conditioning event tests actual equality, not just an empty constraint. -/
theorem frozen_minimumAbsoluteEvent_eq_univ :
    minimumAbsoluteEvent exactTwo Set.univ = Set.univ := by
  ext x
  rw [mem_minimumAbsoluteEvent_iff exactTwo evenPoint_parityPropagating]
  simp only [Set.mem_univ, true_implies, iff_true]
  obtain ⟨h, rfl⟩ := absoluteOfSignedHom_surjective exactTwo.data x
  have he : h = levelRaisedMinimum exactTwo 0 exactTwo.nonneg := Subsingleton.elim _ _
  rw [he]
  intro v
  rfl

end

end SquareIce.RaySpinka.DCKMOBoundaryPushing.Client
