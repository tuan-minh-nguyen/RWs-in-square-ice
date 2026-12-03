import SquareIce.Probability.RaySpinkaAdaptiveNestedHistoryTransition
import SquareIce.Probability.RaySpinkaAdaptiveHistoryNonconstantClient

/-!
# Concrete correlated second iteration

The predecessor is the paired output of the nonconstant `diamond 6`/`diamond 3`
transition. The next operation does not resample a fresh independent pair.
All three inputs to the subsequent-state theorem are discharged by the native
first transition itself.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace SquareIce.RaySpinka.AdaptiveHistoryNonconstantClient

open FiniteColoringModel
open SquareIce.RaySpinka
open SquareIce.RaySpinka.AdaptiveHistoryTransition
open SquareIce.RaySpinka.AdaptiveHistoryTransition.Nested
noncomputable section

local instance nestedDiamondOneNonempty : Nonempty (diamond 1) :=
  ⟨⟨(0, 0), by norm_num [mem_diamond]⟩⟩

private noncomputable instance nestedSixColoringNonempty :
    Nonempty (Coloring (squareLatticeModel (diamond 6) 0 1)) :=
  squareLatticeColoringNonempty (diamond 6) (by decide : (0 : ZMod 3) ≠ 1)

private noncomputable instance nestedThreeColoringNonempty :
    Nonempty (Coloring (squareLatticeModel (diamond 3) 0 1)) :=
  squareLatticeColoringNonempty (diamond 3) (by decide : (0 : ZMod 3) ≠ 1)

/-- The actual second iteration on the correlated paired output of the first. -/
noncomputable def nonconstantSubsequentTransition :=
  subsequentHistoryTransition nonconstantExteriorSelection nonconstantExteriorSelection

/-- The downstream consumer: exact original finite laws and arbitrary-retained-
exterior/whole-second factorization after one genuine subsequent iteration. -/
theorem nonconstantSubsequentTransition_law_client :
    nonconstantSubsequentTransition.map (fun q => q.2.2.2.1) =
      squareLatticeUniformLaw (diamond 6) (by decide : (0 : ZMod 3) ≠ 1) ∧
    nonconstantSubsequentTransition.map (fun q => q.2.2.2.2) =
      squareLatticeUniformLaw (diamond 3) (by decide : (0 : ZMod 3) ≠ 1) ∧
    (∀ (G : (Σ h : BranchHistory, FeasiblePattern
        (squareLatticeModel (diamond 6) 0 1) (branchObservation h)) → ℝ)
      (F : Coloring (squareLatticeModel (diamond 3) 0 1) → ℝ),
      Coupling.expect nonconstantSubsequentTransition
        (fun q => G (adaptiveExteriorSummary branchObservation branchStop q.2.2.2.1) *
          F q.2.2.2.2) =
      Coupling.expect (squareLatticeUniformLaw (diamond 6)
        (by decide : (0 : ZMod 3) ≠ 1))
        (fun c => G (adaptiveExteriorSummary branchObservation branchStop c)) *
      Coupling.expect (squareLatticeUniformLaw (diamond 3)
        (by decide : (0 : ZMod 3) ≠ 1)) F) := by
  exact subsequentHistoryTransition_law nonconstantExteriorSelection
    nonconstantExteriorSelection branchStop_adaptive branchRightStop_adaptive

/-- The statistical input at the next step must bound this same outer-measure
failure event on the actual correlated predecessor. -/
theorem nonconstantSubsequentTransition_disagreement_client :
    nonconstantSubsequentTransition.toOuterMeasure
      {q | ¬ StateInteriorAgreement nonconstantExteriorSelection q} =
    nonconstantSubsequentTransition.toOuterMeasure {q | StateSuccess q = false} := by
  exact nestedHistoryTransition_disagreement_eq_failure nonconstantExteriorSelection
    (previousPairLaw nonconstantExteriorSelection)

end
end SquareIce.RaySpinka.AdaptiveHistoryNonconstantClient
