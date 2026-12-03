import SquareIce.Probability.RaySpinkaAdaptiveHistoryTransition
import SquareIce.Probability.RaySpinkaOuterBeforeInnerCommonCircuitClient

/-!
# Native square-lattice consumer of the adaptive history transition

The client uses the actual strict diamond domains from the verified one-shot
common-circuit module. The larger colouring reveals its entire exterior of
`diamond 3`; the smaller colouring is resampled on its complete current
interior. Both original finite laws and the exterior/second product law are
checked after the flagged transition.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace SquareIce.RaySpinka.AdaptiveHistoryTransitionClient

open FiniteColoringModel
open SquareIce.RaySpinka
open SquareIce.RaySpinka.AdaptiveHistoryTransition
noncomputable section

set_option maxRecDepth 4000

local instance adaptiveHistoryClientPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

local instance diamondTwoNonemptyHistoryClient : Nonempty (diamond 2) :=
  ⟨⟨(0, 0), by norm_num [mem_diamond]⟩⟩

/-- No further sites are revealed on the smaller side in this one-step
consumer; its current unexplored region is the whole smaller domain. -/
def strictDiamondRightObservation : Unit → Empty → diamond 3 :=
  fun _ e => e.elim

/-- The trivial right history is a legitimate stopped exterior history. -/
def strictDiamondRightStop :
    Coloring (squareLatticeModel (diamond 3) 0 1) → Unit := fun _ => ()

lemma strictDiamondRightObservation_rule :
    AdaptiveObservationRule strictDiamondRightObservation strictDiamondRightStop := by
  intro c d hcd
  rfl

/-- The actual nested circuit selection on the two revealed histories. -/
def strictDiamondExteriorSelection :
    ExteriorCircuitSelection
      (squareLatticeModel (diamond 4) 0 1)
      (squareLatticeModel (diamond 3) 0 1)
      strictDiamondOuterObservation strictDiamondOuterStop
      strictDiamondRightObservation strictDiamondRightStop (J := diamond 2) where
  intoLeft := fun _ _ => diamondTwoToFour
  intoRight := fun _ _ => diamondTwoToThree
  circuit := fun _ _ => internalBoundary (diamond 2)
  spliceSpec := fun _ _ => strictDiamondCommonCircuitSpec
  left_unexplored := by
    intro h i j hj
    rcases hj with ⟨k, hk⟩
    apply k.2
    change (strictDiamondOuterObservation h k).1 ∈ diamond 3
    rw [hk]
    exact diamond_mono (by decide : 2 ≤ 3) j.2
  right_unexplored := by
    intro h i j hj
    rcases hj with ⟨k, hk⟩
    exact k.elim

private noncomputable instance strictDiamondFourColoringNonempty :
    Nonempty (Coloring (squareLatticeModel (diamond 4) 0 1)) :=
  squareLatticeColoringNonempty (diamond 4) (by decide : (0 : ZMod 3) ≠ 1)

private noncomputable instance strictDiamondThreeColoringNonempty :
    Nonempty (Coloring (squareLatticeModel (diamond 3) 0 1)) :=
  squareLatticeColoringNonempty (diamond 3) (by decide : (0 : ZMod 3) ≠ 1)

/-- The actual one-iteration law on the strict finite square-lattice models. -/
noncomputable def strictDiamondHistoryTransition :=
  adaptiveHistoryTransition strictDiamondExteriorSelection

/-- Downstream use: exact larger-domain proper-colouring marginal. -/
theorem strictDiamondHistoryTransition_fst_client :
    strictDiamondHistoryTransition.map (fun q => q.2.2.2.1) =
      squareLatticeUniformLaw (diamond 4) (by decide : (0 : ZMod 3) ≠ 1) := by
  exact adaptiveHistoryTransition_fst strictDiamondExteriorSelection
    strictDiamondOuterObservation_rule strictDiamondRightObservation_rule

/-- Downstream use: exact smaller-domain proper-colouring marginal. -/
theorem strictDiamondHistoryTransition_snd_client :
    strictDiamondHistoryTransition.map (fun q => q.2.2.2.2) =
      squareLatticeUniformLaw (diamond 3) (by decide : (0 : ZMod 3) ≠ 1) := by
  exact adaptiveHistoryTransition_snd strictDiamondExteriorSelection
    strictDiamondRightObservation_rule

/-- Downstream use: the retained first exterior still factors against every
observable of the whole second colouring. -/
theorem strictDiamondHistoryTransition_exterior_factorization_client
    (G : (Σ h : Unit, FeasiblePattern (squareLatticeModel (diamond 4) 0 1)
      (strictDiamondOuterObservation h)) → ℝ)
    (F : Coloring (squareLatticeModel (diamond 3) 0 1) → ℝ) :
    Coupling.expect strictDiamondHistoryTransition
      (fun q => G (adaptiveExteriorSummary strictDiamondOuterObservation
        strictDiamondOuterStop q.2.2.2.1) * F q.2.2.2.2) =
    Coupling.expect (squareLatticeUniformLaw (diamond 4)
      (by decide : (0 : ZMod 3) ≠ 1))
      (fun c => G (adaptiveExteriorSummary strictDiamondOuterObservation
        strictDiamondOuterStop c)) *
    Coupling.expect (squareLatticeUniformLaw (diamond 3)
      (by decide : (0 : ZMod 3) ≠ 1)) F := by
  exact adaptiveHistoryTransition_expect_exteriorSummary_mul
    strictDiamondExteriorSelection strictDiamondOuterObservation_rule
    strictDiamondRightObservation_rule G F

/-- The exact disagreement/failure identity consumed by a subsequent loop
estimate. -/
theorem strictDiamondHistoryTransition_disagreement_client :
    strictDiamondHistoryTransition.toOuterMeasure
      {q | ¬ StateInteriorAgreement strictDiamondExteriorSelection q} =
    strictDiamondHistoryTransition.toOuterMeasure
      {q | StateSuccess q = false} := by
  exact adaptiveHistoryTransition_disagreement_eq_failure
    strictDiamondExteriorSelection

/-- The deterministic branch really is stable after mixing. -/
theorem strictDiamondHistoryTransition_branch_stability_client
    (p : Coloring (squareLatticeModel (diamond 4) 0 1) ×
      Coloring (squareLatticeModel (diamond 3) 0 1)) :
    strictDiamondOuterStop (adaptiveCircuitSwap strictDiamondExteriorSelection p).1 =
      strictDiamondOuterStop p.1 ∧
    adaptiveCircuitSwap strictDiamondExteriorSelection
      (adaptiveCircuitSwap strictDiamondExteriorSelection p) = p := by
  exact ⟨adaptiveCircuitSwap_left_history strictDiamondExteriorSelection
      strictDiamondOuterObservation_rule p,
    adaptiveCircuitSwap_involutive strictDiamondExteriorSelection
      strictDiamondOuterObservation_rule strictDiamondRightObservation_rule p⟩

end
end SquareIce.RaySpinka.AdaptiveHistoryTransitionClient
