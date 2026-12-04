import SquareIce.Probability.RaySpinkaTwoStepDeepHistory

set_option warningAsError true
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

/-!
# Concrete radius-six/four/two deep-history client

The actual six-cone revealed-fibre point admits two successive raw-outermost,
source-simple reference observations.  After their exact normalizations, the
literal source-simple stopped recursion survives for two steps and its current
view is the canonical two-history terminal state.  The terminal domain is
`diamond 2`.

This is a bounded two-observation reference tower, not an arbitrary-depth or
full-current-law construction.  The raw singleton below radius two is not
silently converted into a source-simple loop.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.TwoStepDeepHistory.Client

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.InitialLoopPosterior
open SquareIce.RaySpinka.InitialLoopPosterior.Client
open SquareIce.RaySpinka.SimpleDiagonalGeometry
open SquareIce.RaySpinka.SourceSimpleCatalogue
open SquareIce.RaySpinka.SourceSimpleRecursion
open SquareIce.RaySpinka.SourceSimpleRecursion.NextLaw
open SquareIce.RaySpinka.PairedAdaptiveRecursion
open SquareIce.RaySpinka.AdaptiveDeepHistory
open SquareIce.RaySpinka.RawReferenceCertificates
open SquareIce.RaySpinka.RawReferenceCertificates.Client
open SquareIce.RaySpinka.RawSimpleCoverObstruction
open SquareIce.RaySpinka.TwoStepDeepHistory
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- The actual six-cone point of the proved radius-six/four revealed fibre. -/
noncomputable def sixConeRevealed : SixRevealedFiber :=
  ⟨sixConeInitialHeight, revealedOuterLoop_self closedSixGeometry
    closedFourGeometry outerSixAnchor outerSixAnchor_circuit
    outerSix_initialBoundaryCircuit sixConeInitialHeight closedFour_child_initial
    closedFour_revealedFiberStable⟩

/-- A source anchor on the closed simple radius-two circuit. -/
def nearTwoAnchor : (nearGeometry.enclosed : Set (ℤ × ℤ)) :=
  ⟨(2, 0), by norm_num [nearGeometry, mem_diamond]⟩

lemma nearTwoAnchor_circuit : nearTwoAnchor.1 ∈ nearGeometry.circuit := by
  change (2, 0) ∈ nearCircuit
  simp [nearCircuit, diamondCircuit]

lemma closedFourAnchor_not_mem_nearTwo :
    closedFourAnchor.1 ∉ nearGeometry.enclosed := by
  norm_num [closedFourAnchor, nearGeometry, mem_diamond]

lemma closedFour_circuit_avoids_nearTwo :
    ∀ z ∈ closedFourGeometry.circuit, z ∉ nearGeometry.enclosed := by
  intro z hz
  change z ∈ closedFourCircuit at hz
  rw [mem_closedFourCircuit, mem_outerDiamondCircuit_iff_latticeRadius] at hz
  change z ∉ diamond 2
  rw [mem_diamond_iff_latticeRadius]
  omega

/-- On the actual six-cone reference configuration, the first normalized
reference successor is exactly `sixConeHeight - 2` throughout radius four.
The assertion is local to the surviving parent. -/
theorem sixConeRevealed_firstAdvance_values {z : ℤ × ℤ}
    (hz : z ∈ closedFourGeometry.enclosed) :
    (sixReferenceObservation sixConeRevealed).advance.current.currentHeight z =
      sixConeHeight z - 2 := by
  change ((sixReferenceObservation sixConeRevealed).nextCurrent
    (sixReferenceObservation sixConeRevealed).self).currentHeight z = _
  rw [Observation.nextCurrent_apply_of_mem _ _ hz]
  have hlevel : childLevel closedSixGeometry closedFourGeometry zero_even
      (initialInteriorEquiv closedSixGeometry outerSixAnchor
        outerSixAnchor_circuit outerSix_initialBoundaryCircuit sixConeInitialHeight)
      (sixReferenceObservation sixConeRevealed).zeroChildGeometry = 2 :=
    closedFour_circuitHeight_reference
  change _ - childLevel closedSixGeometry closedFourGeometry zero_even
      (initialInteriorEquiv closedSixGeometry outerSixAnchor
        outerSixAnchor_circuit outerSix_initialBoundaryCircuit sixConeInitialHeight)
      (sixReferenceObservation sixConeRevealed).zeroChildGeometry = _
  rw [hlevel]
  rfl

/-- The genuine second raw/source-simple reference observation. -/
noncomputable def sixSecondObservation :
    Observation (sixReferenceObservation sixConeRevealed).advance :=
  secondObservationOfNormalizedSixCone (sixReferenceObservation sixConeRevealed)
    rfl (fun _ hz => sixConeRevealed_firstAdvance_values hz)
    nearTwoAnchor nearTwoAnchor_circuit closedFourAnchor_not_mem_nearTwo
    closedFour_circuit_avoids_nearTwo

/-- The complete two-observation reference history. -/
noncomputable def sixTwoStepHistory : History
    (interiorCurrentOfInitial closedSixGeometry outerSixAnchor
      outerSixAnchor_circuit outerSix_initialBoundaryCircuit sixConeInitialHeight) :=
  twoStepHistory (sixReferenceObservation sixConeRevealed) sixSecondObservation

/-- Its actual canonical sample in the complete two-history fibre. -/
def sixTwoStepHistorySample : sixTwoStepHistory.fibre :=
  twoStepSelf (sixReferenceObservation sixConeRevealed) sixSecondObservation

/-- Exact initial height/domain view of the actual six-cone initial source. -/
theorem sixTwoStepHistory_initialView :
    currentView (initialSourceCurrent closedSixGeometry outerSixAnchor
      outerSixAnchor_circuit outerSix_initialBoundaryCircuit sixConeInitialHeight) =
      currentView (History.startCurrent sixTwoStepHistorySample) :=
  sixReferenceHistory_initialView sixConeRevealed

/-- The stored second certificate is precisely at the normalized successor of
the actual first observation, not merely at its later successor. -/
theorem sixSecondObservation_rawOutermost :
    SourceOutermostChild nearGeometry
      (sixReferenceObservation sixConeRevealed).advance.current.root :=
  sixSecondObservation.rawOutermost

/-- The literal source-simple stopped recursion survives twice and has the
canonical deep terminal view. -/
theorem sixTwoStep_sourceSimpleStoppedIterate :
    ∃ t : ShiftedCurrent 0,
      sourceSimpleStoppedIterate 2
        (initialSourceCurrent closedSixGeometry outerSixAnchor
          outerSixAnchor_circuit outerSix_initialBoundaryCircuit sixConeInitialHeight) =
          some t ∧
      currentView t = currentView
        (History.terminalSource sixTwoStepHistorySample) := by
  have hview := History.exists_sourceSimpleStoppedIterate_view
    sixTwoStepHistory sixTwoStepHistorySample sixTwoStepHistory_initialView
  simpa [sixTwoStepHistory, sixTwoStepHistorySample, twoStepHistory,
    History.length] using hview

/-- The actual stopped state after the two steps has exactly radius-two domain. -/
theorem sixTwoStep_sourceSimpleStoppedIterate_domain :
    ∃ t : ShiftedCurrent 0,
      sourceSimpleStoppedIterate 2
        (initialSourceCurrent closedSixGeometry outerSixAnchor
          outerSixAnchor_circuit outerSix_initialBoundaryCircuit sixConeInitialHeight) =
          some t ∧
      t.root.certificate.enclosed = diamond 2 := by
  obtain ⟨t, hstop, hview⟩ := sixTwoStep_sourceSimpleStoppedIterate
  refine ⟨t, hstop, ?_⟩
  calc
    t.root.certificate.enclosed =
        (History.terminalSource sixTwoStepHistorySample).root.certificate.enclosed :=
      congrArg CurrentView.enclosed hview
    _ = nearGeometry.enclosed := rfl
    _ = diamond 2 := rfl

end
end SquareIce.RaySpinka.TwoStepDeepHistory.Client
