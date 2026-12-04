import SquareIce.Probability.RaySpinkaRawReferenceCertificates
import SquareIce.Probability.RaySpinkaSourceSimpleNextLawClient

set_option warningAsError true
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

/-!
# Concrete native reference-history client

The validated radius-six/radius-four source fibre is instantiated as an actual
`AdaptiveDeepHistory.History`, including its canonical sample and initial
height/domain view.  The resulting stopped successor is retained, and its
complete domain is identified as radius four.  This is a one-observation
instance, not an assertion that later raw representatives are simple.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.RawReferenceCertificates.Client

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
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- A genuine raw-outermost, source-simple reference observation at every
point of the native radius-six/radius-four revealed fibre. -/
noncomputable def sixReferenceObservation (h : SixRevealedFiber) :
    Observation (interiorCurrentOfInitial closedSixGeometry outerSixAnchor
      outerSixAnchor_circuit outerSix_initialBoundaryCircuit h.1) :=
  observationOfRevealedFiber closedSixGeometry closedFourGeometry outerSixAnchor
    outerSixAnchor_circuit outerSix_initialBoundaryCircuit sixConeInitialHeight
    closedFour_child_initial closedFour_simpleDiagonalLoop closedFourAnchor
    closedFourAnchor_circuit outerSixAnchor_not_mem_closedFour
    outerSix_circuit_avoids_closedFour h

/-- The raw certificate is the actual one carried by the source revealed
observation; it is not inferred from the source-simple cardinality selector. -/
theorem sixReferenceObservation_rawOutermost (h : SixRevealedFiber) :
    SourceOutermostChild closedFourGeometry
      (interiorCurrentOfInitial closedSixGeometry outerSixAnchor
        outerSixAnchor_circuit outerSix_initialBoundaryCircuit h.1).current.root :=
  (sixReferenceObservation h).rawOutermost

/-- One complete observation followed by the unexplored terminal fibre. -/
noncomputable def sixReferenceHistory (h : SixRevealedFiber) :
    History (interiorCurrentOfInitial closedSixGeometry outerSixAnchor
      outerSixAnchor_circuit outerSix_initialBoundaryCircuit h.1) :=
  .cons (sixReferenceObservation h) (.nil (sixReferenceObservation h).advance)

/-- The reference configuration is a point of this complete history fibre. -/
noncomputable def sixReferenceHistorySample (h : SixRevealedFiber) :
    (sixReferenceHistory h).fibre :=
  oneStepSelf (sixReferenceObservation h)

/-- The exact initial equality required by the arbitrary-depth view theorem:
full ambient current height and parent enclosed domain both agree. -/
theorem sixReferenceHistory_initialView (h : SixRevealedFiber) :
    currentView (initialSourceCurrent closedSixGeometry outerSixAnchor
      outerSixAnchor_circuit outerSix_initialBoundaryCircuit h.1) =
    currentView (History.startCurrent (sixReferenceHistorySample h)) := by
  change currentView (initialSourceCurrent closedSixGeometry outerSixAnchor
    outerSixAnchor_circuit outerSix_initialBoundaryCircuit h.1) =
  currentView (History.startCurrent (oneStepSelf (sixReferenceObservation h)))
  rw [startCurrent_oneStepSelf]
  exact currentView_interiorCurrentOfInitial closedSixGeometry outerSixAnchor
    outerSixAnchor_circuit outerSix_initialBoundaryCircuit h.1

/-- The literal source stopped recursion survives on every actual revealed
sample, with the constructed normalized successor's full height/domain view. -/
theorem sixSourceSimpleStoppedIterate_one (h : SixRevealedFiber) :
    ∃ t : ShiftedCurrent 0,
      sourceSimpleStoppedIterate 1 (initialSourceCurrent closedSixGeometry
        outerSixAnchor outerSixAnchor_circuit outerSix_initialBoundaryCircuit h.1) =
        some t ∧
      currentView t = currentView ((sixReferenceObservation h).nextCurrent
        (sixReferenceObservation h).self) := by
  exact exists_sourceSimpleStoppedIterate_one_revealedFiber closedSixGeometry
    closedFourGeometry outerSixAnchor outerSixAnchor_circuit
    outerSix_initialBoundaryCircuit sixConeInitialHeight closedFour_child_initial
    closedFour_simpleDiagonalLoop closedFourAnchor closedFourAnchor_circuit
    outerSixAnchor_not_mem_closedFour outerSix_circuit_avoids_closedFour h

/-- The accepted arbitrary-depth history theorem itself applies to this
constructed history and sample, with no additional initial-view premise. -/
theorem sixReferenceHistory_terminalView (h : SixRevealedFiber) :
    ∃ t : ShiftedCurrent 0,
      sourceSimpleStoppedIterate 1 (initialSourceCurrent closedSixGeometry
        outerSixAnchor outerSixAnchor_circuit outerSix_initialBoundaryCircuit h.1) =
        some t ∧ currentView t =
          currentView (History.terminalSource (sixReferenceHistorySample h)) := by
  have hview := History.exists_sourceSimpleStoppedIterate_view
    (sixReferenceHistory h) (sixReferenceHistorySample h)
    (sixReferenceHistory_initialView h)
  simpa [sixReferenceHistory, History.length] using hview

/-- The surviving actual source state has exactly the native radius-four
observation domain. -/
theorem sixSourceSimpleStoppedIterate_one_domain (h : SixRevealedFiber) :
    ∃ t : ShiftedCurrent 0,
      sourceSimpleStoppedIterate 1 (initialSourceCurrent closedSixGeometry
        outerSixAnchor outerSixAnchor_circuit outerSix_initialBoundaryCircuit h.1) =
        some t ∧ t.root.certificate.enclosed = diamond 4 := by
  obtain ⟨t, hstop, hview⟩ := sixSourceSimpleStoppedIterate_one h
  refine ⟨t, hstop, ?_⟩
  calc
    t.root.certificate.enclosed =
        ((sixReferenceObservation h).nextCurrent
          (sixReferenceObservation h).self).root.certificate.enclosed :=
      congrArg CurrentView.enclosed hview
    _ = closedFourGeometry.enclosed := rfl
    _ = diamond 4 := rfl

end
end SquareIce.RaySpinka.RawReferenceCertificates.Client
