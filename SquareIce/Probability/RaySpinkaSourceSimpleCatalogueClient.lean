import SquareIce.Probability.RaySpinkaSourceSimpleSaturation
import SquareIce.Probability.RaySpinkaInitialLoopPosteriorClient

set_option maxHeartbeats 800000
set_option maxRecDepth 10000

/-!
# Non-vacuous source-simple catalogue client

The actual radius-six/radius-four initial parent has a source-simple eligible
and raw outermost radius-four child.  Consequently the new restricted selector
is inhabited, selects exactly the radius-four enclosed domain, and retains the
actual circuit height two.
-/

namespace SquareIce.RaySpinka.SourceSimpleCatalogue.Client

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.InitialLoopPosterior
open SquareIce.RaySpinka.InitialLoopPosterior.Client
open SquareIce.RaySpinka.SimpleDiagonalGeometry
open SquareIce.RaySpinka.SourceSimpleCatalogue
open SquareIce.RaySpinka.SourceSimpleSaturation
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- The reference initial parent supplied by the existing actual-law client. -/
abbrev SixSourceParent := initialParent closedSixGeometry outerSixAnchor
  outerSixAnchor_circuit outerSix_initialBoundaryCircuit sixConeInitialHeight

/-- Radius four is a source-simple eligible child of the actual initial parent. -/
theorem closedFour_initial_sourceSimpleGeometry :
    SimpleDiagonalChildGeometry closedFourGeometry SixSourceParent :=
  ⟨closedFour_child_initial, closedFour_simpleDiagonalLoop⟩

/-- The same specified radius-four circuit is outermost even against the full
raw catalogue at the reference height.  This comes from its concrete shell
fibre stability, not from the contradictory `SimpleDiagonalChildrenOnly`. -/
theorem closedFour_initial_rawOutermost :
    SourceOutermostChild closedFourGeometry SixSourceParent := by
  exact (closedFour_revealedFiberStable sixConeInitialHeight
    (remainingShell_self closedSixGeometry closedFourGeometry outerSixAnchor
      outerSixAnchor_circuit outerSix_initialBoundaryCircuit sixConeInitialHeight
      closedFour_child_initial)).1

/-- The actual initial parent thus inhabits the new source-simple outermost API. -/
theorem closedFour_initial_sourceSimpleOutermost :
    SourceSimpleOutermostChild closedFourGeometry SixSourceParent :=
  SourceSimpleOutermostChild.ofRaw closedFour_initial_rawOutermost
    closedFour_simpleDiagonalLoop

/-- The restricted selector cannot collapse to `none` on the actual parent. -/
theorem closedFour_initial_sourceSimpleOutermost_ne_none :
    sourceSimpleOutermostChild? SixSourceParent ≠ none := by
  intro hnone
  exact (sourceSimpleOutermostChild?_none_iff SixSourceParent).mp hnone
    closedFourGeometry closedFour_initial_sourceSimpleGeometry

/-- An actual selected subtype value has exactly the radius-four domain and the
reference extended height two.  No simplicity proof for arbitrary raw selected
representatives is inferred. -/
theorem closedFour_initial_sourceSimple_selection :
    ∃ γ : SourceSimpleEligibleChild SixSourceParent,
      sourceSimpleOutermostChild? SixSourceParent = some γ ∧
      γ.1.enclosed = diamond 4 ∧
      circuitHeight γ.1 (extendedHeight closedSixGeometry
        (initialInteriorEquiv closedSixGeometry outerSixAnchor outerSixAnchor_circuit
          outerSix_initialBoundaryCircuit sixConeInitialHeight)) = 2 := by
  cases hselect : sourceSimpleOutermostChild? SixSourceParent with
  | none => exact (closedFour_initial_sourceSimpleOutermost_ne_none hselect).elim
  | some γ =>
      have hmax : ∀ η : LoopGeometry 0,
          SimpleDiagonalChildGeometry η SixSourceParent →
            η.enclosed ⊆ closedFourGeometry.enclosed :=
        fun η hη => closedFour_initial_rawOutermost.2 η hη.1
      refine ⟨γ, rfl, ?_, ?_⟩
      · exact sourceSimpleOutermostChild?_enclosed_eq_of_maximum
          closedFour_initial_sourceSimpleGeometry hmax hselect
      · calc
          circuitHeight γ.1 (extendedHeight closedSixGeometry
              (initialInteriorEquiv closedSixGeometry outerSixAnchor
                outerSixAnchor_circuit outerSix_initialBoundaryCircuit
                sixConeInitialHeight)) =
              circuitHeight closedFourGeometry (extendedHeight closedSixGeometry
                (initialInteriorEquiv closedSixGeometry outerSixAnchor
                  outerSixAnchor_circuit outerSix_initialBoundaryCircuit
                  sixConeInitialHeight)) :=
            sourceSimpleOutermostChild?_height_eq_of_maximum
              closedFour_initial_sourceSimpleGeometry hmax hselect
          _ = 2 := closedFour_circuitHeight_reference

/-- Saturation on every member of the actual initial remaining shell.  The
selected source-simple child retains radius four and height two at the new
extended height, using the reference raw-outermost hypothesis and no global
raw-list simplicity assertion. -/
theorem closedFour_sourceSimple_selection_of_shell (h : SixInitial)
    (hh : RemainingShell closedSixGeometry closedFourGeometry outerSixAnchor
      outerSixAnchor_circuit outerSix_initialBoundaryCircuit sixConeInitialHeight
      closedFour_child_initial h) :
    ∃ ε : SourceSimpleEligibleChild
        (initialParent closedSixGeometry outerSixAnchor outerSixAnchor_circuit
          outerSix_initialBoundaryCircuit h),
      sourceSimpleOutermostChild?
        (initialParent closedSixGeometry outerSixAnchor outerSixAnchor_circuit
          outerSix_initialBoundaryCircuit h) = some ε ∧
      ε.1.enclosed = diamond 4 ∧
      circuitHeight ε.1 (extendedHeight closedSixGeometry
        (initialInteriorEquiv closedSixGeometry outerSixAnchor outerSixAnchor_circuit
          outerSix_initialBoundaryCircuit h)) = 2 := by
  let hs : ShellFiber closedSixGeometry closedFourGeometry outerSixAnchor
      0 zero_even (initialInteriorEquiv closedSixGeometry outerSixAnchor
        outerSixAnchor_circuit outerSix_initialBoundaryCircuit sixConeInitialHeight)
      closedFour_child_initial :=
    ⟨initialInteriorEquiv closedSixGeometry outerSixAnchor outerSixAnchor_circuit
      outerSix_initialBoundaryCircuit h,
      (remainingShell_iff_mem_shellFiber closedSixGeometry closedFourGeometry
        outerSixAnchor outerSixAnchor_circuit outerSix_initialBoundaryCircuit
        sixConeInitialHeight closedFour_child_initial h).mp hh⟩
  obtain ⟨ε, hselect, hdom, hlevel⟩ :=
    exists_sourceSimpleOutermost_shellFiber
      (γ := closedSixGeometry) (δ := closedFourGeometry)
      outerSixAnchor 0 zero_even
      (initialInteriorEquiv closedSixGeometry outerSixAnchor outerSixAnchor_circuit
        outerSix_initialBoundaryCircuit sixConeInitialHeight)
      closedFour_initial_rawOutermost closedFour_simpleDiagonalLoop hs
  refine ⟨ε, hselect, ?_, ?_⟩
  · exact hdom
  · exact hlevel.trans closedFour_circuitHeight_reference

end
end SquareIce.RaySpinka.SourceSimpleCatalogue.Client
