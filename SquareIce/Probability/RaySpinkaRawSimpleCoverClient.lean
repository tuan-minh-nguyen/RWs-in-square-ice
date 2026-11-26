import SquareIce.Probability.RaySpinkaRawSimpleCoverObstruction
import SquareIce.Probability.RaySpinkaInitialLoopPosteriorClient
import SquareIce.Probability.RaySpinkaSourceSimpleSaturation

set_option maxHeartbeats 800000
set_option maxRecDepth 10000

/-!
# Realized clients for the raw/source-simple comparison

The radius-six/radius-four experiment realizes the positive simple
raw-outermost bridge with domain and height computed exactly.  Independently,
the two-island countermodel belongs to the actual finite `Height01` carrier;
its displayed raw eligible child is not an empty or contrived stopping case.
-/

namespace SquareIce.RaySpinka.RawSimpleCover.Client

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.InitialLoopPosterior
open SquareIce.RaySpinka.InitialLoopPosterior.Client
open SquareIce.RaySpinka.SimpleDiagonalGeometry
open SquareIce.RaySpinka.SourceSimpleCatalogue
open SquareIce.RaySpinka.RawSimpleCover
open SquareIce.RaySpinka.RawSimpleCoverObstruction
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- The existing actual radius-six initial parent. -/
abbrev SixSourceParent := initialParent closedSixGeometry outerSixAnchor
  outerSixAnchor_circuit outerSix_initialBoundaryCircuit sixConeInitialHeight

/-- The radius-four raw outermost fact, obtained from its actual revealed
fibre rather than from the vacuous raw `SimpleDiagonalChildrenOnly` premise. -/
theorem closedFour_rawOutermost :
    SourceOutermostChild closedFourGeometry SixSourceParent := by
  exact (closedFour_revealedFiberStable sixConeInitialHeight
    (remainingShell_self closedSixGeometry closedFourGeometry outerSixAnchor
      outerSixAnchor_circuit outerSix_initialBoundaryCircuit sixConeInitialHeight
      closedFour_child_initial)).1

/-- On the actual initial parent all raw children are covered, and the two
complete selectors have exactly radius four.  The source-simple representative
has actual circuit height two. -/
theorem closedFour_raw_and_sourceSimple_selection :
    RawSourceSimpleCover SixSourceParent ∧
      ∃ γ : LoopGeometry 0,
        genuineOutermostEssentialGeometry? SixSourceParent = some γ ∧
        γ.enclosed = diamond 4 ∧
        ∃ ε : SourceSimpleEligibleChild SixSourceParent,
          sourceSimpleOutermostChild? SixSourceParent = some ε ∧
          ε.1.enclosed = diamond 4 ∧
          circuitHeight ε.1 (extendedHeight closedSixGeometry
            (initialInteriorEquiv closedSixGeometry outerSixAnchor
              outerSixAnchor_circuit outerSix_initialBoundaryCircuit
              sixConeInitialHeight)) = 2 := by
  obtain ⟨hcover, γ, hraw, hdom, ε, hselect, hdoms, hheight⟩ :=
    raw_and_sourceSimple_selection_of_simple_rawOutermost
      closedFour_rawOutermost closedFour_simpleDiagonalLoop
  exact ⟨hcover, γ, hraw, hdom, ε, hselect, hdoms,
    hheight.trans closedFour_circuitHeight_reference⟩


/-- The same positive comparison on every actual remaining-shell resampling.
This uses raw fibre stability; it is independent of the existing source-only
`exists_sourceSimpleOutermost_shellResampling` conclusion and makes no claim
that source-only outermostness alone would bound raw competitors. -/
theorem closedFour_raw_and_sourceSimple_selection_of_shell (h : SixInitial)
    (hh : RemainingShell closedSixGeometry closedFourGeometry outerSixAnchor
      outerSixAnchor_circuit outerSix_initialBoundaryCircuit sixConeInitialHeight
      closedFour_child_initial h) :
    RawSourceSimpleCover
      (initialParent closedSixGeometry outerSixAnchor outerSixAnchor_circuit
        outerSix_initialBoundaryCircuit h) ∧
      ∃ γ : LoopGeometry 0,
        genuineOutermostEssentialGeometry?
          (initialParent closedSixGeometry outerSixAnchor outerSixAnchor_circuit
            outerSix_initialBoundaryCircuit h) = some γ ∧
        γ.enclosed = diamond 4 ∧
        ∃ ε : SourceSimpleEligibleChild
          (initialParent closedSixGeometry outerSixAnchor outerSixAnchor_circuit
            outerSix_initialBoundaryCircuit h),
          sourceSimpleOutermostChild?
            (initialParent closedSixGeometry outerSixAnchor outerSixAnchor_circuit
              outerSix_initialBoundaryCircuit h) = some ε ∧
          ε.1.enclosed = diamond 4 ∧
          circuitHeight ε.1 (extendedHeight closedSixGeometry
            (initialInteriorEquiv closedSixGeometry outerSixAnchor
              outerSixAnchor_circuit outerSix_initialBoundaryCircuit h)) = 2 := by
  have houter := (closedFour_revealedFiberStable h hh).1
  obtain ⟨hcover, γ, hraw, hdom, ε, hselect, hdoms, hheight⟩ :=
    raw_and_sourceSimple_selection_of_simple_rawOutermost houter
      closedFour_simpleDiagonalLoop
  exact ⟨hcover, γ, hraw, hdom, ε, hselect, hdoms,
    hheight.trans (closedFour_circuitHeight_of_shell h hh)⟩

/-- The radius-ten diamond satisfies the finite model's actual connectivity
hypotheses, reusing the established general diamond proofs. -/
theorem diamondTen_finiteSimplyConnected : FiniteSimplyConnected (diamond 10) :=
  ⟨diamond_vertexConnected 10, diamond_complement_vertexConnected 10⟩

/-- The two-island full-plane height restricted to the actual finite parent is
an admissible `Height01` configuration, not merely an `IsHeight` countermodel.
Boundary vertices are on radius ten, where the constructed height is zero. -/
def twoIslandHeight01 : FiniteAlternating.Height01 (diamond 10) where
  val z := twoIslandHeight z.1
  property := by
    constructor
    · intro z w hzw
      exact (isHeight_iff_adjacent _).mp twoIslandHeight_isHeight z.1 w.1 hzw
    · intro z hz
      have hc : z.1 ∈ repeatedCircuit 10 := by
        rcases (mem_internalBoundary z).mp hz with he | hn | hw | hs
        · exact mem_repeatedCircuit_of_inside_outside z.2 he (Or.inl rfl)
        · exact mem_repeatedCircuit_of_inside_outside z.2 hn
            (Or.inr (Or.inr (Or.inl rfl)))
        · exact mem_repeatedCircuit_of_inside_outside z.2 hw
            (Or.inr (Or.inl (by simp [east, west])))
        · exact mem_repeatedCircuit_of_inside_outside z.2 hs
            (Or.inr (Or.inr (Or.inr (by simp [north, south]))))
      have hr : latticeRadius z.1 = 10 := mem_repeatedCircuit_iff.mp hc
      change twoIslandHeight z.1 = parityHeight z.1
      rw [twoIslandHeight_eq_zero_of_radius_ten hr]
      simp [parityHeight, evenVertex_of_latticeRadius_ten hr]

/-- The explicit counterexample is nonvacuous in the actual finite uniform
configuration space and simultaneously has a source-simple and a raw eligible
child, yet the raw-to-source-simple cover property fails. -/
theorem twoIsland_actual_client :
    twoIslandHeight01 ∈ (uniformHeight01Law (diamond 10)
      diamondTen_finiteSimplyConnected).support ∧
      SimpleDiagonalChildGeometry nearGeometry twoIslandParent ∧
      EssentialChildGeometry rawGeometry twoIslandParent ∧
      ¬ RawSourceSimpleCover twoIslandParent := by
  refine ⟨?_, near_sourceSimpleChild, rawGeometry_eligible,
    not_rawSourceSimpleCover_twoIslandParent⟩
  simp [uniformHeight01Law]

end
end SquareIce.RaySpinka.RawSimpleCover.Client
