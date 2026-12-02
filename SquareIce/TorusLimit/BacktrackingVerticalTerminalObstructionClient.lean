import SquareIce.TorusLimit.BacktrackingVerticalTerminalObstruction

set_option warningAsError true

/-!
# Actual full-plane client for the vertical-rank terminal obstruction

The mathematical source uses a finite-spin one-Lipschitz height. This client
rewrites it as the normalized height of its actual `arrowOfHeight` environment
and supplies both required nonempty catalogues explicitly.
-/

open SquareIce Environment.Torus

namespace SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.VerticalTerminalObstruction.Client

open Components InfiniteVolume OrderedRectangleCrossings VerticalTerminalObstruction

noncomputable section

/-- The short crossing makes the auxiliary-height catalogue nonempty. -/
lemma terminalCatalogueNonempty :
    (eligibleSelfAvoidingBoxPaths terminalHeight 0 2 0 1 12).Nonempty :=
  eligibleSelfAvoidingBoxPaths_nonempty shortTerminalPath_selfAvoiding

/-- The same crossing makes the normalized full-plane catalogue nonempty. -/
lemma normalizedTerminalCatalogueNonempty :
    (eligibleSelfAvoidingBoxPaths (normalizedHeight terminalState) 0 2 0 1 12).Nonempty := by
  rw [normalizedHeight_terminalState]
  exact terminalCatalogueNonempty

/-- The backtracking highest-contact crossing is realized on the normalized
height of the actual full-plane square-ice environment. -/
theorem normalized_highTerminalPath_selfAvoiding :
    SelfAvoidingPathCrossingAtStartIndex (normalizedHeight terminalState)
      0 2 0 1 12 highTerminalPath := by
  rw [normalizedHeight_terminalState]
  exact highTerminalPath_selfAvoiding

/-- The height rewrite identifies the two vertical-rank selections, including
the proof-independent choice arguments. -/
theorem verticalHighestCrossing_normalized_eq :
    verticalHighestCrossing (normalizedHeight terminalState) 0 2 0 1 12
      normalizedTerminalCatalogueNonempty =
    verticalHighestCrossing terminalHeight 0 2 0 1 12 terminalCatalogueNonempty := by
  exact verticalHighestCrossing_congr 0 2 0 1 12 normalizedHeight_terminalState
    normalizedTerminalCatalogueNonempty terminalCatalogueNonempty

/-- The actual normalized full-plane state contains a backtracking path with
highest right-side contact 42. -/
theorem normalized_highTerminalPath_isHighestRightContact :
    IsHighestRightContact (normalizedHeight terminalState) highTerminalPath (4, 42) := by
  rw [normalizedHeight_terminalState]
  exact highTerminalPath_isHighestRightContact

/-- **Native client of the checked obstruction.** On the actual normalized
full-plane environment, the vertical-rank minimizer cannot be any highest
right-contact crossing. -/
theorem normalized_verticalHighestCrossing_not_isHighestRightContact {w : Lattice} :
    ¬ IsHighestRightContact (normalizedHeight terminalState)
      (verticalHighestCrossing (normalizedHeight terminalState) 0 2 0 1 12
        normalizedTerminalCatalogueNonempty) w := by
  rw [verticalHighestCrossing_normalized_eq, normalizedHeight_terminalState]
  exact verticalHighestCrossing_not_isHighestRightContact terminalCatalogueNonempty

end

end SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.VerticalTerminalObstruction.Client
