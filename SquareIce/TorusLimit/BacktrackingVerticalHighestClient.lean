import SquareIce.TorusLimit.BacktrackingVerticalHighest
import SquareIce.TorusLimit.BacktrackingUpperDetourSurgeryClient

set_option warningAsError true

/-!
# Actual square-ice clients for the global vertical-area crossing

The clients use the normalized height of the existing full-plane
`lexEnvelopeState`.  They exercise both the strict detour inequality and the
selection over the complete actual self-avoiding catalogue.
-/

open SquareIce Environment.Torus

namespace SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.VerticalHighestClient

open Components InfiniteVolume OrderedRectangleCrossings UpperContactDetour UpperContactClient

noncomputable section

lemma lexVerticalCatalogueNonempty :
    (eligibleSelfAvoidingBoxPaths lexEnvelopeHeight 0 2 0 1 2).Nonempty :=
  eligibleSelfAvoidingBoxPaths_nonempty lexGeometricUpperPath_envelope_selfAvoiding

lemma normalized_lexVerticalCatalogueNonempty :
    (eligibleSelfAvoidingBoxPaths (normalizedHeight lexEnvelopeState) 0 2 0 1 2).Nonempty := by
  apply eligibleSelfAvoidingBoxPaths_nonempty
  rw [normalizedHeight_lexEnvelopeState]
  exact lexGeometricUpperPath_envelope_selfAvoiding

/-- The global selection on the normalized actual full-plane state is a
nonempty, literal self-avoiding crossing. -/
theorem normalized_verticalHighestCrossing_spec :
    SelfAvoidingPathCrossingAtStartIndex (normalizedHeight lexEnvelopeState) 0 2 0 1 2
      (verticalHighestCrossing (normalizedHeight lexEnvelopeState) 0 2 0 1 2
        normalized_lexVerticalCatalogueNonempty) :=
  verticalHighestCrossing_spec _ _ _ _ _ _ _

/-- No actual separated upper detour can improve the selected normalized
crossing. -/
theorem normalized_not_separatedUpperDetour_verticalHighestCrossing
    {raised : List Lattice}
    (hr : SeparatedUpperDetour (normalizedHeight lexEnvelopeState) 0 2 0 1 2
      (verticalHighestCrossing (normalizedHeight lexEnvelopeState) 0 2 0 1 2
        normalized_lexVerticalCatalogueNonempty) raised) : False :=
  not_separatedUpperDetour_verticalHighestCrossing _ _ _ _ _ _ _ hr

/-- The previously constructed genuine upper-contact replacement is a direct
consumer of the new strict vertical-area inequality. -/
theorem lexTopUpperContactDetour_verticalAreaRank_lt :
    verticalAreaRank 0 2 lexTopUpperContactDetour.replacement <
      verticalAreaRank 0 2 lexGeometricUpperPath := by
  apply lexTopUpperContactDetour.verticalAreaRank_replacement_lt_of_startIndex
    lexGeometricTopChordPath_envelope_selfAvoiding
    lexGeometricUpperPath_envelope_selfAvoiding
  exact separated_lexTopUpperContactDetour

/-- The direct upper chord has strictly lower vertical-area rank than the
original detour which minimizes the rejected path code. -/
theorem verticalAreaRank_topChord_lt_upper :
    verticalAreaRank 0 2 lexGeometricTopChordPath <
      verticalAreaRank 0 2 lexGeometricUpperPath := by
  norm_num [verticalAreaRank, verticalVertexWeight, verticalRankBase,
    verticalRankCeiling, centeredFaceBox, lexGeometricTopChordPath, lexGeometricUpperPath]

/-- The direct upper chord also precedes the lower chord in vertical area. -/
theorem verticalAreaRank_topChord_lt_lowerChord :
    verticalAreaRank 0 2 lexGeometricTopChordPath <
      verticalAreaRank 0 2 lexGeometricLowerChordPath := by
  norm_num [verticalAreaRank, verticalVertexWeight, verticalRankBase,
    verticalRankCeiling, centeredFaceBox, lexGeometricTopChordPath, lexGeometricLowerChordPath]

/-- The direct upper chord precedes its own lower continuation. -/
theorem verticalAreaRank_topChord_lt_topChordLower :
    verticalAreaRank 0 2 lexGeometricTopChordPath <
      verticalAreaRank 0 2 lexGeometricTopChordLowerPath := by
  norm_num [verticalAreaRank, verticalVertexWeight, verticalRankBase,
    verticalRankCeiling, centeredFaceBox, lexGeometricTopChordPath, lexGeometricTopChordLowerPath]

/-- **Global identification on the actual four-path catalogue.**  The minimum
vertical-area path is exactly the direct geometric upper chord, not the
code-minimal lower detour. -/
theorem verticalHighestCrossing_lexEnvelope_eq_topChord :
    verticalHighestCrossing lexEnvelopeHeight 0 2 0 1 2 lexVerticalCatalogueNonempty =
      lexGeometricTopChordPath := by
  have hspec := verticalHighestCrossing_spec lexEnvelopeHeight 0 2 0 1 2
    lexVerticalCatalogueNonempty
  have hmin := verticalHighestCrossing_min lexEnvelopeHeight 0 2 0 1 2
    lexVerticalCatalogueNonempty lexGeometricTopChordPath_envelope_selfAvoiding
  rcases lexEnvelope_selfAvoiding_eq_four hspec with hs | hs | hs | hs
  · rw [hs] at hmin
    exact (not_le_of_gt verticalAreaRank_topChord_lt_upper hmin).elim
  · rw [hs] at hmin
    exact (not_le_of_gt verticalAreaRank_topChord_lt_lowerChord hmin).elim
  · exact hs
  · rw [hs] at hmin
    exact (not_le_of_gt verticalAreaRank_topChord_lt_topChordLower hmin).elim

/-- The normalized actual-environment selection is the same direct chord. -/
theorem normalized_verticalHighestCrossing_eq_topChord :
    verticalHighestCrossing (normalizedHeight lexEnvelopeState) 0 2 0 1 2
      normalized_lexVerticalCatalogueNonempty = lexGeometricTopChordPath := by
  calc
    verticalHighestCrossing (normalizedHeight lexEnvelopeState) 0 2 0 1 2
        normalized_lexVerticalCatalogueNonempty =
      verticalHighestCrossing lexEnvelopeHeight 0 2 0 1 2 lexVerticalCatalogueNonempty :=
        verticalHighestCrossing_congr 0 2 0 1 2 normalizedHeight_lexEnvelopeState _ _
    _ = lexGeometricTopChordPath := verticalHighestCrossing_lexEnvelope_eq_topChord

/-- The globally selected path feeds the existing separated-maximum consumer
for the complete actual crossing catalogue. -/
theorem normalized_verticalHighestCrossing_separated_maximum {path : List Lattice}
    (hp : SelfAvoidingPathCrossingAtStartIndex (normalizedHeight lexEnvelopeState)
      0 2 0 1 2 path) :
    path = verticalHighestCrossing (normalizedHeight lexEnvelopeState) 0 2 0 1 2
        normalized_lexVerticalCatalogueNonempty ∨
      StrictlyDominatedSeparatedBranch
        (verticalHighestCrossing (normalizedHeight lexEnvelopeState) 0 2 0 1 2
          normalized_lexVerticalCatalogueNonempty) path 6 40 := by
  rw [normalized_verticalHighestCrossing_eq_topChord]
  rw [normalizedHeight_lexEnvelopeState] at hp
  exact lexGeometricTopChord_is_separated_maximum hp

end

end SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.VerticalHighestClient
