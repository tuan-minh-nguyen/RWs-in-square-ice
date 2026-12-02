import SquareIce.TorusLimit.BacktrackingUpperDetourSurgery

set_option warningAsError true

/-!
# Actual square-ice client for upper-contact detour surgery

The repository's ten-vertex `lexEnvelopeHeight` has a lower detour and a direct
upper chord with five vertices before their first split and a later common
contact.  The initial first-contact operation sees the second vertex at once
and can return the lower detour unchanged.  Upper-contact replacement instead
returns the direct upper chord and removes both vertices of the lower arc.

The same result is checked on the normalized height of the actual full-plane
`lexEnvelopeState`.  This remains a finite real-object client, not a global
highest-crossing or probability theorem.
-/

open SquareIce Environment.Torus

namespace SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.UpperContactClient

open Components InfiniteVolume OrderedRectangleCrossings
open SquareIce.TorusLimit.DKKLMPolarExplored
open SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope
open SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.UpperContactDetour

/-- The first later contact after the common head is the common second vertex.
Retaining the top chord's one-vertex prefix and the lower path's suffix from
that vertex returns the lower path, not an upper improvement. -/
def naiveSharedPrefixContactOutput : List Lattice :=
  sharedVertexSplice [(2, 46)] (3, 45) (lexGeometricUpperPath.drop 2)

/-- The naive initial-contact output is exactly the original lower detour. -/
theorem naiveSharedPrefixContactOutput_eq_lower :
    naiveSharedPrefixContactOutput = lexGeometricUpperPath := by
  decide

/-- That unchanged output is still strictly dominated by the direct upper
chord in the existing horizontal branch-separation order. -/
theorem naiveSharedPrefixContactOutput_strictly_dominated :
    StrictlyDominatedSeparatedBranch lexGeometricTopChordPath
      naiveSharedPrefixContactOutput 6 40 := by
  rw [naiveSharedPrefixContactOutput_eq_lower]
  exact lexGeometricTopChord_is_separated_maximum
    lexGeometricUpperPath_envelope_selfAvoiding |>.resolve_left (by
      norm_num [lexGeometricUpperPath, lexGeometricTopChordPath])

/-- The upper and lower paths decomposed at their genuine post-prefix contact.
The upper arc is the two-vertex chord `(3,41) -- (4,40)`. -/
def lexTopUpperContactDetour :
    UpperContactDetour lexGeometricTopChordPath lexGeometricUpperPath where
  commonPrefix := [(2, 46), (3, 45), (2, 44), (3, 43), (2, 42)]
  left := (3, 41)
  right := (4, 40)
  upperPrefix := []
  lowerPrefix := [(2, 40), (3, 39)]
  upperSuffix := []
  lowerSuffix := []
  upper_eq := by decide
  lower_eq := by decide
  fresh := by simp

/-- The replacement is literally the direct upper chord. -/
theorem replacement_lexTopUpperContactDetour :
    lexTopUpperContactDetour.replacement = lexGeometricTopChordPath := by
  decide

/-- The two arc interiors are disjoint, lie on opposite weak sides of `y=40`,
and the lower arc has a strict witness `(3,39)`. -/
theorem separated_lexTopUpperContactDetour :
    lexTopUpperContactDetour.SeparatedBelow 40 := by
  unfold UpperContactDetour.SeparatedBelow lexTopUpperContactDetour
  refine ⟨by decide, by decide, ⟨(3, 39), by simp, by norm_num⟩, ?_⟩
  simp [List.disjoint_left]

/-- Both lower-arc vertices disappear from the replacement. -/
theorem lowerArc_lexTopUpperContactDetour_not_mem_replacement {v : Lattice}
    (hv : v ∈ lexTopUpperContactDetour.lowerPrefix) :
    v ∉ lexTopUpperContactDetour.replacement :=
  not_mem_replacement_of_mem_lowerPrefix lexTopUpperContactDetour
    separated_lexTopUpperContactDetour
    lexGeometricUpperPath_envelope_selfAvoiding.2 hv

/-- The replacement is an actual self-avoiding crossing for the finite-spin
height, derived from the two input crossings rather than assumed afresh. -/
theorem lexTopUpperContactDetour_replacement_selfAvoiding :
    SelfAvoidingPathCrossingAtStartIndex lexEnvelopeHeight 0 2 0 1 2
      lexTopUpperContactDetour.replacement := by
  apply selfAvoidingPathCrossingAtStartIndex_replacement lexTopUpperContactDetour
  · exact lexGeometricTopChordPath_envelope_selfAvoiding
  · exact lexGeometricUpperPath_envelope_selfAvoiding

/-- The same replacement is a crossing of the normalized height of the actual
full-plane square-ice environment. -/
theorem normalized_lexTopUpperContactDetour_replacement_selfAvoiding :
    SelfAvoidingPathCrossingAtStartIndex (normalizedHeight lexEnvelopeState)
      0 2 0 1 2 lexTopUpperContactDetour.replacement := by
  rw [normalizedHeight_lexEnvelopeState]
  exact lexTopUpperContactDetour_replacement_selfAvoiding

/-- Direct separated-maximum consumer: the path obtained by surgery is the
upper representative for the complete actual four-path catalogue. -/
theorem lexTopUpperContactDetour_separated_maximum {path : List Lattice}
    (hp : SelfAvoidingPathCrossingAtStartIndex lexEnvelopeHeight 0 2 0 1 2 path) :
    path = lexTopUpperContactDetour.replacement ∨
      StrictlyDominatedSeparatedBranch lexTopUpperContactDetour.replacement path 6 40 := by
  rw [replacement_lexTopUpperContactDetour]
  exact lexGeometricTopChord_is_separated_maximum hp

/-- Combined normalized real-object statement: surgery produces the direct
upper chord, preserves the literal crossing predicate, and removes every
vertex of the original lower detour. -/
theorem normalized_lexEnvelope_upperContactSurgery :
    lexTopUpperContactDetour.replacement = lexGeometricTopChordPath ∧
      SelfAvoidingPathCrossingAtStartIndex (normalizedHeight lexEnvelopeState)
        0 2 0 1 2 lexGeometricTopChordPath ∧
      ∀ v ∈ lexTopUpperContactDetour.lowerPrefix,
        v ∉ lexTopUpperContactDetour.replacement := by
  refine ⟨replacement_lexTopUpperContactDetour, ?_, ?_⟩
  · rw [← replacement_lexTopUpperContactDetour]
    exact normalized_lexTopUpperContactDetour_replacement_selfAvoiding
  · intro v hv
    exact lowerArc_lexTopUpperContactDetour_not_mem_replacement hv

/-- A second contact decomposition with one internal vertex on each side.
The replacement is the lower-chord path; this example exercises non-empty
freshness and both non-empty arc lists. -/
def lexNontrivialContactDetour :
    UpperContactDetour lexGeometricUpperPath lexGeometricTopChordLowerPath where
  commonPrefix := [(2, 46), (3, 45), (2, 44), (3, 43), (2, 42)]
  left := (3, 41)
  right := (3, 39)
  upperPrefix := [(2, 40)]
  lowerPrefix := [(4, 40)]
  upperSuffix := [(4, 40)]
  lowerSuffix := [(4, 38)]
  upper_eq := by decide
  lower_eq := by decide
  fresh := by simp

/-- The second replacement is exactly the actual lower-chord candidate. -/
theorem replacement_lexNontrivialContactDetour :
    lexNontrivialContactDetour.replacement = lexGeometricLowerChordPath := by
  decide

/-- The non-empty-interior replacement remains an actual crossing. -/
theorem lexNontrivialContactDetour_replacement_selfAvoiding :
    SelfAvoidingPathCrossingAtStartIndex lexEnvelopeHeight 0 2 0 1 2
      lexNontrivialContactDetour.replacement := by
  apply selfAvoidingPathCrossingAtStartIndex_replacement lexNontrivialContactDetour
  · exact lexGeometricUpperPath_envelope_selfAvoiding
  · exact lexGeometricTopChordLowerPath_envelope_selfAvoiding

/-- Normalized-height form of the non-empty-interior surgery. -/
theorem normalized_lexNontrivialContactDetour_replacement_selfAvoiding :
    SelfAvoidingPathCrossingAtStartIndex (normalizedHeight lexEnvelopeState)
      0 2 0 1 2 lexNontrivialContactDetour.replacement := by
  rw [normalizedHeight_lexEnvelopeState]
  exact lexNontrivialContactDetour_replacement_selfAvoiding

/-- Using only the common prefix and a later contact invokes the generic
first-contact constructor.  No `UpperContactDetour` or freshness witness is
supplied to this real-object client. -/
theorem normalized_lexEnvelope_contactConstructed_replacement :
    ∃ r : List Lattice,
      SelfAvoidingPathCrossingAtStartIndex (normalizedHeight lexEnvelopeState)
        0 2 0 1 2 r ∧
      r.getLast? = lexGeometricUpperPath.getLast? ∧
      ∀ v ∈ r, v ∈ lexGeometricTopChordPath ∨ v ∈ lexGeometricUpperPath := by
  rw [normalizedHeight_lexEnvelopeState]
  apply exists_selfAvoidingPathCrossingAtStartIndex_replacement_of_sharedPrefix
    (common := [(2, 46), (3, 45), (2, 44), (3, 43), (2, 42)])
    (sharedLeft := (3, 41)) (upperTail := [(4, 40)])
    (lowerTail := [(2, 40), (3, 39), (4, 40)])
  · decide
  · decide
  · exact ⟨(4, 40), by simp, by simp⟩
  · exact lexGeometricTopChordPath_envelope_selfAvoiding
  · exact lexGeometricUpperPath_envelope_selfAvoiding

end SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.UpperContactClient
