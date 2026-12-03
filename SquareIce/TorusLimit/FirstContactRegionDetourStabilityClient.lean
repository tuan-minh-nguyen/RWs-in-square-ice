import SquareIce.TorusLimit.FirstContactRegionDetourStability
import SquareIce.TorusLimit.PlanarRegionDetourStabilityClient

set_option warningAsError true

/-!
# Native first-hit repair of the earlier-contact obstruction

The old `earlierContactDetour` skips the common vertex `(2,0)` and cuts at
`(4,0)`; hence it fails the whole-tail freshness certificate. Cutting at the
actual first hit instead gives `earlierFirstContactDetour`. Its arcs are
noncrossing and strictly column-dominated, and its exact replacement has
conditional measure one on the corresponding actual period-64 adaptive fibre.
-/

open scoped ENNReal
open MeasureTheory ProbabilityTheory Set
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.BacktrackingExterior.PlanarRegion.FirstContact.NativeClient

open InfiniteVolume EnvironmentCompact OrderedRectangleCrossings Components
open SquareIce.TorusLimit
open SquareIce.TorusLimit.DKKLMAuxiliary.ProjectedSignedLaw
open SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope
open SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.BacktrackingExterior.PlanarRegion.ContactObstruction
open UpperContactDetour

noncomputable section

/-- The skipped late-contact example is not a first-later-contact detour:
`(2,0)` belongs both to its retained upper interior and to its lower tail. -/
theorem earlierContactDetour_not_firstLaterContact :
    ¬ FirstLaterContact earlierContactDetour := by
  intro hf
  have hu : (2, 0) ∈ earlierContactDetour.upperPrefix := by decide
  have hl : (2, 0) ∈ earlierContactDetour.lowerPrefix ++
      earlierContactDetour.right :: earlierContactDetour.lowerSuffix := by decide
  exact List.disjoint_left.mp hf hu hl

/-- Take the actual first later hit `(2,0)`, rather than the artificial later
contact `(4,0)` used by the obstruction example. -/
def earlierFirstContactDetour : UpperContactDetour earlierUpper earlierLower where
  commonPrefix := []
  left := (0, 0)
  right := (2, 0)
  upperPrefix := [(1, 1)]
  lowerPrefix := [(1, -1)]
  upperSuffix := [(3, 1), (4, 0)]
  lowerSuffix := [(3, -1), (4, 0)]
  upper_eq := rfl
  lower_eq := rfl
  fresh := by simp

/-- The first-hit replacement uses the upper arc through `(1,1)` and the lower
suffix through `(3,-1)`. -/
@[simp] theorem earlierFirstContactDetour_replacement :
    earlierFirstContactDetour.replacement =
      [(0, 0), (1, 1), (2, 0), (3, -1), (4, 0)] := rfl

/-- The explicit cut has the whole-tail first-contact certificate. -/
theorem earlierFirstContactDetour_firstLaterContact :
    FirstLaterContact earlierFirstContactDetour := by
  simp [FirstLaterContact, earlierFirstContactDetour]

/-- Consequently its retained and removed arcs are noncrossing. -/
theorem earlierFirstContactDetour_noncrossing :
    earlierFirstContactDetour.lowerPrefix.Disjoint
      (retainedUpperArc earlierFirstContactDetour) :=
  lowerPrefix_disjoint_retainedUpperArc_of_firstLaterContact
    earlierFirstContactDetour earlierFirstContactDetour_firstLaterContact (by decide)

/-- The retained arc is itself a literal separating region. -/
theorem earlierFirstContactDetour_regionSeparatedAbove_retained :
    RegionSeparatedAbove earlierFirstContactDetour
      {u | u ∈ retainedUpperArc earlierFirstContactDetour} :=
  regionSeparatedAbove_retainedArc_of_firstLaterContact
    earlierFirstContactDetour earlierFirstContactDetour_firstLaterContact (by decide)

/-- In this native example the stronger epigraph certificate is available too. -/
theorem earlierFirstContactDetour_columnwiseAbove :
    ColumnwiseAbove earlierFirstContactDetour := by
  norm_num [ColumnwiseAbove, retainedUpperArc, earlierFirstContactDetour]

/-- The actual first-hit decomposition is above-separated by the strict
lower-arc epigraph. -/
theorem earlierFirstContactDetour_regionSeparatedAbove_epigraph :
    RegionSeparatedAbove earlierFirstContactDetour
      (lowerArcEpigraph earlierFirstContactDetour) :=
  regionSeparatedAbove_of_columnwiseAbove earlierFirstContactDetour
    earlierFirstContactDetour_columnwiseAbove

lemma earlierUpper_originalState_firstContact :
    SelfAvoidingPathCrossingAtStartIndex (zeroWindingHeight earlierOriginalState).1.1
      (-4, 0) 4 0 1 96 earlierUpper := by
  simp only [earlierOriginalState, zeroWindingHeight_spinEnvironment64, spinTorusHeight64]
  exact earlierUpper_selfAvoiding

lemma earlierLower_originalState_firstContact :
    SelfAvoidingPathCrossingAtStartIndex (zeroWindingHeight earlierOriginalState).1.1
      (-4, 0) 4 0 1 96 earlierLower := by
  simp only [earlierOriginalState, zeroWindingHeight_spinEnvironment64, spinTorusHeight64]
  exact earlierLower_selfAvoiding

/-- Correcting the late cut to the actual first contact gives certainty, not
the old strictly-intermediate path-event mass. The state and both input paths
are the actual period-64 both-zero-winding ones from the earlier obstruction. -/
theorem earlierFirstContact_adaptive_replacement_eq_one :
    (adaptiveZeroWindingExteriorConditionalLaw
      (fun _ : ZeroWindingEnvironment 64 => ())
      (fun _ : Unit => lowerArcRegion earlierFirstContactDetour)
      earlierOriginalState).toMeasure
        (detourReplacementCrossingEvent earlierFirstContactDetour
          (-4, 0) 4 0 1 96) = 1 :=
  adaptiveZeroWindingExteriorConditionalLaw_replacement_eq_one_of_firstLaterContact
    earlierFirstContactDetour earlierFirstContactDetour_firstLaterContact
    (fun _ => ()) earlierUpper_originalState_firstContact
    earlierLower_originalState_firstContact

end

end SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.BacktrackingExterior.PlanarRegion.FirstContact.NativeClient
