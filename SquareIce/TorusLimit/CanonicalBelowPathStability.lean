import SquareIce.TorusLimit.GeometricHighestPathObstruction
import SquareIce.TorusLimit.ExposedStartFibreObstruction

/-!
# Below-path stability across an actual scar

The oriented lexicographic path representative is compared on the scarred
`exposedHeight` and the scar-free `flatOddHeight`. At their common actual
positive start, every self-avoiding crossing has the same two possible second
vertices. Consequently the explicit upper path is code-minimal on both
heights, even though the exposed height has a negative start strictly below
it. This is a one-cell periodic exterior-stability example, not a general
highest-path exploration theorem.
-/

open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMPolarExplored

open Components InfiniteVolume DKKLMAuxiliary OrderedRectangleCrossings
open AdaptiveStartSideBlocking ExposedStartFibreObstruction

noncomputable section

/-- Geometry alone determines the first two vertices of every self-avoiding
crossing at the displayed width-one start, independently of the height away
from those vertices. -/
theorem exists_cons_cons_of_selfAvoiding_widthOne_start
    {h : Lattice → ℤ} {path : List Lattice}
    (hp : SelfAvoidingPathCrossingAtStartIndex h 0 1 0 1 1 path) :
    ∃ a b rest, path = a :: b :: rest ∧ a = (1, 23) ∧
      (b = (2, 24) ∨ b = (2, 22)) := by
  obtain ⟨z, ⟨w, hhead, hlast, hstart, hend, hsupp, hsigned⟩, hi⟩ := hp.1
  have hcross : CrossesFrom (SignedAgreementPath h) 0 1 0 1 z :=
    ⟨path, w, hhead, hlast, hstart, hend, hsupp, hsigned⟩
  have hz : z = (1, 23) := by
    have hz' := eq_rectangleStartVertex_of_crossesFrom hcross hi
    norm_num [rectangleStartVertex] at hz'
    exact hz'
  cases path with
  | nil => simp at hhead
  | cons a tail =>
      have haz : a = z := by simpa using hhead
      subst a
      cases tail with
      | nil =>
          have hwz : w = z := by simpa using hlast.symm
          subst w
          simp [crossingProgress, crossingStart] at hstart hend
          omega
      | cons b rest =>
          refine ⟨z, b, rest, rfl, hz, ?_⟩
          have hadj := (List.isChain_cons_cons.mp hsigned.2).1.1
          rw [hz] at hadj
          rcases hadj with h | h | h | h
          · left
            norm_num at h ⊢
            exact h
          · exfalso
            have hb := hsupp b (by simp)
            rw [h] at hb
            norm_num [mem_crossingRectangle_iff, crossingProgress,
              crossingOrder, crossingStart] at hb
          · right
            norm_num at h ⊢
            exact h
          · exfalso
            have hb := hsupp b (by simp)
            rw [h] at hb
            norm_num [mem_crossingRectangle_iff, crossingProgress,
              crossingOrder, crossingStart] at hb

/-- The upper two-vertex path is code-minimal at the width-one start for any
height. No flatness or positivity hypothesis away from the path is needed. -/
theorem flatOddTopPath_min_selfAvoiding_widthOne
    {h : Lattice → ℤ} {path : List Lattice}
    (hp : SelfAvoidingPathCrossingAtStartIndex h 0 1 0 1 1 path) :
    PathCodeLE (crossingPathCode 0 0 flatOddTopPath)
      (crossingPathCode 0 0 path) := by
  obtain ⟨a, b, rest, rfl, rfl, hb⟩ :=
    exists_cons_cons_of_selfAvoiding_widthOne_start hp
  simp only [crossingPathCode, crossingVertexCode, flatOddTopPath,
    crossingProgress, crossingOrder, List.map_cons, List.map_nil]
  rcases hb with rfl | rfl
  · cases rest with
    | nil => exact pathCodeLE_rfl
    | cons c rest =>
        apply pathCodeLE_cons_of_tail_le
        apply pathCodeLE_cons_of_tail_le
        exact pathCodeLE_of_lt List.Lex.nil
  · apply pathCodeLE_cons_of_tail_le
    apply pathCodeLE_cons_of_head_lt
    decide

/-- Eligibility of the explicit upper path forces it to be canonical at the
width-one start, regardless of the height everywhere else. -/
theorem flatOddTopPath_eq_canonical_of_selfAvoiding
    {h : Lattice → ℤ}
    (hp : SelfAvoidingPathCrossingAtStartIndex h 0 1 0 1 1 flatOddTopPath) :
    flatOddTopPath = canonicalSelfAvoidingPathAtStartIndex h 0 1 0 1 1
      (eligibleSelfAvoidingBoxPaths_nonempty hp) := by
  apply canonicalSelfAvoidingPathAtStartIndex_unique
  · exact hp
  · intro q hq
    exact flatOddTopPath_min_selfAvoiding_widthOne hq

/-- The displayed self-avoiding crossing depends only on its two height
values, not on the rest of the crossing rectangle. -/
theorem selfAvoiding_flatOddTopPath_congr {h g : Lattice → ℤ}
    (heq : ∀ v ∈ flatOddTopPath, h v = g v) :
    SelfAvoidingPathCrossingAtStartIndex h 0 1 0 1 1 flatOddTopPath ↔
      SelfAvoidingPathCrossingAtStartIndex g 0 1 0 1 1 flatOddTopPath := by
  have transfer {h g : Lattice → ℤ}
      (heq : ∀ v ∈ flatOddTopPath, h v = g v)
      (hp : SelfAvoidingPathCrossingAtStartIndex h 0 1 0 1 1 flatOddTopPath) :
      SelfAvoidingPathCrossingAtStartIndex g 0 1 0 1 1 flatOddTopPath := by
    refine ⟨?_, hp.2⟩
    obtain ⟨z, ⟨w, hhead, hlast, hstart, hend, hsupp, hsigned⟩, hi⟩ := hp.1
    exact ⟨z, ⟨w, hhead, hlast, hstart, hend, hsupp,
      highestStart_signedAgreementPath_congr heq hsigned⟩, hi⟩
  exact ⟨transfer heq, transfer (fun v hv => (heq v hv).symm)⟩

/-- Canonical top-path stability under equality on just the two path vertices.
In particular, any proposed resampling domain disjoint from that path preserves
the selected representative at this start. -/
theorem canonicalSelfAvoidingPath_congr_of_flatOddTopPath
    {h g : Lattice → ℤ}
    (hp : SelfAvoidingPathCrossingAtStartIndex h 0 1 0 1 1 flatOddTopPath)
    (heq : ∀ v ∈ flatOddTopPath, h v = g v) :
    canonicalSelfAvoidingPathAtStartIndex h 0 1 0 1 1
      (eligibleSelfAvoidingBoxPaths_nonempty hp) =
    canonicalSelfAvoidingPathAtStartIndex g 0 1 0 1 1
      (eligibleSelfAvoidingBoxPaths_nonempty
        ((selfAvoiding_flatOddTopPath_congr heq).mp hp)) := by
  rw [← flatOddTopPath_eq_canonical_of_selfAvoiding hp,
    ← flatOddTopPath_eq_canonical_of_selfAvoiding
      ((selfAvoiding_flatOddTopPath_congr heq).mp hp)]

/-- The explicit upper path is a self-avoiding crossing of the scarred height. -/
lemma exposedTopPath_selfAvoiding :
    SelfAvoidingPathCrossingAtStartIndex exposedHeight 0 1 0 1 1 flatOddTopPath :=
  ⟨exposedTopPath_hasPathCrossingAtStartIndex, by decide⟩

lemma exposedEligibleSelfAvoiding_nonempty :
    (eligibleSelfAvoidingBoxPaths exposedHeight 0 1 0 1 1).Nonempty :=
  eligibleSelfAvoidingBoxPaths_nonempty exposedTopPath_selfAvoiding

/-- The upper path is the canonical representative on the scarred height. -/
theorem flatOddTopPath_eq_canonical_exposed :
    flatOddTopPath = canonicalSelfAvoidingPathAtStartIndex
      exposedHeight 0 1 0 1 1 exposedEligibleSelfAvoiding_nonempty := by
  apply canonicalSelfAvoidingPathAtStartIndex_unique
  · exact exposedTopPath_selfAvoiding
  · intro q hq
    exact flatOddTopPath_min_selfAvoiding_widthOne hq

/-- A negative start below the revealed upper path does not change its
canonical representative. -/
theorem exposed_flat_canonicalSelfAvoidingPath_eq :
    canonicalSelfAvoidingPathAtStartIndex exposedHeight 0 1 0 1 1
      exposedEligibleSelfAvoiding_nonempty =
    canonicalSelfAvoidingPathAtStartIndex flatOddHeight 0 1 0 1 1
      flatOddEligibleSelfAvoiding_nonempty := by
  rw [← flatOddTopPath_eq_canonical_exposed, ← flatOddTopPath_eq_canonical]

/-- The singleton start-index history and its selected geometric path are both
unchanged by the scar below the path. -/
theorem exposed_flat_canonicalPathsOfHighestStartObservation_eq :
    canonicalSelfAvoidingPathsOfHighestStartObservation exposedHeight 0 1 0 1
      exposedHeight_highestStartObservation =
    canonicalSelfAvoidingPathsOfHighestStartObservation flatOddHeight 0 1 0 1
      flatOdd_highestStartObservation := by
  funext i
  fin_cases i
  simpa [canonicalSelfAvoidingPathsOfHighestStartObservation] using
    exposed_flat_canonicalSelfAvoidingPath_eq

/-- All integer lifts of the one exposed torus cell.  The orbit, rather than
just `(1,21)`, is needed by the literal exterior-height relation. -/
def exposedStartOrbit : Set Lattice :=
  {v | vertexMod 64 v = vertexMod 64 exposedStart}

lemma exposedStart_mem_exposedStartOrbit : exposedStart ∈ exposedStartOrbit := rfl

lemma exposedStartOrbit_subset_start_tail :
    exposedStartOrbit ⊆
      {v | ∃ k : ℕ, 2 ≤ k ∧ k < orderedStartBound 1 ∧
        v = rectangleStartVertex 0 1 0 k} ∪
      {v | v ∉ {u | integerToPlane u ∈ crossingRectangle 0 1 0}} := by
  intro v hv
  by_cases hr : integerToPlane v ∈ crossingRectangle 0 1 0
  · apply Or.inl
    have hv' := (mem_crossingRectangle_iff 0).mp hr
    have hv0 : v.1 = 1 ∨ v.1 = 2 := by
      norm_num [crossingProgress, crossingStart] at hv'
      omega
    change vertexMod 64 v = vertexMod 64 exposedStart at hv
    have hmod1 := congrArg Prod.fst hv
    have hmod2 := congrArg Prod.snd hv
    obtain ⟨a, ha⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub v.1 exposedStart.1 64).mp hmod1
    obtain ⟨b, hb⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub v.2 exposedStart.2 64).mp hmod2
    norm_num [exposedStart, rectangleStartVertex] at ha hb
    have hv1 : v.1 = 1 := by omega
    have hv2 : 0 ≤ v.2 ∧ v.2 ≤ 24 := by
      norm_num [crossingOrder] at hv'
      omega
    have hv2' : v.2 = 21 := by omega
    refine ⟨3, by norm_num, by norm_num [orderedStartBound], ?_⟩
    norm_num [rectangleStartVertex]
    exact Prod.ext hv1 hv2'
  · exact Or.inr hr

/-- The two displayed path vertices are frozen outside the exposed cell. -/
lemma flatOddTopPath_not_mem_exposedStartOrbit {v : Lattice}
    (hv : v ∈ flatOddTopPath) : v ∉ exposedStartOrbit := by
  change vertexMod 64 v ≠ vertexMod 64 exposedStart
  norm_num [flatOddTopPath] at hv
  rcases hv with rfl | rfl <;>
    norm_num [vertexMod, exposedStart, rectangleStartVertex] <;> decide

/-- The flat period-64 representative has the expected normalized height. -/
lemma normalizedHeight_flatBlockState :
    normalizedHeight (periodicLift flatBlockState.1) = flatOddHeight := by
  have hlift : periodicLift flatBlockState.1 =
      torusHeightEnvironment (flatOddTorusHeight 32) :=
    torusHeightEnvironment_eq_periodicLift 64 (flatOddTorusHeight 32)
  rw [hlift, normalizedHeight_torusHeightEnvironment]
  rfl

/-- The flat and scarred actual states agree exactly outside the exposed
periodic start cell. -/
theorem sameZeroWindingExterior_exposedStartOrbit_flat_exposed :
    SameZeroWindingExterior exposedStartOrbit flatBlockState exposedState := by
  intro v hv
  simp only [exposedState, flatBlockState, zeroWindingHeight_environmentOfHeight]
  exact exposedHeight_eq_flatOdd_of_mod_ne hv

/-- A nondependent top-path selection at the displayed start.  The empty list
is only the default when no crossing exists there. -/
noncomputable def canonicalWidthOneTopPath (h : Lattice → ℤ) : List Lattice :=
  if hne : (eligibleSelfAvoidingBoxPaths h 0 1 0 1 1).Nonempty then
    canonicalSelfAvoidingPathAtStartIndex h 0 1 0 1 1 hne
  else []

/-- A nondependent adaptive summary: the complete highest-start history and
the canonical path at the displayed start.  The separate theorem
`exposed_flat_canonicalPathsOfHighestStartObservation_eq` also compares every
entry of the singleton full-path family. -/
noncomputable def canonicalStartAndTopPathSummary (h : Lattice → ℤ) :
    List ℕ × List Lattice :=
  (highestStartObservation h 0 1 0 1, canonicalWidthOneTopPath h)

/-- The same summary read on an actual both-zero-winding torus environment. -/
noncomputable def zeroWindingStartAndTopPathSummary
    (ω : ZeroWindingEnvironment 64) : List ℕ × List Lattice :=
  canonicalStartAndTopPathSummary (normalizedHeight (periodicLift ω.1))

/-- The scar does not alter the displayed top-path default-free branch. -/
theorem exposed_flat_canonicalWidthOneTopPath_eq :
    canonicalWidthOneTopPath exposedHeight = canonicalWidthOneTopPath flatOddHeight := by
  unfold canonicalWidthOneTopPath
  rw [dif_pos exposedEligibleSelfAvoiding_nonempty,
    dif_pos flatOddEligibleSelfAvoiding_nonempty]
  exact exposed_flat_canonicalSelfAvoidingPath_eq

/-- The complete start history and selected top path are unchanged. -/
theorem exposed_flat_canonicalStartAndTopPathSummary_eq :
    canonicalStartAndTopPathSummary exposedHeight =
      canonicalStartAndTopPathSummary flatOddHeight := by
  unfold canonicalStartAndTopPathSummary
  rw [exposedHeight_highestStartObservation, flatOdd_highestStartObservation,
    exposed_flat_canonicalWidthOneTopPath_eq]

/-- Equality of the start-history/top-path summaries on the actual period-64
both-zero-winding states. -/
theorem exposed_flat_zeroWindingStartAndTopPathSummary_eq :
    zeroWindingStartAndTopPathSummary exposedState =
      zeroWindingStartAndTopPathSummary flatBlockState := by
  unfold zeroWindingStartAndTopPathSummary
  rw [normalizedHeight_exposedState, normalizedHeight_flatBlockState]
  exact exposed_flat_canonicalStartAndTopPathSummary_eq

/-- A concrete adaptive fibre relation across the scar: resample the exposed
start orbit and preserve the whole start history and selected top path.  The
full singleton path-family equality is proved separately above.  This is only
a pair theorem, not the universal `AdaptiveZeroWindingObservationRule`. -/
theorem sameAdaptiveZeroWindingExterior_exposed_flat :
    SameAdaptiveZeroWindingExterior zeroWindingStartAndTopPathSummary
      (fun _ => exposedStartOrbit) exposedState flatBlockState := by
  refine ⟨exposed_flat_zeroWindingStartAndTopPathSummary_eq.symm, ?_⟩
  exact sameZeroWindingExterior_symm
    sameZeroWindingExterior_exposedStartOrbit_flat_exposed

end

end SquareIce.TorusLimit.DKKLMPolarExplored
