import SquareIce.TorusLimit.ExposedStartFibreObstruction

/-!
# Enlarging an exposed-start fibre can destroy start-index stability

Two actual period-64 both-zero-winding heights agree outside the residue
classes `(1,21)` and `(2,20)`. The flat one satisfies the concrete protective
event. The other has the same positive index-one path and an additional
negative index-three crossing. Thus enlarging the fibre repairs protective
support but destroys stability of the canonical start-index summary.

This is not a highest-geometric-path construction, a circuit estimate, or a
positive fibre-uniform decrement.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.ExposedDomainStabilityObstruction

open Components InfiniteVolume EnvironmentCompact OrderedRectangleCrossings
open SquareIce.TorusLimit.OrderedPairDecrement
open SquareIce.TorusLimit.AdaptiveStartSideBlocking
open SquareIce.TorusLimit.DKKLMPolarExplored
open SquareIce.TorusLimit.ExposedStartFibreObstruction
open SquareIce.TorusLimit.DKKLMAuxiliary.ProjectedSignedLaw

noncomputable section

/-- The second endpoint of the new negative width-one crossing. -/
def negativeEnd : Lattice := (2, 20)

lemma evenFace_negativeEnd : EvenFace negativeEnd := by
  norm_num [negativeEnd, EvenFace, Int.even_iff]

lemma vertexMod_exposedStart_ne_negativeEnd :
    vertexMod 64 exposedStart ≠ vertexMod 64 negativeEnd := by
  norm_num [vertexMod, exposedStart, rectangleStartVertex, negativeEnd]
  decide

lemma vertexMod_zero_ne_negativeEnd :
    vertexMod 64 0 ≠ vertexMod 64 negativeEnd := by
  norm_num [vertexMod, negativeEnd]
  decide

/-- Exactly the start and endpoint of the displayed negative path are minus. -/
def twoDefectSpin : Vertex 64 → Bool :=
  fun v => decide (v ≠ vertexMod 64 exposedStart ∧ v ≠ vertexMod 64 negativeEnd)

/-- The canonical one-Lipschitz lift of the two-defect even-spin field. -/
noncomputable def twoDefectHeight : Lattice → ℤ :=
  evenSpinHeight twoDefectSpin

lemma twoDefectHeight_add_horizontal (x : Lattice) :
    twoDefectHeight (x + (((64 : ℕ) : ℤ), 0)) = twoDefectHeight x := by
  have hn₁ : Even (((64 : ℕ) : ℤ)) := ⟨32, by norm_num⟩
  have hn₀ : Even (0 : ℤ) := ⟨0, by simp⟩
  have hmod : vertexMod 64 (x + (((64 : ℕ) : ℤ), 0)) = vertexMod 64 x := by
    norm_num [vertexMod]
    decide
  simp only [twoDefectHeight, evenSpinHeight]
  rw [evenFace_add_even_displacement hn₁ hn₀, hmod]

lemma twoDefectHeight_add_vertical (x : Lattice) :
    twoDefectHeight (x + (0, ((64 : ℕ) : ℤ))) = twoDefectHeight x := by
  have hn₁ : Even (((64 : ℕ) : ℤ)) := ⟨32, by norm_num⟩
  have hn₀ : Even (0 : ℤ) := ⟨0, by simp⟩
  have hmod : vertexMod 64 (x + (0, ((64 : ℕ) : ℤ))) = vertexMod 64 x := by
    norm_num [vertexMod]
    decide
  simp only [twoDefectHeight, evenSpinHeight]
  rw [evenFace_add_even_displacement hn₀ hn₁, hmod]

lemma twoDefectHeight_zero : twoDefectHeight 0 = 0 := by
  have hs : twoDefectSpin (vertexMod 64 0) = true := by
    simp [twoDefectSpin, vertexMod_zero_ne_exposedStart,
      vertexMod_zero_ne_negativeEnd]
  simp [twoDefectHeight, evenSpinHeight, hs, EvenFace]

/-- The displayed height descends to a period-64 torus height. -/
noncomputable def twoDefectTorusHeight : TorusHeight 64 where
  val := ⟨twoDefectHeight, twoDefectHeight_zero,
    evenSpinHeight_oneLipschitz twoDefectSpin⟩
  property x := ⟨twoDefectHeight_add_horizontal x, twoDefectHeight_add_vertical x⟩

/-- Away from both defect residues the constructed height is flat-odd. -/
lemma twoDefectHeight_eq_flatOdd_of_mod_ne {z : Lattice}
    (hzs : vertexMod 64 z ≠ vertexMod 64 exposedStart)
    (hze : vertexMod 64 z ≠ vertexMod 64 negativeEnd) :
    twoDefectHeight z = flatOddHeight z := by
  by_cases he : EvenFace z
  · have hs : twoDefectSpin (vertexMod 64 z) = true := by
      simp [twoDefectSpin, hzs, hze]
    simp [twoDefectHeight, evenSpinHeight, flatOddHeight_apply, he, hs]
  · simp [twoDefectHeight, evenSpinHeight, flatOddHeight_apply, he]

lemma evenSpin_twoDefectHeight_exposedStart :
    evenSpin twoDefectHeight exposedStart = -1 := by
  have hs : twoDefectSpin (vertexMod 64 exposedStart) = false := by
    simp [twoDefectSpin]
  norm_num [evenSpin, twoDefectHeight, evenSpinHeight,
    evenFace_exposedStart, hs, signPow]

lemma evenSpin_twoDefectHeight_negativeEnd :
    evenSpin twoDefectHeight negativeEnd = -1 := by
  have hs : twoDefectSpin (vertexMod 64 negativeEnd) = false := by
    simp [twoDefectSpin]
  norm_num [evenSpin, twoDefectHeight, evenSpinHeight,
    evenFace_negativeEnd, hs, signPow]

/-- The previously exposed top path avoids both defect residue classes. -/
lemma flatOddTopPath_twoDefectHeight (v : Lattice) (hv : v ∈ flatOddTopPath) :
    flatOddHeight v = twoDefectHeight v := by
  symm
  apply twoDefectHeight_eq_flatOdd_of_mod_ne
  · norm_num [flatOddTopPath] at hv
    rcases hv with rfl | rfl <;>
      norm_num [vertexMod, exposedStart, rectangleStartVertex] <;> decide
  · norm_num [flatOddTopPath] at hv
    rcases hv with rfl | rfl <;>
      norm_num [vertexMod, negativeEnd] <;> decide

lemma twoDefectTopPath_signed :
    SignedAgreementPath twoDefectHeight 1 flatOddTopPath := by
  exact highestStart_signedAgreementPath_congr
    flatOddTopPath_twoDefectHeight flatOddTopPath_signed

/-- The positive index-one path remains present after adding the two defects. -/
lemma twoDefectTopPath_hasPathCrossingAtStartIndex :
    HasPathCrossingAtStartIndex twoDefectHeight 0 1 0 1 1 flatOddTopPath := by
  refine ⟨(1, 23), ?_, by norm_num [crossingOrder]⟩
  obtain ⟨w, hhead, hlast, hstart, hend, hsupp, hsigned⟩ :=
    flatOddTopPath_crossesFromOnPath
  exact ⟨w, hhead, hlast, hstart, hend, hsupp, twoDefectTopPath_signed⟩

lemma twoDefectHeight_hasPositiveCrossingAtStartIndex_one :
    HasCrossingAtStartIndex twoDefectHeight 0 1 0 1 1 :=
  hasCrossingAtStartIndex_of_hasPathCrossingAtStartIndex
    twoDefectTopPath_hasPathCrossingAtStartIndex

/-- A two-vertex negative path immediately below the revealed positive path. -/
def twoDefectNegativePath : List Lattice := [exposedStart, negativeEnd]

lemma twoDefectNegativePath_signed :
    SignedAgreementPath twoDefectHeight (-1) twoDefectNegativePath := by
  constructor
  · rw [List.forall_iff_forall_mem]
    intro v hv
    norm_num [twoDefectNegativePath] at hv
    rcases hv with rfl | rfl
    · exact ⟨evenFace_exposedStart, evenSpin_twoDefectHeight_exposedStart⟩
    · exact ⟨evenFace_negativeEnd, evenSpin_twoDefectHeight_negativeEnd⟩
  · norm_num [twoDefectNegativePath, List.IsChain, AgreementDiagonal,
      DiagonalAdjacent, exposedStart, negativeEnd, rectangleStartVertex]
    exact ⟨evenFace_exposedStart,
      evenSpin_twoDefectHeight_exposedStart.trans
        evenSpin_twoDefectHeight_negativeEnd.symm⟩

lemma twoDefectNegativePath_crossesFromOnPath :
    CrossesFromOnPath twoDefectHeight 0 1 0 (-1) exposedStart
      twoDefectNegativePath := by
  refine ⟨negativeEnd, by norm_num [twoDefectNegativePath],
    by norm_num [twoDefectNegativePath], ?_, ?_, ?_, twoDefectNegativePath_signed⟩
  · norm_num [exposedStart, rectangleStartVertex, crossingProgress, crossingStart]
  · norm_num [negativeEnd, crossingProgress, crossingStart]
  · intro v hv
    norm_num [twoDefectNegativePath] at hv
    rcases hv with rfl | rfl <;>
      norm_num [exposedStart, negativeEnd, rectangleStartVertex,
        mem_crossingRectangle_iff, crossingProgress, crossingOrder, crossingStart]

/-- The defect state has a genuine negative crossing at start index three. -/
lemma twoDefectNegativePath_hasPathCrossingAtStartIndex :
    HasPathCrossingAtStartIndex twoDefectHeight 0 1 0 (-1) 3
      twoDefectNegativePath := by
  exact ⟨exposedStart, twoDefectNegativePath_crossesFromOnPath,
    by norm_num [exposedStart, rectangleStartVertex, crossingOrder]⟩

lemma twoDefectHeight_hasNegativeCrossingAtStartIndex_three :
    HasCrossingAtStartIndex twoDefectHeight 0 1 0 (-1) 3 :=
  hasCrossingAtStartIndex_of_hasPathCrossingAtStartIndex
    twoDefectNegativePath_hasPathCrossingAtStartIndex

/-- Positive index one followed by negative index three is an ordered pair. -/
lemma twoDefectHeight_hasOrderedCrossings_two :
    HasOrderedCrossings twoDefectHeight 0 1 0 1 2 := by
  rw [← hasOrderedCrossingIndices_iff]
  let w : Fin 2 → ℕ := fun i => if i.1 = 0 then 1 else 3
  refine ⟨w, ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [w]
  · intro i
    fin_cases i
    · refine ⟨by norm_num [w, orderedStartBound], ?_⟩
      simpa [w] using twoDefectHeight_hasPositiveCrossingAtStartIndex_one
    · refine ⟨by norm_num [w, orderedStartBound], ?_⟩
      simpa [w] using twoDefectHeight_hasNegativeCrossingAtStartIndex_three

lemma two_le_length_twoDefectObservation :
    2 ≤ (highestStartObservation twoDefectHeight 0 1 0 1).length :=
  (le_length_highestStartObservation_iff twoDefectHeight 0 1 0 1 2).mpr
    twoDefectHeight_hasOrderedCrossings_two

/-- The new negative crossing changes the canonical start-index summary. -/
lemma twoDefectObservation_ne_flatOddObservation :
    highestStartObservation twoDefectHeight 0 1 0 1 ≠
      highestStartObservation flatOddHeight 0 1 0 1 := by
  rw [flatOdd_highestStartObservation]
  intro heq
  have hlen := two_le_length_twoDefectObservation
  rw [heq] at hlen
  norm_num at hlen

/-- An actual both-zero-winding representative of the two-defect height. -/
noncomputable def twoDefectState : ZeroWindingEnvironment 64 :=
  zeroWindingEnvironmentOfHeight 64 twoDefectTorusHeight

local instance twoDefectNonempty : Nonempty (ZeroWindingEnvironment 64) :=
  ⟨twoDefectState⟩

lemma normalizedHeight_twoDefectState :
    normalizedHeight (periodicLift twoDefectState.1) = twoDefectHeight := by
  have hlift : periodicLift twoDefectState.1 =
      torusHeightEnvironment twoDefectTorusHeight :=
    torusHeightEnvironment_eq_periodicLift 64 twoDefectTorusHeight
  rw [hlift, normalizedHeight_torusHeightEnvironment]
  rfl

lemma normalizedHeight_flatBlockState :
    normalizedHeight (periodicLift flatBlockState.1) = flatOddHeight := by
  have hlift : periodicLift flatBlockState.1 =
      torusHeightEnvironment (flatOddTorusHeight 32) :=
    torusHeightEnvironment_eq_periodicLift 64 (flatOddTorusHeight 32)
  rw [hlift, normalizedHeight_torusHeightEnvironment]
  rfl

/-- Resample exactly the two defect residue classes. -/
def defectDomain : Set Lattice :=
  {v | vertexMod 64 v = vertexMod 64 exposedStart ∨
    vertexMod 64 v = vertexMod 64 negativeEnd}

lemma exposedStart_mem_defectDomain : exposedStart ∈ defectDomain :=
  Or.inl rfl

lemma negativeEnd_mem_defectDomain : negativeEnd ∈ defectDomain :=
  Or.inr rfl

lemma flatOddTopPath_not_mem_defectDomain {v : Lattice} (hv : v ∈ flatOddTopPath) :
    v ∉ defectDomain := by
  intro hd
  norm_num [flatOddTopPath] at hv
  rcases hv with rfl | rfl
  · have hs : vertexMod 64 (1, 23) ≠ vertexMod 64 exposedStart := by
      norm_num [vertexMod, exposedStart, rectangleStartVertex]
      decide
    have he : vertexMod 64 (1, 23) ≠ vertexMod 64 negativeEnd := by
      norm_num [vertexMod, negativeEnd]
      decide
    exact hd.elim hs he
  · have hs : vertexMod 64 (2, 24) ≠ vertexMod 64 exposedStart := by
      norm_num [vertexMod, exposedStart, rectangleStartVertex]
      decide
    have he : vertexMod 64 (2, 24) ≠ vertexMod 64 negativeEnd := by
      norm_num [vertexMod, negativeEnd]
      decide
    exact hd.elim hs he

lemma twoDefectHeight_eq_flatOdd_outside {v : Lattice} (hv : v ∉ defectDomain) :
    twoDefectHeight v = flatOddHeight v := by
  apply twoDefectHeight_eq_flatOdd_of_mod_ne
  · intro h
    exact hv (Or.inl h)
  · intro h
    exact hv (Or.inr h)

/-- The two actual states have exactly the requested common frozen exterior. -/
lemma sameExterior_twoDefect_flatBlockState :
    SameZeroWindingExterior defectDomain twoDefectState flatBlockState := by
  intro v hv
  rw [show twoDefectState = zeroWindingEnvironmentOfHeight 64 twoDefectTorusHeight from rfl,
    show flatBlockState = zeroWindingEnvironmentOfHeight 64 (flatOddTorusHeight 32) from rfl,
    zeroWindingHeight_environmentOfHeight, zeroWindingHeight_environmentOfHeight]
  exact (twoDefectHeight_eq_flatOdd_outside hv).symm

lemma sameExterior_flatBlockState_twoDefect :
    SameZeroWindingExterior defectDomain flatBlockState twoDefectState :=
  sameZeroWindingExterior_symm sameExterior_twoDefect_flatBlockState

/-- The canonical start-index observation as an actual torus summary. -/
def startSummary (ω : ZeroWindingEnvironment 64) : List ℕ :=
  highestStartObservation (normalizedHeight (periodicLift ω.1)) 0 1 0 1

lemma startSummary_twoDefect_ne_flat :
    startSummary twoDefectState ≠ startSummary flatBlockState := by
  unfold startSummary
  rw [normalizedHeight_twoDefectState, normalizedHeight_flatBlockState]
  exact twoDefectObservation_ne_flatOddObservation

/-- Enlarging any realized resampling domain to include both defect classes is
incompatible with stability of the canonical start-index summary. -/
theorem not_startSummary_adaptiveRule_of_defectDomain_subset
    (domain : List ℕ → Set Lattice)
    (hsub : defectDomain ⊆ domain (startSummary twoDefectState)) :
    ¬ AdaptiveZeroWindingObservationRule startSummary domain := by
  intro hτ
  apply startSummary_twoDefect_ne_flat
  symm
  apply hτ twoDefectState flatBlockState
  intro v hv
  apply sameExterior_twoDefect_flatBlockState
  intro hd
  exact hv (hsub hd)

/-- The two-class enlarged domain is a concrete non-stability counterexample. -/
theorem not_startSummary_adaptiveRule_defectDomain :
    ¬ AdaptiveZeroWindingObservationRule startSummary (fun _ => defectDomain) := by
  apply not_startSummary_adaptiveRule_of_defectDomain_subset
  exact Set.Subset.rfl

/-- The enlarged fibre repairs the exposed-start support defect: its flat
related member satisfies the actual first all-positive-start protective event. -/
theorem exists_related_flat_protective_witness :
    ∃ η : ZeroWindingEnvironment 64,
      SameZeroWindingExterior defectDomain η twoDefectState ∧
      η ∈ zeroWindingAdaptiveStartSideBlock 64 0 8 0 0 := by
  exact ⟨flatBlockState, sameExterior_flatBlockState_twoDefect,
    flatBlockState_mem_zeroWindingAdaptiveStartSideBlock⟩

/-- That related protective member is charged by the exact fixed-fibre Gibbs
kernel. This is support positivity only, not a uniform mass ratio. -/
theorem flatBlockState_mem_support_twoDefectConditionalLaw :
    flatBlockState ∈
      (zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).support := by
  apply ((zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState).apply_pos_iff
    flatBlockState).mp
  rw [zeroWindingExteriorConditionalLaw_apply,
    if_pos sameExterior_flatBlockState_twoDefect]
  exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)

/-- Membership in the particular frozen positive-path observation cell. -/
def topPathPresent (ω : ZeroWindingEnvironment 64) : Prop :=
  HasPathCrossingAtStartIndex (normalizedHeight (periodicLift ω.1))
    0 1 0 1 1 flatOddTopPath

/-- On the frozen top-path cell, only the cell itself is retained in the
summary. Off that cell, the complete start history is retained. -/
noncomputable def topPathSummary (ω : ZeroWindingEnvironment 64) :
    Option (List ℕ) := by
  classical
  exact if topPathPresent ω then none else some (startSummary ω)

/-- Resample the two defect classes on the top-path cell. Off that cell there
is nothing to resample, so its exterior determines the entire height. -/
def topPathDomain (s : Option (List ℕ)) : Set Lattice :=
  if s = none then defectDomain else ∅

/-- The specified positive path transfers across its frozen exterior. -/
lemma topPathPresent_of_sameExterior {ω η : ZeroWindingEnvironment 64}
    (hrel : SameZeroWindingExterior defectDomain ω η)
    (hp : topPathPresent ω) : topPathPresent η := by
  obtain ⟨z, hcross, hi⟩ := hp
  obtain ⟨w, hhead, hlast, hstart, hend, hsupp, hsigned⟩ := hcross
  refine ⟨z, ⟨w, hhead, hlast, hstart, hend, hsupp, ?_⟩, hi⟩
  apply highestStart_signedAgreementPath_congr (h := normalizedHeight (periodicLift ω.1))
    (g := normalizedHeight (periodicLift η.1)) _ hsigned
  intro v hv
  exact (hrel v (flatOddTopPath_not_mem_defectDomain hv)).symm

/-- This concrete path-cell summary is an actual stable adaptive observation
rule; no stability premise is assumed. -/
theorem topPathSummary_adaptiveRule :
    AdaptiveZeroWindingObservationRule topPathSummary topPathDomain := by
  classical
  intro ω η hrel
  by_cases hp : topPathPresent ω
  · have hrel' : SameZeroWindingExterior defectDomain ω η := by
      simpa [topPathDomain, topPathSummary, hp] using hrel
    have hpη : topPathPresent η := topPathPresent_of_sameExterior hrel' hp
    simp [topPathSummary, hp, hpη]
  · have hrel' : SameZeroWindingExterior ∅ ω η := by
      simpa [topPathDomain, topPathSummary, hp] using hrel
    have heq : normalizedHeight (periodicLift ω.1) =
        normalizedHeight (periodicLift η.1) := by
      funext v
      exact (hrel' v (by simp)).symm
    have hpiff : topPathPresent ω ↔ topPathPresent η := by
      unfold topPathPresent
      apply hasPathCrossingAtStartIndex_congr
      intro v hv
      exact congrFun heq v
    have hpη : ¬ topPathPresent η := fun h => hp (hpiff.mpr h)
    have hs : startSummary ω = startSummary η := by
      unfold startSummary
      apply highestStartObservation_congr
      intro v hv
      exact congrFun heq v
    simp [topPathSummary, hp, hpη, hs]

lemma topPathPresent_twoDefectState : topPathPresent twoDefectState := by
  unfold topPathPresent
  rw [normalizedHeight_twoDefectState]
  exact twoDefectTopPath_hasPathCrossingAtStartIndex

lemma topPathPresent_flatBlockState : topPathPresent flatBlockState := by
  unfold topPathPresent
  rw [normalizedHeight_flatBlockState]
  exact flatOddTopPath_hasPathCrossingAtStartIndex

lemma topPathDomain_twoDefectState :
    topPathDomain (topPathSummary twoDefectState) = defectDomain := by
  simp [topPathDomain, topPathSummary, topPathPresent_twoDefectState]

/-- The defect and flat states belong to the same fibre of the new stable
path-cell observation, despite having different full start histories. -/
lemma sameAdaptive_topPath_twoDefect_flat :
    SameAdaptiveZeroWindingExterior topPathSummary topPathDomain
      twoDefectState flatBlockState := by
  refine ⟨?_, ?_⟩
  · simp [topPathSummary, topPathPresent_twoDefectState,
      topPathPresent_flatBlockState]
  · rw [topPathDomain_twoDefectState]
    exact sameExterior_twoDefect_flatBlockState

lemma sameAdaptive_topPath_flat_twoDefect :
    SameAdaptiveZeroWindingExterior topPathSummary topPathDomain
      flatBlockState twoDefectState :=
  sameAdaptiveZeroWindingExterior_symm sameAdaptive_topPath_twoDefect_flat

/-- The corrected adaptive fibre contains the actual flat protective witness. -/
theorem exists_adaptive_related_flat_protective_witness :
    ∃ η : ZeroWindingEnvironment 64,
      SameAdaptiveZeroWindingExterior topPathSummary topPathDomain η twoDefectState ∧
      η ∈ zeroWindingAdaptiveStartSideBlock 64 0 8 0 0 := by
  exact ⟨flatBlockState, sameAdaptive_topPath_flat_twoDefect,
    flatBlockState_mem_zeroWindingAdaptiveStartSideBlock⟩

/-- The corrected adaptive Gibbs kernel charges that protective witness. -/
theorem flatBlockState_mem_support_topPathAdaptiveLaw :
    flatBlockState ∈
      (adaptiveZeroWindingExteriorConditionalLaw topPathSummary topPathDomain
        twoDefectState).support := by
  apply ((adaptiveZeroWindingExteriorConditionalLaw topPathSummary topPathDomain
    twoDefectState).apply_pos_iff flatBlockState).mp
  exact adaptiveZeroWindingExteriorConditionalLaw_pos sameAdaptive_topPath_flat_twoDefect

/-- The defect representative belongs to the actual next even crossing event. -/
lemma twoDefectState_mem_next :
    twoDefectState ∈ torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 2 := by
  change HasOrderedCrossingsOn (TorusSignedAgreementPath twoDefectState) 0
    (crossingN 8) 0 1 2
  rw [torusHasOrderedCrossings_iff twoDefectState 0 0 1 2
    (by norm_num [crossingN]), normalizedHeight_twoDefectState]
  simpa [crossingN] using twoDefectHeight_hasOrderedCrossings_two

/-- Its related flat protective representative does not belong to that event. -/
lemma flatBlockState_not_mem_next :
    flatBlockState ∉ torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 2 := by
  intro h
  change HasOrderedCrossingsOn (TorusSignedAgreementPath flatBlockState) 0
    (crossingN 8) 0 1 2 at h
  rw [torusHasOrderedCrossings_iff flatBlockState 0 0 1 2
    (by norm_num [crossingN]), normalizedHeight_flatBlockState] at h
  norm_num [crossingN] at h
  have hl := (le_length_highestStartObservation_iff flatOddHeight 0 1 0 1 2).mpr h
  rw [flatOdd_highestStartObservation] at hl
  norm_num at hl

/-- In particular the next event is not frozen on the corrected fibre, so the
standard frozen-next obstruction does not apply to this instantiation. -/
theorem nextEvent_not_exteriorStable_defectDomain :
    ¬ ZeroWindingExteriorStable defectDomain
      (torusOrderedCrossingEvent 64 0 (crossingN 8) 0 1 2) := by
  intro hs
  have hiff := hs sameExterior_twoDefect_flatBlockState
  exact flatBlockState_not_mem_next (hiff.mp twoDefectState_mem_next)

/-- The instantiated adaptive stable-fibre kernel identifies exactly with the
concrete two-defect fixed exterior kernel on this cell. -/
theorem topPathAdaptiveLaw_twoDefect_eq_fixed :
    adaptiveZeroWindingExteriorConditionalLaw topPathSummary topPathDomain
        twoDefectState =
      zeroWindingExteriorConditionalLaw 64 defectDomain twoDefectState := by
  rw [adaptiveZeroWindingExteriorConditionalLaw_eq topPathSummary_adaptiveRule,
    topPathDomain_twoDefectState]

/-- The protective event has strictly positive real mass in the corrected
adaptive fibre. This is a single-fibre positivity result, not a lower ratio
uniform over fibres. -/
theorem zeroWindingAdaptiveStartSideBlock_topPath_measureReal_pos :
    0 < (adaptiveZeroWindingExteriorConditionalLaw topPathSummary topPathDomain
      twoDefectState).toMeasure.real
        (zeroWindingAdaptiveStartSideBlock 64 0 8 0 0) := by
  let μ := adaptiveZeroWindingExteriorConditionalLaw topPathSummary topPathDomain
    twoDefectState
  let B := zeroWindingAdaptiveStartSideBlock 64 0 8 0 0
  have hatom : 0 < μ flatBlockState :=
    adaptiveZeroWindingExteriorConditionalLaw_pos sameAdaptive_topPath_flat_twoDefect
  have hle : μ.toOuterMeasure {flatBlockState} ≤ μ.toOuterMeasure B :=
    measure_mono (Set.singleton_subset_iff.mpr
      flatBlockState_mem_zeroWindingAdaptiveStartSideBlock)
  have hpos : 0 < μ.toOuterMeasure B := by
    rw [PMF.toOuterMeasure_apply_singleton] at hle
    exact hatom.trans_le hle
  change 0 < μ.toMeasure.real B
  rw [Measure.real, PMF.toMeasure_apply_eq_toOuterMeasure_apply _
    (Set.toFinite B).measurableSet]
  apply ENNReal.toReal_pos hpos.ne'
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _
    (Set.toFinite B).measurableSet]
  exact measure_ne_top _ _

end

end SquareIce.TorusLimit.ExposedDomainStabilityObstruction
