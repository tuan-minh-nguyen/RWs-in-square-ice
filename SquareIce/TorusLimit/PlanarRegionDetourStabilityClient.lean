import SquareIce.TorusLimit.PlanarRegionDetourStability
import SquareIce.TorusLimit.BacktrackingLowerWitnessHighestClient
import SquareIce.TorusLimit.ExposedDomainStabilityObstruction

set_option warningAsError true

/-!
# Native planar-region stability and the first-contact obstruction

The previously exhibited interlaced detour has no horizontal separation
certificate, but it is columnwise dominated. Its exact upper replacement is
certain on the rooted adaptive fibre of the actual period-64 flat state.

A second native detour has the lower-witness property yet an earlier shared
contact in its two arc interiors. Flipping that one torus-face residue leaves
the complete lower-arc-orbit exterior fixed and destroys the replacement path.
The actual adaptive fibre law therefore gives this path event mass neither zero
nor one. Lower-witness/rank information alone cannot replace planar domination
in an exterior-stability argument.
-/

open scoped ENNReal
open MeasureTheory ProbabilityTheory Set
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.BacktrackingExterior.PlanarRegion.NativeClient

open InfiniteVolume EnvironmentCompact OrderedRectangleCrossings
open SquareIce.TorusLimit
open SquareIce.TorusLimit.ExposedDomainStabilityObstruction
open SquareIce.TorusLimit.AdaptiveStartSideBlocking
open SquareIce.TorusLimit.ExposedStartFibreObstruction
open SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.LowerWitnessClient
open UpperContactDetour

noncomputable section

local instance flatBlockStateNonemptyPlanarRegion : Nonempty (ZeroWindingEnvironment 64) :=
  ⟨flatBlockState⟩

/-- The interlaced native example satisfies strict columnwise domination. -/
theorem interlaced_columnwiseAbove : ColumnwiseAbove interlacedDetour := by
  norm_num [ColumnwiseAbove, retainedUpperArc, interlacedDetour]

/-- Its strict lower-arc epigraph is a genuine planar separating region. -/
theorem interlaced_regionSeparatedAbove :
    RegionSeparatedAbove interlacedDetour (lowerArcEpigraph interlacedDetour) :=
  regionSeparatedAbove_of_columnwiseAbove interlacedDetour interlaced_columnwiseAbove

/-- The two input arcs occur on the original height of the actual period-64
flat both-zero-winding state. -/
theorem interlacedUpper_flatBlockState :
    SelfAvoidingPathCrossingAtStartIndex (zeroWindingHeight flatBlockState).1.1
      (-6, 0) 6 0 1 144 interlacedUpper := by
  change SelfAvoidingPathCrossingAtStartIndex
    (normalizedHeight (periodicLift flatBlockState.1)) (-6, 0) 6 0 1 144 interlacedUpper
  rw [normalizedHeight_flatBlockState]
  exact interlacedUpper_selfAvoiding

/-- The second interlaced arc occurs on the same actual torus state. -/
theorem interlacedLower_flatBlockState :
    SelfAvoidingPathCrossingAtStartIndex (zeroWindingHeight flatBlockState).1.1
      (-6, 0) 6 0 1 144 interlacedLower := by
  change SelfAvoidingPathCrossingAtStartIndex
    (normalizedHeight (periodicLift flatBlockState.1)) (-6, 0) 6 0 1 144 interlacedLower
  rw [normalizedHeight_flatBlockState]
  exact interlacedLower_selfAvoiding

/-- Planar domination makes the exact upper replacement certain on the adaptive
fibre, although the older horizontal separation certificate is impossible. -/
theorem interlaced_adaptive_replacement_eq_one :
    (adaptiveZeroWindingExteriorConditionalLaw
      (fun _ : ZeroWindingEnvironment 64 => ())
      (fun _ : Unit => lowerArcRegion interlacedDetour) flatBlockState).toMeasure
        (detourReplacementCrossingEvent interlacedDetour (-6, 0) 6 0 1 144) = 1 := by
  exact adaptiveZeroWindingExteriorConditionalLaw_replacement_eq_one
    interlacedDetour interlaced_regionSeparatedAbove (fun _ => ())
    interlacedUpper_flatBlockState interlacedLower_flatBlockState

end

end SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.BacktrackingExterior.PlanarRegion.NativeClient

namespace SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.BacktrackingExterior.PlanarRegion.ContactObstruction

open InfiniteVolume EnvironmentCompact OrderedRectangleCrossings Components
open SquareIce.TorusLimit
open SquareIce.TorusLimit.DKKLMAuxiliary.ProjectedSignedLaw
open UpperContactDetour

noncomputable section

/-- A detour with an earlier shared contact at `(2,0)` in both arc interiors. -/
def earlierUpper : List Lattice := [(0, 0), (1, 1), (2, 0), (3, 1), (4, 0)]

/-- The lower arc shares `(2,0)` before the artificially late right contact. -/
def earlierLower : List Lattice := [(0, 0), (1, -1), (2, 0), (3, -1), (4, 0)]

/-- Its replacement retains the shared earlier contact, so no planar region can
contain the upper arc while avoiding the lower arc. -/
def earlierContactDetour : UpperContactDetour earlierUpper earlierLower where
  commonPrefix := []
  left := (0, 0)
  right := (4, 0)
  upperPrefix := [(1, 1), (2, 0), (3, 1)]
  lowerPrefix := [(1, -1), (2, 0), (3, -1)]
  upperSuffix := []
  lowerSuffix := []
  upper_eq := rfl
  lower_eq := rfl
  fresh := by simp

@[simp] theorem earlierContactDetour_replacement :
    earlierContactDetour.replacement = earlierUpper := rfl

/-- The old lower-witness property still holds at level zero. -/
theorem earlierContactDetour_hasLowerWitness :
    earlierContactDetour.HasLowerWitness 0 := by
  constructor
  · decide
  · exact ⟨(1, -1), by decide, by norm_num⟩

/-- No above-region can separate the two interiors: their intersection is
nonempty. -/
theorem earlierContactDetour_no_region (A : Set Lattice) :
    ¬ RegionSeparatedAbove earlierContactDetour A := by
  apply not_regionSeparatedAbove_of_mem_arc_intersection
    (v := (2, 0)) (by decide)
  decide

/-- The native positive even faces used by the two input arcs. -/
def earlierVertices : Finset Lattice :=
  {(0, 0), (1, 1), (2, 0), (3, 1), (4, 0), (1, -1), (3, -1)}

lemma evenFace_of_mem_earlierVertices {v : Lattice} (hv : v ∈ earlierVertices) :
    EvenFace v := by
  norm_num [earlierVertices] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [EvenFace, Int.even_iff]

/-- The period-64 spin prescription: plus on every residue in the complete
path catalogue. Existential residue matching also covers negative coordinates. -/
def earlierSpin (v : Vertex 64) : Bool :=
  decide (∃ w ∈ earlierVertices, vertexMod 64 w = v)

/-- Change exactly the residue of the earlier shared contact. -/
def earlierFlippedSpin (v : Vertex 64) : Bool :=
  if v = vertexMod 64 (2, 0) then false else earlierSpin v

lemma earlierSpin_at_shared : earlierSpin (vertexMod 64 (2, 0)) = true := by
  simp only [earlierSpin, decide_eq_true_eq]
  exact ⟨(2, 0), by simp [earlierVertices], rfl⟩

lemma earlierFlippedSpin_at_shared :
    earlierFlippedSpin (vertexMod 64 (2, 0)) = false := by
  simp [earlierFlippedSpin]

lemma earlierSpin_eq_of_modeq {v : Lattice} (hv : v ∈ earlierVertices) :
    earlierSpin (vertexMod 64 v) = true := by
  simp only [earlierSpin, decide_eq_true_eq]
  exact ⟨v, hv, rfl⟩

lemma evenSpin_earlierSpinHeight_of_mem {v : Lattice} (hv : v ∈ earlierVertices) :
    evenSpin (evenSpinHeight earlierSpin) v = 1 := by
  have he := evenFace_of_mem_earlierVertices hv
  have hs := earlierSpin_eq_of_modeq hv
  simp [evenSpin, evenSpinHeight, he, hs, signPow]

lemma evenSpin_earlierFlippedSpinHeight_shared :
    evenSpin (evenSpinHeight earlierFlippedSpin) (2, 0) = -1 := by
  have he : EvenFace (2, 0) := by norm_num [EvenFace, Int.even_iff]
  norm_num [evenSpin, evenSpinHeight, he, earlierFlippedSpin_at_shared, signPow]

/-- Any diagonal chain in the positive catalogue is an actual signed path. -/
lemma signedAgreementPath_earlierSpinHeight_of_chain {path : List Lattice}
    (hsupp : ∀ v ∈ path, v ∈ earlierVertices)
    (hchain : path.IsChain DiagonalAdjacent) :
    SignedAgreementPath (evenSpinHeight earlierSpin) 1 path := by
  constructor
  · apply List.forall_iff_forall_mem.mpr
    intro v hv
    exact ⟨evenFace_of_mem_earlierVertices (hsupp v hv),
      evenSpin_earlierSpinHeight_of_mem (hsupp v hv)⟩
  · apply hchain.imp_of_mem_imp
    intro u v hu hv huv
    have hu1 := evenSpin_earlierSpinHeight_of_mem (hsupp u hu)
    have hv1 := evenSpin_earlierSpinHeight_of_mem (hsupp v hv)
    exact ⟨huv, evenFace_of_mem_earlierVertices (hsupp u hu), hu1.trans hv1.symm⟩

lemma earlier_upper_signed : SignedAgreementPath (evenSpinHeight earlierSpin) 1 earlierUpper := by
  apply signedAgreementPath_earlierSpinHeight_of_chain
  · intro v hv
    norm_num [earlierUpper, earlierVertices] at hv ⊢
    tauto
  · norm_num [earlierUpper, List.isChain_cons_cons, DiagonalAdjacent]

lemma earlier_lower_signed : SignedAgreementPath (evenSpinHeight earlierSpin) 1 earlierLower := by
  apply signedAgreementPath_earlierSpinHeight_of_chain
  · intro v hv
    norm_num [earlierLower, earlierVertices] at hv ⊢
    tauto
  · norm_num [earlierLower, List.isChain_cons_cons, DiagonalAdjacent]

/-- Exact full-path crossing data for the upper arc. -/lemma earlierUpper_crossesFromOnPath :
    CrossesFromOnPath (evenSpinHeight earlierSpin) (-4, 0) 4 0 1 0 earlierUpper := by
  refine ⟨(4, 0), by decide, by decide, ?_, ?_, ?_, earlier_upper_signed⟩
  · norm_num [crossingProgress, crossingStart]
  · norm_num [crossingProgress, crossingStart]
  · intro v hv
    norm_num [earlierUpper] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [mem_crossingRectangle_iff, crossingProgress, crossingOrder, crossingStart]

lemma earlierLower_crossesFromOnPath :
    CrossesFromOnPath (evenSpinHeight earlierSpin) (-4, 0) 4 0 1 0 earlierLower := by
  refine ⟨(4, 0), by decide, by decide, ?_, ?_, ?_, earlier_lower_signed⟩
  · norm_num [crossingProgress, crossingStart]
  · norm_num [crossingProgress, crossingStart]
  · intro v hv
    norm_num [earlierLower] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [mem_crossingRectangle_iff, crossingProgress, crossingOrder, crossingStart]

lemma earlierUpper_selfAvoiding :
    SelfAvoidingPathCrossingAtStartIndex (evenSpinHeight earlierSpin)
      (-4, 0) 4 0 1 96 earlierUpper :=
  ⟨⟨0, earlierUpper_crossesFromOnPath, by norm_num [crossingOrder]⟩, by decide⟩

lemma earlierLower_selfAvoiding :
    SelfAvoidingPathCrossingAtStartIndex (evenSpinHeight earlierSpin)
      (-4, 0) 4 0 1 96 earlierLower :=
  ⟨⟨0, earlierLower_crossesFromOnPath, by norm_num [crossingOrder]⟩, by decide⟩

lemma evenSpinHeight_period64_horizontal (σ : Vertex 64 → Bool) (x : Lattice) :
    evenSpinHeight σ (x + (((64 : ℕ) : ℤ), 0)) = evenSpinHeight σ x := by
  have hn₁ : Even (((64 : ℕ) : ℤ)) := ⟨32, by norm_num⟩
  have hn₀ : Even (0 : ℤ) := by simp
  have hmod : vertexMod 64 (x + (((64 : ℕ) : ℤ), 0)) = vertexMod 64 x := by
    norm_num [vertexMod]
    decide
  simp only [evenSpinHeight]
  rw [evenFace_add_even_displacement hn₁ hn₀, hmod]

lemma evenSpinHeight_period64_vertical (σ : Vertex 64 → Bool) (x : Lattice) :
    evenSpinHeight σ (x + (0, ((64 : ℕ) : ℤ))) = evenSpinHeight σ x := by
  have hn₁ : Even (((64 : ℕ) : ℤ)) := ⟨32, by norm_num⟩
  have hn₀ : Even (0 : ℤ) := by simp
  have hmod : vertexMod 64 (x + (0, ((64 : ℕ) : ℤ))) = vertexMod 64 x := by
    norm_num [vertexMod]
    decide
  simp only [evenSpinHeight]
  rw [evenFace_add_even_displacement hn₀ hn₁, hmod]

/-- Wrap a normalized native spin height on the even period-64 torus. -/
noncomputable def spinTorusHeight64 (σ : Vertex 64 → Bool)
    (h0 : evenSpinHeight σ 0 = 0) : TorusHeight 64 where
  val := ⟨evenSpinHeight σ, h0, evenSpinHeight_oneLipschitz σ⟩
  property x := ⟨evenSpinHeight_period64_horizontal σ x,
    evenSpinHeight_period64_vertical σ x⟩

noncomputable def spinEnvironment64 (σ : Vertex 64 → Bool)
    (h0 : evenSpinHeight σ 0 = 0) : ZeroWindingEnvironment 64 :=
  zeroWindingEnvironmentOfHeight 64 (spinTorusHeight64 σ h0)

@[simp] lemma zeroWindingHeight_spinEnvironment64 (σ : Vertex 64 → Bool)
    (h0 : evenSpinHeight σ 0 = 0) :
    zeroWindingHeight (spinEnvironment64 σ h0) = spinTorusHeight64 σ h0 :=
  zeroWindingHeight_environmentOfHeight 64 _

lemma earlierSpinHeight_zero : evenSpinHeight earlierSpin 0 = 0 := by
  have he : EvenFace (0 : Lattice) := by simp [EvenFace]
  have hs : earlierSpin (vertexMod 64 0) = true :=
    earlierSpin_eq_of_modeq (by norm_num [earlierVertices, Prod.ext_iff])
  simp [evenSpinHeight, he, hs]

lemma earlierFlippedSpinHeight_zero : evenSpinHeight earlierFlippedSpin 0 = 0 := by
  have he : EvenFace (0 : Lattice) := by simp [EvenFace]
  have hs : earlierSpin (vertexMod 64 0) = true :=
    earlierSpin_eq_of_modeq (by norm_num [earlierVertices, Prod.ext_iff])
  have hne : vertexMod 64 (0 : Lattice) ≠ vertexMod 64 (2, 0) := by
    norm_num [vertexMod]
    decide
  simp [evenSpinHeight, he, earlierFlippedSpin, hne, hs]

/-- Actual reference and contact-flipped both-zero-winding environments. -/
noncomputable def earlierOriginalState : ZeroWindingEnvironment 64 :=
  spinEnvironment64 earlierSpin earlierSpinHeight_zero

noncomputable def earlierFlippedState : ZeroWindingEnvironment 64 :=
  spinEnvironment64 earlierFlippedSpin earlierFlippedSpinHeight_zero

/-- The entire periodic orbit of the removed lower arc. -/
def earlierLowerArcOrbit : Set Lattice :=
  {v | ∃ u ∈ earlierContactDetour.lowerPrefix, vertexMod 64 v = vertexMod 64 u}

lemma sameExterior_earlierOriginal_flipped :
    SameZeroWindingExterior earlierLowerArcOrbit earlierOriginalState earlierFlippedState := by
  intro x hx
  simp only [earlierOriginalState, earlierFlippedState, zeroWindingHeight_spinEnvironment64,
    spinTorusHeight64]
  have hxmod : vertexMod 64 x ≠ vertexMod 64 (2, 0) := by
    intro heq
    exact hx ⟨(2, 0), by decide, heq⟩
  have hs : earlierFlippedSpin (vertexMod 64 x) = earlierSpin (vertexMod 64 x) := by
    simp [earlierFlippedSpin, hxmod]
  by_cases he : EvenFace x
  · simp only [evenSpinHeight, if_pos he, hs]
  · simp only [evenSpinHeight, if_neg he]

/-- The reference realizes its would-be upper replacement crossing. -/
theorem earlierOriginal_mem_replacement :
    earlierOriginalState ∈
      detourReplacementCrossingEvent earlierContactDetour (-4, 0) 4 0 1 96 := by
  change SelfAvoidingPathCrossingAtStartIndex
    (zeroWindingHeight earlierOriginalState).1.1 (-4, 0) 4 0 1 96 earlierUpper
  simp only [earlierOriginalState, zeroWindingHeight_spinEnvironment64, spinTorusHeight64]
  exact earlierUpper_selfAvoiding

/-- The exterior-related contact flip destroys that exact replacement path. -/
theorem earlierFlipped_not_mem_replacement :
    earlierFlippedState ∉
      detourReplacementCrossingEvent earlierContactDetour (-4, 0) 4 0 1 96 := by
  intro h
  change SelfAvoidingPathCrossingAtStartIndex
    (zeroWindingHeight earlierFlippedState).1.1 (-4, 0) 4 0 1 96 earlierUpper at h
  obtain ⟨z, ⟨w, hhead, hlast, hstart, hend, hsupp, hsigned⟩, hi⟩ := h.1
  have hmem : (2, 0) ∈ earlierUpper := by decide
  have hspin := (List.forall_iff_forall_mem.mp hsigned.1 (2, 0) hmem).2
  simp only [earlierFlippedState, zeroWindingHeight_spinEnvironment64, spinTorusHeight64] at hspin
  rw [evenSpin_earlierFlippedSpinHeight_shared] at hspin
  norm_num at hspin

/-- A frozen-summary adaptive observation whose domain is the complete removed
arc orbit. The summary freezes no path history. -/
noncomputable def earlierAdaptiveLaw : PMF (ZeroWindingEnvironment 64) :=
  adaptiveZeroWindingExteriorConditionalLaw (fun _ : ZeroWindingEnvironment 64 => ())
    (fun _ : Unit => earlierLowerArcOrbit) earlierOriginalState

lemma sameAdaptive_earlierOriginal_flipped :
    SameAdaptiveZeroWindingExterior (fun _ : ZeroWindingEnvironment 64 => ())
      (fun _ : Unit => earlierLowerArcOrbit) earlierOriginalState earlierFlippedState :=
  ⟨rfl, sameExterior_earlierOriginal_flipped⟩

lemma earlierFlipped_mem_adaptiveSupport : earlierFlippedState ∈ earlierAdaptiveLaw.support := by
  apply (earlierAdaptiveLaw.apply_pos_iff earlierFlippedState).mp
  exact adaptiveZeroWindingExteriorConditionalLaw_pos
    (sameAdaptiveZeroWindingExterior_symm sameAdaptive_earlierOriginal_flipped)

lemma earlierOriginal_mem_adaptiveSupport : earlierOriginalState ∈ earlierAdaptiveLaw.support := by
  apply (earlierAdaptiveLaw.apply_pos_iff earlierOriginalState).mp
  exact adaptiveZeroWindingExteriorConditionalLaw_pos
    (sameAdaptiveZeroWindingExterior_refl _ _ _)

/-- The native path event is really random on the adaptive fibre: it has
nonzero mass because the reference is charged, but not full mass because the
exterior-related contact flip is also charged. -/
theorem earlier_adaptive_replacement_ne_zero_and_ne_one :
    earlierAdaptiveLaw.toMeasure
        (detourReplacementCrossingEvent earlierContactDetour (-4, 0) 4 0 1 96) ≠ 0 ∧
      earlierAdaptiveLaw.toMeasure
        (detourReplacementCrossingEvent earlierContactDetour (-4, 0) 4 0 1 96) ≠ 1 := by
  constructor
  · intro hzero
    have hd := (PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete).mp hzero
    exact Set.disjoint_left.mp hd earlierOriginal_mem_adaptiveSupport
      earlierOriginal_mem_replacement
  · intro hone
    have hm := (PMF.toMeasure_apply_eq_one_iff _ MeasurableSet.of_discrete).mp hone
      earlierFlipped_mem_adaptiveSupport
    exact earlierFlipped_not_mem_replacement hm

end

end SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.BacktrackingExterior.PlanarRegion.ContactObstruction
