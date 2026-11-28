import SquareIce.Components.NativeBoundedComponentLocality
import SquareIce.TorusLimit.FlatStarComponentSigns
import SquareIce.TorusLimit.Bridge.CommonFinitePatternExchange

/-!
# Clopen box witnesses for native bounded-component flips

A fixed coordinate box containing a finite complementary component is a
clopen local certificate.  We exhaust the marked finite-component events by
these certificates and reduce restricted native-flip measure preservation to
mass equality on each fixed box.  No torus law, winding condition, radius
interface, or almost-everywhere finiteness assumption is used.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology Classical
open SquareIce Environment Environment.Torus

namespace SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentWitness

open InfiniteVolume EnvironmentCompact TorusLimit
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentDLR
open SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentLocality
open SquareIce.ComponentBandBridge.CompatibleO1.RestrictedGoodSeedsDLR
open SquareIce.ComponentBandBridge.CompatibleO1.E3Integrity
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.TorusLimit.NativeFlatFamilyLimitFlip
open SquareIce.TorusLimit.CommonLimit.Bridge
open SquareIce.TorusLimit.CommonLimit.FinitePatternExchange
open SquareIce.TorusLimit.M7 SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FlatStar

noncomputable section

/-- The component at `seed` is finite and contained in the coordinate box of
radius `R`. -/
def ComponentContainedInBoxAt (seed : Lattice) (R : ℕ) (ω : Environment) : Prop :=
  FiniteComponentAt seed ω ∧
    ContainedInBox R (complementComponent (normalizedHeight ω) seed)

lemma componentContainedInBoxAt_of_agree {seed : Lattice} {R : ℕ} {ω η : Environment}
    (hω : ComponentContainedInBoxAt seed R ω)
    (hagree : ∀ z ∈ boxFaces (R + 1), normalizedHeight ω z = normalizedHeight η z) :
    ComponentContainedInBoxAt seed R η := by
  have hcomp : complementComponent (normalizedHeight η) seed =
      complementComponent (normalizedHeight ω) seed :=
    complementComponent_eq_of_agree_on_box hω.1 hagree hω.2
  refine ⟨?_, ?_⟩
  · change (complementComponent (normalizedHeight η) seed).Finite
    rw [hcomp]
    exact hω.1
  · rw [hcomp]
    exact hω.2

lemma componentContainedInBoxAt_congr_of_agree {seed : Lattice} {R : ℕ}
    {ω η : Environment}
    (hagree : ∀ z ∈ boxFaces (R + 1), normalizedHeight ω z = normalizedHeight η z) :
    ComponentContainedInBoxAt seed R ω ↔ ComponentContainedInBoxAt seed R η := by
  constructor
  · exact fun hω => componentContainedInBoxAt_of_agree hω hagree
  · exact fun hη => componentContainedInBoxAt_of_agree hη (fun z hz => (hagree z hz).symm)

lemma componentContainedInBoxAt_congr_of_agree' {seed : Lattice} {R : ℕ}
    {ω η : Environment}
    (hagree : ∀ z ∈ boxFaces (R + 1), normalizedHeight η z = normalizedHeight ω z) :
    ComponentContainedInBoxAt seed R η ↔ ComponentContainedInBoxAt seed R ω :=
  componentContainedInBoxAt_congr_of_agree (ω := η) (η := ω) hagree

/-- A fixed component-containment certificate is clopen. -/
theorem isClopen_componentContainedInBoxAt (seed : Lattice) (R : ℕ) :
    IsClopen {ω : Environment | ComponentContainedInBoxAt seed R ω} := by
  apply isClopen_of_fixedOn_heights (boxFaces (R + 1))
  intro ω η hagree
  exact componentContainedInBoxAt_congr_of_agree' hagree

lemma componentContainedInBoxAt_mono {seed : Lattice} {R S : ℕ} (hRS : R ≤ S)
    {ω : Environment} (hω : ComponentContainedInBoxAt seed R ω) :
    ComponentContainedInBoxAt seed S ω :=
  ⟨hω.1, fun z hz => by
    have hcast : (R : ℤ) ≤ (S : ℤ) := Int.ofNat_le.mpr hRS
    exact ⟨(hω.2 z hz).1.trans hcast, (hω.2 z hz).2.trans hcast⟩⟩

lemma finiteComponentAt_iff_exists_componentContainedInBoxAt (seed : Lattice)
    (ω : Environment) :
    FiniteComponentAt seed ω ↔ ∃ R : ℕ, ComponentContainedInBoxAt seed R ω := by
  constructor
  · intro hC
    exact ⟨finiteCoordinateBound hC, hC, containedInBox_finiteCoordinateBound hC⟩
  · rintro ⟨R, hR⟩
    exact hR.1

/-- One common box certificate for the flipped component and every marked
component.  Including `i` even when it is absent from `s` is intentional. -/
def MarkedComponentsContainedInBox (s : Finset OddFaceIndex) (i : OddFaceIndex)
    (R : ℕ) (ω : Environment) : Prop :=
  ∀ j ∈ insert i s, ComponentContainedInBoxAt j.1 R ω

lemma markedComponentsContainedInBox_congr_of_agree {s : Finset OddFaceIndex}
    {i : OddFaceIndex} {R : ℕ} {ω η : Environment}
    (hagree : ∀ z ∈ boxFaces (R + 1), normalizedHeight η z = normalizedHeight ω z) :
    MarkedComponentsContainedInBox s i R η ↔ MarkedComponentsContainedInBox s i R ω := by
  simp only [MarkedComponentsContainedInBox]
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro _hj
  exact componentContainedInBoxAt_congr_of_agree' hagree

/-- The common-box marked certificate is clopen. -/
theorem isClopen_markedComponentsContainedInBox (s : Finset OddFaceIndex)
    (i : OddFaceIndex) (R : ℕ) :
    IsClopen {ω : Environment | MarkedComponentsContainedInBox s i R ω} := by
  apply isClopen_of_fixedOn_heights (boxFaces (R + 1))
  intro ω η hagree
  exact markedComponentsContainedInBox_congr_of_agree hagree

lemma markedComponentsContainedInBox_mono {s : Finset OddFaceIndex} {i : OddFaceIndex}
    {R S : ℕ} (hRS : R ≤ S) {ω : Environment}
    (hω : MarkedComponentsContainedInBox s i R ω) :
    MarkedComponentsContainedInBox s i S ω := by
  intro j hj
  exact componentContainedInBoxAt_mono hRS (hω j hj)

lemma goodSeeds_of_markedComponentsContainedInBox {s : Finset OddFaceIndex}
    {i : OddFaceIndex} {R : ℕ} {ω : Environment}
    (hω : MarkedComponentsContainedInBox s i R ω) : GoodSeeds s ω := by
  intro j hj
  exact (hω j (Finset.mem_insert_of_mem hj)).1

lemma finiteComponentAt_of_markedComponentsContainedInBox {s : Finset OddFaceIndex}
    {i : OddFaceIndex} {R : ℕ} {ω : Environment}
    (hω : MarkedComponentsContainedInBox s i R ω) : FiniteComponentAt i.1 ω :=
  (hω i (Finset.mem_insert_self i s)).1

lemma markedComponentsContainedInBox_of_forall_finite {s : Finset OddFaceIndex}
    {i : OddFaceIndex} {ω : Environment}
    (hfin : ∀ j ∈ insert i s, FiniteComponentAt j.1 ω) :
    ∃ R : ℕ, MarkedComponentsContainedInBox s i R ω := by
  let r : OddFaceIndex → ℕ := fun j =>
    if hC : FiniteComponentAt j.1 ω then finiteCoordinateBound hC else 0
  refine ⟨(insert i s).sup r, fun j hj => ?_⟩
  have hC := hfin j hj
  have hr : r j = finiteCoordinateBound hC := dif_pos hC
  have hbase : ComponentContainedInBoxAt j.1 (r j) ω := by
    rw [hr]
    exact ⟨hC, containedInBox_finiteCoordinateBound hC⟩
  exact componentContainedInBoxAt_mono (Finset.le_sup hj) hbase

/-- The common-box certificates exhaust exactly the marked finite-component
event, including finiteness at the flipped seed. -/
theorem iUnion_markedComponentsContainedInBox (s : Finset OddFaceIndex)
    (i : OddFaceIndex) :
    (⋃ R : ℕ, {ω : Environment | MarkedComponentsContainedInBox s i R ω}) =
      {ω : Environment | GoodSeeds s ω ∧ FiniteComponentAt i.1 ω} := by
  ext ω
  constructor
  · intro hω
    obtain ⟨R, hR⟩ := Set.mem_iUnion.mp hω
    exact ⟨goodSeeds_of_markedComponentsContainedInBox hR,
      finiteComponentAt_of_markedComponentsContainedInBox hR⟩
  · intro hω
    have hfin : ∀ j ∈ insert i s, FiniteComponentAt j.1 ω := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact hω.2
      · exact hω.1 j hj'
    obtain ⟨R, hR⟩ := markedComponentsContainedInBox_of_forall_finite hfin
    exact Set.mem_iUnion.mpr ⟨R, hR⟩

lemma monotone_markedComponentsContainedInBox (s : Finset OddFaceIndex)
    (i : OddFaceIndex) :
    Monotone (fun R : ℕ => {ω : Environment | MarkedComponentsContainedInBox s i R ω}) := by
  intro R S hRS ω hω
  exact markedComponentsContainedInBox_mono hRS hω

/-- Every common-box certificate is exactly invariant under the native flip. -/
theorem markedComponentsContainedInBox_boundedComponentFlip_iff
    (s : Finset OddFaceIndex) (i : OddFaceIndex) (R : ℕ) (ω : Environment) :
    MarkedComponentsContainedInBox s i R (boundedComponentFlip i.1 i.2 ω) ↔
      MarkedComponentsContainedInBox s i R ω := by
  simp only [MarkedComponentsContainedInBox, ComponentContainedInBoxAt]
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro _hj
  rw [finiteComponentAt_boundedComponentFlip_iff,
    complementComponent_boundedComponentFlip]

/-- GoodSeeds itself is exactly invariant; this is the finite-set restriction
needed by the restricted measure, with no AE-finiteness input. -/
theorem goodSeeds_boundedComponentFlip_iff (s : Finset OddFaceIndex)
    (i : OddFaceIndex) (ω : Environment) :
    GoodSeeds s (boundedComponentFlip i.1 i.2 ω) ↔ GoodSeeds s ω := by
  apply goodSeeds_iff_of_selectedField_eq
  exact selectedField_boundedComponentFlip i.1 i.2 ω


/-- Restriction of the normalized height to a finite coordinate set. -/
def HeightRestriction (J : Finset Lattice) (ω : Environment) : J → ℤ :=
  fun z => normalizedHeight ω z.1

lemma continuous_heightRestriction (J : Finset Lattice) : Continuous (HeightRestriction J) := by
  apply continuous_pi
  intro z
  exact continuous_normalizedHeight_int z.1

/-- Only finitely many finite-dimensional height patterns occur on compact
square-ice space.  This avoids assigning a numerical bound by hand. -/
theorem finite_range_heightRestriction (J : Finset Lattice) :
    (Set.range (HeightRestriction J)).Finite := by
  have hcompact : IsCompact (Set.range (HeightRestriction J)) := by
    have h := (isCompact_univ : IsCompact (Set.univ : Set Environment)).image
      (continuous_heightRestriction J)
    simpa only [Set.image_univ] using h
  exact hcompact.finite_of_discrete

/-- The finite list of all realized normalized-height patterns on `J`. -/
noncomputable def RealizedHeightPatterns (J : Finset Lattice) : Finset (J → ℤ) :=
  (finite_range_heightRestriction J).toFinset

lemma mem_realizedHeightPatterns {J : Finset Lattice} {a : J → ℤ} :
    a ∈ RealizedHeightPatterns J ↔ ∃ ω : Environment, HeightRestriction J ω = a := by
  exact (finite_range_heightRestriction J).mem_toFinset

/-- Realized height patterns whose cylinder meets a specified event. -/
noncomputable def RealizedHeightPatternsFor (J : Finset Lattice)
    (P : Environment → Prop) : Finset (J → ℤ) :=
  (RealizedHeightPatterns J).filter fun a =>
    ∃ ω : Environment, P ω ∧ HeightRestriction J ω = a

lemma mem_realizedHeightPatternsFor {J : Finset Lattice} {P : Environment → Prop}
    {a : J → ℤ} :
    a ∈ RealizedHeightPatternsFor J P ↔
      ∃ ω : Environment, P ω ∧ HeightRestriction J ω = a := by
  constructor
  · intro ha
    exact (Finset.mem_filter.mp ha).2
  · rintro ⟨ω, hP, rfl⟩
    exact Finset.mem_filter.mpr ⟨mem_realizedHeightPatterns.mpr ⟨ω, rfl⟩, ω, hP, rfl⟩

/-- A finite-height-determined event is exactly a finite union of its realized
height cylinders. -/
theorem setOf_eq_biUnion_realizedHeightPatternsFor (J : Finset Lattice)
    (P : Environment → Prop)
    (hP : ∀ ω η : Environment, (∀ z ∈ J,
      normalizedHeight η z = normalizedHeight ω z) → (P η ↔ P ω)) :
    {ω : Environment | P ω} =
      ⋃ a ∈ RealizedHeightPatternsFor J P, ComponentBandBridge.heightCylinder J a := by
  ext ω
  constructor
  · intro hω
    let a : J → ℤ := HeightRestriction J ω
    have ha : a ∈ RealizedHeightPatternsFor J P :=
      mem_realizedHeightPatternsFor.mpr ⟨ω, hω, rfl⟩
    refine Set.mem_biUnion ha ?_
    intro z hz
    rfl
  · intro hω
    obtain ⟨a, hω⟩ := Set.mem_iUnion.mp hω
    obtain ⟨ha, hωa⟩ := Set.mem_iUnion.mp hω
    obtain ⟨η, hPη, hηa⟩ := mem_realizedHeightPatternsFor.mp ha
    apply (hP η ω ?_).mpr hPη
    intro z hz
    calc
      normalizedHeight ω z = a ⟨z, hz⟩ := hωa z hz
      _ = normalizedHeight η z := (congrFun hηa ⟨z, hz⟩).symm

/-- Exact height cylinders for distinct assignments are disjoint. -/
lemma pairwiseDisjoint_heightCylinder (J : Finset Lattice) (A : Finset (J → ℤ)) :
    (↑A : Set (J → ℤ)).PairwiseDisjoint (ComponentBandBridge.heightCylinder J) := by
  intro a _ha b _hb hab
  change Disjoint (ComponentBandBridge.heightCylinder J a)
    (ComponentBandBridge.heightCylinder J b)
  rw [Set.disjoint_left]
  intro ω hωa hωb
  apply hab
  funext z
  exact (hωa z z.2).symm.trans (hωb z z.2)

/-- Measure of a height-local event as a finite sum over exact patterns. -/
theorem measureReal_setOf_eq_sum_realizedHeightPatternsFor {μ : Measure Environment}
    [IsFiniteMeasure μ] (J : Finset Lattice) (P : Environment → Prop)
    (hP : ∀ ω η : Environment, (∀ z ∈ J,
      normalizedHeight η z = normalizedHeight ω z) → (P η ↔ P ω)) :
    μ.real {ω : Environment | P ω} =
      ∑ a ∈ RealizedHeightPatternsFor J P,
        μ.real (ComponentBandBridge.heightCylinder J a) := by
  rw [setOf_eq_biUnion_realizedHeightPatternsFor J P hP]
  exact measureReal_biUnion_finset (pairwiseDisjoint_heightCylinder J _)
    (fun a _ha => measurableSet_heightCylinder J a)

/-- The fixed-box part of the native-flip preimage of `C`. -/
def NativeFlipBoxEvent (s : Finset OddFaceIndex) (i : OddFaceIndex) (R : ℕ)
    (C : Set Environment) : Set Environment :=
  {ω : Environment | MarkedComponentsContainedInBox s i R ω ∧
    boundedComponentFlip i.1 i.2 ω ∈ C}

/-- The matching original-cylinder event on the same fixed-box certificate. -/
def OriginalBoxEvent (s : Finset OddFaceIndex) (i : OddFaceIndex) (R : ℕ)
    (C : Set Environment) : Set Environment :=
  {ω : Environment | MarkedComponentsContainedInBox s i R ω ∧ ω ∈ C}

/-- The native involution identifies each fixed-box flipped event with the
original event on exactly the same marked component witness. -/
theorem mem_nativeFlipBoxEvent_iff_flip_mem_originalBoxEvent
    (s : Finset OddFaceIndex) (i : OddFaceIndex) (R : ℕ)
    (C : Set Environment) (ω : Environment) :
    ω ∈ NativeFlipBoxEvent s i R C ↔
      boundedComponentFlip i.1 i.2 ω ∈ OriginalBoxEvent s i R C := by
  simp only [NativeFlipBoxEvent, OriginalBoxEvent, Set.mem_ofPred_eq,
    markedComponentsContainedInBox_boundedComponentFlip_iff]

/-- Set-level form of the exact fixed-box involution dictionary. -/
theorem nativeFlipBoxEvent_eq_preimage_originalBoxEvent
    (s : Finset OddFaceIndex) (i : OddFaceIndex) (R : ℕ) (C : Set Environment) :
    NativeFlipBoxEvent s i R C =
      boundedComponentFlip i.1 i.2 ⁻¹' OriginalBoxEvent s i R C := by
  ext ω
  exact mem_nativeFlipBoxEvent_iff_flip_mem_originalBoxEvent s i R C ω

/-- Involutivity gives the reverse fixed-box dictionary as well. -/
theorem originalBoxEvent_eq_preimage_nativeFlipBoxEvent
    (s : Finset OddFaceIndex) (i : OddFaceIndex) (R : ℕ) (C : Set Environment) :
    OriginalBoxEvent s i R C =
      boundedComponentFlip i.1 i.2 ⁻¹' NativeFlipBoxEvent s i R C := by
  ext ω
  simp only [NativeFlipBoxEvent, OriginalBoxEvent, Set.mem_preimage, Set.mem_ofPred_eq,
    markedComponentsContainedInBox_boundedComponentFlip_iff,
    boundedComponentFlip_boundedComponentFlip]

/-- The full bounded branch of the native-flip preimage. -/
def NativeFlipFiniteEvent (s : Finset OddFaceIndex) (i : OddFaceIndex)
    (C : Set Environment) : Set Environment :=
  {ω : Environment | GoodSeeds s ω ∧ FiniteComponentAt i.1 ω ∧
    boundedComponentFlip i.1 i.2 ω ∈ C}

/-- The corresponding original bounded-cylinder event. -/
def OriginalFiniteEvent (s : Finset OddFaceIndex) (i : OddFaceIndex)
    (C : Set Environment) : Set Environment :=
  {ω : Environment | GoodSeeds s ω ∧ FiniteComponentAt i.1 ω ∧ ω ∈ C}

/-- On a fixed component box, the native-flipped membership in a height-local
cylinder is determined by that box and the cylinder support. -/
lemma boundedComponentFlip_mem_iff_of_agree {s : Finset OddFaceIndex}
    {i : OddFaceIndex} {R : ℕ} {ω η : Environment} {C : Set Environment}
    {J : Finset Lattice}
    (hlocal : ∀ ω η : Environment, (∀ z ∈ J,
      normalizedHeight η z = normalizedHeight ω z) → (η ∈ C ↔ ω ∈ C))
    (hM : MarkedComponentsContainedInBox s i R ω)
    (hbox : ∀ z ∈ boxFaces (R + 1), normalizedHeight ω z = normalizedHeight η z)
    (hJ : ∀ z ∈ J, normalizedHeight η z = normalizedHeight ω z) :
    boundedComponentFlip i.1 i.2 η ∈ C ↔ boundedComponentFlip i.1 i.2 ω ∈ C := by
  apply hlocal
  intro z hz
  have hi := hM i (Finset.mem_insert_self i s)
  have hinc := normalizedHeight_boundedComponentFlip_sub_eq_of_agree_on_box
    i.2 hi.1 hbox hi.2 z
  have hbase := hJ z hz
  linarith

/-- Finite-support congruence for the fixed-box native-flip event. -/
lemma nativeFlipBoxEvent_congr_of_agree {s : Finset OddFaceIndex}
    {i : OddFaceIndex} {R : ℕ} {ω η : Environment} {C : Set Environment}
    {J : Finset Lattice}
    (hlocal : ∀ ω η : Environment, (∀ z ∈ J,
      normalizedHeight η z = normalizedHeight ω z) → (η ∈ C ↔ ω ∈ C))
    (hagree : ∀ z ∈ boxFaces (R + 1) ∪ J,
      normalizedHeight η z = normalizedHeight ω z) :
    (η ∈ NativeFlipBoxEvent s i R C ↔ ω ∈ NativeFlipBoxEvent s i R C) := by
  have hbox : ∀ z ∈ boxFaces (R + 1),
      normalizedHeight ω z = normalizedHeight η z := by
    intro z hz
    exact (hagree z (Finset.mem_union_left J hz)).symm
  have hbox' : ∀ z ∈ boxFaces (R + 1),
      normalizedHeight η z = normalizedHeight ω z := by
    intro z hz
    exact hagree z (Finset.mem_union_left J hz)
  have hJ : ∀ z ∈ J, normalizedHeight η z = normalizedHeight ω z := by
    intro z hz
    exact hagree z (Finset.mem_union_right _ hz)
  have hM : MarkedComponentsContainedInBox s i R η ↔
      MarkedComponentsContainedInBox s i R ω :=
    markedComponentsContainedInBox_congr_of_agree hbox'
  constructor
  · rintro ⟨hMη, hηC⟩
    have hMω := hM.mp hMη
    exact ⟨hMω, (boundedComponentFlip_mem_iff_of_agree hlocal hMω hbox hJ).mp hηC⟩
  · rintro ⟨hMω, hωC⟩
    exact ⟨hM.mpr hMω,
      (boundedComponentFlip_mem_iff_of_agree hlocal hMω hbox hJ).mpr hωC⟩

/-- Finite-support congruence for the matching original fixed-box event. -/
lemma originalBoxEvent_congr_of_agree {s : Finset OddFaceIndex}
    {i : OddFaceIndex} {R : ℕ} {ω η : Environment} {C : Set Environment}
    {J : Finset Lattice}
    (hlocal : ∀ ω η : Environment, (∀ z ∈ J,
      normalizedHeight η z = normalizedHeight ω z) → (η ∈ C ↔ ω ∈ C))
    (hagree : ∀ z ∈ boxFaces (R + 1) ∪ J,
      normalizedHeight η z = normalizedHeight ω z) :
    (η ∈ OriginalBoxEvent s i R C ↔ ω ∈ OriginalBoxEvent s i R C) := by
  have hM : MarkedComponentsContainedInBox s i R η ↔
      MarkedComponentsContainedInBox s i R ω := by
    apply markedComponentsContainedInBox_congr_of_agree
    intro z hz
    exact hagree z (Finset.mem_union_left J hz)
  have hC : η ∈ C ↔ ω ∈ C := by
    apply hlocal
    intro z hz
    exact hagree z (Finset.mem_union_right _ hz)
  exact and_congr hM hC

/-- The native-flip preimage on a fixed box is clopen, not merely open.  In
particular it has empty frontier, independently of any radius law. -/
theorem isClopen_nativeFlipBoxEvent (s : Finset OddFaceIndex) (i : OddFaceIndex)
    (R : ℕ) {C : Set Environment} (hCfin : C ∈ finiteHeightCylinders) :
    IsClopen (NativeFlipBoxEvent s i R C) := by
  obtain ⟨J, hlocal⟩ := exists_support_of_mem_finiteHeightCylinders hCfin
  apply isClopen_of_fixedOn_heights (boxFaces (R + 1) ∪ J)
  intro ω η hagree
  exact nativeFlipBoxEvent_congr_of_agree hlocal hagree

/-- The original fixed-box cylinder is likewise clopen. -/
theorem isClopen_originalBoxEvent (s : Finset OddFaceIndex) (i : OddFaceIndex)
    (R : ℕ) {C : Set Environment} (hCfin : C ∈ finiteHeightCylinders) :
    IsClopen (OriginalBoxEvent s i R C) := by
  have hM := isClopen_markedComponentsContainedInBox s i R
  have hC := isClopen_of_mem_finiteHeightCylinders hCfin
  exact hM.inter hC

lemma monotone_nativeFlipBoxEvent (s : Finset OddFaceIndex) (i : OddFaceIndex)
    (C : Set Environment) : Monotone (fun R : ℕ => NativeFlipBoxEvent s i R C) := by
  intro R S hRS ω hω
  exact ⟨markedComponentsContainedInBox_mono hRS hω.1, hω.2⟩

lemma monotone_originalBoxEvent (s : Finset OddFaceIndex) (i : OddFaceIndex)
    (C : Set Environment) : Monotone (fun R : ℕ => OriginalBoxEvent s i R C) := by
  intro R S hRS ω hω
  exact ⟨markedComponentsContainedInBox_mono hRS hω.1, hω.2⟩

/-- Fixed-box native-flip preimages exhaust the entire bounded branch. -/
theorem iUnion_nativeFlipBoxEvent (s : Finset OddFaceIndex) (i : OddFaceIndex)
    (C : Set Environment) :
    (⋃ R : ℕ, NativeFlipBoxEvent s i R C) = NativeFlipFiniteEvent s i C := by
  ext ω
  constructor
  · intro hω
    obtain ⟨R, hM, hC⟩ := Set.mem_iUnion.mp hω
    exact ⟨goodSeeds_of_markedComponentsContainedInBox hM,
      finiteComponentAt_of_markedComponentsContainedInBox hM, hC⟩
  · rintro ⟨hgood, hfin, hC⟩
    have hall : ∀ j ∈ insert i s, FiniteComponentAt j.1 ω := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact hfin
      · exact hgood j hj'
    obtain ⟨R, hM⟩ := markedComponentsContainedInBox_of_forall_finite hall
    exact Set.mem_iUnion.mpr ⟨R, hM, hC⟩

/-- Fixed-box original cylinders exhaust the same bounded branch. -/
theorem iUnion_originalBoxEvent (s : Finset OddFaceIndex) (i : OddFaceIndex)
    (C : Set Environment) :
    (⋃ R : ℕ, OriginalBoxEvent s i R C) = OriginalFiniteEvent s i C := by
  ext ω
  constructor
  · intro hω
    obtain ⟨R, hM, hC⟩ := Set.mem_iUnion.mp hω
    exact ⟨goodSeeds_of_markedComponentsContainedInBox hM,
      finiteComponentAt_of_markedComponentsContainedInBox hM, hC⟩
  · rintro ⟨hgood, hfin, hC⟩
    have hall : ∀ j ∈ insert i s, FiniteComponentAt j.1 ω := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact hfin
      · exact hgood j hj'
    obtain ⟨R, hM⟩ := markedComponentsContainedInBox_of_forall_finite hall
    exact Set.mem_iUnion.mpr ⟨R, hM, hC⟩

/-- Exhaustion converts exact mass equality on every fixed local witness into
mass equality on the full bounded branch.  This is a finite-measure limit, not
an interchange of an uncontrolled weak-limit intersection. -/
theorem measureReal_nativeFlipFiniteEvent_eq_of_box {μ : Measure Environment}
    [IsFiniteMeasure μ] (s : Finset OddFaceIndex) (i : OddFaceIndex)
    (C : Set Environment)
    (hbox : ∀ R : ℕ, μ.real (NativeFlipBoxEvent s i R C) =
      μ.real (OriginalBoxEvent s i R C)) :
    μ.real (NativeFlipFiniteEvent s i C) = μ.real (OriginalFiniteEvent s i C) := by
  have hFenn : Tendsto (fun R : ℕ => μ (NativeFlipBoxEvent s i R C)) atTop
      (𝓝 (μ (NativeFlipFiniteEvent s i C))) := by
    rw [← iUnion_nativeFlipBoxEvent]
    exact tendsto_measure_iUnion_atTop (monotone_nativeFlipBoxEvent s i C)
  have hOenn : Tendsto (fun R : ℕ => μ (OriginalBoxEvent s i R C)) atTop
      (𝓝 (μ (OriginalFiniteEvent s i C))) := by
    rw [← iUnion_originalBoxEvent]
    exact tendsto_measure_iUnion_atTop (monotone_originalBoxEvent s i C)
  have hF : Tendsto (fun R : ℕ => μ.real (NativeFlipBoxEvent s i R C)) atTop
      (𝓝 (μ.real (NativeFlipFiniteEvent s i C))) := by
    have h := (ENNReal.tendsto_toReal (measure_ne_top μ (NativeFlipFiniteEvent s i C))).comp hFenn
    simpa only [Measure.real_def, Function.comp_def] using h
  have hO : Tendsto (fun R : ℕ => μ.real (OriginalBoxEvent s i R C)) atTop
      (𝓝 (μ.real (OriginalFiniteEvent s i C))) := by
    have h := (ENNReal.tendsto_toReal (measure_ne_top μ (OriginalFiniteEvent s i C))).comp hOenn
    simpa only [Measure.real_def, Function.comp_def] using h
  exact tendsto_nhds_unique (hF.congr' (Filter.Eventually.of_forall hbox)) hO


/-- The infinite-component branch is the identity, so fixed-box equalities on
all generating cylinders give the exact restricted `MeasurePreserving` law. -/
theorem measurePreserving_boundedComponentFlip_restrict_goodSeeds_of_box
    {μ : Measure Environment} [IsFiniteMeasure μ]
    (s : Finset OddFaceIndex) (i : OddFaceIndex)
    (hbox : ∀ {C : Set Environment}, C ∈ finiteHeightCylinders → ∀ R : ℕ,
      μ.real (NativeFlipBoxEvent s i R C) = μ.real (OriginalBoxEvent s i R C)) :
    MeasurePreserving (boundedComponentFlip i.1 i.2)
      (μ.restrict {ω : Environment | GoodSeeds s ω})
      (μ.restrict {ω : Environment | GoodSeeds s ω}) := by
  let T : Environment → Environment := boundedComponentFlip i.1 i.2
  let G : Set Environment := {ω | GoodSeeds s ω}
  let B : Set Environment := {ω | FiniteComponentAt i.1 ω}
  have hT : Measurable T := measurable_boundedComponentFlip i.1 i.2
  have hG : MeasurableSet G := measurableSet_goodSeeds s
  have hB : MeasurableSet B := measurableSet_finiteComponentAt i.1
  refine ⟨hT, ?_⟩
  apply MeasureTheory.ext_of_generate_finite finiteHeightCylinders
    generateFrom_finiteHeightCylinders isPiSystem_finiteHeightCylinders
  · intro C hCfin
    have hCm : MeasurableSet C := (isClopen_of_mem_finiteHeightCylinders hCfin).1.measurableSet
    rw [Measure.map_apply hT hCm, Measure.restrict_apply (hCm.preimage hT),
      Measure.restrict_apply hCm]
    let F : Set Environment := NativeFlipFiniteEvent s i C
    let O : Set Environment := OriginalFiniteEvent s i C
    let J : Set Environment := C ∩ G ∩ Bᶜ
    have hleft : T ⁻¹' C ∩ G = F ∪ J := by
      ext ω
      constructor
      · intro hω
        by_cases hfinite : FiniteComponentAt i.1 ω
        · exact Or.inl ⟨hω.2, hfinite, hω.1⟩
        · have hid : T ω = ω := by simp [T, boundedComponentFlip, hfinite]
          have hCω : ω ∈ C := by
            rw [← hid]
            exact hω.1
          exact Or.inr ⟨⟨hCω, hω.2⟩, hfinite⟩
      · rintro (hω | hω)
        · exact ⟨hω.2.2, hω.1⟩
        · have hfinite : ¬ FiniteComponentAt i.1 ω := hω.2
          have hid : T ω = ω := by simp [T, boundedComponentFlip, hfinite]
          have hTC : T ω ∈ C := by
            rw [hid]
            exact hω.1.1
          exact ⟨hTC, hω.1.2⟩
    have hright : C ∩ G = O ∪ J := by
      ext ω
      constructor
      · intro hω
        by_cases hfinite : FiniteComponentAt i.1 ω
        · exact Or.inl ⟨hω.2, hfinite, hω.1⟩
        · exact Or.inr ⟨hω, hfinite⟩
      · rintro (hω | hω)
        · exact ⟨hω.2.2, hω.1⟩
        · exact hω.1
    have hdF : Disjoint F J := by
      apply Set.disjoint_left.mpr
      intro ω hωF hωJ
      exact hωJ.2 hωF.2.1
    have hdO : Disjoint O J := by
      apply Set.disjoint_left.mpr
      intro ω hωO hωJ
      exact hωJ.2 hωO.2.1
    have hJ : MeasurableSet J := (hCm.inter hG).inter hB.compl
    have hreal : μ.real F = μ.real O := by
      exact measureReal_nativeFlipFiniteEvent_eq_of_box (μ := μ) s i C (hbox hCfin)
    have hmass : μ F = μ O := (measureReal_eq_measureReal_iff).mp hreal
    rw [hleft, hright, measure_union hdF hJ, measure_union hdO hJ, hmass]
  · rw [Measure.map_apply hT MeasurableSet.univ, Set.preimage_univ]

/-- Event-level box inputs on the exact common law imply the requested
restricted native-flip statement.  No crossing-arm or radius object occurs. -/
theorem commonLimit_measurePreserving_boundedComponentFlip_restrict_goodSeeds_of_box
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (s : Finset OddFaceIndex) (i : OddFaceIndex)
    (hbox : ∀ {C : Set Environment}, C ∈ finiteHeightCylinders → ∀ R : ℕ,
      (commonLimitCertificate H U).balancedPlaneLimit.model.π.real
          (NativeFlipBoxEvent s i R C) =
        (commonLimitCertificate H U).balancedPlaneLimit.model.π.real
          (OriginalBoxEvent s i R C)) :
    MeasurePreserving (boundedComponentFlip i.1 i.2)
      ((commonLimitCertificate H U).balancedPlaneLimit.model.π.restrict
        {ω : Environment | GoodSeeds s ω})
      ((commonLimitCertificate H U).balancedPlaneLimit.model.π.restrict
        {ω : Environment | GoodSeeds s ω}) := by
  exact measurePreserving_boundedComponentFlip_restrict_goodSeeds_of_box s i hbox

/-- All marked restrictions at once, still with only the explicit fixed-box
mass equalities as input. -/
theorem commonLimit_boundedComponentFlips_restrict_goodSeeds_of_box
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (hbox : ∀ (s : Finset OddFaceIndex) (i : OddFaceIndex)
      {C : Set Environment}, C ∈ finiteHeightCylinders → ∀ R : ℕ,
      (commonLimitCertificate H U).balancedPlaneLimit.model.π.real
          (NativeFlipBoxEvent s i R C) =
        (commonLimitCertificate H U).balancedPlaneLimit.model.π.real
          (OriginalBoxEvent s i R C)) :
    ∀ (s : Finset OddFaceIndex) (i : OddFaceIndex),
      MeasurePreserving (boundedComponentFlip i.1 i.2)
        ((commonLimitCertificate H U).balancedPlaneLimit.model.π.restrict
          {ω : Environment | GoodSeeds s ω})
        ((commonLimitCertificate H U).balancedPlaneLimit.model.π.restrict
          {ω : Environment | GoodSeeds s ω}) := by
  intro s i
  exact commonLimit_measurePreserving_boundedComponentFlip_restrict_goodSeeds_of_box
    H U s i (hbox s i)

/-- The coherent-E3 consumer applies immediately once those fixed-box
 equalities are supplied; no all-odd finiteness premise is added. -/
theorem commonLimit_coherentE3Input_of_box
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (hbox : ∀ (s : Finset OddFaceIndex) (i : OddFaceIndex)
      {C : Set Environment}, C ∈ finiteHeightCylinders → ∀ R : ℕ,
      (commonLimitCertificate H U).balancedPlaneLimit.model.π.real
          (NativeFlipBoxEvent s i R C) =
        (commonLimitCertificate H U).balancedPlaneLimit.model.π.real
          (OriginalBoxEvent s i R C)) :
    CoherentE3Input (commonLimitCertificate H U).balancedPlaneLimit.model := by
  exact coherentE3Input_of_goodSeeds_native_flips
    (commonLimitCertificate H U).balancedPlaneLimit.model
    (commonLimit_boundedComponentFlips_restrict_goodSeeds_of_box H U hbox)


/-- Eventual raw even-torus equality on one fixed box passes to the raw
rectangular limit, using only clopen weak convergence. -/
theorem rectangularLimit_nativeFlipBoxEvent_measureReal_eq_of_eventually
    (H : RectangularTorusLimitInput) (s : Finset OddFaceIndex) (i : OddFaceIndex)
    (R : ℕ) {C : Set Environment} (hCfin : C ∈ finiteHeightCylinders)
    (heq : ∀ᶠ k : ℕ in atTop,
      (torusProbability (2 * k + 1) : Measure Environment).real
          (NativeFlipBoxEvent s i R C) =
        (torusProbability (2 * k + 1) : Measure Environment).real
          (OriginalBoxEvent s i R C)) :
    (H.law : Measure Environment).real (NativeFlipBoxEvent s i R C) =
      (H.law : Measure Environment).real (OriginalBoxEvent s i R C) := by
  exact measureReal_eq_of_tendsto_of_eventually_eq H.torus_evenSquare_tendsto
    (isClopen_nativeFlipBoxEvent s i R hCfin)
    (isClopen_originalBoxEvent s i R hCfin) heq

/-- Raw even-torus fixed-box swaps, with no winding restriction, imply the
exact restricted native flip on the common model. -/
theorem commonLimit_measurePreserving_boundedComponentFlip_restrict_goodSeeds_of_eventual_raw_box
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (s : Finset OddFaceIndex) (i : OddFaceIndex)
    (hswap : ∀ {C : Set Environment}, C ∈ finiteHeightCylinders → ∀ R : ℕ,
      ∀ᶠ k : ℕ in atTop,
        (torusProbability (2 * k + 1) : Measure Environment).real
            (NativeFlipBoxEvent s i R C) =
          (torusProbability (2 * k + 1) : Measure Environment).real
            (OriginalBoxEvent s i R C)) :
    MeasurePreserving (boundedComponentFlip i.1 i.2)
      ((commonLimitCertificate H U).balancedPlaneLimit.model.π.restrict
        {ω : Environment | GoodSeeds s ω})
      ((commonLimitCertificate H U).balancedPlaneLimit.model.π.restrict
        {ω : Environment | GoodSeeds s ω}) := by
  apply commonLimit_measurePreserving_boundedComponentFlip_restrict_goodSeeds_of_box
    H U s i
  intro C hCfin R
  change (H.law : Measure Environment).real (NativeFlipBoxEvent s i R C) =
    (H.law : Measure Environment).real (OriginalBoxEvent s i R C)
  exact rectangularLimit_nativeFlipBoxEvent_measureReal_eq_of_eventually
    H s i R hCfin (hswap hCfin R)

/-- All restricted native flips from the raw even-torus fixed-box contract. -/
theorem commonLimit_boundedComponentFlips_restrict_goodSeeds_of_eventual_raw_box
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (hswap : ∀ (s : Finset OddFaceIndex) (i : OddFaceIndex)
      {C : Set Environment}, C ∈ finiteHeightCylinders → ∀ R : ℕ,
      ∀ᶠ k : ℕ in atTop,
        (torusProbability (2 * k + 1) : Measure Environment).real
            (NativeFlipBoxEvent s i R C) =
          (torusProbability (2 * k + 1) : Measure Environment).real
            (OriginalBoxEvent s i R C)) :
    ∀ (s : Finset OddFaceIndex) (i : OddFaceIndex),
      MeasurePreserving (boundedComponentFlip i.1 i.2)
        ((commonLimitCertificate H U).balancedPlaneLimit.model.π.restrict
          {ω : Environment | GoodSeeds s ω})
        ((commonLimitCertificate H U).balancedPlaneLimit.model.π.restrict
          {ω : Environment | GoodSeeds s ω}) := by
  intro s i
  exact commonLimit_measurePreserving_boundedComponentFlip_restrict_goodSeeds_of_eventual_raw_box
    H U s i (hswap s i)

end

end SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentWitness
