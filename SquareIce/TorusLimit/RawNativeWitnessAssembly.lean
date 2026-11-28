import SquareIce.TorusLimit.RawNativePatternExchange
import SquareIce.Components.NativeBoundedComponentWitness
import SquareIce.TorusLimit.Bridge.CommonRestrictedSignClient

/-!
# Assembly of the raw finite-pattern swap on bounded-component witnesses

The deterministic common-box events are decomposed into finitely many exact
height patterns.  Each native-event pattern is paired with the original pattern
of its native flip.  Raw finite-pattern exchange identifies their limiting
masses.  No almost-everywhere finiteness or crossing/radius input is used.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology Classical
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.RawNativeWitnessAssembly

open InfiniteVolume EnvironmentCompact TorusLimit
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentDLR
open SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentLocality
open SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentWitness
open SquareIce.ComponentBandBridge.CompatibleO1.RestrictedGoodSeedsDLR
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.TorusLimit.RawNativePatternExchange
open SquareIce.TorusLimit.NativeFlatFamilyLimitFlip
open SquareIce.TorusLimit.CommonLimit.Bridge
open SquareIce.TorusLimit.M7 SquareIce.TorusLimit.Entropy

noncomputable section

/-- The canonical `l¹` bound is at most twice any coordinate-box radius. -/
lemma finiteCoordinateBound_le_two_of_containedInBox
    {Ccomp : Set Lattice} (hC : Ccomp.Finite) {R : ℕ}
    (hbox : ContainedInBox R Ccomp) : finiteCoordinateBound hC ≤ 2 * R := by
  apply Finset.sup_le
  intro z hz
  have hb := hbox z ((hC.mem_toFinset).mp hz)
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hb
  have hb1 : z.1.natAbs ≤ R := by exact_mod_cast hb.1
  have hb2 : z.2.natAbs ≤ R := by exact_mod_cast hb.2
  omega

/-- On a common component box, equality of a sufficiently large height
restriction is preserved by the native flip. -/
theorem heightRestriction_boundedComponentFlip_eq_of_marked
    {s : Finset OddFaceIndex} {i : OddFaceIndex} {R : ℕ}
    {L : Finset Lattice} (hL : boxFaces (R + 1) ⊆ L)
    {ω η : Environment} (hM : MarkedComponentsContainedInBox s i R ω)
    (hagree : HeightRestriction L ω = HeightRestriction L η) :
    HeightRestriction L (boundedComponentFlip i.1 i.2 ω) =
      HeightRestriction L (boundedComponentFlip i.1 i.2 η) := by
  funext z
  have hi := hM i (Finset.mem_insert_self i s)
  have hbox : ∀ z ∈ boxFaces (R + 1),
      normalizedHeight ω z = normalizedHeight η z := by
    intro y hy
    exact congrFun hagree ⟨y, hL hy⟩
  have hinc := normalizedHeight_boundedComponentFlip_sub_eq_of_agree_on_box
    i.2 hi.1 hbox hi.2 z.1
  have hbase := congrFun hagree z
  change normalizedHeight (boundedComponentFlip i.1 i.2 ω) z.1 =
    normalizedHeight (boundedComponentFlip i.1 i.2 η) z.1
  change normalizedHeight ω z.1 = normalizedHeight η z.1 at hbase
  linarith

/-- A finite supremum bounding both integer coordinates on a finite set. -/
def coordinateBound (K : Finset Lattice) : ℕ :=
  K.sup (fun z => max z.1.natAbs z.2.natAbs)

lemma subset_boxFaces_add_coordinateBound (K : Finset Lattice) (R : ℕ) :
    K ⊆ boxFaces (R + coordinateBound K) := by
  intro z hz
  have hle : max z.1.natAbs z.2.natAbs ≤ coordinateBound K := Finset.le_sup (f := fun z : Lattice => max z.1.natAbs z.2.natAbs) hz
  rw [mem_boxFaces_iff_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  constructor
  · exact_mod_cast (show z.1.natAbs ≤ R + coordinateBound K by omega)
  · exact_mod_cast (show z.2.natAbs ≤ R + coordinateBound K by omega)


/-- A selected full-plane witness of a realized height pattern. -/
noncomputable def realizedPatternWitness {L : Finset Lattice}
    {P : Environment → Prop} {a : L → ℤ}
    (ha : a ∈ RealizedHeightPatternsFor L P) : Environment :=
  Classical.choose (mem_realizedHeightPatternsFor.mp ha)

lemma realizedPatternWitness_property {L : Finset Lattice}
    {P : Environment → Prop} {a : L → ℤ}
    (ha : a ∈ RealizedHeightPatternsFor L P) :
    P (realizedPatternWitness ha) := by
  exact (Classical.choose_spec (mem_realizedHeightPatternsFor.mp ha)).1

lemma realizedPatternWitness_heightRestriction {L : Finset Lattice}
    {P : Environment → Prop} {a : L → ℤ}
    (ha : a ∈ RealizedHeightPatternsFor L P) :
    HeightRestriction L (realizedPatternWitness ha) = a := by
  exact (Classical.choose_spec (mem_realizedHeightPatternsFor.mp ha)).2

/-- Exact fixed-box mass equality on the raw rectangular limit, obtained by
finite summation over native/original pattern pairs. -/
theorem rectangularLimit_nativeFlipBoxEvent_measureReal_eq
    (H : RectangularTorusLimitInput) (s : Finset OddFaceIndex) (i : OddFaceIndex)
    {C : Set Environment} (hCfin : C ∈ finiteHeightCylinders) (R : ℕ) :
    (H.law : Measure Environment).real (NativeFlipBoxEvent s i R C) =
      (H.law : Measure Environment).real (OriginalBoxEvent s i R C) := by
  obtain ⟨J, hlocal⟩ := exists_support_of_mem_finiteHeightCylinders hCfin
  let K := boxFaces (R + 1) ∪ J
  let B := coordinateBound K
  let r := 2 * R + B
  let N := r + 3
  let L := heightArrowBox N
  let μ : Measure Environment := H.law
  have hKr : K ⊆ boxFaces r := by
    dsimp only [r, B]
    exact subset_boxFaces_add_coordinateBound K (2 * R)
  have hKL : K ⊆ L := by
    intro z hz
    apply boxFaces_subset_heightArrowBox N
    apply boxFaces_mono (show r ≤ N by dsimp only [N]; omega)
    exact hKr hz
  have hL : boxFaces (R + 1) ⊆ L := by
    intro z hz
    apply boxFaces_subset_heightArrowBox N
    apply boxFaces_mono (show R + 1 ≤ N by dsimp only [N, r, B]; omega)
    exact hz
  have hNativeK : ∀ ω η : Environment, (∀ z ∈ K,
      normalizedHeight η z = normalizedHeight ω z) →
      (η ∈ NativeFlipBoxEvent s i R C ↔ ω ∈ NativeFlipBoxEvent s i R C) := by
    intro ω η hagree
    exact nativeFlipBoxEvent_congr_of_agree hlocal (by simpa only [K] using hagree)
  have hOriginalK : ∀ ω η : Environment, (∀ z ∈ K,
      normalizedHeight η z = normalizedHeight ω z) →
      (η ∈ OriginalBoxEvent s i R C ↔ ω ∈ OriginalBoxEvent s i R C) := by
    intro ω η hagree
    exact originalBoxEvent_congr_of_agree hlocal (by simpa only [K] using hagree)
  have hNativeL : ∀ ω η : Environment, (∀ z ∈ L,
      normalizedHeight η z = normalizedHeight ω z) →
      (η ∈ NativeFlipBoxEvent s i R C ↔ ω ∈ NativeFlipBoxEvent s i R C) := by
    intro ω η hagree
    apply hNativeK
    intro z hz
    exact hagree z (hKL hz)
  have hOriginalL : ∀ ω η : Environment, (∀ z ∈ L,
      normalizedHeight η z = normalizedHeight ω z) →
      (η ∈ OriginalBoxEvent s i R C ↔ ω ∈ OriginalBoxEvent s i R C) := by
    intro ω η hagree
    apply hOriginalK
    intro z hz
    exact hagree z (hKL hz)
  change μ.real (NativeFlipBoxEvent s i R C) = μ.real (OriginalBoxEvent s i R C)
  have hdecompN : μ.real (NativeFlipBoxEvent s i R C) =
      ∑ a ∈ RealizedHeightPatternsFor L (fun ω => ω ∈ NativeFlipBoxEvent s i R C),
        μ.real (ComponentBandBridge.heightCylinder L a) := by
    simpa only [Set.ofPred_mem_eq] using
      measureReal_setOf_eq_sum_realizedHeightPatternsFor (μ := μ) L
        (fun ω => ω ∈ NativeFlipBoxEvent s i R C) hNativeL
  have hdecompO : μ.real (OriginalBoxEvent s i R C) =
      ∑ a ∈ RealizedHeightPatternsFor L (fun ω => ω ∈ OriginalBoxEvent s i R C),
        μ.real (ComponentBandBridge.heightCylinder L a) := by
    simpa only [Set.ofPred_mem_eq] using
      measureReal_setOf_eq_sum_realizedHeightPatternsFor (μ := μ) L
        (fun ω => ω ∈ OriginalBoxEvent s i R C) hOriginalL
  rw [hdecompN, hdecompO]
  refine Finset.sum_bij
    (fun a ha => HeightRestriction L (boundedComponentFlip i.1 i.2
      (realizedPatternWitness ha))) ?_ ?_ ?_ ?_
  · intro a ha
    let ω := realizedPatternWitness ha
    have hω := realizedPatternWitness_property ha
    apply mem_realizedHeightPatternsFor.mpr
    refine ⟨boundedComponentFlip i.1 i.2 ω, ?_, rfl⟩
    exact (mem_nativeFlipBoxEvent_iff_flip_mem_originalBoxEvent s i R C ω).mp hω
  · intro a₁ ha₁ a₂ ha₂ heq
    let ω₁ := realizedPatternWitness ha₁
    let ω₂ := realizedPatternWitness ha₂
    let ξ₁ := boundedComponentFlip i.1 i.2 ω₁
    let ξ₂ := boundedComponentFlip i.1 i.2 ω₂
    have hM₁ := (realizedPatternWitness_property ha₁).1
    have hMξ₁ : MarkedComponentsContainedInBox s i R ξ₁ :=
      (markedComponentsContainedInBox_boundedComponentFlip_iff s i R ω₁).mpr hM₁
    have hafter : HeightRestriction L (boundedComponentFlip i.1 i.2 ξ₁) =
        HeightRestriction L (boundedComponentFlip i.1 i.2 ξ₂) :=
      heightRestriction_boundedComponentFlip_eq_of_marked hL hMξ₁ heq
    calc
      a₁ = HeightRestriction L ω₁ := (realizedPatternWitness_heightRestriction ha₁).symm
      _ = HeightRestriction L (boundedComponentFlip i.1 i.2 ξ₁) := by
        simp only [ξ₁, boundedComponentFlip_boundedComponentFlip]
      _ = HeightRestriction L (boundedComponentFlip i.1 i.2 ξ₂) := hafter
      _ = HeightRestriction L ω₂ := by
        simp only [ξ₂, boundedComponentFlip_boundedComponentFlip]
      _ = a₂ := realizedPatternWitness_heightRestriction ha₂
  · intro b hb
    let η := realizedPatternWitness hb
    let ω := boundedComponentFlip i.1 i.2 η
    let a := HeightRestriction L ω
    have hη := realizedPatternWitness_property hb
    have hωNative : ω ∈ NativeFlipBoxEvent s i R C := by
      apply (mem_nativeFlipBoxEvent_iff_flip_mem_originalBoxEvent s i R C ω).mpr
      simpa only [ω, boundedComponentFlip_boundedComponentFlip] using hη
    have ha : a ∈ RealizedHeightPatternsFor L (fun ω => ω ∈ NativeFlipBoxEvent s i R C) :=
      mem_realizedHeightPatternsFor.mpr ⟨ω, hωNative, rfl⟩
    refine ⟨a, ha, ?_⟩
    let ζ := realizedPatternWitness ha
    have hζspec := realizedPatternWitness_heightRestriction ha
    have hMω : MarkedComponentsContainedInBox s i R ω :=
      (markedComponentsContainedInBox_boundedComponentFlip_iff s i R η).mpr hη.1
    have hagree : HeightRestriction L ω = HeightRestriction L ζ := by
      exact hζspec.symm
    have hafter := heightRestriction_boundedComponentFlip_eq_of_marked hL hMω hagree
    calc
      HeightRestriction L (boundedComponentFlip i.1 i.2 ζ) =
          HeightRestriction L (boundedComponentFlip i.1 i.2 ω) := hafter.symm
      _ = HeightRestriction L η := by
        simp only [ω, boundedComponentFlip_boundedComponentFlip]
      _ = b := realizedPatternWitness_heightRestriction hb
  · intro a ha
    let ω := realizedPatternWitness ha
    have hωspec := realizedPatternWitness_property ha
    have hi := hωspec.1 i (Finset.mem_insert_self i s)
    have hbound : finiteCoordinateBound hi.1 ≤ r := by
      exact (finiteCoordinateBound_le_two_of_containedInBox hi.1 hi.2).trans
        (by dsimp only [r, B]; omega)
    have hm := rectangularLimit_measureReal_nativePattern_eq H i.2 hi.1 hbound
    rw [finiteArrowPattern_arrowBox_eq_heightCylinder,
      finiteArrowPattern_arrowBox_eq_heightCylinder] at hm
    change μ.real (ComponentBandBridge.heightCylinder L a) =
      μ.real (ComponentBandBridge.heightCylinder L (HeightRestriction L
        (boundedComponentFlip i.1 i.2 ω)))
    rw [← realizedPatternWitness_heightRestriction ha]
    change μ.real (ComponentBandBridge.heightCylinder L
        (fun x => normalizedHeight (realizedPatternWitness ha) x.1)) =
      μ.real (ComponentBandBridge.heightCylinder L
        (fun x => normalizedHeight (boundedComponentFlip i.1 i.2
          (realizedPatternWitness ha)) x.1))
    simpa only [μ, L, N] using hm

/-- The exact requested restricted native-flip invariance on the common model. -/
theorem commonLimit_boundedComponentFlips_restrict_goodSeeds_raw
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy) :
    ∀ (s : Finset OddFaceIndex) (i : OddFaceIndex),
      MeasurePreserving (boundedComponentFlip i.1 i.2)
        ((commonLimitCertificate H U).balancedPlaneLimit.model.π.restrict
          {ω : Environment | GoodSeeds s ω})
        ((commonLimitCertificate H U).balancedPlaneLimit.model.π.restrict
          {ω : Environment | GoodSeeds s ω}) := by
  apply commonLimit_boundedComponentFlips_restrict_goodSeeds_of_box H U
  intro s i C hCfin R
  change (H.law : Measure Environment).real (NativeFlipBoxEvent s i R C) =
    (H.law : Measure Environment).real (OriginalBoxEvent s i R C)
  exact rectangularLimit_nativeFlipBoxEvent_measureReal_eq H s i hCfin R

/-- The repaired coherent E3 input follows from the proved native flips. -/
theorem commonLimit_coherentE3Input_raw
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy) :
    CoherentE3Input (commonLimitCertificate H U).balancedPlaneLimit.model := by
  exact coherentE3Input_of_goodSeeds_native_flips
    (commonLimitCertificate H U).balancedPlaneLimit.model
    (commonLimit_boundedComponentFlips_restrict_goodSeeds_raw H U)

end

end SquareIce.TorusLimit.RawNativeWitnessAssembly
