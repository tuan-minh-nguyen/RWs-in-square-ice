/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.TorusLimit.MeasurablePlanarExteriorSelectionClient
import SquareIce.TorusLimit.UnpinnedComponentFiniteness

/-!
# Measurable finite-component/sign records under the native flip

The finite component is identified by its exact finite set of odd faces.  The
record also contains the measurably selected rightmost face and the actual
native sign.  It is `none` on an infinite component, with no geometric meaning
attached to that branch.  A native flip fixes the component and selected face
and negates exactly the sign.  Consequently its pushforward preserves the joint
law while reversing the sign coordinate.
-/

set_option warningAsError true
set_option maxHeartbeats 2000000

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Classical Set Topology Metric
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.TorusLimit

namespace SquareIce.ComponentBandBridge.CompatibleO1.FiniteComponentSignRecord

open SquareIce SquareIce.Environment
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.MeasurablePlanarExteriorSelection
open SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentDLR
open SquareIce.TorusLimit.CommonLimit.Bridge
open SquareIce.ComponentBandBridge.CompatibleO1.E3Integrity
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.M7

noncomputable section

/-- Exact finite-component identifier, selected rightmost face and sign. -/
abbrev ComponentSignRecord := Finset Lattice × Lattice × Bool

/-- The optional record has no geometric `none` branch interpretation. -/
def selectedComponentSignRecord (seed : Lattice) (ω : Environment) :
    Option ComponentSignRecord :=
  if h : FiniteComponentAt seed ω then
    some (h.toFinset, selectedRightmostComponentFaceOrZero seed ω,
      nativeOddSign seed ω)
  else none

/-- Countable optional records carry the discrete sigma-field. -/
local instance optionComponentSignRecordMeasurableSpace :
    MeasurableSpace (Option ComponentSignRecord) := ⊤

/-- Reversing a component leaves the whole selected face invariant. -/
private theorem selectedRightmostComponentFace_eq_of_component_eq
    {ω η : Environment} {hω : FiniteComponentAt seed ω}
    {hη : FiniteComponentAt seed η}
    (hcomp : complementComponent (normalizedHeight ω) seed =
      complementComponent (normalizedHeight η) seed) :
    selectedRightmostComponentFace seed ⟨ω, hω⟩ =
      selectedRightmostComponentFace seed ⟨η, hη⟩ := by
  unfold selectedRightmostComponentFace rightmostComponentFaceCode
  congr 1
  apply Nat.find_congr (Nat.find_spec (exists_rightmostCode seed ⟨ω, hω⟩))
  intro n _hn
  unfold rightmostCodePredicate RightmostComponentFace
  rw [hcomp]

/-- The global rightmost-face observable depends only on the selected field. -/
theorem selectedRightmostComponentFaceOrZero_eq_of_selectedField_eq
    {ω η : Environment} (hgeom : selectedField ω = selectedField η) (seed : Lattice) :
    selectedRightmostComponentFaceOrZero seed ω =
      selectedRightmostComponentFaceOrZero seed η := by
  by_cases hω : FiniteComponentAt seed ω
  · have hη : FiniteComponentAt seed η :=
      (finiteComponentAt_iff_of_selectedField_eq hgeom seed).mp hω
    rw [selectedRightmostComponentFaceOrZero_of_finite seed ω hω,
      selectedRightmostComponentFaceOrZero_of_finite seed η hη]
    exact selectedRightmostComponentFace_eq_of_component_eq
      (complementComponent_eq_of_selectedField_eq hgeom seed)
  · have hη : ¬ FiniteComponentAt seed η :=
      (finiteComponentAt_iff_of_selectedField_eq hgeom seed).not.mp hω
    simp [selectedRightmostComponentFaceOrZero, hω, hη]

/-- The component/sign record is arrow-cylinder measurable on both branches. -/
theorem measurable_selectedComponentSignRecord (seed : Lattice) :
    Measurable (selectedComponentSignRecord seed) := by
  apply measurable_to_countable'
  intro r
  rcases r with _ | ⟨C, v, ε⟩
  · have heq : selectedComponentSignRecord seed ⁻¹' {none} =
        {ω : Environment | ¬ FiniteComponentAt seed ω} := by
      ext ω
      simp [selectedComponentSignRecord]
    rw [heq]
    exact (measurableSet_finiteComponentAt seed).compl
  · have heq : selectedComponentSignRecord seed ⁻¹' {some (C, v, ε)} =
        {ω : Environment | FiniteComponentAt seed ω ∧
          complementComponent (normalizedHeight ω) seed = (C : Set Lattice) ∧
          selectedRightmostComponentFaceOrZero seed ω = v ∧
          nativeOddSign seed ω = ε} := by
      ext ω
      change selectedComponentSignRecord seed ω = some (C, v, ε) ↔ _
      by_cases hω : FiniteComponentAt seed ω
      · rw [selectedComponentSignRecord, dif_pos hω]
        simp only [Option.some.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨hC, hv, hs⟩
          have hC' : hω.toFinset = C.finite_toSet.toFinset := by simpa using hC
          exact ⟨hω, Set.Finite.toFinset_inj.mp hC', hv, hs⟩
        · rintro ⟨_hω, hC, hv, hs⟩
          have hC' : hω.toFinset = C.finite_toSet.toFinset :=
            Set.Finite.toFinset_inj.mpr hC
          exact ⟨by simpa using hC', hv, hs⟩
      · rw [selectedComponentSignRecord, dif_neg hω]
        simp [hω]
    rw [heq]
    have hface : MeasurableSet {ω : Environment |
        selectedRightmostComponentFaceOrZero seed ω = v} :=
      measurable_selectedRightmostComponentFaceOrZero seed (measurableSet_singleton v)
    have hsign : MeasurableSet {ω : Environment | nativeOddSign seed ω = ε} :=
      ((measurable_of_countable HeightEnsemble.spinBool).comp
        (measurable_oddSpin_normalizedHeight seed)) (measurableSet_singleton ε)
    exact (measurableSet_finiteComponentAt seed).inter
      ((measurableSet_complementComponent_eq_finite seed C.finite_toSet).inter
        (hface.inter hsign))

/-- The native flip acts on the record by negating only its sign coordinate. -/
theorem selectedComponentSignRecord_boundedComponentFlip
    (seed : Lattice) (hseed : OddFace seed) (ω : Environment) :
    selectedComponentSignRecord seed (boundedComponentFlip seed hseed ω) =
      (selectedComponentSignRecord seed ω).map fun r => (r.1, r.2.1, !r.2.2) := by
  by_cases hω : FiniteComponentAt seed ω
  · have hflip : FiniteComponentAt seed (boundedComponentFlip seed hseed ω) :=
      (finiteComponentAt_boundedComponentFlip_iff seed hseed ω seed).mpr hω
    have hcomp : complementComponent
        (normalizedHeight (boundedComponentFlip seed hseed ω)) seed =
        complementComponent (normalizedHeight ω) seed :=
      complementComponent_boundedComponentFlip seed hseed ω seed
    have hface := selectedRightmostComponentFaceOrZero_eq_of_selectedField_eq
      (selectedField_boundedComponentFlip seed hseed ω) seed
    simp only [selectedComponentSignRecord, dif_pos hω, dif_pos hflip,
      Option.map_some, nativeOddSign_boundedComponentFlip, if_pos hω, hface]
    congr 2
    exact Set.Finite.toFinset_inj.mpr hcomp
  · have hflip : ¬ FiniteComponentAt seed (boundedComponentFlip seed hseed ω) := by
      rw [finiteComponentAt_boundedComponentFlip_iff]
      exact hω
    simp [selectedComponentSignRecord, hω, hflip]

/-- Reverse just the sign coordinate of an optional finite-component record. -/
def reverseRecordedSign : Option ComponentSignRecord → Option ComponentSignRecord :=
  Option.map fun r => (r.1, r.2.1, !r.2.2)

/-- Native flip invariance gives the exact joint law of component identity,
rightmost-face selection and conditional sign on the same measure. -/
theorem map_reverseRecordedSign_selectedComponentSignRecord
    {μ : Measure Environment} (seed : Lattice) (hseed : OddFace seed)
    (hflip : MeasurePreserving (boundedComponentFlip seed hseed) μ μ) :
    Measure.map reverseRecordedSign (Measure.map (selectedComponentSignRecord seed) μ) =
      Measure.map (selectedComponentSignRecord seed) μ := by
  have hrecord := measurable_selectedComponentSignRecord seed
  have hreverse : Measurable (reverseRecordedSign : Option ComponentSignRecord → _) :=
    measurable_of_countable _
  rw [Measure.map_map hreverse hrecord]
  have hcomp : reverseRecordedSign ∘ selectedComponentSignRecord seed =
      selectedComponentSignRecord seed ∘ boundedComponentFlip seed hseed := by
    funext ω
    exact (selectedComponentSignRecord_boundedComponentFlip seed hseed ω).symm
  rw [hcomp, ← Measure.map_map hrecord hflip.measurable, hflip.map_eq]

/-- Reversing the sign identifies the two fixed-record fibres. -/
private lemma reverseRecordedSign_preimage_false (C : Finset Lattice) (v : Lattice) :
    reverseRecordedSign ⁻¹' {some (C, v, false)} = {some (C, v, true)} := by
  ext r
  rcases r with _ | ⟨D, w, ε⟩
  · simp [reverseRecordedSign]
  · cases ε <;> simp [reverseRecordedSign]

/-- Each prescribed finite component/rightmost face has equal false and true
sign masses whenever the joint law is invariant under sign reversal. -/
theorem measure_selectedComponentSignRecord_false_eq_true_of_map_reverse
    {μ : Measure Environment} (seed : Lattice)
    (hlaw : Measure.map reverseRecordedSign
        (Measure.map (selectedComponentSignRecord seed) μ) =
      Measure.map (selectedComponentSignRecord seed) μ)
    (C : Finset Lattice) (v : Lattice) :
    μ (selectedComponentSignRecord seed ⁻¹' {some (C, v, false)}) =
      μ (selectedComponentSignRecord seed ⁻¹' {some (C, v, true)}) := by
  have hreverse : Measurable (reverseRecordedSign : Option ComponentSignRecord → _) :=
    measurable_of_countable _
  have hrecord := measurable_selectedComponentSignRecord seed
  have h := congrArg (fun ν : Measure (Option ComponentSignRecord) =>
    ν {some (C, v, false)}) hlaw
  rw [Measure.map_apply hreverse (measurableSet_singleton _),
    reverseRecordedSign_preimage_false,
    Measure.map_apply hrecord (measurableSet_singleton (some (C, v, true))),
    Measure.map_apply hrecord (measurableSet_singleton (some (C, v, false)))] at h
  exact h.symm

/-- With a positive geometric denominator, the conditional sign law at one
prescribed finite-component/rightmost-face record is exactly one half. -/
theorem measureReal_selectedComponentSignRecord_false_div_geometry_of_map_reverse
    {μ : Measure Environment} [IsFiniteMeasure μ] (seed : Lattice)
    (hlaw : Measure.map reverseRecordedSign
        (Measure.map (selectedComponentSignRecord seed) μ) =
      Measure.map (selectedComponentSignRecord seed) μ)
    (C : Finset Lattice) (v : Lattice)
    (hpos : 0 < μ.real
      ((selectedComponentSignRecord seed ⁻¹' {some (C, v, false)}) ∪
        (selectedComponentSignRecord seed ⁻¹' {some (C, v, true)}))) :
    μ.real (selectedComponentSignRecord seed ⁻¹' {some (C, v, false)}) /
      μ.real ((selectedComponentSignRecord seed ⁻¹' {some (C, v, false)}) ∪
        (selectedComponentSignRecord seed ⁻¹' {some (C, v, true)})) = 1 / 2 := by
  have hmeas (ε : Bool) : MeasurableSet
      (selectedComponentSignRecord seed ⁻¹' {some (C, v, ε)}) :=
    measurable_selectedComponentSignRecord seed (measurableSet_singleton _)
  have hdis : Disjoint
      (selectedComponentSignRecord seed ⁻¹' {some (C, v, false)})
      (selectedComponentSignRecord seed ⁻¹' {some (C, v, true)}) := by
    rw [Set.disjoint_left]
    intro ω hf ht
    change selectedComponentSignRecord seed ω = some (C, v, false) at hf
    change selectedComponentSignRecord seed ω = some (C, v, true) at ht
    rw [hf] at ht
    simp at ht
  have heq := measure_selectedComponentSignRecord_false_eq_true_of_map_reverse
    seed hlaw C v
  have heqreal := congrArg ENNReal.toReal heq
  change μ.real (selectedComponentSignRecord seed ⁻¹' {some (C, v, false)}) =
    μ.real (selectedComponentSignRecord seed ⁻¹' {some (C, v, true)}) at heqreal
  have hgeometry : μ.real
      ((selectedComponentSignRecord seed ⁻¹' {some (C, v, false)}) ∪
        (selectedComponentSignRecord seed ⁻¹' {some (C, v, true)})) =
      2 * μ.real (selectedComponentSignRecord seed ⁻¹' {some (C, v, false)}) := by
    rw [measureReal_union hdis (hmeas true), ← heqreal]
    ring
  have hfalse : 0 < μ.real (selectedComponentSignRecord seed ⁻¹'
      {some (C, v, false)}) := by
    rw [hgeometry] at hpos
    nlinarith
  rw [hgeometry]
  field_simp [ne_of_gt hfalse]

/-- On the exact common full-rectangular/balanced/both-zero limit, the joint
finite-record law is invariant under reversing the sign coordinate. -/
theorem commonLimit_map_reverseRecordedSign_selectedComponentSignRecord
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (seed : Lattice) (hseed : OddFace seed) :
    Measure.map reverseRecordedSign
        (Measure.map (selectedComponentSignRecord seed)
          (commonLimitCertificate H U).balancedPlaneLimit.model.π) =
      Measure.map (selectedComponentSignRecord seed)
        (commonLimitCertificate H U).balancedPlaneLimit.model.π := by
  change Measure.map reverseRecordedSign
      (Measure.map (selectedComponentSignRecord seed) H.law) =
    Measure.map (selectedComponentSignRecord seed) H.law
  apply map_reverseRecordedSign_selectedComponentSignRecord seed hseed
  unfold boundedComponentFlip FiniteComponentAt
  exact Components.measurePreserving_componentFlip_of_evenTorusLimit
    H.evenTorus_tendsto seed hseed

end
end SquareIce.ComponentBandBridge.CompatibleO1.FiniteComponentSignRecord
