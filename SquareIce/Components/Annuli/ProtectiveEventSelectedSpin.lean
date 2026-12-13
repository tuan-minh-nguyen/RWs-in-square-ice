import SquareIce.Components.Annuli.ActualContinuousCircuitDefect
import SquareIce.Components.Signs.CoherentComponentSigns
import SquareIce.Analysis.Circuits.FixedRatioProbability

/-! # Measurability of the protective event with respect to the selected spins -/

set_option autoImplicit false

open MeasureTheory Set

namespace SquareIce.TorusLimit

open InfiniteVolume Components ComponentBandBridge.CompatibleO1
open Analysis.O2NativeCelwideFixedRatioProbability

noncomputable section

private def evenSpinExtension (s : SelectedFaceIndex → ℤ) (z : Lattice) : ℤ := by
  classical
  exact if h : EvenFace z then s ⟨z, h⟩ else 0

private theorem measurable_evenSpinExtension :
    Measurable evenSpinExtension := by
  classical
  apply measurable_pi_lambda
  intro z
  by_cases hz : EvenFace z
  · simp only [evenSpinExtension, hz, dite_true]
    exact measurable_pi_apply (⟨z, hz⟩ : SelectedFaceIndex)
  · simp only [evenSpinExtension, hz, dite_false]
    exact measurable_const

private theorem selectedField_circuit_iff (ω : Environment) (κ : ℤ) (γ : List Lattice) :
    SignedAgreementCircuitSpin (evenSpinExtension (selectedField ω)) κ γ ↔
      SignedAgreementCircuit (normalizedHeight ω) κ γ := by
  rw [← signedAgreementCircuitSpin_evenSpin]
  constructor
  · intro h
    have he (z : Lattice) (hz : z ∈ γ) : EvenFace z :=
      ((List.forall_iff_forall_mem.mp h.1.1) z hz).1
    apply (signedAgreementCircuitSpin_congr_of_forall_mem (fun z hz => ?_)).mp h
    simp only [evenSpinExtension, he z hz, dite_true, selectedField]
  · intro h
    have he (z : Lattice) (hz : z ∈ γ) : EvenFace z :=
      ((List.forall_iff_forall_mem.mp h.1.1) z hz).1
    apply (signedAgreementCircuitSpin_congr_of_forall_mem (fun z hz => ?_)).mpr h
    simp only [evenSpinExtension, he z hz, dite_true, selectedField]

private theorem measurableSet_nested_selectedGeometry (x : ℝ × ℝ)
    (r R : ℝ) (κ τ : ℤ) :
    MeasurableSet[selectedGeometrySigma] {ω : Environment | actualContinuousNestedCircuit ω x r R κ τ} := by
  let Γ := {γ : List Lattice // 5 ≤ γ.length}
  let G (a b : Γ) : Prop :=
    (continuousCircuitPolygon a.1 a.2).boundary ⊆ realSquareAnnulus x r R ∧
    (continuousCircuitPolygon b.1 b.2).boundary ⊆ realSquareAnnulus x r R ∧
    Disjoint (continuousCircuitPolygon a.1 a.2).boundary (continuousCircuitPolygon b.1 b.2).boundary ∧
    x ∈ boundedComplementInterior (continuousCircuitPolygon b.1 b.2) ∧
    boundedComplementInterior (continuousCircuitPolygon b.1 b.2) ⊆
      boundedComplementInterior (continuousCircuitPolygon a.1 a.2)
  let E (a b : Γ) : Set (SelectedFaceIndex → ℤ) :=
    {s | SignedAgreementCircuitSpin (evenSpinExtension s) κ a.1 ∧
      SignedAgreementCircuitSpin (evenSpinExtension s) τ b.1 ∧ G a b}
  have hE (a b : Γ) : MeasurableSet (E a b) := by
    classical
    by_cases h : G a b
    · have he : E a b =
          evenSpinExtension ⁻¹' {s | SignedAgreementCircuitSpin s κ a.1} ∩
          evenSpinExtension ⁻¹' {s | SignedAgreementCircuitSpin s τ b.1} := by
        ext s
        simp [E, h]
      rw [he]
      exact ((measurableSet_signedAgreementCircuitSpin κ a.1).preimage
        measurable_evenSpinExtension).inter
          ((measurableSet_signedAgreementCircuitSpin τ b.1).preimage measurable_evenSpinExtension)
    · have he : E a b = ∅ := by ext s; simp [E, h]
      rw [he]
      exact MeasurableSet.empty
  refine ⟨⋃ a : Γ, ⋃ b : Γ, E a b, MeasurableSet.iUnion fun a => MeasurableSet.iUnion (hE a), ?_⟩
  ext ω
  simp only [mem_preimage, mem_iUnion, E, Set.mem_ofPred_eq, selectedField_circuit_iff]
  constructor
  · rintro ⟨a, b, hκ, hτ, hgeom⟩
    exact ⟨a.1, b.1, a.2, b.2, hκ, hτ, hgeom⟩
  · rintro ⟨a, b, ha, hb, hκ, hτ, hgeom⟩
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hκ, hτ, hgeom⟩

/-- The protective event may be retained when conditioning on the selected
spins, including both orders of the two circuit signs. -/
theorem measurableSet_protectiveEvent_selectedGeometry (x : Lattice) (r R : ℝ) :
    MeasurableSet[selectedGeometrySigma] (protectiveEvent x r R) :=
  (measurableSet_nested_selectedGeometry (Pick.toReal x) r R 1 (-1)).union
    (measurableSet_nested_selectedGeometry (Pick.toReal x) r R (-1) 1)

end
end SquareIce.TorusLimit
