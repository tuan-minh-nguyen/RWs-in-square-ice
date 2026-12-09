import SquareIce.TorusLimit.DKKLMPlaneEvenSpinFiniteEnergy

set_option autoImplicit false

/-!
# Preservation of null events under an even-spin overwrite

Finite energy on the exterior even-spin field makes the preimage of an
even-spin null event under any prescribed finite overwrite a null event.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open SquareIce

namespace SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior.Client

open InfiniteVolume
noncomputable section

/-- The even-spin field recovered from an E8 plane state. -/
def evenSpinField (s : PlaneSpinState) (z : {z : Lattice // EvenFace z}) : Bool :=
  planeSpin s z.1

lemma measurable_evenSpinField : Measurable evenSpinField :=
  measurable_pi_lambda _ (fun z => (continuous_planeSpin z.1).measurable)

/-- Set the spins on the prescribed even faces to the chosen pattern. -/
def overwriteEvenSpins (S : Finset Lattice) (ξ : S → Bool)
    (σ : {z : Lattice // EvenFace z} → Bool) (z : {z : Lattice // EvenFace z}) : Bool :=
  if hz : z.1 ∈ S then ξ ⟨z.1, hz⟩ else σ z

/-- Every null event of the even-spin law stays null under a fixed finite
overwrite. -/
theorem measure_eq_zero_of_overwriteEvenSpins
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {P : ProbabilityMeasure PlaneSpinState}
    (hP : Tendsto (e8Sequence ∘ φ) atTop (𝓝 P))
    (S : Finset Lattice) (hS : ∀ z ∈ S, EvenFace z) (ξ : S → Bool)
    {A : Set ({z : Lattice // EvenFace z} → Bool)} (hA : MeasurableSet A)
    (hzero : (P : Measure PlaneSpinState) (evenSpinField ⁻¹' A) = 0) :
    (P : Measure PlaneSpinState) ((overwriteEvenSpins S ξ ∘ evenSpinField) ⁻¹' A) = 0 := by
  let U := {z : Lattice // EvenFace z ∧ z ∉ S}
  let V := {z : Lattice // EvenFace z}
  let fill : (U → Bool) → (V → Bool) := fun σ z =>
    if hz : z.1 ∈ S then ξ ⟨z.1, hz⟩ else σ ⟨z.1, z.2, hz⟩
  have hfill : Measurable fill := by
    apply measurable_pi_lambda
    intro z
    by_cases hz : z.1 ∈ S
    · simpa only [fill, dif_pos hz] using
        (measurable_const : Measurable (fun _ : U → Bool => ξ ⟨z.1, hz⟩))
    · simpa only [fill, dif_neg hz] using
        (measurable_pi_apply (⟨z.1, z.2, hz⟩ : U))
  let B := fill ⁻¹' A
  have hsub : exteriorEvenSpinField S ⁻¹' B ∩ planePatternCell S ξ ⊆ evenSpinField ⁻¹' A := by
    rintro s ⟨hs, hpat⟩
    have he : fill (exteriorEvenSpinField S s) = evenSpinField s := by
      funext z
      by_cases hz : z.1 ∈ S
      · exact (dif_pos hz).trans (congrFun hpat ⟨z.1, hz⟩).symm
      · exact dif_neg hz
    change evenSpinField s ∈ A
    rw [← he]
    exact hs
  have hnull := measure_mono_null hsub hzero
  have hbound := inv_pow_mul_le_planePatternCell_inter_exterior_of_tendsto_e8Sequence
    hφ hP S hS ξ (hA.preimage hfill)
  have hreal : (P : Measure PlaneSpinState).real
      (exteriorEvenSpinField S ⁻¹' B ∩ planePatternCell S ξ) = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr hnull
  rw [hreal] at hbound
  have hpos : 0 < ((32 : ℝ) ^ S.card)⁻¹ := by positivity
  have hBzero : (P : Measure PlaneSpinState) (exteriorEvenSpinField S ⁻¹' B) = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
      (le_antisymm (nonpos_of_mul_nonpos_right hbound hpos) measureReal_nonneg)
  exact hBzero

end

end SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior.Client
