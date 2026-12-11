import SquareIce.Components.RealPlanarRadiusCutoff
import SquareIce.Components.ComponentNormalizedGlobalGradient

/-!
# Height increments of planar radius cutoffs

We show that each oriented edge difference of a cutoff field is the
original height difference multiplied by the radius test for the
component containing its odd endpoint.
-/

set_option autoImplicit false
set_option warningAsError true

open Set MeasureTheory
open scoped BigOperators Classical

namespace SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff

open InfiniteVolume Components ComponentNormalized SaturatedActualPhase TorusLimit

noncomputable section

private theorem cutoffTerm_eq_if_radius {I : Set ℝ} {ω : Environment} {i : OddFaceIndex}
    (hi : FiniteComponentAt i.1 ω) (x : Lattice) :
    (if RealRadiusCutoff.ActiveAt I i x ω then normalizedSummand i x ω else 0) =
      if dualRadius (normalizedHeight ω) i.1 hi ∈ I then normalizedSummand i x ω else 0 := by
  have hactive : RealRadiusCutoff.ActiveAt I i x ω ↔
      componentPotential (normalizedHeight ω) i.1 hi x ≠ 0 ∧
        dualRadius (normalizedHeight ω) i.1 hi ∈ I := by
    constructor
    · rintro ⟨_, hp, hr⟩
      exact ⟨hp, hr⟩
    · rintro ⟨hp, hr⟩
      exact ⟨hi, hp, hr⟩
  rw [hactive]
  by_cases hp : componentPotential (normalizedHeight ω) i.1 hi x = 0
  · have hz : normalizedSummand i x ω = 0 := by
      simp [normalizedSummand, AEActualBandData.saturatedSummand,
        componentPotentialOrZero_of_finite hi, hp]
    simp [hz]
  · simp [hp]

private theorem latticeRadiusCutoff_sub_eq_masked_height
    (I : Set ℝ) {M : ℕ} (hI : I ⊆ Iic ((M : ℝ) + 1))
    {ω : Environment} {u v : Lattice} (huv : Adjacent u v) (hu : EvenFace u)
    (hf : ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω) :
    let hC := hf ⟨v, oddFace_of_even_adjacent huv hu⟩
    RealRadiusCutoff.value I M v ω - RealRadiusCutoff.value I M u ω =
      if dualRadius (normalizedHeight ω) v hC ∈ I then
        ((normalizedHeight ω v - normalizedHeight ω u : ℤ) : ℝ) else 0 := by
  let hv := oddFace_of_even_adjacent huv hu
  let hC := hf ⟨v, hv⟩
  let t := componentSeeds hv hC
  let s := RealRadiusCutoff.candidates M u ∪ RealRadiusCutoff.candidates M v ∪ t
  have hc (x : Lattice) (hx : RealRadiusCutoff.candidates M x ⊆ s) :
      RealRadiusCutoff.value I M x ω = RealRadiusCutoff.cylinder I s x ω :=
    RealRadiusCutoff.cylinder_eq_of_active_subset I
      (fun _ hi => RealRadiusCutoff.mem_candidates_of_active hI hi)
      (fun _ hi => hx (RealRadiusCutoff.mem_candidates_of_active hI hi))
  have hsv : RealRadiusCutoff.candidates M v ⊆ s :=
    fun _ hi => Finset.mem_union_left _ (Finset.mem_union_right _ hi)
  have hsu : RealRadiusCutoff.candidates M u ⊆ s :=
    fun _ hi => Finset.mem_union_left _ (Finset.mem_union_left _ hi)
  rw [hc v hsv, hc u hsu]
  unfold RealRadiusCutoff.cylinder
  simp_rw [cutoffTerm_eq_if_radius (hf _)]
  rw [← Finset.sum_sub_distrib]
  let f := fun i : OddFaceIndex =>
    if dualRadius (normalizedHeight ω) i.1 (hf i) ∈ I then
      normalizedSummand i v ω - normalizedSummand i u ω else 0
  have hs : (∑ i ∈ s, ((if dualRadius (normalizedHeight ω) i.1 (hf i) ∈ I then
      normalizedSummand i v ω else 0) -
      (if dualRadius (normalizedHeight ω) i.1 (hf i) ∈ I then normalizedSummand i u ω else 0))) =
      ∑ i ∈ s, f i := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [f]
    split_ifs <;> simp
  rw [hs]
  have ht : (∑ i ∈ t, f i) = ∑ i ∈ s, f i := by
    apply Finset.sum_subset (fun _ hi => Finset.mem_union_right _ hi)
    intro i _ hi
    have hz : normalizedSummand i v ω - normalizedSummand i u ω = 0 := by
      by_contra hn
      exact hi (mem_componentSeeds_of_normalizedSummand_sub_ne_zero huv hu hC hn)
    simp [f, hz]
  rw [← ht]
  have hr (i : OddFaceIndex) (hi : i ∈ t) :
      dualRadius (normalizedHeight ω) i.1 (hf i) = dualRadius (normalizedHeight ω) v hC :=
    ComponentNormalized.dualRadius_eq_of_mem ((mem_componentSeeds hv hC i).mp hi) (hf i) hC
  change (∑ i ∈ t, f i) = if dualRadius (normalizedHeight ω) v hC ∈ I then _ else _
  by_cases hsel : dualRadius (normalizedHeight ω) v hC ∈ I
  · rw [if_pos hsel, height_sub_eq_globalNormalizedGradient huv hu hC,
      globalNormalizedGradient_eq_componentSeeds huv hu hC]
    unfold normalizedCompleteCylinder
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simp [f, hr i hi, hsel]
  · rw [if_neg hsel]
    apply Finset.sum_eq_zero
    intro i hi
    simp [f, hr i hi, hsel]

/-- The cutoff by the actual planar radius keeps exactly the height increment
on an edge when the component at its odd endpoint has an accepted radius. -/
theorem cylinder_sub_eq_masked_height
    (I : Set ℝ) {M : ℕ} (hI : (fun r : ℝ => r + 2) ⁻¹' I ⊆ Iic ((M : ℝ) + 1))
    {ω : Environment} {u v : Lattice} (huv : Adjacent u v) (hu : EvenFace u)
    (hf : ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω) :
    cylinder I (RealRadiusCutoff.candidates M v) v ω -
        cylinder I (RealRadiusCutoff.candidates M u) u ω =
      if 1 + Metric.diam (filledPlanarRegion
        (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ
          (Pick.toReal v))) ∈ I then
        ((normalizedHeight ω v - normalizedHeight ω u : ℤ) : ℝ) else 0 := by
  rw [cylinder_eq_dual_cylinder, cylinder_eq_dual_cylinder]
  have hv := oddFace_of_even_adjacent huv hu
  rw [filledPlanarComponent_radius_eq_dualRadius_add_two hv (hf ⟨v, hv⟩)]
  exact latticeRadiusCutoff_sub_eq_masked_height _ hI huv hu hf

/-- Every cutoff height increment has absolute value at most one. -/
theorem abs_cylinder_sub_le_one
    (I : Set ℝ) {M : ℕ} (hI : (fun r : ℝ => r + 2) ⁻¹' I ⊆ Iic ((M : ℝ) + 1))
    {ω : Environment} {u v : Lattice} (huv : Adjacent u v) (hu : EvenFace u)
    (hf : ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω) :
    |cylinder I (RealRadiusCutoff.candidates M v) v ω -
        cylinder I (RealRadiusCutoff.candidates M u) u ω| ≤ 1 := by
  rw [cylinder_sub_eq_masked_height I hI huv hu hf]
  split_ifs
  · exact_mod_cast (normalizedHeight_oneLipschitz ω v u (adjacent_symm huv)).le
  · norm_num

/-- For either checkerboard phase and either orientation of a nearest-neighbour
edge, a single radius determines the increment in every bounded radius set. -/
theorem exists_phaseField_increment_radius
    (σ : PhaseAugmented.Phase) (ω : Environment) {u v : Lattice} (huv : Adjacent u v)
    (hf : ∀ i : OddFaceIndex, FiniteComponentAt i.1 (translate (phaseAnchor σ) ω)) :
    ∃ r : ℝ, ∀ (I : Set ℝ) (M : ℕ)
      (hI : (fun t : ℝ => t + 2) ⁻¹' I ⊆ Iic ((M : ℝ) + 1)),
      (phaseField I M hI).toFun σ ω v - (phaseField I M hI).toFun σ ω u =
        if r ∈ I then ((normalizedHeight ω v - normalizedHeight ω u : ℤ) : ℝ) else 0 := by
  let z := phaseAnchor σ
  let u' := u - z
  let v' := v - z
  let ω' := translate z ω
  have h' : Adjacent u' v' := by
    simpa only [u', v', sub_eq_add_neg] using ComponentTranslation.adjacent_add (-z) huv
  have hheight (x y : Lattice) :
      normalizedHeight ω' (x - z) - normalizedHeight ω' (y - z) =
        normalizedHeight ω x - normalizedHeight ω y := by
    simp only [ω', SquareIce.normalizedHeight_translate, sub_add_cancel]
    ring
  rcases evenFace_or_oddFace u' with he | ho
  · refine ⟨1 + Metric.diam (filledPlanarRegion
      (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω'))ᶜ
        (Pick.toReal v'))), fun I M hI => ?_⟩
    rw [phaseField_apply_eq_cylinder, phaseField_apply_eq_cylinder,
      cylinder_sub_eq_masked_height I hI h' he hf, hheight]
  · have he := evenFace_of_odd_adjacent (adjacent_symm h') ho
    refine ⟨1 + Metric.diam (filledPlanarRegion
      (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω'))ᶜ
        (Pick.toReal u'))), fun I M hI => ?_⟩
    have h := cylinder_sub_eq_masked_height I hI (adjacent_symm h') he hf
    rw [hheight u v] at h
    rw [phaseField_apply_eq_cylinder, phaseField_apply_eq_cylinder]
    change _ = if _ ∈ I then _ else 0 at h
    split_ifs at h ⊢ with hr <;> push_cast at h ⊢ <;> linarith only [h]

end
end SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff
