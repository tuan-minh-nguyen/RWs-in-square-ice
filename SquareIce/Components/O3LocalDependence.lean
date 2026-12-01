import SquareIce.Components.CumulativeFairResidual
import SquareIce.Components.ActualComponentLocality

/-!
# Uniform finite spatial dependence of the retained component field

The radius bound of an active component controls its entire finite
component, not just the seed. Local equality of the normalized heights
therefore identifies the component, its potential, its radius and its
multiplicity. The converse uses the same argument with the environments
interchanged; infinite components need not be ruled out in either
environment. The height observations are recovered from actual arrows
along the two segments in the definition of the normalized height.
-/

open scoped BigOperators
open MeasureTheory

namespace SquareIce.ComponentBandBridge.O3LocalDependence

open SquareIce Components InfiniteVolume
open ComponentNormalized ComponentConditionalOrthogonality
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open RawCumulativePhysicalComparison CumulativeFixedPhaseCeliso

noncomputable section

/-- A finite box of actual arrow observations. -/
def BoxArrowAgreement (R : ℕ) (ω η : Environment) : Prop :=
  ∀ x : Lattice, |x.1| ≤ (R : ℤ) → |x.2| ≤ (R : ℤ) →
    ω.omega1 x = η.omega1 x ∧ ω.omega2 x = η.omega2 x

private lemma intSum_eq_of_interval {R : ℕ} {f g : ℤ → ℤ} {n : ℤ}
    (hn : |n| ≤ (R : ℤ))
    (h : ∀ k : ℤ, -(R : ℤ) ≤ k → k < (R : ℤ) → f k = g k) :
    intSum f n = intSum g n := by
  rw [abs_le] at hn
  cases n with
  | ofNat n =>
    simp only [intSum_ofNat]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    apply h <;> omega
  | negSucc n =>
    simp only [intSum_negSucc]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    apply h <;> omega

/-- The actual path used to define the height stays within the arrow box. -/
theorem normalizedHeight_eq_of_boxArrowAgreement {R : ℕ}
    {ω η : Environment} (h : BoxArrowAgreement R ω η)
    (x : Lattice) (hx : |x.1| ≤ (R : ℤ)) (hy : |x.2| ≤ (R : ℤ)) :
    normalizedHeight ω x = normalizedHeight η x := by
  unfold normalizedHeight potential
  congr 1
  · apply intSum_eq_of_interval hy
    intro k hlo hhi
    have hk : |k+1| ≤ (R : ℤ) := by rw [abs_le]; omega
    have h0 : |(0:ℤ)| ≤ (R:ℤ) := by simp
    simpa [verticalForm] using (h (0,k+1) h0 hk).1
  · apply intSum_eq_of_interval hx
    intro k hlo hhi
    have hk : |k+1| ≤ (R : ℤ) := by rw [abs_le]; omega
    simpa [horizontalForm] using congrArg Neg.neg (h (k+1,x.2) hk hy).2

/-- An active component of radius at most R+1 is wholly within distance R
of the observation face. -/
theorem component_containedInBox_of_active
    {h : Lattice → ℤ} {seed x : Lattice}
    (hseed : OddFace seed) (hC : (complementComponent h seed).Finite)
    (hx : componentPotential h seed hC x ≠ 0)
    {M R : ℕ} (hR : dualRadius h seed hC ≤ (R : ℝ)+1)
    (hx1 : |x.1| ≤ (M:ℤ)) (hx2 : |x.2| ≤ (M:ℤ)) :
    ContainedInBox (M+R) (complementComponent h seed) := by
  intro z hz
  have hd := dist_le_dualRadius_sub_one hC
    (mem_dualFill_of_componentPotential_ne_zero hC hx)
    (complementComponent_subset_dualFill hseed hC hz)
  rw [dist_integerToPlane, lInfinityDist] at hd
  push_cast at hd
  have h1 : |(z.1:ℝ)-(x.1:ℝ)| ≤ (R:ℝ) := by
    rw [abs_sub_comm]
    have hh := (le_max_left |(x.1:ℝ)-(z.1:ℝ)|
      |(x.2:ℝ)-(z.2:ℝ)|).trans hd
    linarith
  have h2 : |(z.2:ℝ)-(x.2:ℝ)| ≤ (R:ℝ) := by
    rw [abs_sub_comm]
    have hh := (le_max_right |(x.1:ℝ)-(z.1:ℝ)|
      |(x.2:ℝ)-(z.2:ℝ)|).trans hd
    linarith
  have h1' : |z.1-x.1| ≤ (R:ℤ) := by exact_mod_cast h1
  have h2' : |z.2-x.2| ≤ (R:ℤ) := by exact_mod_cast h2
  constructor
  · rw [abs_le] at hx1 h1' ⊢
    omega
  · rw [abs_le] at hx2 h2' ⊢
    omega

private lemma active_data_of_agreement {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {M R : ℕ}
    (hR : 2*B.scale ≤ (R:ℝ)+1)
    (x : Lattice) (hx1 : |x.1| ≤ (M:ℤ)) (hx2 : |x.2| ≤ (M:ℤ))
    {ω η : Environment}
    (hagree : ∀ z ∈ boxFaces (M+R+1), normalizedHeight ω z = normalizedHeight η z)
    (i : ι) (ha : B.IsActiveAt i x ω) :
    B.IsActiveAt i x η ∧
      normalizedSummand ⟨B.seed i,B.oddSeed i⟩ x η =
        normalizedSummand ⟨B.seed i,B.oddSeed i⟩ x ω := by
  obtain ⟨hC,hp,hl,hu⟩ := ha
  have hb := component_containedInBox_of_active (B.oddSeed i) hC hp
    (hu.trans hR) hx1 hx2
  have hc := complementComponent_eq_of_agree_on_box hC hagree hb
  have hD : FiniteComponentAt (B.seed i) η := by
    change (complementComponent (normalizedHeight η) (B.seed i)).Finite
    rw [hc]
    exact hC
  have hd := componentData_eq_of_agree_on_box hC hD hagree hb x
  refine ⟨⟨hD,?_,?_,?_⟩,?_⟩
  · rw [hd.2.1]; exact hp
  · rw [hd.2.2.2.1]; exact hl
  · rw [hd.2.2.2.1]; exact hu
  · unfold normalizedSummand componentMultiplicity AEActualBandData.saturatedSummand
    simp only [componentPotentialOrZero_of_finite hC,componentPotentialOrZero_of_finite hD]
    rw [hd.1,hd.2.1,hd.2.2.2.2]

/-- The literal normalized band is determined by the fixed finite box,
with the same radius and normalization in both environments. -/
theorem normalizedValue_eq_of_heightBox {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {M R : ℕ}
    (hR : 2*B.scale ≤ (R:ℝ)+1)
    (x : Lattice) (hx1 : |x.1| ≤ (M:ℤ)) (hx2 : |x.2| ≤ (M:ℤ))
    {ω η : Environment}
    (hagree : ∀ z ∈ boxFaces (M+R+1), normalizedHeight ω z = normalizedHeight η z) :
    AEActualBandData.normalizedValue B x ω = AEActualBandData.normalizedValue B x η := by
  classical
  rw [AEActualBandData.normalizedValue_eq_sum_seedBoxCandidates,
    AEActualBandData.normalizedValue_eq_sum_seedBoxCandidates]
  apply Finset.sum_congr rfl
  intro i _
  by_cases ha : B.IsActiveAt i x ω
  · have hd := active_data_of_agreement B hR x hx1 hx2 hagree i ha
    rw [if_pos ha,if_pos hd.1,hd.2]
  · have hb : ¬ B.IsActiveAt i x η := by
      intro h
      exact ha (active_data_of_agreement B hR x hx1 hx2
        (fun z hz => (hagree z hz).symm) i h).1
    rw [if_neg ha,if_neg hb]

/-- Uniform finite-arrow version of the same result. -/
theorem normalizedValue_eq_of_arrowBox {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {M R : ℕ}
    (hR : 2*B.scale ≤ (R:ℝ)+1)
    (x : Lattice) (hx1 : |x.1| ≤ (M:ℤ)) (hx2 : |x.2| ≤ (M:ℤ))
    {ω η : Environment} (h : BoxArrowAgreement (M+R+1) ω η) :
    AEActualBandData.normalizedValue B x ω = AEActualBandData.normalizedValue B x η := by
  apply normalizedValue_eq_of_heightBox B hR x hx1 hx2
  intro z hz
  simp only [boxFaces,Finset.mem_product,Finset.mem_Icc] at hz
  apply normalizedHeight_eq_of_boxArrowAgreement h
  · rw [abs_le]; exact ⟨hz.1.1,hz.2.1⟩
  · rw [abs_le]; exact ⟨hz.1.2,hz.2.2⟩

/-- The finite spatial support transports under any even translation,
rather than depending on the distance of the observation from the origin. -/
theorem saturatedNormalizedValue_eq_of_translatedArrowBox {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hS : B.IsSeedSaturated)
    {M R : ℕ} (hR : 2*B.scale ≤ (R:ℝ)+1)
    (z x : Lattice) (hz : EvenFace z)
    (hx1 : |x.1| ≤ (M:ℤ)) (hx2 : |x.2| ≤ (M:ℤ))
    {ω η : Environment}
    (h : BoxArrowAgreement (M+R+1) (translate z ω) (translate z η)) :
    AEActualBandData.normalizedValue B (x+z) ω =
      AEActualBandData.normalizedValue B (x+z) η := by
  rw [← AEActualBandData.normalizedValue_translate_of_isSeedSaturated B hS z hz x ω,
    ← AEActualBandData.normalizedValue_translate_of_isSeedSaturated B hS z hz x η]
  exact normalizedValue_eq_of_arrowBox B hR x hx1 hx2 h

end
end SquareIce.ComponentBandBridge.O3LocalDependence
