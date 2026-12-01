import SquareIce.Components.CumulativeFairResidual
import SquareIce.Components.ActualComponentLocality
import SquareIce.Components.SingleSeedRadiusTailAllFinite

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
open RawCumulativeMeanCellCorrection CellGrid FiniteCell FiniteCell.Grid
open SquareIce.CelisoReflection.AEObservableResponse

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
    have hnR : n ≤ R := by
      have hi : Int.ofNat n ≤ (R : ℤ) := hn.2
      change (n : ℤ) ≤ (R : ℤ) at hi
      exact_mod_cast hi
    simp only [intSum_ofNat]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    apply h
    · omega
    · exact_mod_cast hk'.trans_le hnR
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
    (complementComponent_subset_dualFill hseed hC hz)
    (mem_dualFill_of_componentPotential_ne_zero hC hx)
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
  · rw [abs_le]; exact hz.1
  · rw [abs_le]; exact hz.2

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
  rw [← normalizedValue_translate_of_isSeedSaturated B hS z hz x ω,
    ← normalizedValue_translate_of_isSeedSaturated B hS z hz x η]
  exact normalizedValue_eq_of_arrowBox B hR x hx1 hx2 h


/-- The full cumulative phase field, with all dyadic levels retained,
has one fixed arrow radius. -/
theorem cumulativeNormalizedPhaseValue_eq_of_translatedArrowBox
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (z x : Lattice) (hz : EvenFace z)
    {M : ℕ} (hx1 : |(x-phaseAnchor σ-z).1| ≤ (M:ℤ))
    (hx2 : |(x-phaseAnchor σ-z).2| ≤ (M:ℤ))
    {ω η : Environment}
    (h : BoxArrowAgreement (M+2^N+1)
      (translate z (translate (phaseAnchor σ) ω))
      (translate z (translate (phaseAnchor σ) η))) :
    cumulativeNormalizedPhaseValue D hfinite N σ x ω =
      cumulativeNormalizedPhaseValue D hfinite N σ x η := by
  unfold cumulativeNormalizedPhaseValue
  apply Finset.sum_congr rfl
  intro n hn
  have hn' : n ≤ N := by have hh := Finset.mem_range.mp hn; omega
  have hR : 2*(AEActualBandData.dyadicBand D hfinite n).scale ≤
      ((2^N:ℕ):ℝ)+1 := by
    rw [AEActualBandData.dyadicBand_scale,two_mul_dyadicScale,Nat.cast_pow,Nat.cast_ofNat]
    have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hn'
    linarith
  have he := saturatedNormalizedValue_eq_of_translatedArrowBox
    (AEActualBandData.dyadicBand D hfinite n)
    (AEActualBandData.saturated_isSeedSaturated D (dyadicScale n) hfinite)
    hR z (x-phaseAnchor σ-z) hz hx1 hx2 h
  simpa only [sub_add_cancel,normalizedPhaseValue] using he

local instance localDependenceNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance localDependenceNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩

/-- Choose the center of the arrow observations within one lattice step
of the cell anchor. The same center works for every face in the cell. -/
theorem exists_even_center_for_cell (U : Rect) (θ : GridOffset U)
    (x : Lattice) (σ : Phase) :
    ∃ z : Lattice, EvenFace z ∧
      (∀ f : Rect.Face U,
        |(cellAnchor U θ x+((f.1.val:ℤ),(f.2.val:ℤ))-phaseAnchor σ-z).1| ≤
          ((max U.m U.n+1:ℕ):ℤ) ∧
        |(cellAnchor U θ x+((f.1.val:ℤ),(f.2.val:ℤ))-phaseAnchor σ-z).2| ≤
          ((max U.m U.n+1:ℕ):ℤ)) ∧
      |(cellAnchor U θ x-phaseAnchor σ-z).1| ≤ 1 ∧
      |(cellAnchor U θ x-phaseAnchor σ-z).2| ≤ 1 := by
  let y := cellAnchor U θ x-phaseAnchor σ
  rcases evenFace_or_oddFace y with he | ho
  · refine ⟨y,he,?_,?_,?_⟩
    · intro f
      have hxy : cellAnchor U θ x+((f.1.val:ℤ),(f.2.val:ℤ))-phaseAnchor σ-y =
          ((f.1.val:ℤ),(f.2.val:ℤ)) := by dsimp [y]; abel
      rw [hxy]
      have hm := f.1.isLt
      have hn := f.2.isLt
      have hm' := le_max_left U.m U.n
      have hn' := le_max_right U.m U.n
      constructor <;> rw [abs_le] <;> omega
    · change |(y-y).1| ≤ 1
      simp
    · change |(y-y).2| ≤ 1
      simp
  · let z := y-phaseOneAnchor
    refine ⟨z,evenFace_sub_of_oddFace ho oddFace_phaseOneAnchor,?_,?_,?_⟩
    · intro f
      have hxy : cellAnchor U θ x+((f.1.val:ℤ),(f.2.val:ℤ))-phaseAnchor σ-z =
          ((f.1.val:ℤ),(f.2.val:ℤ))+phaseOneAnchor := by dsimp [z,y]; abel
      rw [hxy]
      have hm := f.1.isLt
      have hn := f.2.isLt
      have hm' := le_max_left U.m U.n
      have hn' := le_max_right U.m U.n
      constructor <;> simp only [phaseOneAnchor,Prod.fst_add,Prod.snd_add] <;>
        rw [abs_le] <;> omega
    · change |(y-z).1| ≤ 1
      have h : y-z=phaseOneAnchor := by dsimp [z]; abel
      rw [h]
      norm_num [phaseOneAnchor]
    · change |(y-z).2| ≤ 1
      have h : y-z=phaseOneAnchor := by dsimp [z]; abel
      rw [h]
      norm_num [phaseOneAnchor]

/-- Fixed-phase, fixed-offset spatial determination of the literal cell
face data. For a square of side r and cutoff 2^N, the radius of the
observed arrow box is at most r+2^N+2 about a point at distance at most
one from the cell anchor. Every observable of the cell minimizer is
therefore determined by the same observations. -/
theorem exists_cumulativeCellData_arrowBox
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U) (x : Lattice) :
    ∃ z : Lattice,
      |(cellAnchor U θ x-z).1| ≤ 1 ∧ |(cellAnchor U θ x-z).2| ≤ 1 ∧
      ∀ ω η : Environment,
        BoxArrowAgreement (max U.m U.n+1+2^N+1)
          (translate z ω) (translate z η) →
        cellFaceData U θ x (fun y => cumulativeNormalizedPhaseObservable D hfinite N σ y ω) =
          cellFaceData U θ x (fun y => cumulativeNormalizedPhaseObservable D hfinite N σ y η) := by
  obtain ⟨z,hz,hfaces,h1,h2⟩ := exists_even_center_for_cell U θ x σ
  let w := phaseAnchor σ+z
  refine ⟨w,?_,?_,?_⟩
  · have he : cellAnchor U θ x-w=cellAnchor U θ x-phaseAnchor σ-z := by dsimp [w]; abel
    rwa [he]
  · have he : cellAnchor U θ x-w=cellAnchor U θ x-phaseAnchor σ-z := by dsimp [w]; abel
    rwa [he]
  · intro ω η h
    funext f
    have h' : BoxArrowAgreement (max U.m U.n+1+2^N+1)
        (translate z (translate (phaseAnchor σ) ω))
        (translate z (translate (phaseAnchor σ) η)) := by
      intro v hv1 hv2
      have hh := h v hv1 hv2
      simpa only [translate, w,add_assoc,add_comm z (phaseAnchor σ)] using hh
    change cumulativeNormalizedPhaseValue D hfinite N σ
        (cellAnchor U θ x+((f.1.val:ℤ),(f.2.val:ℤ))) ω =
      cumulativeNormalizedPhaseValue D hfinite N σ
        (cellAnchor U θ x+((f.1.val:ℤ),(f.2.val:ℤ))) η
    exact cumulativeNormalizedPhaseValue_eq_of_translatedArrowBox D hfinite N σ z _
      hz (hfaces f).1 (hfaces f).2 h'


end
end SquareIce.ComponentBandBridge.O3LocalDependence
