import SquareIce.Components.O3LocalDependence

/- Literal statement clients for every public theorem, followed by an actual
seed-saturated dyadic-band specialization of the translated-arrow interface. -/
open scoped BigOperators
open MeasureTheory

namespace SquareIce.ComponentBandBridge.O3LocalDependenceClient

open SquareIce Components InfiniteVolume
open O3LocalDependence ComponentNormalized ComponentConditionalOrthogonality
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open RawCumulativePhysicalComparison CumulativeFixedPhaseCeliso
open RawCumulativeMeanCellCorrection CellGrid FiniteCell FiniteCell.Grid
open SquareIce.CelisoReflection.AEObservableResponse

noncomputable section

example {R : ℕ} {ω η : Environment} (h : BoxArrowAgreement R ω η)
    (x : Lattice) (hx : |x.1| ≤ (R : ℤ)) (hy : |x.2| ≤ (R : ℤ)) :
    normalizedHeight ω x = normalizedHeight η x :=
  normalizedHeight_eq_of_boxArrowAgreement h x hx hy

example {h : Lattice → ℤ} {seed x : Lattice}
    (hseed : OddFace seed) (hC : (complementComponent h seed).Finite)
    (hx : componentPotential h seed hC x ≠ 0)
    {M R : ℕ} (hR : dualRadius h seed hC ≤ (R : ℝ)+1)
    (hx1 : |x.1| ≤ (M:ℤ)) (hx2 : |x.2| ≤ (M:ℤ)) :
    ContainedInBox (M+R) (complementComponent h seed) :=
  component_containedInBox_of_active hseed hC hx hR hx1 hx2

example {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {M R : ℕ}
    (hR : 2*B.scale ≤ (R:ℝ)+1)
    (x : Lattice) (hx1 : |x.1| ≤ (M:ℤ)) (hx2 : |x.2| ≤ (M:ℤ))
    {ω η : Environment}
    (hagree : ∀ z ∈ boxFaces (M+R+1), normalizedHeight ω z = normalizedHeight η z) :
    AEActualBandData.normalizedValue B x ω = AEActualBandData.normalizedValue B x η :=
  normalizedValue_eq_of_heightBox B hR x hx1 hx2 hagree

example {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) {M R : ℕ}
    (hR : 2*B.scale ≤ (R:ℝ)+1)
    (x : Lattice) (hx1 : |x.1| ≤ (M:ℤ)) (hx2 : |x.2| ≤ (M:ℤ))
    {ω η : Environment} (h : BoxArrowAgreement (M+R+1) ω η) :
    AEActualBandData.normalizedValue B x ω = AEActualBandData.normalizedValue B x η :=
  normalizedValue_eq_of_arrowBox B hR x hx1 hx2 h

example {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hS : B.IsSeedSaturated)
    {M R : ℕ} (hR : 2*B.scale ≤ (R:ℝ)+1)
    (z x : Lattice) (hz : EvenFace z)
    (hx1 : |x.1| ≤ (M:ℤ)) (hx2 : |x.2| ≤ (M:ℤ))
    {ω η : Environment}
    (h : BoxArrowAgreement (M+R+1) (translate z ω) (translate z η)) :
    AEActualBandData.normalizedValue B (x+z) ω =
      AEActualBandData.normalizedValue B (x+z) η :=
  saturatedNormalizedValue_eq_of_translatedArrowBox B hS hR z x hz hx1 hx2 h

example (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (z x : Lattice) (hz : EvenFace z)
    {M : ℕ} (hx1 : |(x-phaseAnchor σ-z).1| ≤ (M:ℤ))
    (hx2 : |(x-phaseAnchor σ-z).2| ≤ (M:ℤ))
    {ω η : Environment}
    (h : BoxArrowAgreement (M+2^N+1)
      (translate z (translate (phaseAnchor σ) ω))
      (translate z (translate (phaseAnchor σ) η))) :
    cumulativeNormalizedPhaseValue D hfinite N σ x ω =
      cumulativeNormalizedPhaseValue D hfinite N σ x η :=
  cumulativeNormalizedPhaseValue_eq_of_translatedArrowBox
    D hfinite N σ z x hz hx1 hx2 h

example (U : Rect) (θ : GridOffset U) (x : Lattice) (σ : Phase) :
    ∃ z : Lattice, EvenFace z ∧
      (∀ f : Rect.Face U,
        |(cellAnchor U θ x+((f.1.val:ℤ),(f.2.val:ℤ))-phaseAnchor σ-z).1| ≤
          ((max U.m U.n+1:ℕ):ℤ) ∧
        |(cellAnchor U θ x+((f.1.val:ℤ),(f.2.val:ℤ))-phaseAnchor σ-z).2| ≤
          ((max U.m U.n+1:ℕ):ℤ)) ∧
      |(cellAnchor U θ x-phaseAnchor σ-z).1| ≤ 1 ∧
      |(cellAnchor U θ x-phaseAnchor σ-z).2| ≤ 1 := by
  exact exists_even_center_for_cell U θ x σ

example (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U) (x : Lattice) :
    ∃ z : Lattice,
      |(cellAnchor U θ x-z).1| ≤ 1 ∧ |(cellAnchor U θ x-z).2| ≤ 1 ∧
      ∀ ω η : Environment,
        BoxArrowAgreement (max U.m U.n+1+2^N+1)
          (translate z ω) (translate z η) →
        cellFaceData U θ x (fun y => cumulativeNormalizedPhaseObservable D hfinite N σ y ω) =
          cellFaceData U θ x (fun y => cumulativeNormalizedPhaseObservable D hfinite N σ y η) := by
  exact exists_cumulativeCellData_arrowBox D hfinite N σ U θ x

/- Actual source/group-band specialization: no replacement field or extra input. -/
example (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) {M R : ℕ}
    (hR : 2*(AEActualBandData.dyadicBand D hfinite N).scale ≤ (R:ℝ)+1)
    (z x : Lattice) (hz : EvenFace z)
    (hx1 : |x.1| ≤ (M:ℤ)) (hx2 : |x.2| ≤ (M:ℤ))
    {ω η : Environment}
    (h : BoxArrowAgreement (M+R+1) (translate z ω) (translate z η)) :
    AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite N) (x+z) ω =
      AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite N) (x+z) η := by
  exact saturatedNormalizedValue_eq_of_translatedArrowBox
    (AEActualBandData.dyadicBand D hfinite N)
    (AEActualBandData.saturated_isSeedSaturated D (dyadicScale N) hfinite)
    hR z x hz hx1 hx2 h

end
end SquareIce.ComponentBandBridge.O3LocalDependenceClient
