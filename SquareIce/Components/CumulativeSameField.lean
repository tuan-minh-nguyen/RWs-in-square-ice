/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.RawCumulativeMeanCellDihedral
import SquareIce.Components.AESaturatedSameField

set_option maxHeartbeats 800000

/-!
# Fixed-phase dihedral covariance of cumulative component fields

The inverse-multiplicity normalization is geometric: reflection and oriented
transposition preserve the number of marked representatives of a component.
Consequently the normalized bands, and finite cumulative sums of them, have
the same fixed-phase dihedral covariance as the raw saturated bands.  This
repairs the extra four-observable average used by the existing cumulative
mean-cell theorem.  No changing-scale limit or physical response is asserted.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.ComponentBandBridge.CumulativeSameField

open SquareIce.ComponentBandBridge.AEActualBandData
open SquareIce SquareIce.Environment Components ComponentTranslation InfiniteVolume
open ComponentNormalized ComponentConditionalOrthogonality
open PhysicalComponentConditionalMoments RawComponentConditionalMoments
open RawCumulativePhysicalComparison RawCumulativeMeanCellCorrection
open RawCumulativeMeanCellDihedral
open CompatibleO1 SquareIce.TorusLimit InfiniteVolume.PhaseAugmented
open SquareIce.CelisoReflection SquareIce.CelisoReflection.GridTranspose
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.CelisoDuality SquareIce.CelisoDuality.AEMeanCell
open SquareIce.CelisoDuality.AENormalizedMeanCellFixedBand
open SquareIce.CelisoDuality.AEFourfoldMeanCell
open SquareIce.CelisoDuality.AESaturatedSameField
open SquareIce.CelisoDuality.AEChangingCellResidual.DihedralComparison
open SquareIce.CelisoReflection.PhaseResponse SquareIce.CelisoTranspose.BandResponse
open SquareIce.CelisoTranspose SquareIce.CelisoTranspose.DihedralObservable
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.CelisoReflection.AEObservableResponse

noncomputable section

/-- Transposition preserves the literal marked multiplicity of a component. -/
theorem componentMultiplicity_transposeEnvironment (ω : Environment)
    (seed : Lattice) :
    componentMultiplicity (normalizedHeight (transposeEnvironment ω))
        (swapPoint seed) = componentMultiplicity (normalizedHeight ω) seed := by
  unfold componentMultiplicity
  rw [CelisoTranspose.complementComponent_transposeEnvironment]
  exact Set.ncard_image_of_injective _ transposePointEquiv.injective

/-- The normalized physical summand has the same oriented transpose law as the
raw summand; the reciprocal multiplicity contributes no sign. -/
theorem normalizedSummand_transposeEnvironment_twice (ω : Environment)
    (i : OddFaceIndex) (x : Lattice) :
    normalizedSummand ⟨swapPoint i.1, (oddFace_swapPoint _).2 i.2⟩ x ω =
      -normalizedSummand i (swapPoint x) (transposeEnvironment ω) := by
  unfold normalizedSummand AEActualBandData.saturatedSummand
  rw [show componentMultiplicity (normalizedHeight ω)
      ((⟨swapPoint i.1, (oddFace_swapPoint _).2 i.2⟩ : OddFaceIndex).1) =
      componentMultiplicity (normalizedHeight (transposeEnvironment ω)) i.1 by
    have h := componentMultiplicity_transposeEnvironment (transposeEnvironment ω) i.1
    simpa only [transposeEnvironment_involutive, swapPoint_involutive] using h,
    CelisoTranspose.oddSpin_transposeEnvironment_twice ω i.2,
    AEActualBandData.componentPotentialOrZero_transposeEnvironment_twice]
  push_cast
  ring

/-- One-axis reflection preserves the literal marked multiplicity. -/
theorem componentMultiplicity_reflectEnvironment (ω : Environment)
    (seed : Lattice) :
    componentMultiplicity (normalizedHeight (reflectEnvironment ω))
        (reflectPoint seed) = componentMultiplicity (normalizedHeight ω) seed := by
  unfold componentMultiplicity
  rw [CelisoReflection.complementComponent_reflectEnvironment]
  exact Set.ncard_image_of_injective _ reflectPointEquiv.injective

/-- Reflection also preserves the inverse-multiplicity normalized summand. -/
theorem normalizedSummand_reflectEnvironment_twice (ω : Environment)
    (i : OddFaceIndex) (x : Lattice) :
    normalizedSummand ⟨reflectPoint i.1, (oddFace_reflectPoint _).2 i.2⟩ x ω =
      normalizedSummand i (reflectPoint x) (reflectEnvironment ω) := by
  unfold normalizedSummand AEActualBandData.saturatedSummand
  rw [show componentMultiplicity (normalizedHeight ω)
      ((⟨reflectPoint i.1, (oddFace_reflectPoint _).2 i.2⟩ : OddFaceIndex).1) =
      componentMultiplicity (normalizedHeight (reflectEnvironment ω)) i.1 by
    have h := componentMultiplicity_reflectEnvironment (reflectEnvironment ω) i.1
    simpa only [reflectEnvironment_involutive, reflectPoint_involutive] using h,
    CelisoReflection.oddSpin_reflectEnvironment_twice ω i.1,
    AEActualBandData.componentPotentialOrZero_reflectEnvironment_twice]

/-- The normalized band transported by transposition is the oriented
transpose of the original normalized band. -/
theorem normalizedValue_transpose {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι)
    (htransData : MeasurePreserving transposeEnvironment D.π D.π)
    (x : Lattice) (ω : Environment) :
    ComponentNormalized.AEActualBandData.normalizedValue
        (B.transpose htransData) x ω =
      -ComponentNormalized.AEActualBandData.normalizedValue B
        (swapPoint x) (transposeEnvironment ω) := by
  unfold ComponentNormalized.AEActualBandData.normalizedValue
  rw [← Finset.sum_neg_distrib, B.components_transpose htransData]
  apply Finset.sum_congr rfl
  intro i _hi
  exact normalizedSummand_transposeEnvironment_twice ω ⟨B.seed i, B.oddSeed i⟩ x

/-- The normalized band transported by reflection is the reflected original. -/
theorem normalizedValue_reflect {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι)
    (hreflectData : MeasurePreserving reflectEnvironment D.π D.π)
    (x : Lattice) (ω : Environment) :
    ComponentNormalized.AEActualBandData.normalizedValue
        (AEActualBandData.reflect hreflectData B) x ω =
      ComponentNormalized.AEActualBandData.normalizedValue B
        (reflectPoint x) (reflectEnvironment ω) := by
  unfold ComponentNormalized.AEActualBandData.normalizedValue
  rw [B.components_reflect hreflectData]
  apply Finset.sum_congr rfl
  intro i _hi
  exact normalizedSummand_reflectEnvironment_twice ω ⟨B.seed i, B.oddSeed i⟩ x

/-- Exact normalized phase transposition with its even anchor displacement. -/
theorem normalizedPhaseValue_transpose_reanchor {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex)
    (htransData : MeasurePreserving transposeEnvironment D.π D.π)
    (σ : Phase) (x : Lattice) (ω : Environment) :
    normalizedPhaseValue (B.transpose htransData) σ x ω =
      -normalizedPhaseValue B σ (swapPoint x - transpositionAnchorDisplacement σ)
        (translate (transpositionAnchorDisplacement σ) (transposeEnvironment ω)) := by
  let a := phaseAnchor σ
  let d := transpositionAnchorDisplacement σ
  have had : a + d = swapPoint a := by
    dsimp [d, a, transpositionAnchorDisplacement]
    abel
  have hx : swapPoint (x - a) = swapPoint x - d - a := by
    apply Prod.ext <;>
      simp [swapPoint, d, a, transpositionAnchorDisplacement] <;> abel
  unfold normalizedPhaseValue
  rw [normalizedValue_transpose]
  change -(ComponentNormalized.AEActualBandData.normalizedValue B (swapPoint (x - a))
      (transposeEnvironment (translate a ω))) =
    -(ComponentNormalized.AEActualBandData.normalizedValue B (swapPoint x - d - a)
      (translate a (translate d (transposeEnvironment ω))))
  rw [transposeEnvironment_translate, translate_translate, had]
  apply congrArg Neg.neg
  exact congrArg (fun y : Lattice => ComponentNormalized.AEActualBandData.normalizedValue B y
    (translate (swapPoint a) (transposeEnvironment ω))) hx

/-- Translation covariance of a normalized phase-switched representative. -/
theorem normalizedPhaseValue_phaseTranslatedData_translate {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (σ : Phase) (z x : Lattice) (ω : Environment) :
    normalizedPhaseValue (B.phaseTranslatedData σ z) (σ + phaseIncrement z) x
        (translate z ω) = normalizedPhaseValue B σ (x + z) ω := by
  let a := phaseAnchor σ
  let b := phaseAnchor (σ + phaseIncrement z)
  let d := ActualBandData.phaseDisplacement σ z
  have hd : EvenFace d := ActualBandData.evenFace_phaseDisplacement σ z
  have henv : translate b (translate z ω) = translate d (translate a ω) := by
    rw [translate_translate, translate_translate]
    congr 1
    dsimp [d, b, a, ActualBandData.phaseDisplacement]
    abel
  change ComponentNormalized.AEActualBandData.normalizedValue
      (B.phaseTranslatedData σ z) (x - b) (translate b (translate z ω)) =
    ComponentNormalized.AEActualBandData.normalizedValue B ((x + z) - a) (translate a ω)
  rw [henv]
  change ComponentNormalized.AEActualBandData.normalizedValue
      (B.shiftedSeeds d hd) (x - b) (translate d (translate a ω)) = _
  rw [ComponentNormalized.AEActualBandData.normalizedValue_shiftedSeeds_translate]
  apply congrArg (fun y : Lattice => ComponentNormalized.AEActualBandData.normalizedValue B y
    (translate a ω))
  dsimp [d, b, a, ActualBandData.phaseDisplacement]
  abel

/-- Fixed-centre normalized phase covariance under oriented transposition. -/
theorem normalizedPhaseValue_phaseTransposedData {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex)
    (htransData : MeasurePreserving transposeEnvironment D.π D.π)
    (σ : Phase) (x : Lattice) (ω : Environment) :
    normalizedPhaseValue (B.phaseTransposedData htransData σ) σ x ω =
      -normalizedPhaseValue B σ (swapPoint x) (transposeEnvironment ω) := by
  let d := transpositionAnchorDisplacement σ
  let C := B.phaseTranslatedData σ d
  have hd : phaseIncrement d = 0 := phaseIncrement_transpositionAnchorDisplacement σ
  have hR := normalizedPhaseValue_transpose_reanchor C htransData σ x ω
  have hT := normalizedPhaseValue_phaseTranslatedData_translate B σ d
    (swapPoint x - d) (transposeEnvironment ω)
  rw [hd, add_zero, sub_add_cancel] at hT
  exact hR.trans (congrArg Neg.neg hT)

/-- The reindexed transposed normalized representative retains its oriented sign. -/
theorem normalizedPhaseValue_transposedSaturatedData {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (σ : Phase) (x : Lattice) (ω : Environment) :
    normalizedPhaseValue (transposedSaturatedData B hs htrans σ) σ x ω =
      -normalizedPhaseValue B σ (swapPoint x) (transposeEnvironment ω) := by
  change normalizedPhaseValue ((B.phaseTransposedData htrans σ).reindex
    (transpositionSeedEquiv σ)) σ x ω = _
  unfold normalizedPhaseValue
  rw [ComponentNormalized.AEActualBandData.normalizedValue_reindex]
  exact normalizedPhaseValue_phaseTransposedData B htrans σ x ω

/-- Seed saturation makes the normalized phase field itself transpose covariant. -/
theorem normalizedPhaseValue_transpose_of_isSeedSaturated {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (σ : Phase) (x : Lattice) (ω : Environment) :
    normalizedPhaseValue B σ x ω =
      -normalizedPhaseValue B σ (swapPoint x) (transposeEnvironment ω) := by
  calc
    normalizedPhaseValue B σ x ω =
        normalizedPhaseValue (transposedSaturatedData B hs htrans σ) σ x ω :=
      congrArg (fun E : AEActualBandData D OddFaceIndex => normalizedPhaseValue E σ x ω)
        (transposedSaturatedData_eq_self B hs htrans σ).symm
    _ = _ := normalizedPhaseValue_transposedSaturatedData B hs htrans σ x ω

/-- Exact normalized phase reflection with its even anchor displacement. -/
theorem normalizedPhaseValue_reflect_reanchor {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex)
    (hreflectData : MeasurePreserving reflectEnvironment D.π D.π)
    (σ : Phase) (x : Lattice) (ω : Environment) :
    normalizedPhaseValue (AEActualBandData.reflect hreflectData B) σ x ω =
      normalizedPhaseValue B σ (reflectPoint x - reflectionAnchorDisplacement σ)
        (translate (reflectionAnchorDisplacement σ) (reflectEnvironment ω)) := by
  unfold normalizedPhaseValue
  rw [normalizedValue_reflect, reflectEnvironment_translate, translate_translate]
  have hpoint : reflectPoint x - reflectionAnchorDisplacement σ - phaseAnchor σ =
      reflectPoint (x - phaseAnchor σ) := by
    apply Prod.ext <;> simp [reflectionAnchorDisplacement, reflectPoint] ; abel
  have henv : phaseAnchor σ + reflectionAnchorDisplacement σ =
      reflectPoint (phaseAnchor σ) := by
    dsimp [reflectionAnchorDisplacement]
    abel
  rw [hpoint, henv]

/-- The reindexed reflected normalized representative has the same phase comparison. -/
theorem normalizedPhaseValue_reflectedSaturatedData {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (σ : Phase) (x : Lattice) (ω : Environment) :
    normalizedPhaseValue (reflectedSaturatedData B hs hreflect) σ x ω =
      normalizedPhaseValue B σ (reflectPoint x - reflectionAnchorDisplacement σ)
        (translate (reflectionAnchorDisplacement σ) (reflectEnvironment ω)) := by
  change normalizedPhaseValue ((AEActualBandData.reflect hreflect B).reindex
    oddFaceReflect) σ x ω = _
  unfold normalizedPhaseValue
  rw [ComponentNormalized.AEActualBandData.normalizedValue_reindex]
  exact normalizedPhaseValue_reflect_reanchor B hreflect σ x ω

/-- Seed saturation absorbs the reflection anchor shift for normalized fields. -/
theorem normalizedPhaseValue_reflect_of_isSeedSaturated {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (σ : Phase) (x : Lattice) (ω : Environment) :
    normalizedPhaseValue B σ (reflectPoint x) (reflectEnvironment ω) =
      normalizedPhaseValue B σ x ω := by
  let d := reflectionAnchorDisplacement σ
  have hd : EvenFace d := evenFace_reflectionAnchorDisplacement σ
  have hreanchor : normalizedPhaseValue B σ x ω =
      normalizedPhaseValue B σ (reflectPoint x - d)
        (translate d (reflectEnvironment ω)) := by
    calc
      normalizedPhaseValue B σ x ω =
          normalizedPhaseValue (reflectedSaturatedData B hs hreflect) σ x ω :=
        congrArg (fun E : AEActualBandData D OddFaceIndex => normalizedPhaseValue E σ x ω)
          (reflectedSaturatedData_eq_self B hs hreflect).symm
      _ = _ := normalizedPhaseValue_reflectedSaturatedData B hs hreflect σ x ω
  have hcov := normalizedPhaseValue_translate_of_isSeedSaturated B hs σ d
    (reflectPoint x - d) (reflectEnvironment ω)
  simp only [phaseIncrement_eq_zero_of_even hd, add_zero, sub_add_cancel] at hcov
  exact hcov.symm.trans hreanchor.symm

/-- The normalized band as a fixed-phase face observable for the existing
weighted-cell API. -/
def normalizedPhaseObservable {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (σ : Phase) : FaceObservable :=
  fun x ω => normalizedPhaseValue B σ x ω

/-- The normalized fixed-phase observable is invariant as an oriented
observable, not merely after a four-observable average. -/
theorem transposeObservable_normalizedPhaseObservable_eq_self {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π) (σ : Phase) :
    transposeObservable (normalizedPhaseObservable B σ) = normalizedPhaseObservable B σ := by
  funext x ω
  exact (normalizedPhaseValue_transpose_of_isSeedSaturated B hs htrans σ x ω).symm

/-- Reflection likewise fixes the normalized fixed-phase observable. -/
theorem reflectObservable_normalizedPhaseObservable_eq_self {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π) (σ : Phase) :
    reflectObservable (normalizedPhaseObservable B σ) = normalizedPhaseObservable B σ := by
  funext x ω
  exact normalizedPhaseValue_reflect_of_isSeedSaturated B hs hreflect σ x ω

/-- The raw cumulative fixed-phase observable is fixed by oriented transposition
at every finite cutoff. -/
theorem transposeObservable_cumulativeRawPhaseObservable_eq_self
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (Ncut : ℕ) (σ : Phase) :
    transposeObservable (cumulativeRawPhaseObservable D hfinite Ncut σ) =
      cumulativeRawPhaseObservable D hfinite Ncut σ := by
  funext x ω
  change -cumulativeRawPhaseValue D hfinite Ncut σ (swapPoint x)
      (transposeEnvironment ω) = cumulativeRawPhaseValue D hfinite Ncut σ x ω
  unfold cumulativeRawPhaseValue
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro n _hn
  let B := AEActualBandData.dyadicBand D hfinite n
  exact congrFun (congrFun (B.transposeObservable_phaseObservable_eq_self
    (AEActualBandData.saturated_isSeedSaturated D (dyadicScale n) hfinite)
    htrans σ) x) ω

/-- Inverse-multiplicity normalization preserves the same cumulative
fixed-phase transposition covariance. -/
theorem transposeObservable_cumulativeNormalizedPhaseObservable_eq_self
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (Ncut : ℕ) (σ : Phase) :
    transposeObservable (cumulativeNormalizedPhaseObservable D hfinite Ncut σ) =
      cumulativeNormalizedPhaseObservable D hfinite Ncut σ := by
  funext x ω
  change -cumulativeNormalizedPhaseValue D hfinite Ncut σ (swapPoint x)
      (transposeEnvironment ω) = cumulativeNormalizedPhaseValue D hfinite Ncut σ x ω
  unfold cumulativeNormalizedPhaseValue
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro n _hn
  exact (normalizedPhaseValue_transpose_of_isSeedSaturated
    (AEActualBandData.dyadicBand D hfinite n)
    (AEActualBandData.saturated_isSeedSaturated D (dyadicScale n) hfinite)
    htrans σ x ω).symm

/-- The raw cumulative fixed-phase observable is fixed by reflection. -/
theorem reflectObservable_cumulativeRawPhaseObservable_eq_self
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (Ncut : ℕ) (σ : Phase) :
    reflectObservable (cumulativeRawPhaseObservable D hfinite Ncut σ) =
      cumulativeRawPhaseObservable D hfinite Ncut σ := by
  funext x ω
  change cumulativeRawPhaseValue D hfinite Ncut σ (reflectPoint x)
      (reflectEnvironment ω) = cumulativeRawPhaseValue D hfinite Ncut σ x ω
  unfold cumulativeRawPhaseValue
  apply Finset.sum_congr rfl
  intro n _hn
  let B := AEActualBandData.dyadicBand D hfinite n
  exact congrFun (congrFun (B.reflectObservable_phaseObservable_eq_self
    (AEActualBandData.saturated_isSeedSaturated D (dyadicScale n) hfinite)
    hreflect σ) x) ω

/-- The normalized cumulative observable has the identical reflection law. -/
theorem reflectObservable_cumulativeNormalizedPhaseObservable_eq_self
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (Ncut : ℕ) (σ : Phase) :
    reflectObservable (cumulativeNormalizedPhaseObservable D hfinite Ncut σ) =
      cumulativeNormalizedPhaseObservable D hfinite Ncut σ := by
  funext x ω
  change cumulativeNormalizedPhaseValue D hfinite Ncut σ (reflectPoint x)
      (reflectEnvironment ω) = cumulativeNormalizedPhaseValue D hfinite Ncut σ x ω
  unfold cumulativeNormalizedPhaseValue
  apply Finset.sum_congr rfl
  intro n _hn
  exact normalizedPhaseValue_reflect_of_isSeedSaturated
    (AEActualBandData.dyadicBand D hfinite n)
    (AEActualBandData.saturated_isSeedSaturated D (dyadicScale n) hfinite)
    hreflect σ x ω

/-- Fixed-phase weighted-cell matrix of any face observable in the native
potential/flux basis. -/
noncomputable def fixedPhaseMeanCellMatrix (μ : Measure Environment)
    (H : FaceObservable) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  fun i j => centreResponse μ H hN ν hν (nativeMeanCellBasis i) (nativeMeanCellBasis j)

/-- A reversal-odd observable which is itself reflection and transpose
covariant has a scalar fixed-phase four-block response.  The proof uses no
spatial-orbit averaging. -/
theorem fixedPhaseMeanCellMatrix_eq_scalarFourBlock_of_dihedral
    {μ : Measure Environment} {H : FaceObservable}
    (hodd : ∀ x ω, H x (SquareIce.reverse ω) = -H x ω)
    (hR : reflectObservable H = H) (hT : transposeObservable H = H)
    (hreflect : MeasurePreserving reflectEnvironment μ μ)
    (htrans : MeasurePreserving transposeEnvironment μ μ)
    (hrev : MeasurePreserving SquareIce.reverse μ μ)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    fixedPhaseMeanCellMatrix μ H hN ν hν =
      scalarMeanCellFourBlock
        (fixedPhaseMeanCellMatrix μ H hN ν hν (Sum.inl 0) (Sum.inl 0))
        (fixedPhaseMeanCellMatrix μ H hN ν hν (Sum.inr 0) (Sum.inr 0)) := by
  have hp01 : fixedPhaseMeanCellMatrix μ H hN ν hν (Sum.inl 0) (Sum.inl 1) = 0 := by
    have h := reflectionMean_pp01_zero H hreflect hN ν hν
    unfold reflectionMean at h
    rw [hR] at h
    have hz : centreResponse μ H hN ν hν
        (pair AEObservableResponse.e0 0) (pair AEObservableResponse.e1 0) = 0 := by
      linarith
    simpa [fixedPhaseMeanCellMatrix, nativeMeanCellBasis,
      AEObservableResponse.e0, AEObservableResponse.e1,
      CelisoTranspose.SquareOrbit.e0, CelisoTranspose.SquareOrbit.e1] using hz
  have hp10 : fixedPhaseMeanCellMatrix μ H hN ν hν (Sum.inl 1) (Sum.inl 0) = 0 := by
    have hs := centreResponse_symm μ H hN ν hν
      (nativeMeanCellBasis (Sum.inl 0)) (nativeMeanCellBasis (Sum.inl 1))
    change fixedPhaseMeanCellMatrix μ H hN ν hν (Sum.inl 0) (Sum.inl 1) =
      fixedPhaseMeanCellMatrix μ H hN ν hν (Sum.inl 1) (Sum.inl 0) at hs
    rw [hp01] at hs
    exact hs.symm
  have hp00eq11 : fixedPhaseMeanCellMatrix μ H hN ν hν (Sum.inl 0) (Sum.inl 0) =
      fixedPhaseMeanCellMatrix μ H hN ν hν (Sum.inl 1) (Sum.inl 1) := by
    have h := centreResponse_transpose_pp H htrans hN ν hν
      CelisoTranspose.SquareOrbit.e0 CelisoTranspose.SquareOrbit.e0
    rw [hT] at h
    simpa [fixedPhaseMeanCellMatrix, nativeMeanCellBasis,
      CelisoTranspose.SquareOrbit.transpose_e0,
      CelisoTranspose.SquareOrbit.transpose_e1] using h.symm
  have hq01 : fixedPhaseMeanCellMatrix μ H hN ν hν (Sum.inr 0) (Sum.inr 1) = 0 := by
    have h := reflectionMean_qq01_zero H hreflect hN ν hν
    unfold reflectionMean at h
    rw [hR] at h
    have hz : centreResponse μ H hN ν hν
        (pair 0 AEObservableResponse.e0) (pair 0 AEObservableResponse.e1) = 0 := by
      linarith
    simpa [fixedPhaseMeanCellMatrix, nativeMeanCellBasis,
      AEObservableResponse.e0, AEObservableResponse.e1,
      CelisoTranspose.SquareOrbit.e0, CelisoTranspose.SquareOrbit.e1] using hz
  have hq10 : fixedPhaseMeanCellMatrix μ H hN ν hν (Sum.inr 1) (Sum.inr 0) = 0 := by
    have hs := centreResponse_symm μ H hN ν hν
      (nativeMeanCellBasis (Sum.inr 0)) (nativeMeanCellBasis (Sum.inr 1))
    change fixedPhaseMeanCellMatrix μ H hN ν hν (Sum.inr 0) (Sum.inr 1) =
      fixedPhaseMeanCellMatrix μ H hN ν hν (Sum.inr 1) (Sum.inr 0) at hs
    rw [hq01] at hs
    exact hs.symm
  have hq00eq11 : fixedPhaseMeanCellMatrix μ H hN ν hν (Sum.inr 0) (Sum.inr 0) =
      fixedPhaseMeanCellMatrix μ H hN ν hν (Sum.inr 1) (Sum.inr 1) := by
    have h := centreResponse_transpose_qq H htrans hN ν hν
      CelisoTranspose.SquareOrbit.e0 CelisoTranspose.SquareOrbit.e0
    rw [hT] at h
    simpa [fixedPhaseMeanCellMatrix, nativeMeanCellBasis,
      CelisoTranspose.SquareOrbit.transpose_e0,
      CelisoTranspose.SquareOrbit.transpose_e1] using h.symm
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i <;> fin_cases j <;>
      simp [scalarMeanCellFourBlock, hp01, hp10, hp00eq11]
  · exact centreResponse_pq_reverse_eq_zero_of_odd_averaged hodd hrev hN ν hν _ _
  · exact centreResponse_qp_reverse_eq_zero_of_odd_averaged hodd hrev hN ν hν _ _
  · fin_cases i <;> fin_cases j <;>
      simp [scalarMeanCellFourBlock, hq01, hq10, hq00eq11]

/-- Full fixed-phase cumulative raw-cell `celiso` normalization.  Unlike the
existing orbit theorem, every coefficient is evaluated on the original
cumulative observable itself. -/
theorem cumulativeRawMeanCellMatrix_celiso_fixedPhase
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (Ncut : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) :
    let M := cumulativeRawMeanCellMatrix D hfinite Ncut σ hNcell ν hν
    0 ≤ meanCellDefect M ∧ 0 < meanCellQQ00 M ∧ ν ≤ meanCellInverseFlux M ∧
      M = fixedBandCelisoDiagonal (meanCellInverseFlux M) (meanCellDefect M) := by
  dsimp only
  let M := cumulativeRawMeanCellMatrix D hfinite Ncut σ hNcell ν hν
  have hd : 0 ≤ meanCellDefect M :=
    cumulativeRawMeanCellDefect_nonneg D hfinite Ncut σ hNcell ν hν
  have hb : 0 < meanCellQQ00 M :=
    cumulativeRawMeanCellMatrix_qq00_pos D hfinite Ncut σ hNcell ν hν
  have hs : ν ≤ meanCellInverseFlux M := by
    have h := nu_le_centreResponse_fixedPhase_qq00_inv
      (cumulativeRawAugmentedFaceField D hfinite Ncut) σ (μ := D.π) hNcell ν hν
    simpa only [meanCellInverseFlux, meanCellQQ00, M, cumulativeRawMeanCellMatrix,
      cumulativeRawPhaseObservable, nativeMeanCellBasis, Matrix.cons_val_zero] using h
  have ha : meanCellPP00 M = meanCellInverseFlux M * (1 + meanCellDefect M / 2) :=
    meanCellPP00_eq_inverseFlux_mul_one_add_defect_half M (ne_of_gt hb)
  have hshape : M = scalarMeanCellFourBlock (meanCellPP00 M) (meanCellQQ00 M) := by
    change fixedPhaseMeanCellMatrix D.π (cumulativeRawPhaseObservable D hfinite Ncut σ)
        hNcell ν hν =
      scalarMeanCellFourBlock
        (fixedPhaseMeanCellMatrix D.π (cumulativeRawPhaseObservable D hfinite Ncut σ)
          hNcell ν hν (Sum.inl 0) (Sum.inl 0))
        (fixedPhaseMeanCellMatrix D.π (cumulativeRawPhaseObservable D hfinite Ncut σ)
          hNcell ν hν (Sum.inr 0) (Sum.inr 0))
    exact fixedPhaseMeanCellMatrix_eq_scalarFourBlock_of_dihedral
      (cumulativeRawPhaseObservable_reverse D hfinite Ncut σ)
      (reflectObservable_cumulativeRawPhaseObservable_eq_self
        D hfinite hreflect Ncut σ)
      (transposeObservable_cumulativeRawPhaseObservable_eq_self
        D hfinite htrans Ncut σ)
      hreflect htrans hrev hNcell ν hν
  refine ⟨hd, hb, hs, ?_⟩
  rw [ha] at hshape
  simpa only [scalarMeanCellFourBlock, fixedBandCelisoDiagonal,
    meanCellInverseFlux, inv_inv] using hshape

/-- Full fixed-phase cumulative one-copy `celiso` normalization on the same
actual band family, without any four-observable replacement. -/
theorem cumulativeNormalizedMeanCellMatrix_celiso_fixedPhase
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (Ncut : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) :
    let M := cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hNcell ν hν
    0 ≤ meanCellDefect M ∧ 0 < meanCellQQ00 M ∧ ν ≤ meanCellInverseFlux M ∧
      M = fixedBandCelisoDiagonal (meanCellInverseFlux M) (meanCellDefect M) := by
  dsimp only
  let M := cumulativeNormalizedMeanCellMatrix D hfinite Ncut σ hNcell ν hν
  have hd : 0 ≤ meanCellDefect M :=
    cumulativeNormalizedMeanCellDefect_nonneg D hfinite Ncut σ hNcell ν hν
  have hb : 0 < meanCellQQ00 M :=
    cumulativeNormalizedMeanCellMatrix_qq00_pos D hfinite Ncut σ hNcell ν hν
  have hs : ν ≤ meanCellInverseFlux M := by
    have h := nu_le_centreResponse_fixedPhase_qq00_inv
      (cumulativeAugmentedFaceField D hfinite Ncut) σ (μ := D.π) hNcell ν hν
    simpa only [meanCellInverseFlux, meanCellQQ00, M, cumulativeNormalizedMeanCellMatrix,
      cumulativeNormalizedPhaseObservable, nativeMeanCellBasis, Matrix.cons_val_zero] using h
  have ha : meanCellPP00 M = meanCellInverseFlux M * (1 + meanCellDefect M / 2) :=
    meanCellPP00_eq_inverseFlux_mul_one_add_defect_half M (ne_of_gt hb)
  have hshape : M = scalarMeanCellFourBlock (meanCellPP00 M) (meanCellQQ00 M) := by
    change fixedPhaseMeanCellMatrix D.π (cumulativeNormalizedPhaseObservable D hfinite Ncut σ)
        hNcell ν hν =
      scalarMeanCellFourBlock
        (fixedPhaseMeanCellMatrix D.π (cumulativeNormalizedPhaseObservable D hfinite Ncut σ)
          hNcell ν hν (Sum.inl 0) (Sum.inl 0))
        (fixedPhaseMeanCellMatrix D.π (cumulativeNormalizedPhaseObservable D hfinite Ncut σ)
          hNcell ν hν (Sum.inr 0) (Sum.inr 0))
    exact fixedPhaseMeanCellMatrix_eq_scalarFourBlock_of_dihedral
      (cumulativeNormalizedPhaseObservable_reverse D hfinite Ncut σ)
      (reflectObservable_cumulativeNormalizedPhaseObservable_eq_self
        D hfinite hreflect Ncut σ)
      (transposeObservable_cumulativeNormalizedPhaseObservable_eq_self
        D hfinite htrans Ncut σ)
      hreflect htrans hrev hNcell ν hν
  refine ⟨hd, hb, hs, ?_⟩
  rw [ha] at hshape
  simpa only [scalarMeanCellFourBlock, fixedBandCelisoDiagonal,
    meanCellInverseFlux, inv_inv] using hshape

end
end SquareIce.ComponentBandBridge.CumulativeSameField
