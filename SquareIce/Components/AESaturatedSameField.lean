/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.AENormalizedMeanCellScalarity
import SquareIce.Components.AEChangingCellResidualDihedralFourBlock

/-!
# Same-field dihedral covariance of a seed-saturated actual band

Seed saturation determines the complete marked data at a fixed scale.  Thus
reindexing an oriented copy back to the literal odd-face marks does not leave
a different physical band: it gives the source band itself.  We use this
extensional fact to transport the actual zero-on-infinite component field,
including its gauge and radius cutoff, under transpose and reflection.

The conclusions are fixed-band field and native-response covariance.  They do
not evaluate a changing-scale limit or assert `celiso`, `thm:main`, or `qip`.
-/

open scoped BigOperators ENNReal InnerProductSpace Matrix
open MeasureTheory ProbabilityTheory
open Classical

namespace SquareIce.ComponentBandBridge.AEActualBandData

open InfiniteVolume Components InfiniteVolume.PhaseAugmented
open SquareIce.CelisoReflection SquareIce.CelisoTranspose
open SquareIce.CelisoReflection.PhaseResponse
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoTranspose.DihedralObservable
open SquareIce.CelisoDuality.AEChangingCellResidual.DihedralComparison
open SquareIce.CelisoDuality.AEChangingCellResidual.TranslatedFairPhase
open TorusLimit

noncomputable section

/-- Two saturated actual bands at one scale are literally the same data. -/
theorem eq_of_isSeedSaturated_of_scale_eq {D : StationaryModel}
    {B C : AEActualBandData D OddFaceIndex}
    (hB : B.IsSeedSaturated) (hC : C.IsSeedSaturated)
    (hscale : B.scale = C.scale) : B = C := by
  cases B with
  | mk seedB oddB injectiveB scaleB finiteB =>
    cases C with
    | mk seedC oddC injectiveC scaleC finiteC =>
      have hseed : seedB = seedC := funext fun i => (hB i).trans (hC i).symm
      dsimp only at hscale
      subst seedC
      subst scaleC
      rfl

/-- The reanchored, reindexed transposed saturated band is the source band. -/
theorem transposedSaturatedData_eq_self {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π) (σ : Phase) :
    transposedSaturatedData B hs htrans σ = B := by
  apply eq_of_isSeedSaturated_of_scale_eq
  · exact transposedSaturatedData_isSeedSaturated B hs htrans σ
  · exact hs
  · rfl

/-- Same-field pointwise transpose covariance of the actual band value. -/
theorem value_transpose_of_isSeedSaturated {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (x : Lattice) (ω : Environment) :
    B.value x ω = -B.value (swapPoint x) (transposeEnvironment ω) := by
  calc
    B.value x ω = (transposedSaturatedData B hs htrans 0).value x ω :=
      congrArg (fun E : AEActualBandData D OddFaceIndex => E.value x ω)
        (transposedSaturatedData_eq_self B hs htrans 0).symm
    _ = -B.value (swapPoint x) (transposeEnvironment ω) :=
      value_transposedSaturatedData_of_isSeedSaturated B hs htrans 0 x ω

/-- The oriented transpose of a saturated phase observable is itself. -/
theorem transposeObservable_phaseObservable_eq_self {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π) (σ : Phase) :
    transposeObservable (phaseObservable B σ) = phaseObservable B σ := by
  funext x ω
  change -B.phaseValue σ (swapPoint x) (transposeEnvironment ω) = B.phaseValue σ x ω
  calc
    -B.phaseValue σ (swapPoint x) (transposeEnvironment ω) =
        (transposedSaturatedData B hs htrans σ).phaseValue σ x ω :=
      (phaseValue_transposedSaturatedData B hs htrans σ x ω).symm
    _ = B.phaseValue σ x ω :=
      congrArg (fun E : AEActualBandData D OddFaceIndex => E.phaseValue σ x ω)
        (transposedSaturatedData_eq_self B hs htrans σ)

/-- Finiteness after reflecting both environment and seed. -/
lemma finiteComponentAt_reflect_twice_iff (seed : Lattice) (ω : Environment) :
    FiniteComponentAt (reflectPoint seed) ω ↔
      FiniteComponentAt seed (reflectEnvironment ω) := by
  have h := finite_complementComponent_reflectEnvironment (reflectEnvironment ω) seed
  simpa only [FiniteComponentAt, reflectEnvironment_involutive] using h

/-- Reflect an AE marked actual band, retaining its AE finiteness field. -/
def reflect (hreflectData : MeasurePreserving reflectEnvironment D.π D.π)
    {ι : Type*} (B : AEActualBandData D ι) : AEActualBandData D ι where
  seed i := reflectPoint (B.seed i)
  oddSeed i := (oddFace_reflectPoint _).mpr (B.oddSeed i)
  seed_injective := by
    intro i j hij
    exact B.seed_injective (reflectPointEquiv.injective hij)
  scale := B.scale
  finiteComponent_ae i := by
    have hfin : ∀ᵐ ω ∂D.π,
        FiniteComponentAt (B.seed i) (reflectEnvironment ω) :=
      hreflectData.quasiMeasurePreserving.tendsto_ae.eventually (B.finiteComponent_ae i)
    filter_upwards [hfin] with ω hω
    exact (finiteComponentAt_reflect_twice_iff (B.seed i) ω).mpr hω

@[simp] lemma reflect_scale {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι)
    (hreflectData : MeasurePreserving reflectEnvironment D.π D.π) :
    (B.reflect hreflectData).scale = B.scale := rfl

@[simp] lemma reflect_seed {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι)
    (hreflectData : MeasurePreserving reflectEnvironment D.π D.π) (i : ι) :
    (B.reflect hreflectData).seed i = reflectPoint (B.seed i) := rfl

/-- The active fibres agree after reflection, including the radius cutoff. -/
lemma components_reflect {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι)
    (hreflectData : MeasurePreserving reflectEnvironment D.π D.π)
    (x : Lattice) (ω : Environment) :
    (B.reflect hreflectData).components x ω =
      B.components (reflectPoint x) (reflectEnvironment ω) := by
  ext i
  rw [B.mem_components, (B.reflect hreflectData).mem_components]
  unfold IsActiveAt
  change (∃ hCr : FiniteComponentAt (reflectPoint (B.seed i)) ω,
      componentPotential (normalizedHeight ω) (reflectPoint (B.seed i)) hCr x ≠ 0 ∧
      B.scale < dualRadius (normalizedHeight ω) (reflectPoint (B.seed i)) hCr ∧
      dualRadius (normalizedHeight ω) (reflectPoint (B.seed i)) hCr ≤ 2 * B.scale) ↔ _
  constructor
  · rintro ⟨hCr, hp, hl, hu⟩
    have hC : FiniteComponentAt (B.seed i) (reflectEnvironment ω) :=
      (finiteComponentAt_reflect_twice_iff (B.seed i) ω).mp hCr
    refine ⟨hC, ?_⟩
    rw [← componentPotential_reflectEnvironment_twice ω (B.seed i) x hCr hC,
      ← dualRadius_reflectEnvironment_twice ω (B.seed i) hCr hC]
    exact ⟨hp, hl, hu⟩
  · rintro ⟨hC, hp, hl, hu⟩
    have hCr : FiniteComponentAt (reflectPoint (B.seed i)) ω :=
      (finiteComponentAt_reflect_twice_iff (B.seed i) ω).mpr hC
    refine ⟨hCr, ?_⟩
    rw [componentPotential_reflectEnvironment_twice ω (B.seed i) x hCr hC,
      dualRadius_reflectEnvironment_twice ω (B.seed i) hCr hC]
    exact ⟨hp, hl, hu⟩

/-- Unconditional reflection of the zero-on-infinite primitive. -/
lemma componentPotentialOrZero_reflectEnvironment_twice
    (ω : Environment) (seed x : Lattice) :
    componentPotentialOrZero (normalizedHeight ω) (reflectPoint seed) x =
      componentPotentialOrZero (normalizedHeight (reflectEnvironment ω)) seed
        (reflectPoint x) := by
  by_cases hC : FiniteComponentAt seed (reflectEnvironment ω)
  · have hCr : FiniteComponentAt (reflectPoint seed) ω :=
      (finiteComponentAt_reflect_twice_iff seed ω).mpr hC
    rw [componentPotentialOrZero_of_finite hCr, componentPotentialOrZero_of_finite hC]
    exact componentPotential_reflectEnvironment_twice ω seed x hCr hC
  · have hCr : ¬ FiniteComponentAt (reflectPoint seed) ω := fun hfin =>
      hC ((finiteComponentAt_reflect_twice_iff seed ω).mp hfin)
    rw [componentPotentialOrZero_of_infinite hCr, componentPotentialOrZero_of_infinite hC]

/-- Pointwise reflection covariance, including zero on infinite components. -/
theorem value_reflect {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι)
    (hreflectData : MeasurePreserving reflectEnvironment D.π D.π)
    (x : Lattice) (ω : Environment) :
    (B.reflect hreflectData).value x ω =
      B.value (reflectPoint x) (reflectEnvironment ω) := by
  unfold value
  rw [B.components_reflect hreflectData]
  apply Finset.sum_congr rfl
  intro i _hi
  simp only [reflect]
  rw [oddSpin_reflectEnvironment_twice, componentPotentialOrZero_reflectEnvironment_twice]

/-- Reflection permutes the complete family of odd-face marks. -/
def oddFaceReflect : OddFaceIndex ≃ OddFaceIndex where
  toFun i := ⟨reflectPoint i.1, (oddFace_reflectPoint i.1).2 i.2⟩
  invFun i := ⟨reflectPoint i.1, (oddFace_reflectPoint i.1).2 i.2⟩
  left_inv i := by apply Subtype.ext; exact reflectPoint_involutive i.1
  right_inv i := by apply Subtype.ext; exact reflectPoint_involutive i.1

/-- The reflected copy reindexed back to the literal odd-face marks. -/
noncomputable def reflectedSaturatedData {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (_hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π) :
    AEActualBandData D OddFaceIndex :=
  (B.reflect hreflect).reindex oddFaceReflect

/-- Reindexing the reflected copy restores seed saturation. -/
theorem reflectedSaturatedData_isSeedSaturated {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π) :
    (reflectedSaturatedData B hs hreflect).IsSeedSaturated := by
  intro j
  change reflectPoint (B.seed (oddFaceReflect j)) = j.1
  rw [hs]
  exact reflectPoint_involutive j.1

/-- The reindexed reflected saturated copy is literally the source band. -/
theorem reflectedSaturatedData_eq_self {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π) :
    reflectedSaturatedData B hs hreflect = B := by
  apply eq_of_isSeedSaturated_of_scale_eq
  · exact reflectedSaturatedData_isSeedSaturated B hs hreflect
  · exact hs
  · rfl

/-- Exact phase reflection with the even anchor displacement retained. -/
theorem phaseValue_reflect_reanchor {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι)
    (hreflectData : MeasurePreserving reflectEnvironment D.π D.π)
    (σ : Phase) (x : Lattice) (ω : Environment) :
    (B.reflect hreflectData).phaseValue σ x ω =
      B.phaseValue σ (reflectPoint x - reflectionAnchorDisplacement σ)
        (translate (reflectionAnchorDisplacement σ) (reflectEnvironment ω)) := by
  unfold phaseValue
  rw [B.value_reflect hreflectData, reflectEnvironment_translate, translate_translate]
  have hpoint : reflectPoint x - reflectionAnchorDisplacement σ - phaseAnchor σ =
      reflectPoint (x - phaseAnchor σ) := by
    apply Prod.ext <;> simp [reflectionAnchorDisplacement, reflectPoint] ; abel
  have henv : phaseAnchor σ + reflectionAnchorDisplacement σ =
      reflectPoint (phaseAnchor σ) := by
    dsimp [reflectionAnchorDisplacement]
    abel
  rw [hpoint, henv]

/-- The reindexed reflected copy has the same oriented phase comparison. -/
theorem phaseValue_reflectedSaturatedData {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (σ : Phase) (x : Lattice) (ω : Environment) :
    (reflectedSaturatedData B hs hreflect).phaseValue σ x ω =
      B.phaseValue σ (reflectPoint x - reflectionAnchorDisplacement σ)
        (translate (reflectionAnchorDisplacement σ) (reflectEnvironment ω)) := by
  change ((B.reflect hreflect).reindex oddFaceReflect).phaseValue σ x ω = _
  unfold AEActualBandData.phaseValue
  rw [AEActualBandData.value_reindex]
  exact B.phaseValue_reflect_reanchor hreflect σ x ω

/-- Same-field phase reflection; saturation absorbs the even anchor shift. -/
theorem phaseValue_reflect_of_isSeedSaturated {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (σ : Phase) (x : Lattice) (ω : Environment) :
    B.phaseValue σ (reflectPoint x) (reflectEnvironment ω) = B.phaseValue σ x ω := by
  let d := reflectionAnchorDisplacement σ
  have hd : EvenFace d := evenFace_reflectionAnchorDisplacement σ
  have hreanchor : B.phaseValue σ x ω =
      B.phaseValue σ (reflectPoint x - d) (translate d (reflectEnvironment ω)) := by
    calc
      B.phaseValue σ x ω = (reflectedSaturatedData B hs hreflect).phaseValue σ x ω :=
        congrArg (fun E : AEActualBandData D OddFaceIndex => E.phaseValue σ x ω)
          (reflectedSaturatedData_eq_self B hs hreflect).symm
      _ = B.phaseValue σ (reflectPoint x - d) (translate d (reflectEnvironment ω)) :=
        phaseValue_reflectedSaturatedData B hs hreflect σ x ω
  have hcov := _root_.SquareIce.ComponentBandBridge.SaturatedActualPhase.Fields.phaseValue_translate_of_isSeedSaturated
    B hs σ d (reflectPoint x - d) (reflectEnvironment ω)
  simp only [phaseIncrement_eq_zero_of_even hd, add_zero, sub_add_cancel] at hcov
  exact hcov.symm.trans hreanchor.symm

/-- The reflected saturated phase observable is itself. -/
theorem reflectObservable_phaseObservable_eq_self {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π) (σ : Phase) :
    reflectObservable (phaseObservable B σ) = phaseObservable B σ := by
  funext x ω
  exact phaseValue_reflect_of_isSeedSaturated B hs hreflect σ x ω

end
end SquareIce.ComponentBandBridge.AEActualBandData

namespace SquareIce.CelisoDuality.AESaturatedSameField

open InfiniteVolume ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.CelisoCorner
open SquareIce.CelisoReflection SquareIce.CelisoTranspose
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoTranspose.DihedralObservable
open SquareIce.CelisoDuality.AENormalizedMeanCellFixedBand
open TorusLimit

noncomputable section

/-- Same-field centre-response covariance under transposition. -/
theorem centreResponse_transpose_of_isSeedSaturated {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (σ : Phase) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    centreResponse D.π (phaseObservable B σ) hN ν hν
        (pairEquiv transposeDatumAxis P) (pairEquiv transposeDatumAxis Q) =
      centreResponse D.π (phaseObservable B σ) hN ν hν P Q := by
  have h := centreResponse_transpose_inner (phaseObservable B σ)
    htrans hN ν hν P Q
  rwa [B.transposeObservable_phaseObservable_eq_self hs htrans σ] at h

/-- Same-field centre-response covariance of potential entries under reflection. -/
theorem centreResponse_reflect_pp_of_isSeedSaturated {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (σ : Phase) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    centreResponse D.π (phaseObservable B σ) hN ν hν
        (pair (GridReflection.reflectDatumAxis p) 0)
        (pair (GridReflection.reflectDatumAxis q) 0) =
      centreResponse D.π (phaseObservable B σ) hN ν hν (pair p 0) (pair q 0) := by
  have h := centreResponse_reflect_pp (phaseObservable B σ)
    hreflect hN ν hν p q
  rwa [B.reflectObservable_phaseObservable_eq_self hs hreflect σ] at h

/-- Same-field centre-response covariance of flux entries under reflection. -/
theorem centreResponse_reflect_qq_of_isSeedSaturated {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (σ : Phase) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    centreResponse D.π (phaseObservable B σ) hN ν hν
        (pair 0 (GridReflection.reflectDatumAxis p))
        (pair 0 (GridReflection.reflectDatumAxis q)) =
      centreResponse D.π (phaseObservable B σ) hN ν hν (pair 0 p) (pair 0 q) := by
  have h := centreResponse_reflect_qq (phaseObservable B σ)
    hreflect hN ν hν p q
  rwa [B.reflectObservable_phaseObservable_eq_self hs hreflect σ] at h

/-- The native potential and flux blocks of a saturated actual band are scalar.
This discharges the former same-marked premise by geometry of the complete
odd-face field; it is not an additional covariance hypothesis. -/
theorem normalizedMeanCell_diagonalScalar_of_isSeedSaturated {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (σ : Phase) {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν) :
    normalizedMeanCellPPBlock D.π B σ hN ν hν =
        normalizedMeanCellPPBlock D.π B σ hN ν hν 0 0 •
          (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      normalizedMeanCellQQBlock D.π B σ hN ν hν =
        normalizedMeanCellQQBlock D.π B σ hN ν hν 0 0 •
          (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  apply (normalizedMeanCell_diagonalScalar_iff_sameMarked_axisCovariance
    D.π B σ hN ν hν).mpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    exact centreResponse_reflect_pp_of_isSeedSaturated B hs hreflect σ hN ν hν _ _
  · ext i j
    change centreResponse D.π (phaseObservable B σ) hN ν hν
        (pair (transposeDatumAxis
          (![CelisoTranspose.SquareOrbit.e0, CelisoTranspose.SquareOrbit.e1] i)) 0)
        (pair (transposeDatumAxis
          (![CelisoTranspose.SquareOrbit.e0, CelisoTranspose.SquareOrbit.e1] j)) 0) =
      centreResponse D.π (phaseObservable B σ) hN ν hν
        (pair (![CelisoTranspose.SquareOrbit.e0, CelisoTranspose.SquareOrbit.e1] i) 0)
        (pair (![CelisoTranspose.SquareOrbit.e0, CelisoTranspose.SquareOrbit.e1] j) 0)
    simpa only [pairEquiv_transpose_pair_zero] using
      centreResponse_transpose_of_isSeedSaturated B hs htrans σ hN ν hν
        (pair (![CelisoTranspose.SquareOrbit.e0, CelisoTranspose.SquareOrbit.e1] i) 0)
        (pair (![CelisoTranspose.SquareOrbit.e0, CelisoTranspose.SquareOrbit.e1] j) 0)
  · ext i j
    exact centreResponse_reflect_qq_of_isSeedSaturated B hs hreflect σ hN ν hν _ _
  · ext i j
    change centreResponse D.π (phaseObservable B σ) hN ν hν
        (pair 0 (transposeDatumAxis
          (![CelisoTranspose.SquareOrbit.e0, CelisoTranspose.SquareOrbit.e1] i)))
        (pair 0 (transposeDatumAxis
          (![CelisoTranspose.SquareOrbit.e0, CelisoTranspose.SquareOrbit.e1] j))) =
      centreResponse D.π (phaseObservable B σ) hN ν hν
        (pair 0 (![CelisoTranspose.SquareOrbit.e0, CelisoTranspose.SquareOrbit.e1] i))
        (pair 0 (![CelisoTranspose.SquareOrbit.e0, CelisoTranspose.SquareOrbit.e1] j))
    simpa only [pairEquiv_transpose_zero_pair] using
      centreResponse_transpose_of_isSeedSaturated B hs htrans σ hN ν hν
        (pair 0 (![CelisoTranspose.SquareOrbit.e0, CelisoTranspose.SquareOrbit.e1] i))
        (pair 0 (![CelisoTranspose.SquareOrbit.e0, CelisoTranspose.SquareOrbit.e1] j))

end
end SquareIce.CelisoDuality.AESaturatedSameField
