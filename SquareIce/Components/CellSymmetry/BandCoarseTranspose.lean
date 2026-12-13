import SquareIce.Components.Bands.ActualBandTranspose
import SquareIce.Analysis.FiniteCell.GridTranspose
import SquareIce.Components.CellSymmetry.PhaseReflectedDataCell

/-!
# Offset-cell and checkerboard-phase transposition covariance

The odd phase anchor `e₀` transposes to `e₁`.  The even displacement
`swap(aσ)-aσ` is used in `phaseTranslatedData`, exactly as for one-axis
reflection.  The transposed marked band already has the oriented minus sign,
so the positive coarse response transports directly, with no sign-only
scalarity premise.
-/

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory

namespace SquareIce.CelisoTranspose.BandResponse

open InfiniteVolume _root_.SquareIce.ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoTranspose SquareIce.CelisoReflection.GridTranspose FiniteCell.CelisoCorner
open TorusLimit
open SquareIce.CelisoReflection.BandResponse
open SquareIce.CelisoReflection.PhaseResponse

noncomputable section

/-- Swap the two coordinates of an offset on a literal square. -/
def transposeOffset {N : ℕ} (hN : 0 < N)
    (θ : GridOffset (squareRect N hN)) : GridOffset (squareRect N hN) :=
  (θ.2, θ.1)

@[simp] lemma transposeOffset_involutive {N : ℕ} (hN : 0 < N)
    (θ : GridOffset (squareRect N hN)) :
    transposeOffset hN (transposeOffset hN θ) = θ := by
  cases θ; rfl

/-- Transposed offset as an involutive measurable equivalence. -/
def transposeOffsetEquiv {N : ℕ} (hN : 0 < N) :
    GridOffset (squareRect N hN) ≃ᵐ GridOffset (squareRect N hN) where
  toFun := transposeOffset hN
  invFun := transposeOffset hN
  left_inv := transposeOffset_involutive hN
  right_inv := transposeOffset_involutive hN
  measurable_toFun := by
    let : NeZero N := ⟨hN.ne'⟩
    let : Fintype (GridOffset (squareRect N hN)) := by
      change Fintype (ZMod N × ZMod N)
      infer_instance
    exact measurable_of_finite _
  measurable_invFun := by
    let : NeZero N := ⟨hN.ne'⟩
    let : Fintype (GridOffset (squareRect N hN)) := by
      change Fintype (ZMod N × ZMod N)
      infer_instance
    exact measurable_of_finite _

lemma measurePreserving_transposeOffset {N : ℕ} (hN : 0 < N) :
    MeasurePreserving (transposeOffsetEquiv hN) (offsetLaw (squareRect N hN))
      (offsetLaw (squareRect N hN)) := by
  let : NeZero N := ⟨hN.ne'⟩
  let : Fintype (GridOffset (squareRect N hN)) := by
    change Fintype (ZMod N × ZMod N)
    infer_instance
  exact SquareIce.CelisoReflection.measurePreserving_uniform_measurableEquiv
    (transposeOffsetEquiv hN)

/-- Transposition commutes with environment translation after swapping the
translation vector. -/
lemma transposeEnvironment_translate (z : Lattice) (ω : Environment) :
    transposeEnvironment (translate z ω) = translate (swapPoint z)
      (transposeEnvironment ω) := by
  apply Environment.ext <;> funext x <;> rcases x with ⟨x, y⟩ <;> rfl

@[simp] lemma swapPoint_sub (x z : Lattice) :
    swapPoint (x - z) = swapPoint x - swapPoint z := by
  apply Prod.ext <;> rfl

/-- Exact southwest-anchor covariance on the square grid. -/
lemma cellAnchor_transpose {N : ℕ} (hN : 0 < N)
    (θ : GridOffset (squareRect N hN)) (x : Lattice) :
    cellAnchor (squareRect N hN) (transposeOffset hN θ) (swapPoint x) =
      swapPoint (cellAnchor (squareRect N hN) θ x) := by
  apply Prod.ext <;> rfl

/-- Literal local face restrictions transpose exactly (orientation sign is
kept outside this lemma). -/
lemma cellFaceData_transpose {N : ℕ} (hN : 0 < N)
    (θ : GridOffset (squareRect N hN)) (x : Lattice) (H : Lattice → ℝ) :
    cellFaceData (squareRect N hN) (transposeOffset hN θ) (swapPoint x)
        (fun y => H (swapPoint y)) =
      transposeFaceHeight hN (cellFaceData (squareRect N hN) θ x H) := by
  funext f
  change H (swapPoint (cellAnchor (squareRect N hN) (transposeOffset hN θ)
      (swapPoint x) + ((f.1.val : ℤ), (f.2.val : ℤ)))) =
    H (cellAnchor (squareRect N hN) θ x + ((f.2.val : ℤ), (f.1.val : ℤ)))
  congr 1

/-- Local actual-band data identify with the oriented transposed cell data. -/
lemma bandCellFaceData_transpose {ι : Type*} (B : ActualBandData ι)
    {N : ℕ} (hN : 0 < N) (θ : GridOffset (squareRect N hN))
    (x : Lattice) (ω : Environment) :
    CelisoSignSymmetry.bandCellFaceData
        (CelisoTranspose.ComponentBandBridge.ActualBandData.transpose B)
        (squareRect N hN) (transposeOffset hN θ) (swapPoint x) ω =
      -transposeFaceHeight hN
        (CelisoSignSymmetry.bandCellFaceData B (squareRect N hN) θ x
          (transposeEnvironment ω)) := by
  unfold CelisoSignSymmetry.bandCellFaceData
  let H : Lattice → ℝ := fun y => B.value y (transposeEnvironment ω)
  have hfun : (fun y =>
      (CelisoTranspose.ComponentBandBridge.ActualBandData.transpose B).value y ω) =
      (fun y => -H (swapPoint y)) := by
    funext y
    exact CelisoTranspose.ComponentBandBridge.ActualBandData.value_transpose B y ω
  rw [hfun]
  change -cellFaceData (squareRect N hN) (transposeOffset hN θ) (swapPoint x)
      (fun y => H (swapPoint y)) = _
  rw [cellFaceData_transpose]

/-- Every coarse entry transports under actual oriented band transposition. -/
theorem bandCoarse_transpose_inner {ι : Type*} (B : ActualBandData ι)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (θ : GridOffset (squareRect N hN)) (x : Lattice)
    (ω : Environment) (P Q : Datum2) :
    inner ℝ (pairEquiv transposeDatumAxis P)
      (bandCoarse (CelisoTranspose.ComponentBandBridge.ActualBandData.transpose B)
        (squareRect N hN) ν hν (transposeOffset hN θ) (swapPoint x) ω
        (pairEquiv transposeDatumAxis Q)) =
    inner ℝ P (bandCoarse B (squareRect N hN) ν hν θ x
      (transposeEnvironment ω) Q) := by
  unfold bandCoarse
  rw [bandCellFaceData_transpose]
  exact SquareIce.CelisoReflection.GridTranspose.coarseOperator_transpose_inner hN ν hν
    (CelisoSignSymmetry.bandCellFaceData B (squareRect N hN) θ x
      (transposeEnvironment ω)) P Q

/-- Fixed-offset response covariance under an explicitly transpose-invariant
law; no identification of the original and seed-transposed bands is used. -/
theorem integral_bandCoarse_transpose_inner {ι : Type*} (B : ActualBandData ι)
    {μ : Measure Environment}
    (htrans : MeasurePreserving transposeEnvironment μ μ)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (θ : GridOffset (squareRect N hN)) (x : Lattice) (P Q : Datum2) :
    (∫ ω, inner ℝ (pairEquiv transposeDatumAxis P)
      (bandCoarse (CelisoTranspose.ComponentBandBridge.ActualBandData.transpose B)
        (squareRect N hN) ν hν (transposeOffset hN θ) (swapPoint x) ω
        (pairEquiv transposeDatumAxis Q)) ∂μ) =
    ∫ ω, inner ℝ P (bandCoarse B (squareRect N hN) ν hν θ x ω Q) ∂μ := by
  have hcomp := MeasurePreserving.integral_comp'
    (f := CelisoSymmetry.transposeMeasurableEquiv) htrans
    (fun ω => inner ℝ P (bandCoarse B (squareRect N hN) ν hν θ x ω Q))
  change (∫ ω, inner ℝ P (bandCoarse B (squareRect N hN) ν hν θ x
      (transposeEnvironment ω) Q) ∂μ) = _ at hcomp
  calc
    _ = ∫ ω, inner ℝ P (bandCoarse B (squareRect N hN) ν hν θ x
        (transposeEnvironment ω) Q) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun ω => bandCoarse_transpose_inner B hN ν hν θ x ω P Q)
    _ = _ := hcomp

/-- The even displacement of the checkerboard anchor under transposition. -/
def transpositionAnchorDisplacement (σ : InfiniteVolume.PhaseAugmented.Phase) : Lattice :=
  swapPoint (phaseAnchor σ) - phaseAnchor σ

@[simp] lemma transpositionAnchorDisplacement_zero :
    transpositionAnchorDisplacement 0 = 0 := by
  simp [transpositionAnchorDisplacement]

lemma transpositionAnchorDisplacement_one :
    transpositionAnchorDisplacement 1 = (-1, 1) := by
  norm_num [transpositionAnchorDisplacement, phaseAnchor_one, phaseOneAnchor,
    swapPoint]

lemma evenFace_transpositionAnchorDisplacement
    (σ : InfiniteVolume.PhaseAugmented.Phase) :
    EvenFace (transpositionAnchorDisplacement σ) := by
  rcases phase_anchor_eq_zero_or_one σ with rfl | rfl
  · simp [EvenFace]
  · rw [transpositionAnchorDisplacement_one]
    norm_num [EvenFace, Int.even_iff]

lemma phaseIncrement_transpositionAnchorDisplacement
    (σ : InfiniteVolume.PhaseAugmented.Phase) :
    InfiniteVolume.PhaseAugmented.phaseIncrement (transpositionAnchorDisplacement σ) = 0 :=
  phaseIncrement_eq_zero_of_even (evenFace_transpositionAnchorDisplacement σ)

/-- Exact phase-value transposition before deleting the odd-anchor translation. -/
theorem phaseValue_transpose_reanchor {ι : Type*} (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (x : Lattice) (ω : Environment) :
    (CelisoTranspose.ComponentBandBridge.ActualBandData.transpose B).phaseValue σ x ω =
      -B.phaseValue σ (swapPoint x - transpositionAnchorDisplacement σ)
        (translate (transpositionAnchorDisplacement σ) (transposeEnvironment ω)) := by
  let a := phaseAnchor σ
  let d := transpositionAnchorDisplacement σ
  have had : a + d = swapPoint a := by dsimp [d, a, transpositionAnchorDisplacement]; abel
  have hx : swapPoint (x - a) = swapPoint x - d - a := by
    apply Prod.ext <;>
      simp [swapPoint, d, a, transpositionAnchorDisplacement] <;> abel
  unfold ComponentBandBridge.ActualBandData.phaseValue
  rw [CelisoTranspose.ComponentBandBridge.ActualBandData.value_transpose]
  change -(B.value (swapPoint (x - a))
      (transposeEnvironment (translate a ω))) =
    -(B.value (swapPoint x - d - a)
      (translate a (translate d (transposeEnvironment ω))))
  rw [transposeEnvironment_translate, translate_translate, had]
  apply congrArg Neg.neg
  exact congrArg (fun y : Lattice => B.value y
    (translate (swapPoint a) (transposeEnvironment ω))) hx

/-- The marked band transported by transposition on a fixed phase sector. -/
noncomputable def phaseTransposedData {ι : Type*} (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) : ActualBandData ι :=
  CelisoTranspose.ComponentBandBridge.ActualBandData.transpose
    (B.phaseTranslatedData σ (transpositionAnchorDisplacement σ))

/-- Fixed-centre phase-value covariance with all seed translations explicit. -/
theorem phaseValue_phaseTransposedData {ι : Type*} (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (x : Lattice) (ω : Environment) :
    (phaseTransposedData B σ).phaseValue σ x ω =
      -B.phaseValue σ (swapPoint x) (transposeEnvironment ω) := by
  let d := transpositionAnchorDisplacement σ
  let C := B.phaseTranslatedData σ d
  have hd : InfiniteVolume.PhaseAugmented.phaseIncrement d = 0 :=
    phaseIncrement_transpositionAnchorDisplacement σ
  have hR := phaseValue_transpose_reanchor C σ x ω
  have hT := B.phaseValue_phaseTranslatedData_translate σ d
    (swapPoint x - d) (transposeEnvironment ω)
  rw [hd, add_zero, sub_add_cancel] at hT
  exact hR.trans (congrArg Neg.neg hT)

/-- The fixed-centre local face-data identity induced by phase covariance. -/
theorem phaseCellFaceData_phaseTransposedData {ι : Type*} (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (θ : GridOffset (squareRect N hN)) (x : Lattice) (ω : Environment) :
    phaseCellFaceData (phaseTransposedData B σ) σ (squareRect N hN)
        (transposeOffset hN θ) (swapPoint x) ω =
      -transposeFaceHeight hN
        (phaseCellFaceData B σ (squareRect N hN) θ x (transposeEnvironment ω)) := by
  unfold phaseCellFaceData
  let H : Lattice → ℝ := fun y => B.phaseValue σ y (transposeEnvironment ω)
  have hfun : (fun y => (phaseTransposedData B σ).phaseValue σ y ω) =
      (fun y => -H (swapPoint y)) := by
    funext y
    exact phaseValue_phaseTransposedData B σ y ω
  rw [hfun]
  change -cellFaceData (squareRect N hN) (transposeOffset hN θ) (swapPoint x)
      (fun y => H (swapPoint y)) = _
  rw [cellFaceData_transpose]

/-- Phase-conditional covariance of every positive coarse-response entry. -/
theorem phaseBandCoarse_phaseTransposedData_inner {ι : Type*} (B : ActualBandData ι)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset (squareRect N hN))
    (x : Lattice) (ω : Environment) (P Q : Datum2) :
    inner ℝ (pairEquiv transposeDatumAxis P)
      (phaseBandCoarse (phaseTransposedData B σ) σ (squareRect N hN) ν hν
        (transposeOffset hN θ) (swapPoint x) ω (pairEquiv transposeDatumAxis Q)) =
    inner ℝ P (phaseBandCoarse B σ (squareRect N hN) ν hν θ x
      (transposeEnvironment ω) Q) := by
  unfold phaseBandCoarse
  rw [phaseCellFaceData_phaseTransposedData]
  exact SquareIce.CelisoReflection.GridTranspose.coarseOperator_transpose_inner hN ν hν
    (phaseCellFaceData B σ (squareRect N hN) θ x (transposeEnvironment ω)) P Q

/-- Expected phase-conditional covariance at a fixed offset. -/
theorem integral_phaseBandCoarse_phaseTransposedData_inner {ι : Type*}
    (B : ActualBandData ι) {μ : Measure Environment}
    (htrans : MeasurePreserving transposeEnvironment μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset (squareRect N hN))
    (x : Lattice) (P Q : Datum2) :
    (∫ ω, inner ℝ (pairEquiv transposeDatumAxis P)
      (phaseBandCoarse (phaseTransposedData B σ) σ (squareRect N hN) ν hν
        (transposeOffset hN θ) (swapPoint x) ω (pairEquiv transposeDatumAxis Q)) ∂μ) =
    ∫ ω, inner ℝ P (phaseBandCoarse B σ (squareRect N hN) ν hν θ x ω Q) ∂μ := by
  have hcomp := MeasurePreserving.integral_comp'
    (f := CelisoSymmetry.transposeMeasurableEquiv) htrans
    (fun ω => inner ℝ P (phaseBandCoarse B σ (squareRect N hN) ν hν θ x ω Q))
  change (∫ ω, inner ℝ P (phaseBandCoarse B σ (squareRect N hN) ν hν θ x
      (transposeEnvironment ω) Q) ∂μ) = _ at hcomp
  calc
    _ = ∫ ω, inner ℝ P (phaseBandCoarse B σ (squareRect N hN) ν hν θ x
        (transposeEnvironment ω) Q) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun ω =>
        phaseBandCoarse_phaseTransposedData_inner B σ hN ν hν θ x ω P Q)
    _ = _ := hcomp


/-- Uniform-offset phase covariance at the symmetry centre `0`. -/
theorem integral_offset_phaseBandCoarse_phaseTransposedData_inner {ι : Type*}
    (B : ActualBandData ι) {μ : Measure Environment}
    (htrans : MeasurePreserving transposeEnvironment μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    (∫ θ, ∫ ω, inner ℝ (pairEquiv transposeDatumAxis P)
      (phaseBandCoarse (phaseTransposedData B σ) σ (squareRect N hN) ν hν θ 0 ω
        (pairEquiv transposeDatumAxis Q)) ∂μ ∂offsetLaw (squareRect N hN)) =
    ∫ θ, ∫ ω, inner ℝ P
      (phaseBandCoarse B σ (squareRect N hN) ν hν θ 0 ω Q)
      ∂μ ∂offsetLaw (squareRect N hN) := by
  let : NeZero N := ⟨hN.ne'⟩
  let : Fintype (GridOffset (squareRect N hN)) := by
    change Fintype (ZMod N × ZMod N)
    infer_instance
  let L : GridOffset (squareRect N hN) → ℝ := fun η => ∫ ω,
    inner ℝ (pairEquiv transposeDatumAxis P)
      (phaseBandCoarse (phaseTransposedData B σ) σ (squareRect N hN) ν hν η 0 ω
        (pairEquiv transposeDatumAxis Q)) ∂μ
  let F : GridOffset (squareRect N hN) → ℝ := fun η => ∫ ω,
    inner ℝ P (phaseBandCoarse B σ (squareRect N hN) ν hν η 0 ω Q) ∂μ
  have hcomp := MeasurePreserving.integral_comp'
    (f := transposeOffsetEquiv hN) (measurePreserving_transposeOffset hN) L
  change (∫ η, L (transposeOffset hN η) ∂offsetLaw (squareRect N hN)) =
    ∫ η, L η ∂offsetLaw (squareRect N hN) at hcomp
  calc
    ∫ η, L η ∂offsetLaw (squareRect N hN) =
        ∫ η, L (transposeOffset hN η) ∂offsetLaw (squareRect N hN) := hcomp.symm
    _ = ∫ η, F η ∂offsetLaw (squareRect N hN) := by
      apply integral_congr_ae
      apply ae_of_all
      intro η
      simpa only [L, F, show swapPoint (0 : Lattice) = 0 from rfl] using
        integral_phaseBandCoarse_phaseTransposedData_inner B htrans σ hN ν hν η 0 P Q

end
end SquareIce.CelisoTranspose.BandResponse
