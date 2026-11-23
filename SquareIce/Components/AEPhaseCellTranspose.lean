import SquareIce.Components.AEReflectionCell
import SquareIce.Components.BandCoarseTranspose
import SquareIce.TorusLimit.ZeroWindingDihedralInvariance

/-!
# Transposition of almost-everywhere marked actual-band cells

The strong `ActualBandData` interface assumes finiteness for every environment
and is not used here. An `AEActualBandData` is transposed when the stationary
law carrying its a.e. finiteness fields is transpose invariant. The transposed
marked seeds remain explicit. Expected response covariance separates the law
used by the constructor from the integrated law.

This transports between different marked representatives. It does not identify
them, and therefore does not prove same-seed `celiso`, `thm:main`, or `qip`.
-/

open scoped BigOperators ENNReal InnerProductSpace BoundedContinuousFunction
open MeasureTheory ProbabilityTheory

namespace SquareIce.ComponentBandBridge.AEActualBandData

open InfiniteVolume _root_.SquareIce.ComponentBandBridge Components
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open CelisoTranspose SquareIce.CelisoReflection.GridTranspose FiniteCell.CelisoCorner
open TorusLimit
open SquareIce.CelisoReversal.AEPhaseResponse
open SquareIce.CelisoTranspose.BandResponse
open SquareIce.CelisoReflection.AEObservableResponse

noncomputable section

variable {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)

/-- Finiteness after transposing both environment and seed, in the arbitrary
environment orientation used below. -/
lemma finiteComponentAt_transpose_twice_iff (seed : Lattice) (ω : Environment) :
    FiniteComponentAt (swapPoint seed) ω ↔
      FiniteComponentAt seed (transposeEnvironment ω) := by
  have h := finite_complementComponent_transposeEnvironment
    (transposeEnvironment ω) seed
  simpa only [FiniteComponentAt, transposeEnvironment_involutive] using h

/-- Transpose an AE marked actual band. Transpose invariance transports each
finiteness field almost everywhere through the involution. -/
def transpose (htransData : MeasurePreserving transposeEnvironment D.π D.π) :
    AEActualBandData D ι where
  seed i := swapPoint (B.seed i)
  oddSeed i := (oddFace_swapPoint _).mpr (B.oddSeed i)
  seed_injective := by
    intro i j hij
    exact B.seed_injective (transposePointEquiv.injective hij)
  scale := B.scale
  finiteComponent_ae i := by
    have hfin : ∀ᵐ ω ∂D.π,
        FiniteComponentAt (B.seed i) (transposeEnvironment ω) :=
      htransData.quasiMeasurePreserving.tendsto_ae.eventually (B.finiteComponent_ae i)
    filter_upwards [hfin] with ω hω
    exact (finiteComponentAt_transpose_twice_iff (B.seed i) ω).mpr hω

@[simp] lemma transpose_scale (htransData : MeasurePreserving transposeEnvironment D.π D.π) :
    (B.transpose htransData).scale = B.scale := rfl

@[simp] lemma transpose_seed (htransData : MeasurePreserving transposeEnvironment D.π D.π)
    (i : ι) : (B.transpose htransData).seed i = swapPoint (B.seed i) := rfl

/-- The active component fibres agree after transposition. -/
lemma components_transpose (htransData : MeasurePreserving transposeEnvironment D.π D.π)
    (x : Lattice) (ω : Environment) :
    (B.transpose htransData).components x ω =
      B.components (swapPoint x) (transposeEnvironment ω) := by
  ext i
  rw [B.mem_components, (B.transpose htransData).mem_components]
  unfold IsActiveAt
  change (∃ hCr : FiniteComponentAt (swapPoint (B.seed i)) ω,
      componentPotential (normalizedHeight ω) (swapPoint (B.seed i)) hCr x ≠ 0 ∧
      B.scale < dualRadius (normalizedHeight ω) (swapPoint (B.seed i)) hCr ∧
      dualRadius (normalizedHeight ω) (swapPoint (B.seed i)) hCr ≤ 2 * B.scale) ↔ _
  constructor
  · rintro ⟨hCr, hp, hl, hu⟩
    have hC : FiniteComponentAt (B.seed i) (transposeEnvironment ω) :=
      (finiteComponentAt_transpose_twice_iff (B.seed i) ω).mp hCr
    refine ⟨hC, ?_⟩
    rw [← componentPotential_transposeEnvironment_twice ω (B.seed i) x hCr hC,
      ← dualRadius_transposeEnvironment_twice ω (B.seed i) hCr hC]
    exact ⟨hp, hl, hu⟩
  · rintro ⟨hC, hp, hl, hu⟩
    have hCr : FiniteComponentAt (swapPoint (B.seed i)) ω :=
      (finiteComponentAt_transpose_twice_iff (B.seed i) ω).mpr hC
    refine ⟨hCr, ?_⟩
    rw [componentPotential_transposeEnvironment_twice ω (B.seed i) x hCr hC,
      dualRadius_transposeEnvironment_twice ω (B.seed i) hCr hC]
    exact ⟨hp, hl, hu⟩

/-- Unconditional zero-on-infinite potential transposition. -/
lemma componentPotentialOrZero_transposeEnvironment_twice
    (ω : Environment) (seed x : Lattice) :
    componentPotentialOrZero (normalizedHeight ω) (swapPoint seed) x =
      componentPotentialOrZero (normalizedHeight (transposeEnvironment ω)) seed
        (swapPoint x) := by
  by_cases hC : FiniteComponentAt seed (transposeEnvironment ω)
  · have hCr : FiniteComponentAt (swapPoint seed) ω :=
      (finiteComponentAt_transpose_twice_iff seed ω).mpr hC
    rw [componentPotentialOrZero_of_finite hCr,
      componentPotentialOrZero_of_finite hC]
    exact componentPotential_transposeEnvironment_twice ω seed x hCr hC
  · have hCr : ¬ FiniteComponentAt (swapPoint seed) ω := fun hfin =>
      hC ((finiteComponentAt_transpose_twice_iff seed ω).mp hfin)
    rw [componentPotentialOrZero_of_infinite hCr,
      componentPotentialOrZero_of_infinite hC]

/-- Pointwise oriented covariance, including zero on infinite components. -/
theorem value_transpose (htransData : MeasurePreserving transposeEnvironment D.π D.π)
    (x : Lattice) (ω : Environment) :
    (B.transpose htransData).value x ω =
      -B.value (swapPoint x) (transposeEnvironment ω) := by
  unfold value
  rw [← Finset.sum_neg_distrib, B.components_transpose htransData]
  apply Finset.sum_congr rfl
  intro i _hi
  simp only [transpose]
  rw [oddSpin_transposeEnvironment_twice ω (B.oddSeed i),
    componentPotentialOrZero_transposeEnvironment_twice]
  push_cast
  ring

/-- Exact phase-value transposition before removing the odd-anchor shift. -/
theorem phaseValue_transpose_reanchor
    (htransData : MeasurePreserving transposeEnvironment D.π D.π)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (x : Lattice) (ω : Environment) :
    (B.transpose htransData).phaseValue σ x ω =
      -B.phaseValue σ (swapPoint x - transpositionAnchorDisplacement σ)
        (translate (transpositionAnchorDisplacement σ) (transposeEnvironment ω)) := by
  let a := phaseAnchor σ
  let d := transpositionAnchorDisplacement σ
  have had : a + d = swapPoint a := by
    dsimp [d, a, transpositionAnchorDisplacement]
    abel
  have hx : swapPoint (x - a) = swapPoint x - d - a := by
    apply Prod.ext <;>
      simp [swapPoint, d, a, transpositionAnchorDisplacement] <;> abel
  unfold ComponentBandBridge.AEActualBandData.phaseValue
  rw [B.value_transpose]
  change -(B.value (swapPoint (x - a))
      (transposeEnvironment (translate a ω))) =
    -(B.value (swapPoint x - d - a)
      (translate a (translate d (transposeEnvironment ω))))
  rw [transposeEnvironment_translate, translate_translate, had]
  apply congrArg Neg.neg
  exact congrArg (fun y : Lattice => B.value y
    (translate (swapPoint a) (transposeEnvironment ω))) hx

/-- The transposed marked AE representative on a fixed phase sector. -/
noncomputable def phaseTransposedData
    (htransData : MeasurePreserving transposeEnvironment D.π D.π)
    (σ : InfiniteVolume.PhaseAugmented.Phase) : AEActualBandData D ι :=
  (B.phaseTranslatedData σ (transpositionAnchorDisplacement σ)).transpose htransData

@[simp] lemma phaseTransposedData_seed
    (htransData : MeasurePreserving transposeEnvironment D.π D.π)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (i : ι) :
    (B.phaseTransposedData htransData σ).seed i =
      swapPoint (B.seed i - ActualBandData.phaseDisplacement σ
        (transpositionAnchorDisplacement σ)) := rfl

@[simp] lemma phaseTransposedData_scale
    (htransData : MeasurePreserving transposeEnvironment D.π D.π)
    (σ : InfiniteVolume.PhaseAugmented.Phase) :
    (B.phaseTransposedData htransData σ).scale = B.scale := rfl

/-- Fixed-centre phase covariance with every seed translation explicit. -/
theorem phaseValue_phaseTransposedData
    (htransData : MeasurePreserving transposeEnvironment D.π D.π)
    (σ : InfiniteVolume.PhaseAugmented.Phase) (x : Lattice) (ω : Environment) :
    (B.phaseTransposedData htransData σ).phaseValue σ x ω =
      -B.phaseValue σ (swapPoint x) (transposeEnvironment ω) := by
  let d := transpositionAnchorDisplacement σ
  let C := B.phaseTranslatedData σ d
  have hd : InfiniteVolume.PhaseAugmented.phaseIncrement d = 0 :=
    phaseIncrement_transpositionAnchorDisplacement σ
  have hR := C.phaseValue_transpose_reanchor htransData σ x ω
  have hT := B.phaseValue_phaseTranslatedData_translate σ d
    (swapPoint x - d) (transposeEnvironment ω)
  rw [hd, add_zero, sub_add_cancel] at hT
  exact hR.trans (congrArg Neg.neg hT)


/-- Transposition of the actual local AE phase-cell face data. -/
theorem phaseCellFaceData_phaseTransposedData {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι)
    (htransData : MeasurePreserving transposeEnvironment D.π D.π)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (θ : GridOffset (squareRect N hN)) (x : Lattice) (ω : Environment) :
    phaseCellFaceData (B.phaseTransposedData htransData σ) σ (squareRect N hN)
        (transposeOffset hN θ) (swapPoint x) ω =
      -transposeFaceHeight hN
        (phaseCellFaceData B σ (squareRect N hN) θ x (transposeEnvironment ω)) := by
  unfold phaseCellFaceData
  let H : Lattice → ℝ := fun y => B.phaseValue σ y (transposeEnvironment ω)
  have hfun : (fun y => (B.phaseTransposedData htransData σ).phaseValue σ y ω) =
      (fun y => -H (swapPoint y)) := by
    funext y
    exact B.phaseValue_phaseTransposedData htransData σ y ω
  rw [hfun]
  change -cellFaceData (squareRect N hN) (transposeOffset hN θ) (swapPoint x)
      (fun y => H (swapPoint y)) = _
  rw [cellFaceData_transpose]

/-- Every positive weighted-cell entry transports under AE transposition. -/
theorem phaseBandCoarse_phaseTransposedData_inner {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι)
    (htransData : MeasurePreserving transposeEnvironment D.π D.π)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset (squareRect N hN))
    (x : Lattice) (ω : Environment) (P Q : Datum2) :
    inner ℝ (pairEquiv transposeDatumAxis P)
      (phaseBandCoarse (B.phaseTransposedData htransData σ) σ (squareRect N hN)
        ν hν (transposeOffset hN θ) (swapPoint x) ω
        (pairEquiv transposeDatumAxis Q)) =
    inner ℝ P (phaseBandCoarse B σ (squareRect N hN) ν hν θ x
      (transposeEnvironment ω) Q) := by
  unfold phaseBandCoarse
  rw [phaseCellFaceData_phaseTransposedData]
  exact SquareIce.CelisoReflection.GridTranspose.coarseOperator_transpose_inner hN ν hν
    (phaseCellFaceData B σ (squareRect N hN) θ x (transposeEnvironment ω)) P Q

/-- Fixed-offset expected covariance. The laws for data and integration differ. -/
theorem integral_phaseBandCoarse_phaseTransposedData_inner
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    (htransData : MeasurePreserving transposeEnvironment D.π D.π)
    {μ : Measure Environment} (htransLaw : MeasurePreserving transposeEnvironment μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset (squareRect N hN))
    (x : Lattice) (P Q : Datum2) :
    (∫ ω, inner ℝ (pairEquiv transposeDatumAxis P)
      (phaseBandCoarse (B.phaseTransposedData htransData σ) σ (squareRect N hN)
        ν hν (transposeOffset hN θ) (swapPoint x) ω
        (pairEquiv transposeDatumAxis Q)) ∂μ) =
    ∫ ω, inner ℝ P (phaseBandCoarse B σ (squareRect N hN) ν hν θ x ω Q) ∂μ := by
  have hcomp := MeasurePreserving.integral_comp'
    (f := CelisoSymmetry.transposeMeasurableEquiv) htransLaw
    (fun ω => inner ℝ P (phaseBandCoarse B σ (squareRect N hN) ν hν θ x ω Q))
  change (∫ ω, inner ℝ P (phaseBandCoarse B σ (squareRect N hN) ν hν θ x
      (transposeEnvironment ω) Q) ∂μ) = _ at hcomp
  calc
    _ = ∫ ω, inner ℝ P (phaseBandCoarse B σ (squareRect N hN) ν hν θ x
        (transposeEnvironment ω) Q) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun ω =>
        phaseBandCoarse_phaseTransposedData_inner B htransData σ hN ν hν θ x ω P Q)
    _ = _ := hcomp

/-- Every bounded continuous scalar test of a fixed-offset entry has the
same expectation under actual AE marked-cell transposition. -/
theorem integral_test_phaseBandCoarse_phaseTransposedData_inner
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    (htransData : MeasurePreserving transposeEnvironment D.π D.π)
    {μ : Measure Environment} (htransLaw : MeasurePreserving transposeEnvironment μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (θ : GridOffset (squareRect N hN))
    (x : Lattice) (P Q : Datum2) (g : ℝ →ᵇ ℝ) :
    (∫ ω, g (inner ℝ (pairEquiv transposeDatumAxis P)
      (phaseBandCoarse (B.phaseTransposedData htransData σ) σ (squareRect N hN)
        ν hν (transposeOffset hN θ) (swapPoint x) ω
        (pairEquiv transposeDatumAxis Q))) ∂μ) =
    ∫ ω, g (inner ℝ P (phaseBandCoarse B σ (squareRect N hN) ν hν θ x ω Q)) ∂μ := by
  have hcomp := MeasurePreserving.integral_comp'
    (f := CelisoSymmetry.transposeMeasurableEquiv) htransLaw
    (fun ω => g (inner ℝ P (phaseBandCoarse B σ (squareRect N hN) ν hν θ x ω Q)))
  change (∫ ω, g (inner ℝ P (phaseBandCoarse B σ (squareRect N hN) ν hν θ x
      (transposeEnvironment ω) Q)) ∂μ) = _ at hcomp
  calc
    _ = ∫ ω, g (inner ℝ P (phaseBandCoarse B σ (squareRect N hN) ν hν θ x
        (transposeEnvironment ω) Q)) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun ω => congrArg (fun r : ℝ => g r)
        (phaseBandCoarse_phaseTransposedData_inner B htransData σ hN ν hν θ x ω P Q))
    _ = _ := hcomp

/-- Uniform-offset phase covariance at the centre. -/
theorem integral_offset_phaseBandCoarse_phaseTransposedData_inner
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    (htransData : MeasurePreserving transposeEnvironment D.π D.π)
    {μ : Measure Environment} (htransLaw : MeasurePreserving transposeEnvironment μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    (∫ θ, ∫ ω, inner ℝ (pairEquiv transposeDatumAxis P)
      (phaseBandCoarse (B.phaseTransposedData htransData σ) σ (squareRect N hN)
        ν hν θ 0 ω (pairEquiv transposeDatumAxis Q)) ∂μ ∂offsetLaw (squareRect N hN)) =
    ∫ θ, ∫ ω, inner ℝ P
      (phaseBandCoarse B σ (squareRect N hN) ν hν θ 0 ω Q)
      ∂μ ∂offsetLaw (squareRect N hN) := by
  letI : NeZero N := ⟨hN.ne'⟩
  letI : Fintype (GridOffset (squareRect N hN)) := by
    change Fintype (ZMod N × ZMod N)
    infer_instance
  let L : GridOffset (squareRect N hN) → ℝ := fun η => ∫ ω,
    inner ℝ (pairEquiv transposeDatumAxis P)
      (phaseBandCoarse (B.phaseTransposedData htransData σ) σ (squareRect N hN)
        ν hν η 0 ω (pairEquiv transposeDatumAxis Q)) ∂μ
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
        integral_phaseBandCoarse_phaseTransposedData_inner B htransData htransLaw
          σ hN ν hν η 0 P Q

/-- Bounded continuous test-observable identity after the literal uniform
offset average. This is stronger than comparison of the linear entry alone. -/
theorem integral_offset_test_phaseBandCoarse_phaseTransposedData_inner
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    (htransData : MeasurePreserving transposeEnvironment D.π D.π)
    {μ : Measure Environment} (htransLaw : MeasurePreserving transposeEnvironment μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) (g : ℝ →ᵇ ℝ) :
    (∫ θ, ∫ ω, g (inner ℝ (pairEquiv transposeDatumAxis P)
      (phaseBandCoarse (B.phaseTransposedData htransData σ) σ (squareRect N hN)
        ν hν θ 0 ω (pairEquiv transposeDatumAxis Q))) ∂μ ∂offsetLaw (squareRect N hN)) =
    ∫ θ, ∫ ω, g (inner ℝ P
      (phaseBandCoarse B σ (squareRect N hN) ν hν θ 0 ω Q))
      ∂μ ∂offsetLaw (squareRect N hN) := by
  letI : NeZero N := ⟨hN.ne'⟩
  letI : Fintype (GridOffset (squareRect N hN)) := by
    change Fintype (ZMod N × ZMod N)
    infer_instance
  let L : GridOffset (squareRect N hN) → ℝ := fun η => ∫ ω, g
    (inner ℝ (pairEquiv transposeDatumAxis P)
      (phaseBandCoarse (B.phaseTransposedData htransData σ) σ (squareRect N hN)
        ν hν η 0 ω (pairEquiv transposeDatumAxis Q))) ∂μ
  let F : GridOffset (squareRect N hN) → ℝ := fun η => ∫ ω, g
    (inner ℝ P (phaseBandCoarse B σ (squareRect N hN) ν hν η 0 ω Q)) ∂μ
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
        integral_test_phaseBandCoarse_phaseTransposedData_inner B htransData htransLaw
          σ hN ν hν η 0 P Q g

/-- Centre-response covariance, stated in the existing AE observable
interface rather than in a four-representative orbit. -/
theorem centreResponse_phaseTransposedData
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    (htransData : MeasurePreserving transposeEnvironment D.π D.π)
    {μ : Measure Environment} (htransLaw : MeasurePreserving transposeEnvironment μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    centreResponse μ (phaseObservable (B.phaseTransposedData htransData σ) σ)
      hN ν hν (pairEquiv transposeDatumAxis P) (pairEquiv transposeDatumAxis Q) =
    centreResponse μ (phaseObservable B σ) hN ν hν P Q := by
  simpa only [centreResponse, ← phaseBandCoarse_eq_observableCoarse] using
    integral_offset_phaseBandCoarse_phaseTransposedData_inner B htransData htransLaw
      σ hN ν hν P Q

@[simp] lemma pairEquiv_transposeDatumAxis_involutive (P : Datum2) :
    pairEquiv transposeDatumAxis (pairEquiv transposeDatumAxis P) = P := by
  apply pair_ext <;>
    apply (WithLp.ext_iff 2).mpr <;>
    funext i <;> fin_cases i <;> rfl

/-- Exact missing-input criterion for same-marked-cell isotropy. Equality of
all original and transposed marked responses is equivalent to axis covariance
of the original response. Neither side is assumed here. -/
theorem sameMarked_response_iff_original_transpose_covariance
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    (htransData : MeasurePreserving transposeEnvironment D.π D.π)
    {μ : Measure Environment} (htransLaw : MeasurePreserving transposeEnvironment μ μ)
    (σ : InfiniteVolume.PhaseAugmented.Phase) {N : ℕ} (hN : 0 < N)
    (ν : ℝ) (hν : 0 < ν) :
    (∀ P Q : Datum2,
      centreResponse μ (phaseObservable (B.phaseTransposedData htransData σ) σ)
        hN ν hν P Q = centreResponse μ (phaseObservable B σ) hN ν hν P Q) ↔
    (∀ P Q : Datum2,
      centreResponse μ (phaseObservable B σ) hN ν hν
        (pairEquiv transposeDatumAxis P) (pairEquiv transposeDatumAxis Q) =
      centreResponse μ (phaseObservable B σ) hN ν hν P Q) := by
  constructor
  · intro hsame P Q
    exact (hsame (pairEquiv transposeDatumAxis P) (pairEquiv transposeDatumAxis Q)).symm.trans
      (centreResponse_phaseTransposedData B htransData htransLaw σ hN ν hν P Q)
  · intro hiso P Q
    have hT := centreResponse_phaseTransposedData B htransData htransLaw σ hN ν hν
      (pairEquiv transposeDatumAxis P) (pairEquiv transposeDatumAxis Q)
    simp only [pairEquiv_transposeDatumAxis_involutive] at hT
    exact hT.trans (hiso P Q)

end
end SquareIce.ComponentBandBridge.AEActualBandData
