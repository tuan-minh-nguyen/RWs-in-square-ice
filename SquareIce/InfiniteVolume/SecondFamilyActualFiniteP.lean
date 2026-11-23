import SquareIce.Analysis.SecondFamilyRawLp
import SquareIce.InfiniteVolume.MassiveStreamGradientCoefficients
import SquareIce.InfiniteVolume.GeneralPPhaseConvolutionTransference
import SquareIce.InfiniteVolume.MassiveB2A1UntruncatedLp
import SquareIce.InfiniteVolume.FirstDiagonalFinitePPhaseRows

/-!
# Actual scalar stream-corrector finite-`p` estimates

The new raw second-family estimates are transferred to the literal untruncated
phase correctors. The dictionary contains the spatial reflection used by the
actual representation; it is not an identification of raw and phase actions.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.SecondFamilyActualFiniteP

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open SquareIce.MassiveMultiplier
open SquareIce.MassiveMultiplier.SecondFamilyRawLp
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePRows
open SquareIce.Transverse DiscreteMikhlin

noncomputable section

/-- Nonnegativity of the literal scalar-corrector constant. -/
lemma scalarCorrectorConstant_nonneg (μ : ℝ) :
    0 ≤ (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ := by positivity

/-- The raw strong constant as a nonnegative real, for generic transference. -/
noncomputable def scalarCorrectorConstant (μ : ℝ) : ℝ≥0 :=
  ⟨(8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹, scalarCorrectorConstant_nonneg μ⟩

@[simp] lemma coe_scalarCorrectorConstant (μ : ℝ) :
    (scalarCorrectorConstant μ : ℝ) =
      (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ := rfl

/-- The new first raw estimate, with its constant packaged as `ℝ≥0`. -/
theorem hasStrongType_correctorOne_nnreal (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] {μ : ℝ} (hμ : 0 < μ) :
    HasStrongType
      (kernelConvolution (DiscreteMikhlin.periodicKernel2 (periodicA1OverDen μ)))
      p p Measure.count Measure.count (scalarCorrectorConstant μ : ℝ≥0∞) := by
  have h := hasStrongType_correctorOne (p : ℝ≥0∞) hμ
  rw [ENNReal.ofReal_eq_coe_nnreal (scalarCorrectorConstant_nonneg μ)] at h
  exact h

/-- The new second raw estimate, with its constant packaged as `ℝ≥0`. -/
theorem hasStrongType_correctorTwo_nnreal (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] {μ : ℝ} (hμ : 0 < μ) :
    HasStrongType
      (kernelConvolution (DiscreteMikhlin.periodicKernel2 (periodicA2OverDen μ)))
      p p Measure.count Measure.count (scalarCorrectorConstant μ : ℝ≥0∞) := by
  have h := hasStrongType_correctorTwo (p : ℝ≥0∞) hμ
  rw [ENNReal.ofReal_eq_coe_nnreal (scalarCorrectorConstant_nonneg μ)] at h
  exact h

/-- Exact raw dictionary for the literal first reflected lattice corrector. -/
lemma correctorOneKernel_reindex (μ : ℝ) (n : TwoIndex) :
    correctorOneKernel μ (finTwoArrowEquiv ℤ n) =
      (1 : ℂ) * DiscreteMikhlin.periodicKernel2 (periodicA1OverDen μ) (-(n - 0)) := by
  change DiscreteMikhlin.periodicKernel2 (periodicA1OverDen μ)
    ((finTwoArrowEquiv ℤ).symm (-(finTwoArrowEquiv ℤ n))) = _
  simp
  have hneg : (-n : TwoIndex) = ![-n 0, -n 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hneg]

/-- Exact raw dictionary for the literal second reflected lattice corrector. -/
lemma correctorTwoKernel_reindex (μ : ℝ) (n : TwoIndex) :
    correctorTwoKernel μ (finTwoArrowEquiv ℤ n) =
      (1 : ℂ) * DiscreteMikhlin.periodicKernel2 (periodicA2OverDen μ) (-(n - 0)) := by
  change DiscreteMikhlin.periodicKernel2 (periodicA2OverDen μ)
    ((finTwoArrowEquiv ℤ).symm (-(finTwoArrowEquiv ℤ n))) = _
  simp
  have hneg : (-n : TwoIndex) = ![-n 0, -n 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hneg]

/-- Actual first lattice convolution, obtained by untruncated phase transfer. -/
theorem norm_convolution_correctorOne_le (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : p ≠ 0) {μ : ℝ} (hμ : 0 < μ) :
    ‖convolutionOperator D (p : ℝ≥0∞) (correctorOneKernel μ)‖ ≤
      scalarCorrectorConstant μ := by
  have h := norm_phaseRow_of_scaledReflectedRaw D p hp
    (summable_reflectA1 hμ) (hasStrongType_correctorOne_nnreal p hμ)
    (1 : ℂ) (0 : TwoIndex) (correctorOneKernel_reindex μ)
  simpa using h

/-- Actual second lattice convolution, obtained by untruncated phase transfer. -/
theorem norm_convolution_correctorTwo_le (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : p ≠ 0) {μ : ℝ} (hμ : 0 < μ) :
    ‖convolutionOperator D (p : ℝ≥0∞) (correctorTwoKernel μ)‖ ≤
      scalarCorrectorConstant μ := by
  have h := norm_phaseRow_of_scaledReflectedRaw D p hp
    (summable_reflectA2 hμ) (hasStrongType_correctorTwo_nnreal p hμ)
    (1 : ℂ) (0 : TwoIndex) (correctorTwoKernel_reindex μ)
  simpa using h

/-- Continuous-operator `eq:mul2` for the actual first phase corrector. -/
theorem norm_streamCorrectorOne_operator_le (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : p ≠ 0) {μ : ℝ} (hμ : 0 < μ) :
    ‖streamCorrectorOne D (p : ℝ≥0∞) μ‖ ≤ scalarCorrectorConstant μ := by
  rw [streamCorrectorOne_eq_reflectA1_convolution D _ hμ]
  exact norm_convolution_correctorOne_le D p hp hμ

/-- Continuous-operator `eq:mul2` for the actual second phase corrector. -/
theorem norm_streamCorrectorTwo_operator_le (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : p ≠ 0) {μ : ℝ} (hμ : 0 < μ) :
    ‖streamCorrectorTwo D (p : ℝ≥0∞) μ‖ ≤ scalarCorrectorConstant μ := by
  rw [streamCorrectorTwo_eq_reflectA2_convolution D _ hμ]
  exact norm_convolution_correctorTwo_le D p hp hμ

/-- Actual first-corrector application estimate at the literal normalization. -/
theorem norm_streamCorrectorOne_apply_le_of_raw (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : p ≠ 0) {μ : ℝ} (hμ : 0 < μ)
    (ψ : Lp ℂ (p : ℝ≥0∞) (law D)) :
    ‖streamCorrectorOne D (p : ℝ≥0∞) μ ψ‖ ≤
      ((8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹) * ‖ψ‖ := by
  exact (streamCorrectorOne D (p : ℝ≥0∞) μ).le_of_opNorm_le
    (norm_streamCorrectorOne_operator_le D p hp hμ) ψ

/-- Actual second-corrector application estimate at the literal normalization. -/
theorem norm_streamCorrectorTwo_apply_le_of_raw (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : p ≠ 0) {μ : ℝ} (hμ : 0 < μ)
    (ψ : Lp ℂ (p : ℝ≥0∞) (law D)) :
    ‖streamCorrectorTwo D (p : ℝ≥0∞) μ ψ‖ ≤
      ((8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹) * ‖ψ‖ := by
  exact (streamCorrectorTwo D (p : ℝ≥0∞) μ).le_of_opNorm_le
    (norm_streamCorrectorTwo_operator_le D p hp hμ) ψ

/-- Real-part postcomposition on the actual phase `Lp` space. -/
noncomputable def realPartLp (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p (law D) →L[ℝ] Lp ℝ p (law D) :=
  Complex.reCLM.compLpL p (law D)

/-- Imaginary-part postcomposition on the actual phase `Lp` space. -/
noncomputable def imaginaryPartLp (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p (law D) →L[ℝ] Lp ℝ p (law D) :=
  Complex.imCLM.compLpL p (law D)

lemma norm_reCLM_le : ‖Complex.reCLM‖ ≤ 1 := by
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

lemma norm_imCLM_le : ‖Complex.imCLM‖ ≤ 1 := by
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

lemma norm_realPartLp_le (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖realPartLp D p‖ ≤ 1 :=
  (ContinuousLinearMap.norm_compLpL_le Complex.reCLM).trans norm_reCLM_le

lemma norm_imaginaryPartLp_le (D : StationaryModel) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖imaginaryPartLp D p‖ ≤ 1 :=
  (ContinuousLinearMap.norm_compLpL_le Complex.imCLM).trans norm_imCLM_le

/-- Real output component of the actual first scalar stream corrector. -/
noncomputable def streamCorrectorOneRealPart (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (μ : ℝ) : Lp ℂ p (law D) →L[ℝ] Lp ℝ p (law D) :=
  (realPartLp D p).comp ((streamCorrectorOne D p μ).restrictScalars ℝ)

/-- Imaginary output component of the actual first scalar stream corrector. -/
noncomputable def streamCorrectorOneImaginaryPart (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (μ : ℝ) : Lp ℂ p (law D) →L[ℝ] Lp ℝ p (law D) :=
  (imaginaryPartLp D p).comp ((streamCorrectorOne D p μ).restrictScalars ℝ)

/-- Real output component of the actual second scalar stream corrector. -/
noncomputable def streamCorrectorTwoRealPart (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (μ : ℝ) : Lp ℂ p (law D) →L[ℝ] Lp ℝ p (law D) :=
  (realPartLp D p).comp ((streamCorrectorTwo D p μ).restrictScalars ℝ)

/-- Imaginary output component of the actual second scalar stream corrector. -/
noncomputable def streamCorrectorTwoImaginaryPart (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (μ : ℝ) : Lp ℂ p (law D) →L[ℝ] Lp ℝ p (law D) :=
  (imaginaryPartLp D p).comp ((streamCorrectorTwo D p μ).restrictScalars ℝ)

/-- The real part of the first actual corrector has the same norm budget. -/
theorem norm_streamCorrectorOneRealPart_le (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : p ≠ 0) {μ : ℝ} (hμ : 0 < μ) :
    ‖streamCorrectorOneRealPart D (p : ℝ≥0∞) μ‖ ≤ scalarCorrectorConstant μ := by
  unfold streamCorrectorOneRealPart
  calc
    ‖(realPartLp D (p : ℝ≥0∞)).comp
        ((streamCorrectorOne D (p : ℝ≥0∞) μ).restrictScalars ℝ)‖ ≤
        ‖realPartLp D (p : ℝ≥0∞)‖ *
          ‖((streamCorrectorOne D (p : ℝ≥0∞) μ).restrictScalars ℝ)‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖realPartLp D (p : ℝ≥0∞)‖ * ‖streamCorrectorOne D (p : ℝ≥0∞) μ‖ := by
      rw [ContinuousLinearMap.norm_restrictScalars]
    _ ≤ 1 * scalarCorrectorConstant μ := mul_le_mul
      (norm_realPartLp_le D _) (norm_streamCorrectorOne_operator_le D p hp hμ)
      (norm_nonneg _) zero_le_one
    _ = scalarCorrectorConstant μ := one_mul _

/-- The imaginary part of the first actual corrector has the same norm budget. -/
theorem norm_streamCorrectorOneImaginaryPart_le (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : p ≠ 0) {μ : ℝ} (hμ : 0 < μ) :
    ‖streamCorrectorOneImaginaryPart D (p : ℝ≥0∞) μ‖ ≤ scalarCorrectorConstant μ := by
  unfold streamCorrectorOneImaginaryPart
  calc
    ‖(imaginaryPartLp D (p : ℝ≥0∞)).comp
        ((streamCorrectorOne D (p : ℝ≥0∞) μ).restrictScalars ℝ)‖ ≤
        ‖imaginaryPartLp D (p : ℝ≥0∞)‖ *
          ‖((streamCorrectorOne D (p : ℝ≥0∞) μ).restrictScalars ℝ)‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖imaginaryPartLp D (p : ℝ≥0∞)‖ * ‖streamCorrectorOne D (p : ℝ≥0∞) μ‖ := by
      rw [ContinuousLinearMap.norm_restrictScalars]
    _ ≤ 1 * scalarCorrectorConstant μ := mul_le_mul
      (norm_imaginaryPartLp_le D _) (norm_streamCorrectorOne_operator_le D p hp hμ)
      (norm_nonneg _) zero_le_one
    _ = scalarCorrectorConstant μ := one_mul _

/-- The real part of the second actual corrector has the same norm budget. -/
theorem norm_streamCorrectorTwoRealPart_le (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : p ≠ 0) {μ : ℝ} (hμ : 0 < μ) :
    ‖streamCorrectorTwoRealPart D (p : ℝ≥0∞) μ‖ ≤ scalarCorrectorConstant μ := by
  unfold streamCorrectorTwoRealPart
  calc
    ‖(realPartLp D (p : ℝ≥0∞)).comp
        ((streamCorrectorTwo D (p : ℝ≥0∞) μ).restrictScalars ℝ)‖ ≤
        ‖realPartLp D (p : ℝ≥0∞)‖ *
          ‖((streamCorrectorTwo D (p : ℝ≥0∞) μ).restrictScalars ℝ)‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖realPartLp D (p : ℝ≥0∞)‖ * ‖streamCorrectorTwo D (p : ℝ≥0∞) μ‖ := by
      rw [ContinuousLinearMap.norm_restrictScalars]
    _ ≤ 1 * scalarCorrectorConstant μ := mul_le_mul
      (norm_realPartLp_le D _) (norm_streamCorrectorTwo_operator_le D p hp hμ)
      (norm_nonneg _) zero_le_one
    _ = scalarCorrectorConstant μ := one_mul _

/-- The imaginary part of the second actual corrector has the same norm budget. -/
theorem norm_streamCorrectorTwoImaginaryPart_le (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : p ≠ 0) {μ : ℝ} (hμ : 0 < μ) :
    ‖streamCorrectorTwoImaginaryPart D (p : ℝ≥0∞) μ‖ ≤ scalarCorrectorConstant μ := by
  unfold streamCorrectorTwoImaginaryPart
  calc
    ‖(imaginaryPartLp D (p : ℝ≥0∞)).comp
        ((streamCorrectorTwo D (p : ℝ≥0∞) μ).restrictScalars ℝ)‖ ≤
        ‖imaginaryPartLp D (p : ℝ≥0∞)‖ *
          ‖((streamCorrectorTwo D (p : ℝ≥0∞) μ).restrictScalars ℝ)‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖imaginaryPartLp D (p : ℝ≥0∞)‖ * ‖streamCorrectorTwo D (p : ℝ≥0∞) μ‖ := by
      rw [ContinuousLinearMap.norm_restrictScalars]
    _ ≤ 1 * scalarCorrectorConstant μ := mul_le_mul
      (norm_imaginaryPartLp_le D _) (norm_streamCorrectorTwo_operator_le D p hp hμ)
      (norm_nonneg _) zero_le_one
    _ = scalarCorrectorConstant μ := one_mul _

/-- Application form of the real-component first-corrector estimate. -/
theorem norm_streamCorrectorOneRealPart_apply_le (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : p ≠ 0) {μ : ℝ} (hμ : 0 < μ)
    (ψ : Lp ℂ (p : ℝ≥0∞) (law D)) :
    ‖streamCorrectorOneRealPart D (p : ℝ≥0∞) μ ψ‖ ≤
      ((8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹) * ‖ψ‖ :=
  (streamCorrectorOneRealPart D (p : ℝ≥0∞) μ).le_of_opNorm_le
    (norm_streamCorrectorOneRealPart_le D p hp hμ) ψ

/-- Application form of the imaginary-component first-corrector estimate. -/
theorem norm_streamCorrectorOneImaginaryPart_apply_le (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : p ≠ 0) {μ : ℝ} (hμ : 0 < μ)
    (ψ : Lp ℂ (p : ℝ≥0∞) (law D)) :
    ‖streamCorrectorOneImaginaryPart D (p : ℝ≥0∞) μ ψ‖ ≤
      ((8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹) * ‖ψ‖ :=
  (streamCorrectorOneImaginaryPart D (p : ℝ≥0∞) μ).le_of_opNorm_le
    (norm_streamCorrectorOneImaginaryPart_le D p hp hμ) ψ

/-- Application form of the real-component second-corrector estimate. -/
theorem norm_streamCorrectorTwoRealPart_apply_le (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : p ≠ 0) {μ : ℝ} (hμ : 0 < μ)
    (ψ : Lp ℂ (p : ℝ≥0∞) (law D)) :
    ‖streamCorrectorTwoRealPart D (p : ℝ≥0∞) μ ψ‖ ≤
      ((8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹) * ‖ψ‖ :=
  (streamCorrectorTwoRealPart D (p : ℝ≥0∞) μ).le_of_opNorm_le
    (norm_streamCorrectorTwoRealPart_le D p hp hμ) ψ

/-- Application form of the imaginary-component second-corrector estimate. -/
theorem norm_streamCorrectorTwoImaginaryPart_apply_le (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : p ≠ 0) {μ : ℝ} (hμ : 0 < μ)
    (ψ : Lp ℂ (p : ℝ≥0∞) (law D)) :
    ‖streamCorrectorTwoImaginaryPart D (p : ℝ≥0∞) μ ψ‖ ≤
      ((8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹) * ‖ψ‖ :=
  (streamCorrectorTwoImaginaryPart D (p : ℝ≥0∞) μ).le_of_opNorm_le
    (norm_streamCorrectorTwoImaginaryPart_le D p hp hμ) ψ

/-- The first real-component operator is genuine pointwise real part a.e. -/
theorem coeFn_streamCorrectorOneRealPart (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (μ : ℝ) (ψ : Lp ℂ p (law D)) :
    (streamCorrectorOneRealPart D p μ ψ : Ω → ℝ) =ᵐ[law D]
      fun x => (streamCorrectorOne D p μ ψ x).re := by
  exact Complex.reCLM.coeFn_compLpL (streamCorrectorOne D p μ ψ)

/-- The first imaginary-component operator is genuine pointwise imaginary part a.e. -/
theorem coeFn_streamCorrectorOneImaginaryPart (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (μ : ℝ) (ψ : Lp ℂ p (law D)) :
    (streamCorrectorOneImaginaryPart D p μ ψ : Ω → ℝ) =ᵐ[law D]
      fun x => (streamCorrectorOne D p μ ψ x).im := by
  exact Complex.imCLM.coeFn_compLpL (streamCorrectorOne D p μ ψ)

/-- The second real-component operator is genuine pointwise real part a.e. -/
theorem coeFn_streamCorrectorTwoRealPart (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (μ : ℝ) (ψ : Lp ℂ p (law D)) :
    (streamCorrectorTwoRealPart D p μ ψ : Ω → ℝ) =ᵐ[law D]
      fun x => (streamCorrectorTwo D p μ ψ x).re := by
  exact Complex.reCLM.coeFn_compLpL (streamCorrectorTwo D p μ ψ)

/-- The second imaginary-component operator is genuine pointwise imaginary part a.e. -/
theorem coeFn_streamCorrectorTwoImaginaryPart (D : StationaryModel) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (μ : ℝ) (ψ : Lp ℂ p (law D)) :
    (streamCorrectorTwoImaginaryPart D p μ ψ : Ω → ℝ) =ᵐ[law D]
      fun x => (streamCorrectorTwo D p μ ψ x).im := by
  exact Complex.imCLM.coeFn_compLpL (streamCorrectorTwo D p μ ψ)

/-- Paper-range continuous-operator bound for the first actual corrector. -/
theorem norm_streamCorrectorOne_operator_le_of_one_lt (D : StationaryModel)
    (p : ℝ≥0) (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ) :
    letI : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by exact_mod_cast hp.le⟩
    ‖streamCorrectorOne D (p : ℝ≥0∞) μ‖ ≤
      (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ := by
  letI : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by exact_mod_cast hp.le⟩
  exact norm_streamCorrectorOne_operator_le D p (by positivity) hμ

/-- Paper-range continuous-operator bound for the second actual corrector. -/
theorem norm_streamCorrectorTwo_operator_le_of_one_lt (D : StationaryModel)
    (p : ℝ≥0) (hp : 1 < p) {μ : ℝ} (hμ : 0 < μ) :
    letI : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by exact_mod_cast hp.le⟩
    ‖streamCorrectorTwo D (p : ℝ≥0∞) μ‖ ≤
      (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ := by
  letI : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by exact_mod_cast hp.le⟩
  exact norm_streamCorrectorTwo_operator_le D p (by positivity) hμ

end

end SquareIce.InfiniteVolume.PhaseAugmented.SecondFamilyActualFiniteP
