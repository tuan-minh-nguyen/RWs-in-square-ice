import SquareIce.Analysis.RawConvolutionYoung
import SquareIce.Analysis.SecondFamilyUniformHeatKernel

/-!
# Raw finite-`p` entries for the second massive multiplier family

This module concerns the literal scalar Fourier kernels on `ℤ²`, not the
four-face gradient matrix. For every `1 ≤ p`, the kernels define continuous
operators on raw counting-measure `Lp`, by absolutely convergent translated
vector series. Their representatives are exactly the untruncated lattice
convolutions; no finite cutoff is left in the statements.

For `√μ Aᵢ/(μ+Λ)` the strong-`(p,p)` constant is at most `8√π`, uniformly in
`μ > 0`. For the unscaled scalar corrector entries `Aᵢ/(μ+Λ)` we state the
same estimates with the explicit normalization
`(8√π) * (√μ)⁻¹`. These are raw scalar entries only. They are neither a new
proof of the stationary phase-corrector theorem nor a four-row `eq:mul1`
statement. The proof uses the already verified heat-kernel `ℓ¹` budgets and
raw Young convolution; no `64 / μ` estimate or `L²` argument is used.
-/

open scoped BigOperators ENNReal

open MeasureTheory

namespace SquareIce.MassiveMultiplier.SecondFamilyRawLp

open SquareIce.Transference.Untruncated
open SquareIce.MassiveMultiplier.SecondFamilyUniformHeatKernel

noncomputable section

/-- The raw operator for the literal first matrix kernel
`periodicSecondSymbol1Kernel`, namely `√μ A₁/(μ+Λ)`. -/
noncomputable def secondFamilyOneOperator (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : ℝ) :
    RawLp p →L[ℂ] RawLp p :=
  rawConvolutionOperator p (periodicSecondSymbol1Kernel μ)

/-- The raw operator for the literal second matrix kernel
`periodicSecondSymbol2Kernel`, namely `√μ A₂/(μ+Λ)`. -/
noncomputable def secondFamilyTwoOperator (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : ℝ) :
    RawLp p →L[ℂ] RawLp p :=
  rawConvolutionOperator p (periodicSecondSymbol2Kernel μ)

/-- The unscaled raw scalar-corrector entry `A₁/(μ+Λ)`. -/
noncomputable def correctorOneOperator (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : ℝ) :
    RawLp p →L[ℂ] RawLp p :=
  rawConvolutionOperator p (DiscreteMikhlin.periodicKernel2 (periodicA1OverDen μ))

/-- The unscaled raw scalar-corrector entry `A₂/(μ+Λ)`. -/
noncomputable def correctorTwoOperator (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : ℝ) :
    RawLp p →L[ℂ] RawLp p :=
  rawConvolutionOperator p (DiscreteMikhlin.periodicKernel2 (periodicA2OverDen μ))

/-- Scalar multiplication commutes with the raw translated-vector operator
sum, without a cutoff or an additional summability hypothesis. -/
lemma rawConvolutionOperator_const_mul (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (c : ℂ) (K : TwoIndex → ℂ) :
    rawConvolutionOperator p (fun z => c * K z) = c • rawConvolutionOperator p K := by
  change (∑' z, (c * K z) • (rawTranslateLp p z).toContinuousLinearMap) =
    c • ∑' z, K z • (rawTranslateLp p z).toContinuousLinearMap
  rw [← tsum_const_smul'']
  apply tsum_congr
  intro z
  rw [mul_smul]

/-- The literal first matrix kernel is exactly `√μ` times the first unscaled
corrector kernel. -/
theorem periodicSecondSymbol1Kernel_eq_sqrt_mul_corrector
    {μ : ℝ} (hμ : 0 < μ) (n : TwoIndex) :
    periodicSecondSymbol1Kernel μ n = (Real.sqrt μ : ℂ) *
      DiscreteMikhlin.periodicKernel2 (periodicA1OverDen μ) n := by
  rw [periodicSecondSymbol1Kernel_eq_periodicKernel2 hμ]
  have hfun : periodicSecondSymbol1 μ = fun x y =>
      (Real.sqrt μ : ℂ) * periodicA1OverDen μ x y := by
    funext x y
    exact periodicSecondSymbol1_eq_sqrt_mul μ x y
  rw [hfun, periodicKernel2_const_mul]

/-- The literal second matrix kernel is exactly `√μ` times the second
unscaled corrector kernel. -/
theorem periodicSecondSymbol2Kernel_eq_sqrt_mul_corrector
    {μ : ℝ} (hμ : 0 < μ) (n : TwoIndex) :
    periodicSecondSymbol2Kernel μ n = (Real.sqrt μ : ℂ) *
      DiscreteMikhlin.periodicKernel2 (periodicA2OverDen μ) n := by
  rw [periodicSecondSymbol2Kernel_eq_periodicKernel2 hμ]
  have hfun : periodicSecondSymbol2 μ = fun x y =>
      (Real.sqrt μ : ℂ) * periodicA2OverDen μ x y := by
    funext x y
    exact periodicSecondSymbol2_eq_sqrt_mul μ x y
  rw [hfun, periodicKernel2_const_mul]

/-- Exact operator-level normalization for the first scalar entry. -/
theorem secondFamilyOneOperator_eq_sqrt_smul_corrector
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) :
    secondFamilyOneOperator p μ = (Real.sqrt μ : ℂ) • correctorOneOperator p μ := by
  change rawConvolutionOperator p (periodicSecondSymbol1Kernel μ) =
    (Real.sqrt μ : ℂ) • rawConvolutionOperator p
      (DiscreteMikhlin.periodicKernel2 (periodicA1OverDen μ))
  have hK : periodicSecondSymbol1Kernel μ = fun n => (Real.sqrt μ : ℂ) *
      DiscreteMikhlin.periodicKernel2 (periodicA1OverDen μ) n := by
    funext n
    exact periodicSecondSymbol1Kernel_eq_sqrt_mul_corrector hμ n
  rw [hK]
  exact rawConvolutionOperator_const_mul p (Real.sqrt μ : ℂ) _

/-- Exact operator-level normalization for the second scalar entry. -/
theorem secondFamilyTwoOperator_eq_sqrt_smul_corrector
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) :
    secondFamilyTwoOperator p μ = (Real.sqrt μ : ℂ) • correctorTwoOperator p μ := by
  change rawConvolutionOperator p (periodicSecondSymbol2Kernel μ) =
    (Real.sqrt μ : ℂ) • rawConvolutionOperator p
      (DiscreteMikhlin.periodicKernel2 (periodicA2OverDen μ))
  have hK : periodicSecondSymbol2Kernel μ = fun n => (Real.sqrt μ : ℂ) *
      DiscreteMikhlin.periodicKernel2 (periodicA2OverDen μ) n := by
    funext n
    exact periodicSecondSymbol2Kernel_eq_sqrt_mul_corrector hμ n
  rw [hK]
  exact rawConvolutionOperator_const_mul p (Real.sqrt μ : ℂ) _

lemma tsum_norm_periodicSecondSymbol1Kernel_le {μ : ℝ} (hμ : 0 < μ) :
    (∑' n, ‖periodicSecondSymbol1Kernel μ n‖) ≤ 8 * Real.sqrt Real.pi := by
  calc
    (∑' n, ‖periodicSecondSymbol1Kernel μ n‖) =
        ∑' n, ‖DiscreteMikhlin.periodicKernel2 (periodicSecondSymbol1 μ) n‖ := by
      apply tsum_congr
      intro n
      rw [periodicSecondSymbol1Kernel_eq_periodicKernel2 hμ]
    _ ≤ 8 * Real.sqrt Real.pi :=
      tsum_norm_periodicKernel2_periodicSecondSymbol1_le hμ

lemma tsum_norm_periodicSecondSymbol2Kernel_le {μ : ℝ} (hμ : 0 < μ) :
    (∑' n, ‖periodicSecondSymbol2Kernel μ n‖) ≤ 8 * Real.sqrt Real.pi := by
  calc
    (∑' n, ‖periodicSecondSymbol2Kernel μ n‖) =
        ∑' n, ‖DiscreteMikhlin.periodicKernel2 (periodicSecondSymbol2 μ) n‖ := by
      apply tsum_congr
      intro n
      rw [periodicSecondSymbol2Kernel_eq_periodicKernel2 hμ]
    _ ≤ 8 * Real.sqrt Real.pi :=
      tsum_norm_periodicKernel2_periodicSecondSymbol2_le hμ

/-- Mass-uniform raw operator-norm bound for `√μ A₁/(μ+Λ)`. -/
theorem norm_secondFamilyOneOperator_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ) :
    ‖secondFamilyOneOperator p μ‖ ≤ 8 * Real.sqrt Real.pi := by
  calc
    ‖secondFamilyOneOperator p μ‖ ≤ ∑' n, ‖periodicSecondSymbol1Kernel μ n‖ :=
      norm_rawConvolutionOperator_le p (summable_periodicSecondSymbol1Kernel hμ)
    _ ≤ 8 * Real.sqrt Real.pi := tsum_norm_periodicSecondSymbol1Kernel_le hμ

/-- Mass-uniform raw operator-norm bound for `√μ A₂/(μ+Λ)`. -/
theorem norm_secondFamilyTwoOperator_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ) :
    ‖secondFamilyTwoOperator p μ‖ ≤ 8 * Real.sqrt Real.pi := by
  calc
    ‖secondFamilyTwoOperator p μ‖ ≤ ∑' n, ‖periodicSecondSymbol2Kernel μ n‖ :=
      norm_rawConvolutionOperator_le p (summable_periodicSecondSymbol2Kernel hμ)
    _ ≤ 8 * Real.sqrt Real.pi := tsum_norm_periodicSecondSymbol2Kernel_le hμ

/-- Application form of the first mass-uniform raw finite-`p` estimate. -/
theorem norm_secondFamilyOneOperator_apply_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ) (v : RawLp p) :
    ‖secondFamilyOneOperator p μ v‖ ≤ (8 * Real.sqrt Real.pi) * ‖v‖ :=
  (secondFamilyOneOperator p μ).le_of_opNorm_le
    (norm_secondFamilyOneOperator_le p hμ) v

/-- Application form of the second mass-uniform raw finite-`p` estimate. -/
theorem norm_secondFamilyTwoOperator_apply_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ) (v : RawLp p) :
    ‖secondFamilyTwoOperator p μ v‖ ≤ (8 * Real.sqrt Real.pi) * ‖v‖ :=
  (secondFamilyTwoOperator p μ).le_of_opNorm_le
    (norm_secondFamilyTwoOperator_le p hμ) v

/-- The first raw operator is exactly untruncated convolution by its literal
Fourier matrix kernel. Counting measure has no nontrivial null sets, so the
representative identity is pointwise, not merely almost everywhere. -/
theorem secondFamilyOneOperator_apply_eq_kernelConvolution
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) (v : RawLp p) :
    (secondFamilyOneOperator p μ v : TwoIndex → ℂ) =
      kernelConvolution (periodicSecondSymbol1Kernel μ) (fun n => v n) := by
  funext n
  exact (Measure.ae_count_iff.mp
    (coeFn_rawConvolutionOperator p (summable_periodicSecondSymbol1Kernel hμ) v)) n

/-- The second raw operator is exactly untruncated convolution by its literal
Fourier matrix kernel. -/
theorem secondFamilyTwoOperator_apply_eq_kernelConvolution
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) (v : RawLp p) :
    (secondFamilyTwoOperator p μ v : TwoIndex → ℂ) =
      kernelConvolution (periodicSecondSymbol2Kernel μ) (fun n => v n) := by
  funext n
  exact (Measure.ae_count_iff.mp
    (coeFn_rawConvolutionOperator p (summable_periodicSecondSymbol2Kernel hμ) v)) n

/-- Raw strong type `(p,p)` of the literal `√μ A₁/(μ+Λ)` convolution, with a
mass-uniform real constant converted to `ℝ≥0∞`. -/
theorem hasStrongType_secondFamilyOne (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ) :
    HasStrongType (kernelConvolution (periodicSecondSymbol1Kernel μ)) p p
      Measure.count Measure.count (ENNReal.ofReal (8 * Real.sqrt Real.pi)) := by
  intro f hf
  have h := hasStrongType_kernelConvolution_of_summable p
    (summable_periodicSecondSymbol1Kernel hμ) f hf
  refine ⟨h.1, h.2.trans ?_⟩
  exact mul_le_mul_left
    (ENNReal.ofReal_le_ofReal (tsum_norm_periodicSecondSymbol1Kernel_le hμ)) _

/-- Raw strong type `(p,p)` of the literal `√μ A₂/(μ+Λ)` convolution. -/
theorem hasStrongType_secondFamilyTwo (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ) :
    HasStrongType (kernelConvolution (periodicSecondSymbol2Kernel μ)) p p
      Measure.count Measure.count (ENNReal.ofReal (8 * Real.sqrt Real.pi)) := by
  intro f hf
  have h := hasStrongType_kernelConvolution_of_summable p
    (summable_periodicSecondSymbol2Kernel hμ) f hf
  refine ⟨h.1, h.2.trans ?_⟩
  exact mul_le_mul_left
    (ENNReal.ofReal_le_ofReal (tsum_norm_periodicSecondSymbol2Kernel_le hμ)) _

/-- Explicit off-`L²` specialization: raw strong type `(4,4)` for the first
member, with no interpolation hypothesis. -/
theorem hasStrongType_four_secondFamilyOne {μ : ℝ} (hμ : 0 < μ) :
    HasStrongType (kernelConvolution (periodicSecondSymbol1Kernel μ)) 4 4
      Measure.count Measure.count (ENNReal.ofReal (8 * Real.sqrt Real.pi)) := by
  let _ : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  exact hasStrongType_secondFamilyOne 4 hμ

/-- Exact conversion of the heat-kernel mass factor to the requested
`μ^(-1/2)` normalization. -/
lemma eight_sqrt_pi_div_eq_normalized {μ : ℝ} (hμ : 0 < μ) :
    8 * Real.sqrt (Real.pi / μ) = (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ := by
  rw [← sqrt_mul_eight_sqrt_pi_div hμ]
  calc
    8 * Real.sqrt (Real.pi / μ) = (8 * Real.sqrt (Real.pi / μ)) * 1 :=
      (mul_one _).symm
    _ = (8 * Real.sqrt (Real.pi / μ)) * (Real.sqrt μ * (Real.sqrt μ)⁻¹) := by
      rw [mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 hμ)]
    _ = (Real.sqrt μ * (8 * Real.sqrt (Real.pi / μ))) * (Real.sqrt μ)⁻¹ := by
      ring

/-- Raw unscaled scalar-corrector norm, with explicit `μ^(-1/2)` factor. -/
theorem norm_correctorOneOperator_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ) :
    ‖correctorOneOperator p μ‖ ≤
      (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ := by
  rw [← eight_sqrt_pi_div_eq_normalized hμ]
  exact (norm_rawConvolutionOperator_le p
    (summable_periodicKernel2_periodicA1OverDen hμ)).trans
      (tsum_norm_periodicKernel2_periodicA1OverDen_le hμ)

/-- Raw unscaled scalar-corrector norm, second coordinate, with explicit
`μ^(-1/2)` factor. -/
theorem norm_correctorTwoOperator_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ) :
    ‖correctorTwoOperator p μ‖ ≤
      (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ := by
  rw [← eight_sqrt_pi_div_eq_normalized hμ]
  exact (norm_rawConvolutionOperator_le p
    (summable_periodicKernel2_periodicA2OverDen hμ)).trans
      (tsum_norm_periodicKernel2_periodicA2OverDen_le hμ)

/-- Application form of the first unscaled scalar-corrector estimate. -/
theorem norm_correctorOneOperator_apply_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ) (v : RawLp p) :
    ‖correctorOneOperator p μ v‖ ≤
      ((8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹) * ‖v‖ :=
  (correctorOneOperator p μ).le_of_opNorm_le (norm_correctorOneOperator_le p hμ) v

/-- Application form of the second unscaled scalar-corrector estimate. -/
theorem norm_correctorTwoOperator_apply_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ) (v : RawLp p) :
    ‖correctorTwoOperator p μ v‖ ≤
      ((8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹) * ‖v‖ :=
  (correctorTwoOperator p μ).le_of_opNorm_le (norm_correctorTwoOperator_le p hμ) v

/-- Exact untruncated convolution representative of the first unscaled raw
scalar-corrector operator. -/
theorem correctorOneOperator_apply_eq_kernelConvolution
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) (v : RawLp p) :
    (correctorOneOperator p μ v : TwoIndex → ℂ) =
      kernelConvolution (DiscreteMikhlin.periodicKernel2 (periodicA1OverDen μ))
        (fun n => v n) := by
  funext n
  exact (Measure.ae_count_iff.mp (coeFn_rawConvolutionOperator p
    (summable_periodicKernel2_periodicA1OverDen hμ) v)) n

/-- Exact untruncated convolution representative of the second unscaled raw
scalar-corrector operator. -/
theorem correctorTwoOperator_apply_eq_kernelConvolution
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) (v : RawLp p) :
    (correctorTwoOperator p μ v : TwoIndex → ℂ) =
      kernelConvolution (DiscreteMikhlin.periodicKernel2 (periodicA2OverDen μ))
        (fun n => v n) := by
  funext n
  exact (Measure.ae_count_iff.mp (coeFn_rawConvolutionOperator p
    (summable_periodicKernel2_periodicA2OverDen hμ) v)) n

/-- Raw strong type `(p,p)` of the first unscaled scalar-corrector entry, at
the literal `μ^(-1/2)` normalization. -/
theorem hasStrongType_correctorOne (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ) :
    HasStrongType
      (kernelConvolution (DiscreteMikhlin.periodicKernel2 (periodicA1OverDen μ))) p p
      Measure.count Measure.count
      (ENNReal.ofReal ((8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹)) := by
  intro f hf
  have h := hasStrongType_kernelConvolution_of_summable p
    (summable_periodicKernel2_periodicA1OverDen hμ) f hf
  refine ⟨h.1, h.2.trans ?_⟩
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  rw [← eight_sqrt_pi_div_eq_normalized hμ]
  exact tsum_norm_periodicKernel2_periodicA1OverDen_le hμ

/-- Raw strong type `(p,p)` of the second unscaled scalar-corrector entry. -/
theorem hasStrongType_correctorTwo (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ) :
    HasStrongType
      (kernelConvolution (DiscreteMikhlin.periodicKernel2 (periodicA2OverDen μ))) p p
      Measure.count Measure.count
      (ENNReal.ofReal ((8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹)) := by
  intro f hf
  have h := hasStrongType_kernelConvolution_of_summable p
    (summable_periodicKernel2_periodicA2OverDen hμ) f hf
  refine ⟨h.1, h.2.trans ?_⟩
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  rw [← eight_sqrt_pi_div_eq_normalized hμ]
  exact tsum_norm_periodicKernel2_periodicA2OverDen_le hμ

end

end SquareIce.MassiveMultiplier.SecondFamilyRawLp
