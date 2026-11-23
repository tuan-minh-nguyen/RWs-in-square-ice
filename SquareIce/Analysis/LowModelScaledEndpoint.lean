import SquareIce.Analysis.LowModelXWeakShift
import SquareIce.Analysis.ZeroModelSpatialAssembly
import SquareIce.Analysis.B1A2TightHighStrong
import SquareIce.Analysis.B1A2DenominatorSecondOrder

/-!
# Unconditional low-model weak endpoints by uniform kernel rescaling

The WAVE36 spatial bounds contain noncomputable global majorants. Their API
proves positivity and the spatial estimates, but no numerical upper bound for
the chosen majorants. We therefore do not assert the two unscaled numerical
`C_K 4` caps. Instead the zero kernel is multiplied by one fixed, explicit
positive scale. Both caps become elementary, CZ applies to the scaled kernel,
and the weak estimate is scaled back to the literal original model.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal ContDiff
open Filter MeasureTheory Set Complex AddCircle Metric

namespace SquareIce.MassiveMultiplier

noncomputable section

open DiscreteMikhlin

set_option maxHeartbeats 800000

/-- Denominator of the fixed scale used to meet both literal `C_K 4` caps. -/
noncomputable def b1A2ZeroModelCZScaleDenominator : ℝ :=
  (C_K 4 : ℝ) + 27 * (b1A2ZeroModelOuterThirdConstant + 2) +
    9 * (32 * b1A2ZeroModelOuterThirdConstant + 32 * Real.pi) + 1

/-- A mass-independent positive scale no larger than one. -/
noncomputable def b1A2ZeroModelCZScale : ℝ :=
  (C_K 4 : ℝ) / b1A2ZeroModelCZScaleDenominator

/-- The scaled literal zero model. -/
def b1A2LowModelZeroScaled (μ x y : ℝ) : ℂ :=
  (b1A2ZeroModelCZScale : ℂ) * b1A2LowModelZero μ x y

lemma cK_four_real_pos : 0 < (C_K 4 : ℝ) := by
  norm_num [C_K]

lemma b1A2ZeroModelCZScaleDenominator_pos :
    0 < b1A2ZeroModelCZScaleDenominator := by
  have hA := b1A2ZeroModelSizeCZConstant_nonneg
  have hS := b1A2ZeroModelSpatialCZConstant_nonneg
  have hK := cK_four_real_pos
  unfold b1A2ZeroModelCZScaleDenominator
  linarith

lemma b1A2ZeroModelCZScale_pos : 0 < b1A2ZeroModelCZScale :=
  div_pos cK_four_real_pos b1A2ZeroModelCZScaleDenominator_pos

lemma b1A2ZeroModelCZScale_nonneg : 0 ≤ b1A2ZeroModelCZScale :=
  b1A2ZeroModelCZScale_pos.le

lemma b1A2ZeroModelCZScale_le_one : b1A2ZeroModelCZScale ≤ 1 := by
  rw [b1A2ZeroModelCZScale, div_le_one b1A2ZeroModelCZScaleDenominator_pos]
  have hA := b1A2ZeroModelSizeCZConstant_nonneg
  have hS := b1A2ZeroModelSpatialCZConstant_nonneg
  unfold b1A2ZeroModelCZScaleDenominator
  linarith

lemma b1A2ZeroModelCZScale_mul_size_le_cK :
    b1A2ZeroModelCZScale * (27 * (b1A2ZeroModelOuterThirdConstant + 2)) ≤
      (C_K 4 : ℝ) := by
  have hA : 27 * (b1A2ZeroModelOuterThirdConstant + 2) ≤
      b1A2ZeroModelCZScaleDenominator := by
    have hS := b1A2ZeroModelSpatialCZConstant_nonneg
    have hK := cK_four_real_pos.le
    unfold b1A2ZeroModelCZScaleDenominator
    linarith
  rw [b1A2ZeroModelCZScale]
  calc
    (C_K 4 : ℝ) / b1A2ZeroModelCZScaleDenominator *
        (27 * (b1A2ZeroModelOuterThirdConstant + 2)) ≤
      (C_K 4 : ℝ) / b1A2ZeroModelCZScaleDenominator *
        b1A2ZeroModelCZScaleDenominator :=
      mul_le_mul_of_nonneg_left hA
        (div_nonneg cK_four_real_pos.le b1A2ZeroModelCZScaleDenominator_pos.le)
    _ = (C_K 4 : ℝ) := by
      field_simp [b1A2ZeroModelCZScaleDenominator_pos.ne']

lemma b1A2ZeroModelCZScale_mul_spatial_le_cK :
    b1A2ZeroModelCZScale *
      (9 * (32 * b1A2ZeroModelOuterThirdConstant + 32 * Real.pi)) ≤ (C_K 4 : ℝ) := by
  have hS : 9 * (32 * b1A2ZeroModelOuterThirdConstant + 32 * Real.pi) ≤
      b1A2ZeroModelCZScaleDenominator := by
    have hA := b1A2ZeroModelSizeCZConstant_nonneg
    have hK := cK_four_real_pos.le
    unfold b1A2ZeroModelCZScaleDenominator
    linarith
  rw [b1A2ZeroModelCZScale]
  calc
    (C_K 4 : ℝ) / b1A2ZeroModelCZScaleDenominator *
        (9 * (32 * b1A2ZeroModelOuterThirdConstant + 32 * Real.pi)) ≤
      (C_K 4 : ℝ) / b1A2ZeroModelCZScaleDenominator *
        b1A2ZeroModelCZScaleDenominator :=
      mul_le_mul_of_nonneg_left hS
        (div_nonneg cK_four_real_pos.le b1A2ZeroModelCZScaleDenominator_pos.le)
    _ = (C_K 4 : ℝ) := by
      field_simp [b1A2ZeroModelCZScaleDenominator_pos.ne']

/-- Fourier coefficients preserve the explicit scalar exactly. -/
theorem periodicKernel2_b1A2LowModelZeroScaled (μ : ℝ) (n : TwoIndex) :
    periodicKernel2 (b1A2LowModelZeroScaled μ) n =
      (b1A2ZeroModelCZScale : ℂ) * periodicKernel2 (b1A2LowModelZero μ) n := by
  change periodicKernel2 (fun x y =>
    (b1A2ZeroModelCZScale : ℂ) * b1A2LowModelZero μ x y) n = _
  exact periodicKernel2_const_mul (b1A2ZeroModelCZScale : ℂ) (b1A2LowModelZero μ) n

lemma convolutionCZKernel_const_mul (c : ℂ) (K : TwoIndex → ℂ) (x y : TwoIndex) :
    convolutionCZKernel (fun n => c * K n) x y = c * convolutionCZKernel K x y := by
  by_cases hxy : x = y
  · subst y
    rw [convolutionCZKernel_eq_zero_of_eq, convolutionCZKernel_eq_zero_of_eq, mul_zero]
  · rw [convolutionCZKernel_of_ne _ hxy, convolutionCZKernel_of_ne _ hxy]

lemma convolutionCZKernel_b1A2LowModelZeroScaled (μ : ℝ) (x y : TwoIndex) :
    convolutionCZKernel (periodicKernel2 (b1A2LowModelZeroScaled μ)) x y =
      (b1A2ZeroModelCZScale : ℂ) *
        convolutionCZKernel (periodicKernel2 (b1A2LowModelZero μ)) x y := by
  rw [show periodicKernel2 (b1A2LowModelZeroScaled μ) = fun n =>
    (b1A2ZeroModelCZScale : ℂ) * periodicKernel2 (b1A2LowModelZero μ) n by
      funext n
      exact periodicKernel2_b1A2LowModelZeroScaled μ n]
  exact convolutionCZKernel_const_mul _ _ _ _

/-- The scaled literal kernel satisfies Carleson's size field with no premise. -/
theorem norm_convolutionCZKernel_b1A2LowModelZeroScaled_le_cK
    {μ : ℝ} (hμ : 0 < μ) (x y : TwoIndex) :
    ‖convolutionCZKernel (periodicKernel2 (b1A2LowModelZeroScaled μ)) x y‖ ≤
      C_K 4 / Real.vol x y := by
  rw [convolutionCZKernel_b1A2LowModelZeroScaled, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos b1A2ZeroModelCZScale_pos]
  calc
    b1A2ZeroModelCZScale *
        ‖convolutionCZKernel (periodicKernel2 (b1A2LowModelZero μ)) x y‖ ≤
      b1A2ZeroModelCZScale *
        ((27 * (b1A2ZeroModelOuterThirdConstant + 2)) / Real.vol x y) :=
      mul_le_mul_of_nonneg_left (norm_convolutionCZKernel_zeroModel_le hμ x y)
        b1A2ZeroModelCZScale_nonneg
    _ = (b1A2ZeroModelCZScale * (27 * (b1A2ZeroModelOuterThirdConstant + 2))) /
        Real.vol x y := by ring
    _ ≤ (C_K 4 : ℝ) / Real.vol x y :=
      div_le_div_of_nonneg_right b1A2ZeroModelCZScale_mul_size_le_cK
        measureReal_nonneg

/-- Right-variable quarter-Hölder field for the actual scaled kernel. -/
theorem norm_convolutionCZKernel_b1A2LowModelZeroScaled_sub_le_cK
    {μ : ℝ} (hμ : 0 < μ) {x y y' : TwoIndex}
    (hsep : 2 * dist y y' ≤ dist x y) :
    ‖convolutionCZKernel (periodicKernel2 (b1A2LowModelZeroScaled μ)) x y -
      convolutionCZKernel (periodicKernel2 (b1A2LowModelZeroScaled μ)) x y'‖ ≤
      (dist y y' / dist x y) ^ ((4 : ℝ)⁻¹) * (C_K 4 / Real.vol x y) := by
  rw [convolutionCZKernel_b1A2LowModelZeroScaled,
    convolutionCZKernel_b1A2LowModelZeroScaled, ← mul_sub, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos b1A2ZeroModelCZScale_pos]
  have hfactor : 0 ≤ (dist y y' / dist x y) ^ ((4 : ℝ)⁻¹) := by positivity
  calc
    b1A2ZeroModelCZScale *
        ‖convolutionCZKernel (periodicKernel2 (b1A2LowModelZero μ)) x y -
          convolutionCZKernel (periodicKernel2 (b1A2LowModelZero μ)) x y'‖ ≤
      b1A2ZeroModelCZScale *
        ((9 * (32 * b1A2ZeroModelOuterThirdConstant + 32 * Real.pi)) *
          (dist y y' / dist x y) ^ ((4 : ℝ)⁻¹) / Real.vol x y) :=
      mul_le_mul_of_nonneg_left (norm_convolutionCZKernel_zeroModel_sub_le hμ hsep)
        b1A2ZeroModelCZScale_nonneg
    _ = (dist y y' / dist x y) ^ ((4 : ℝ)⁻¹) *
        ((b1A2ZeroModelCZScale *
          (9 * (32 * b1A2ZeroModelOuterThirdConstant + 32 * Real.pi))) /
            Real.vol x y) := by ring
    _ ≤ (dist y y' / dist x y) ^ ((4 : ℝ)⁻¹) * ((C_K 4 : ℝ) / Real.vol x y) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right b1A2ZeroModelCZScale_mul_spatial_le_cK
          measureReal_nonneg) hfactor

/-- Left-variable quarter-Hölder field for the actual scaled kernel. -/
theorem norm_convolutionCZKernel_b1A2LowModelZeroScaled_left_sub_le_cK
    {μ : ℝ} (hμ : 0 < μ) {x x' y : TwoIndex}
    (hsep : 2 * dist x x' ≤ dist x y) :
    ‖convolutionCZKernel (periodicKernel2 (b1A2LowModelZeroScaled μ)) x y -
      convolutionCZKernel (periodicKernel2 (b1A2LowModelZeroScaled μ)) x' y‖ ≤
      (dist x x' / dist x y) ^ ((4 : ℝ)⁻¹) * (C_K 4 / Real.vol x y) := by
  rw [convolutionCZKernel_b1A2LowModelZeroScaled,
    convolutionCZKernel_b1A2LowModelZeroScaled, ← mul_sub, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos b1A2ZeroModelCZScale_pos]
  have hfactor : 0 ≤ (dist x x' / dist x y) ^ ((4 : ℝ)⁻¹) := by positivity
  calc
    b1A2ZeroModelCZScale *
        ‖convolutionCZKernel (periodicKernel2 (b1A2LowModelZero μ)) x y -
          convolutionCZKernel (periodicKernel2 (b1A2LowModelZero μ)) x' y‖ ≤
      b1A2ZeroModelCZScale *
        ((9 * (32 * b1A2ZeroModelOuterThirdConstant + 32 * Real.pi)) *
          (dist x x' / dist x y) ^ ((4 : ℝ)⁻¹) / Real.vol x y) :=
      mul_le_mul_of_nonneg_left
        (norm_convolutionCZKernel_zeroModel_left_sub_le hμ hsep)
        b1A2ZeroModelCZScale_nonneg
    _ = (dist x x' / dist x y) ^ ((4 : ℝ)⁻¹) *
        ((b1A2ZeroModelCZScale *
          (9 * (32 * b1A2ZeroModelOuterThirdConstant + 32 * Real.pi))) /
            Real.vol x y) := by ring
    _ ≤ (dist x x' / dist x y) ^ ((4 : ℝ)⁻¹) * ((C_K 4 : ℝ) / Real.vol x y) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right b1A2ZeroModelCZScale_mul_spatial_le_cK
          measureReal_nonneg) hfactor

/-- Actual two-sided CZ instance for the explicitly scaled literal zero model. -/
theorem isTwoSidedKernel_b1A2LowModelZeroScaled {μ : ℝ} (hμ : 0 < μ) :
    IsTwoSidedKernel 4 (convolutionCZKernel
      (periodicKernel2 (b1A2LowModelZeroScaled μ))) where
  measurable_K := measurable_of_countable _
  norm_K_le_vol_inv := norm_convolutionCZKernel_b1A2LowModelZeroScaled_le_cK hμ
  norm_K_sub_le := norm_convolutionCZKernel_b1A2LowModelZeroScaled_sub_le_cK hμ
  enorm_K_sub_le' {x x' y} hsep := by
    simp_rw [← ofReal_norm, ← ofReal_vol, ← ENNReal.ofReal_coe_nnreal, edist_dist]
    calc
      _ ≤ ENNReal.ofReal ((dist x x' / dist x y) ^ ((4 : ℝ)⁻¹) *
          (C_K 4 / Real.vol x y)) := by
        gcongr
        exact norm_convolutionCZKernel_b1A2LowModelZeroScaled_left_sub_le_cK hμ hsep
      _ ≤ _ := by
        rw [ENNReal.ofReal_mul']
        swap
        · exact div_nonneg NNReal.zero_le_coe measureReal_nonneg
        gcongr
        · rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
          exact ENNReal.rpow_le_rpow (ENNReal.ofReal_div_le (by positivity)) (by norm_num)
        · exact ENNReal.ofReal_div_le measureReal_nonneg

/-- The uniform symbol bound used for the scaled zero model. -/
noncomputable def b1A2ZeroModelScaledSymbolBound : ℝ≥0 :=
  ⟨2 * b1A2ZeroModelCZScale,
    mul_nonneg (by norm_num) b1A2ZeroModelCZScale_nonneg⟩

/-- Resulting constant after applying CZ to the scaled model and scaling back.
The `+2` is exactly the rescaled diagonal term; the CZ term becomes
`C10_0_3 4 / ε`. -/
noncomputable def b1A2LowModelZeroWeakConstant : ℝ≥0∞ :=
  2 * ((C10_0_3 4 : ℝ≥0∞) / ENNReal.ofReal b1A2ZeroModelCZScale + 2)

/-- The rescaled endpoint is nonvacuous: its constant is finite because the
explicit scale is nonzero and finite. -/
lemma b1A2LowModelZeroWeakConstant_ne_top :
    b1A2LowModelZeroWeakConstant ≠ (∞ : ℝ≥0∞) := by
  have hε0 : ENNReal.ofReal b1A2ZeroModelCZScale ≠ 0 :=
    (ENNReal.ofReal_pos.mpr b1A2ZeroModelCZScale_pos).ne'
  have hC : (C10_0_3 4 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞) := by finiteness
  have hdiv : (C10_0_3 4 : ℝ≥0∞) /
      ENNReal.ofReal b1A2ZeroModelCZScale ≠ (∞ : ℝ≥0∞) :=
    ENNReal.div_ne_top hC hε0
  unfold b1A2LowModelZeroWeakConstant
  exact ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨hdiv, by norm_num⟩)

lemma continuous_b1A2LowModelZeroScaled {μ : ℝ} (hμ : 0 < μ) :
    Continuous (Function.uncurry (b1A2LowModelZeroScaled μ)) := by
  change Continuous (fun p : ℝ × ℝ =>
    (b1A2ZeroModelCZScale : ℂ) * b1A2LowModelZero μ p.1 p.2)
  exact continuous_const.mul (smoothPeriodicLow_b1A2LowModelZero hμ).smooth.continuous

lemma norm_b1A2LowModelZeroScaled_le {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    ‖b1A2LowModelZeroScaled μ x y‖ ≤ b1A2ZeroModelScaledSymbolBound := by
  rw [b1A2LowModelZeroScaled, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos b1A2ZeroModelCZScale_pos]
  change b1A2ZeroModelCZScale * ‖b1A2LowModelZero μ x y‖ ≤
    2 * b1A2ZeroModelCZScale
  calc
    b1A2ZeroModelCZScale * ‖b1A2LowModelZero μ x y‖ ≤
        b1A2ZeroModelCZScale * 2 :=
      mul_le_mul_of_nonneg_left (norm_b1A2LowModelZero_le_two hμ x y)
        b1A2ZeroModelCZScale_nonneg
    _ = 2 * b1A2ZeroModelCZScale := by ring

lemma summable_periodicKernel2_b1A2LowModelZeroScaled {μ : ℝ} (hμ : 0 < μ) :
    Summable (periodicKernel2 (b1A2LowModelZeroScaled μ)) := by
  rw [show periodicKernel2 (b1A2LowModelZeroScaled μ) = fun n =>
    (b1A2ZeroModelCZScale : ℂ) * periodicKernel2 (b1A2LowModelZero μ) n by
      funext n
      exact periodicKernel2_b1A2LowModelZeroScaled μ n]
  exact (summable_b1A2LowPieces hμ).2.1.mul_left _

/-- Exact scalar action of the scaled Fourier kernel on raw convolution. -/
theorem kernelConvolution_b1A2LowModelZeroScaled (μ : ℝ)
    (f : TwoIndex → ℂ) (x : TwoIndex) :
    kernelConvolution (periodicKernel2 (b1A2LowModelZeroScaled μ)) f x =
      (b1A2ZeroModelCZScale : ℂ) *
        kernelConvolution (periodicKernel2 (b1A2LowModelZero μ)) f x := by
  unfold kernelConvolution
  calc
    (∑' y, periodicKernel2 (b1A2LowModelZeroScaled μ) (x - y) * f y) =
        ∑' y, (b1A2ZeroModelCZScale : ℂ) *
          (periodicKernel2 (b1A2LowModelZero μ) (x - y) * f y) := by
      apply tsum_congr
      intro y
      rw [periodicKernel2_b1A2LowModelZeroScaled]
      ring
    _ = (b1A2ZeroModelCZScale : ℂ) *
        ∑' y, periodicKernel2 (b1A2LowModelZero μ) (x - y) * f y := tsum_mul_left

/-- Full CZ estimate for the actual scaled zero model, including its `2ε`
symbol/diagonal bound. -/
theorem hasWeakType_one_one_b1A2LowModelZeroScaled {μ : ℝ} (hμ : 0 < μ) :
    HasWeakType (kernelConvolution (periodicKernel2 (b1A2LowModelZeroScaled μ))) 1 1
      Measure.count Measure.count
      (2 * ((C10_0_3 4 : ℝ≥0∞) + b1A2ZeroModelScaledSymbolBound)) := by
  letI : Measure.IsDoubling (volume : Measure TwoIndex) (defaultA 4) :=
    twoIndexCountIsDoubling
  letI : IsTwoSidedKernel 4 (convolutionCZKernel
    (periodicKernel2 (b1A2LowModelZeroScaled μ))) :=
    isTwoSidedKernel_b1A2LowModelZeroScaled hμ
  apply hasWeakType_one_one_periodicKernel2_of_cz _
    (continuous_b1A2LowModelZeroScaled hμ)
    (summable_periodicKernel2_b1A2LowModelZeroScaled hμ)
    b1A2ZeroModelScaledSymbolBound
    (fun x _ y _ => norm_b1A2LowModelZeroScaled_le hμ x y)
  have hscale : b1A2ZeroModelCZScale ≤ 1 := b1A2ZeroModelCZScale_le_one
  have hB : b1A2ZeroModelScaledSymbolBound ≤ (2 : ℝ≥0) := by
    apply Subtype.coe_le_coe.mp
    change 2 * b1A2ZeroModelCZScale ≤ 2
    linarith
  calc
    (b1A2ZeroModelScaledSymbolBound : ℝ≥0∞) +
        (b1A2ZeroModelScaledSymbolBound : ℝ≥0∞) ≤ 2 + 2 :=
      add_le_add (by exact_mod_cast hB) (by exact_mod_cast hB)
    _ ≤ (C_Ts 4 : ℝ≥0∞) := by norm_num [C_Ts]

lemma enorm_inv_scale_mul_scaledWeakConstant :
    ‖((b1A2ZeroModelCZScale : ℂ)⁻¹)‖ₑ *
      (2 * ((C10_0_3 4 : ℝ≥0∞) + b1A2ZeroModelScaledSymbolBound)) =
    b1A2LowModelZeroWeakConstant := by
  have hnorm : ‖((b1A2ZeroModelCZScale : ℂ)⁻¹)‖ₑ =
      (ENNReal.ofReal b1A2ZeroModelCZScale)⁻¹ := by
    simp only [← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos b1A2ZeroModelCZScale_pos,
      ENNReal.ofReal_inv_of_pos b1A2ZeroModelCZScale_pos]
  have hB : (b1A2ZeroModelScaledSymbolBound : ℝ≥0∞) =
      ENNReal.ofReal (2 * b1A2ZeroModelCZScale) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  have hE0 : ENNReal.ofReal b1A2ZeroModelCZScale ≠ 0 :=
    (ENNReal.ofReal_pos.mpr b1A2ZeroModelCZScale_pos).ne'
  have hEtop : ENNReal.ofReal b1A2ZeroModelCZScale ≠ (∞ : ℝ≥0∞) :=
    ENNReal.ofReal_ne_top
  rw [hnorm, hB, b1A2LowModelZeroWeakConstant,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num only [ENNReal.ofReal_ofNat]
  calc
    (ENNReal.ofReal b1A2ZeroModelCZScale)⁻¹ *
        (2 * ((C10_0_3 4 : ℝ≥0∞) +
          2 * ENNReal.ofReal b1A2ZeroModelCZScale)) =
      2 * ((C10_0_3 4 : ℝ≥0∞) / ENNReal.ofReal b1A2ZeroModelCZScale +
        2 * ((ENNReal.ofReal b1A2ZeroModelCZScale)⁻¹ *
          ENNReal.ofReal b1A2ZeroModelCZScale)) := by
      rw [div_eq_mul_inv]
      ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hE0 hEtop, mul_one]

/-- Rescaling the output by `ε⁻¹` recovers the literal original zero model. -/
theorem invScale_smul_kernelConvolution_b1A2LowModelZeroScaled (μ : ℝ) :
    ((b1A2ZeroModelCZScale : ℂ)⁻¹) •
      kernelConvolution (periodicKernel2 (b1A2LowModelZeroScaled μ)) =
    kernelConvolution (periodicKernel2 (b1A2LowModelZero μ)) := by
  have hs : (b1A2ZeroModelCZScale : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr b1A2ZeroModelCZScale_pos.ne'
  funext f x
  simp only [Pi.smul_apply, smul_eq_mul, kernelConvolution_b1A2LowModelZeroScaled,
    ← mul_assoc, inv_mul_cancel₀ hs, one_mul]

/-- **Unconditional weak-(1,1) endpoint for the literal zero low model.**
Every CZ, summability, `L²`, lattice-doubling and diagonal prerequisite is
proved; there is no remaining typeclass or numerical-cap premise. -/
theorem hasWeakType_one_one_b1A2LowModelZero_actual {μ : ℝ} (hμ : 0 < μ) :
    IsTwoSidedKernel 4 (convolutionCZKernel
      (periodicKernel2 (b1A2LowModelZeroScaled μ))) ∧
    HasWeakType (kernelConvolution (periodicKernel2 (b1A2LowModelZero μ))) 1 1
      Measure.count Measure.count b1A2LowModelZeroWeakConstant := by
  have hscaled := hasWeakType_one_one_b1A2LowModelZeroScaled hμ
  have hback := hscaled.const_smul' (by norm_num : (1 : ℝ≥0∞) ≠ 0)
    ((b1A2ZeroModelCZScale : ℂ)⁻¹)
  rw [invScale_smul_kernelConvolution_b1A2LowModelZeroScaled,
    enorm_inv_scale_mul_scaledWeakConstant] at hback
  exact ⟨isTwoSidedKernel_b1A2LowModelZeroScaled hμ, hback⟩

/-- Literal X transport, with its proved factor-of-two threshold-splitting
cost applied to the actual zero endpoint. -/
theorem hasWeakType_one_one_b1A2LowModelX_actual {μ : ℝ} (hμ : 0 < μ) :
    HasWeakType (kernelConvolution (periodicKernel2 (b1A2LowModelX μ))) 1 1
      Measure.count Measure.count (2 * b1A2LowModelZeroWeakConstant) :=
  hasWeakType_one_one_b1A2LowModelX_of_zero_x hμ
    (hasWeakType_one_one_b1A2LowModelZero_actual hμ).2

/-- Literal Y transport; its two quarter-sized shifts preserve the constant. -/
theorem hasWeakType_one_one_b1A2LowModelY_actual {μ : ℝ} (hμ : 0 < μ) :
    HasWeakType (kernelConvolution (periodicKernel2 (b1A2LowModelY μ))) 1 1
      Measure.count Measure.count b1A2LowModelZeroWeakConstant :=
  hasWeakType_one_one_b1A2LowModelY_of_zero_y hμ
    (hasWeakType_one_one_b1A2LowModelZero_actual hμ).2

/-- **Actual weak-(1,1) estimate for the literal massive `b₁A₂` kernel.** The
three local models are supplied above; the tight-high, phase-error and
denominator-error strong-(1,1) inputs are the existing literal theorems. The
nested threshold-splitting constant is preserved exactly. -/
theorem hasWeakType_one_one_massiveB1A2_actual {μ : ℝ} (hμ : 0 < μ) :
    HasWeakType (kernelConvolution (massiveB1A2Kernel μ)) 1 1
      Measure.count Measure.count
      (b1A2LowEndpointConstant (ENNReal.ofReal b1A2TightHighL1Bound)
        b1A2LowModelZeroWeakConstant (2 * b1A2LowModelZeroWeakConstant)
        b1A2LowModelZeroWeakConstant (ENNReal.ofReal b1A2LowPhaseL1Bound)
        (ENNReal.ofReal (b1A2LowDenominatorL1Bound
          b1A2LowDenominatorSecondDerivativeBound
          b1A2LowDenominatorSecondDerivativeBound
          b1A2LowDenominatorSecondDerivativeBound))) := by
  exact hasWeakType_one_one_massiveB1A2_of_five_low_inputs hμ
    (hasWeakType_one_one_b1A2LowModelZero_actual hμ).2
    (hasWeakType_one_one_b1A2LowModelX_actual hμ)
    (hasWeakType_one_one_b1A2LowModelY_actual hμ)
    (hasStrongType_one_one_b1A2LowPhaseRemainder hμ)
    (hasStrongType_one_one_b1A2LowDenominatorRemainder_closed hμ)

end
end SquareIce.MassiveMultiplier
