import SquareIce.Analysis.Multipliers.LowFrequency.B2A2LowEndpoint
import SquareIce.Analysis.Multipliers.B1A1B2A2FullRangeLp
import SquareIce.Analysis.Multipliers.FirstFamilyAdjointWeakOneOne

/-!
# Mass-uniform finite-exponent strong bounds for raw B2A2

The new mass-uniform weak `(1,1)` endpoint for the literal untruncated raw
B2A2 kernel is interpolated with its strong `(2,2)` constant-one bound.  For
exponents above two, signed reflection first transports the weak endpoint to
the literal reversed-conjugate adjoint, with no change of constant.  The same
interpolation applies to the adjoint, and raw duality returns to the original
kernel.

All estimates are on `TwoIndex` with counting measure.  They are raw scalar
convolution estimates, not phase/action transference or a vector gradient
theorem.  The constants below do not depend on the mass `μ`, though they do
depend on the exponent.
-/

open scoped BigOperators ENNReal NNReal ComplexConjugate
open MeasureTheory Set

namespace SquareIce.MassiveMultiplier

noncomputable section

open Transference.Untruncated DiscreteMikhlin

/-- The mass-independent weak endpoint constant for full raw B2A2. -/
noncomputable def periodicB2A2WeakConstant : ℝ≥0∞ :=
  2 * (ENNReal.ofReal b2A2TightHighL1Bound + b2A2LowWeakConstant)

lemma periodicB2A2WeakConstant_finite :
    periodicB2A2WeakConstant ≠ ∞ := by
  unfold periodicB2A2WeakConstant
  apply ENNReal.mul_ne_top (by norm_num)
  exact ENNReal.add_ne_top.mpr
    ⟨ENNReal.ofReal_ne_top, b2A2LowWeakConstant_ne_top⟩

lemma periodicB2A2WeakConstant_pos : 0 < periodicB2A2WeakConstant := by
  unfold periodicB2A2WeakConstant b2A2LowWeakConstant
  positivity

/-- Positive finite `ℝ≥0` representative of the raw weak constant. -/
noncomputable def periodicB2A2WeakConstantNN : ℝ≥0 :=
  periodicB2A2WeakConstant.toNNReal

@[simp] lemma coe_periodicB2A2WeakConstantNN :
    (periodicB2A2WeakConstantNN : ℝ≥0∞) = periodicB2A2WeakConstant :=
  ENNReal.coe_toNNReal periodicB2A2WeakConstant_finite

lemma periodicB2A2WeakConstantNN_pos : 0 < periodicB2A2WeakConstantNN :=
  ENNReal.toNNReal_pos periodicB2A2WeakConstant_pos.ne'
    periodicB2A2WeakConstant_finite

theorem hasWeakType_one_one_periodicB2A2Kernel_mass_uniformNN {μ : ℝ}
    (hμ : 0 < μ) :
    HasWeakType (kernelConvolution (periodicB2A2Kernel μ)) 1 1
      Measure.count Measure.count (periodicB2A2WeakConstantNN : ℝ≥0∞) := by
  rw [coe_periodicB2A2WeakConstantNN]
  exact hasWeakType_one_one_periodicB2A2Kernel_mass_uniform hμ

/-- Reversed-conjugate convolution is conjugate-reflection of the original
convolution applied to the conjugate-reflected input. -/
theorem kernelConvolution_rawAdjointKernel_eq_signedReflection
    (K : TwoIndex → ℂ) (f : TwoIndex → ℂ) (n : TwoIndex) :
    kernelConvolution (rawAdjointKernel K) f n =
      signedReflection (kernelConvolution K (signedReflection f)) n := by
  unfold kernelConvolution signedReflection rawAdjointKernel
  rw [Complex.conj_tsum]
  simp_rw [map_mul, Complex.conj_conj]
  simpa only [Equiv.neg_apply, neg_neg, neg_add, sub_eq_add_neg] using
    ((Equiv.neg TwoIndex).tsum_eq
      (fun m => conj (K (-(n - m))) * f m)).symm

/-- Signed reflection transports every raw weak `(1,1)` estimate to the
literal reversed-conjugate adjoint kernel with exactly the same constant. -/
theorem hasWeakType_one_one_rawAdjointKernel_of_primal
    {K : TwoIndex → ℂ} {C : ℝ≥0∞}
    (hweak : HasWeakType (kernelConvolution K) 1 1
      Measure.count Measure.count C) :
    HasWeakType (kernelConvolution (rawAdjointKernel K)) 1 1
      Measure.count Measure.count C := by
  intro f hf
  have h := hweak (signedReflection f) (memLp_signedReflection hf)
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  calc
    wnorm (kernelConvolution (rawAdjointKernel K) f) 1 Measure.count =
        wnorm (signedReflection
          (kernelConvolution K (signedReflection f))) 1 Measure.count := by
      congr 1
      exact funext (kernelConvolution_rawAdjointKernel_eq_signedReflection K f)
    _ = wnorm (kernelConvolution K (signedReflection f)) 1 Measure.count :=
      wnorm_one_signedReflection _
    _ ≤ C * eLpNorm (signedReflection f) 1 Measure.count := h.2
    _ = C * eLpNorm f 1 Measure.count := by rw [eLpNorm_signedReflection]

/-- The full raw B2A2 adjoint has the same mass-uniform weak endpoint. -/
theorem hasWeakType_one_one_rawAdjointKernel_periodicB2A2_mass_uniform
    {μ : ℝ} (hμ : 0 < μ) :
    HasWeakType (kernelConvolution (rawAdjointKernel (periodicB2A2Kernel μ)))
      1 1 Measure.count Measure.count
      (periodicB2A2WeakConstantNN : ℝ≥0∞) :=
  hasWeakType_one_one_rawAdjointKernel_of_primal
    (hasWeakType_one_one_periodicB2A2Kernel_mass_uniformNN hμ)

/-- Marcinkiewicz interpolation for a summable raw convolution, using an
arbitrary positive finite weak `(1,1)` constant and strong `(2,2)` constant
one. -/
theorem hasStrongType_kernelConvolution_of_weak_one_one_l2
    {K : TwoIndex → ℂ} {C : ℝ≥0} (hC : 0 < C) (hK : Summable K)
    (hweak : HasWeakType (kernelConvolution K) 1 1
      Measure.count Measure.count (C : ℝ≥0∞))
    (h2 : HasStrongType (kernelConvolution K) 2 2
      Measure.count Measure.count 1)
    {p : ℝ≥0∞} (hp : p ∈ Set.Ioo 1 2) :
    HasStrongType (kernelConvolution K) p p Measure.count Measure.count
      ((C_realInterpolation 1 2 1 2 p C 1 1
        (interpolationParameterOneTwo p) : ℝ≥0) : ℝ≥0∞) := by
  refine exists_hasStrongType_real_interpolation
    (T := kernelConvolution K)
    (p₀ := 1) (p₁ := 2) (q₀ := 1) (q₁ := 2) (p := p) (q := p)
    (A := 1) (t := interpolationParameterOneTwo p)
    ⟨zero_lt_one, le_rfl⟩ ⟨by norm_num, le_rfl⟩ (by norm_num) le_rfl
    (interpolationParameterOneTwo_mem_Ioo hp) hC (by norm_num)
    (interpolationParameterOneTwo_spec hp)
    (interpolationParameterOneTwo_spec hp)
    (fun f _ => (measurable_of_countable _).aestronglyMeasurable)
    (subadditiveOn_kernelConvolution (p₀ := 1) (p₁ := 2)
      (by norm_num) (by norm_num) hK).aeSubadditiveOn
    hweak (h2.hasWeakType (by norm_num))

/-- Mass-uniform raw B2A2 strong bounds for `1 < p < 2`. -/
theorem hasStrongType_kernelConvolution_periodicB2A2_mass_uniform_lt_two
    {μ : ℝ} (hμ : 0 < μ) {p : ℝ≥0∞} (hp : p ∈ Set.Ioo 1 2) :
    HasStrongType (kernelConvolution (periodicB2A2Kernel μ)) p p
      Measure.count Measure.count
      ((C_realInterpolation 1 2 1 2 p periodicB2A2WeakConstantNN 1 1
        (interpolationParameterOneTwo p) : ℝ≥0) : ℝ≥0∞) :=
  hasStrongType_kernelConvolution_of_weak_one_one_l2
    periodicB2A2WeakConstantNN_pos (summable_periodicB2A2Kernel hμ)
    (hasWeakType_one_one_periodicB2A2Kernel_mass_uniformNN hμ)
    (hasStrongType_two_kernelConvolution_periodicB2A2 hμ) hp

/-- The adjoint strong `(2,2)` bound has constant one. -/
theorem hasStrongType_two_rawAdjointKernel_periodicB2A2 {μ : ℝ} (hμ : 0 < μ) :
    HasStrongType (kernelConvolution (rawAdjointKernel (periodicB2A2Kernel μ)))
      2 2 Measure.count Measure.count 1 :=
  hasStrongType_two_rawAdjointKernel (summable_periodicB2A2Kernel hμ)
    (hasStrongType_two_kernelConvolution_periodicB2A2 hμ)

/-- Mass-uniform strong bounds for the raw B2A2 adjoint between one and two. -/
theorem hasStrongType_rawAdjointKernel_periodicB2A2_mass_uniform_lt_two
    {μ : ℝ} (hμ : 0 < μ) {q : ℝ≥0∞} (hq : q ∈ Set.Ioo 1 2) :
    HasStrongType (kernelConvolution (rawAdjointKernel (periodicB2A2Kernel μ)))
      q q Measure.count Measure.count
      ((C_realInterpolation 1 2 1 2 q periodicB2A2WeakConstantNN 1 1
        (interpolationParameterOneTwo q) : ℝ≥0) : ℝ≥0∞) :=
  hasStrongType_kernelConvolution_of_weak_one_one_l2
    periodicB2A2WeakConstantNN_pos
    (summable_rawAdjointKernel (summable_periodicB2A2Kernel hμ))
    (hasWeakType_one_one_rawAdjointKernel_periodicB2A2_mass_uniform hμ)
    (hasStrongType_two_rawAdjointKernel_periodicB2A2 hμ) hq

/-- Mass-uniform raw B2A2 strong bounds for every finite `p > 2`.  The
constant is evaluated at the actual ENNReal conjugate exponent. -/
theorem hasStrongType_kernelConvolution_periodicB2A2_mass_uniform_two_lt
    {μ : ℝ} (hμ : 0 < μ) {p : ℝ≥0∞} (hp : 2 < p) (hpTop : p ≠ ∞) :
    HasStrongType (kernelConvolution (periodicB2A2Kernel μ)) p p
      Measure.count Measure.count
      ((C_realInterpolation 1 2 1 2 (ENNReal.conjExponent p)
        periodicB2A2WeakConstantNN 1 1
        (interpolationParameterOneTwo (ENNReal.conjExponent p)) : ℝ≥0) : ℝ≥0∞) := by
  let q := ENNReal.conjExponent p
  have hq : q ∈ Set.Ioo 1 2 := conjExponent_mem_Ioo_of_two_lt hp hpTop
  have hAdj := hasStrongType_rawAdjointKernel_periodicB2A2_mass_uniform_lt_two
    hμ hq
  have hpq : p⁻¹ + q⁻¹ = 1 :=
    (ENNReal.HolderConjugate.conjExponent
      (show 1 ≤ p from (ENNReal.one_lt_two.trans hp).le)).inv_add_inv_eq_one
  exact hasStrongType_kernelConvolution_of_adjoint
    (summable_periodicB2A2Kernel hμ) (fun _ => rfl)
    (ENNReal.one_lt_two.trans hp) hpTop hpq hAdj

/-- Complete exponent-dependent mass-independent strong constant.  The three
branches are `1 < p < 2`, `p = 2`, and `2 < p < ∞`, respectively. -/
noncomputable def periodicB2A2MassUniformStrongConstant (p : ℝ≥0∞) : ℝ≥0 :=
  if p < 2 then
    C_realInterpolation 1 2 1 2 p periodicB2A2WeakConstantNN 1 1
      (interpolationParameterOneTwo p)
  else if p = 2 then 1
  else
    C_realInterpolation 1 2 1 2 (ENNReal.conjExponent p)
      periodicB2A2WeakConstantNN 1 1
      (interpolationParameterOneTwo (ENNReal.conjExponent p))

/-- **Mass-uniform strong `(p,p)` estimate for the literal untruncated raw
B2A2 convolution, at every finite exponent strictly above one.** -/
theorem hasStrongType_kernelConvolution_periodicB2A2_mass_uniform_all_finite
    {μ : ℝ} (hμ : 0 < μ) {p : ℝ≥0∞} (hp : 1 < p) (hpTop : p ≠ ∞) :
    HasStrongType (kernelConvolution (periodicB2A2Kernel μ)) p p
      Measure.count Measure.count
      (periodicB2A2MassUniformStrongConstant p : ℝ≥0∞) := by
  rcases lt_trichotomy p 2 with hp2 | rfl | hp2
  · simpa [periodicB2A2MassUniformStrongConstant, hp2] using
      hasStrongType_kernelConvolution_periodicB2A2_mass_uniform_lt_two
        hμ ⟨hp, hp2⟩
  · simpa [periodicB2A2MassUniformStrongConstant] using
      hasStrongType_two_kernelConvolution_periodicB2A2 hμ
  · have hplt : ¬p < 2 := not_lt_of_ge hp2.le
    have hpne : p ≠ 2 := hp2.ne'
    simpa [periodicB2A2MassUniformStrongConstant, hplt, hpne] using
      hasStrongType_kernelConvolution_periodicB2A2_mass_uniform_two_lt
        hμ hp2 hpTop

end
end SquareIce.MassiveMultiplier
