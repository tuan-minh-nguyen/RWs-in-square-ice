import SquareIce.Analysis.Multipliers.B1A1RawL2
import SquareIce.Analysis.Multipliers.B2A2RawL2
import SquareIce.Analysis.Multipliers.RawConvolutionYoung
import SquareIce.Analysis.Multipliers.FirstFamilyStrongLpDual

/-!
# Raw finite-exponent bounds for B1A1 and B2A2

For a summable raw convolution kernel, the exact `ℓ¹` coefficient norm gives
strong type `(1,1)`. Interpolating its weak form with a strong `(2,2)`
constant-one estimate covers `1 < p < 2`. The reversed-conjugate kernel has
exactly the same coefficient `ℓ¹` norm and also has strong `(2,2)` constant
one by duality. Interpolating on that side and dualizing covers `2 < p < ∞`.

The constants below use the existing coefficient bound `64 / μ`; they are
finite for each `μ > 0`, but are not claimed to be mass-uniform. This is not
the difficult mass-uniform weak-`(1,1)` theorem, and it does not transfer the
B1A2 low-frequency argument to the directionally singular B2A2 low model.
All results are on raw `TwoIndex` counting measure, not on a stationary phase
model.
-/

open scoped BigOperators ENNReal NNReal ComplexConjugate
open MeasureTheory Set

namespace SquareIce.MassiveMultiplier

noncomputable section

open Transference.Untruncated DiscreteMikhlin

/-- The reversed-conjugate kernel representing the raw adjoint. -/
def rawAdjointKernel (K : TwoIndex → ℂ) (k : TwoIndex) : ℂ := conj (K (-k))

lemma summable_rawAdjointKernel {K : TwoIndex → ℂ} (hK : Summable K) :
    Summable (rawAdjointKernel K) := by
  unfold rawAdjointKernel
  exact summable_star_iff.mpr (hK.comp_injective neg_injective)

/-- Reversal and conjugation preserve the exact coefficient `ℓ¹` norm. -/
theorem tsum_norm_rawAdjointKernel (K : TwoIndex → ℂ) :
    (∑' k, ‖rawAdjointKernel K k‖) = ∑' k, ‖K k‖ := by
  calc
    (∑' k, ‖rawAdjointKernel K k‖) = ∑' k, ‖K (-k)‖ := by
      apply tsum_congr
      intro k
      simp [rawAdjointKernel]
    _ = ∑' k, ‖K k‖ := by
      simpa only [Equiv.neg_apply] using
        (Equiv.neg TwoIndex).tsum_eq (fun k => ‖K k‖)

/-- Convert a finite positive real endpoint bound to a genuinely positive
finite NNReal constant, with no hidden truncation at infinity. -/
noncomputable def rawL1ConstantNN (B : ℝ) : ℝ≥0 :=
  (ENNReal.ofReal B).toNNReal

@[simp] lemma coe_rawL1ConstantNN (B : ℝ) :
    (rawL1ConstantNN B : ℝ≥0∞) = ENNReal.ofReal B :=
  ENNReal.coe_toNNReal (by finiteness)

lemma rawL1ConstantNN_pos {B : ℝ} (hB : 0 < B) : 0 < rawL1ConstantNN B := by
  unfold rawL1ConstantNN
  exact ENNReal.toNNReal_pos (ENNReal.ofReal_pos.mpr hB).ne' (by finiteness)

/-- Young's raw strong bound at any explicitly estimated coefficient `ℓ¹`
constant. In particular, `p = 1` and `p = ∞` are included here. -/
theorem hasStrongType_kernelConvolution_of_l1_bound
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {K : TwoIndex → ℂ} {B : ℝ}
    (hK : Summable K) (hB : (∑' k, ‖K k‖) ≤ B) :
    HasStrongType (kernelConvolution K) p p Measure.count Measure.count
      (ENNReal.ofReal B) := by
  intro f hf
  have h := hasStrongType_kernelConvolution_of_summable p hK f hf
  refine ⟨h.1, h.2.trans ?_⟩
  gcongr

/-- The mass-dependent weak `(1,1)` endpoint supplied by an `ℓ¹` coefficient
bound. This is deliberately not advertised as a mass-uniform CZ endpoint. -/
theorem hasWeakType_one_one_kernelConvolution_of_l1_bound
    {K : TwoIndex → ℂ} {B : ℝ}
    (hK : Summable K) (hB : (∑' k, ‖K k‖) ≤ B) :
    HasWeakType (kernelConvolution K) 1 1 Measure.count Measure.count
      (rawL1ConstantNN B : ℝ≥0∞) := by
  rw [coe_rawL1ConstantNN]
  exact (hasStrongType_kernelConvolution_of_l1_bound 1 hK hB).hasWeakType
    (by norm_num)

/-- Marcinkiewicz interpolation between a coefficient-bound weak `(1,1)`
endpoint and the literal strong `(2,2)` estimate with constant one. -/
theorem hasStrongType_kernelConvolution_of_l1_l2_lt_two
    {K : TwoIndex → ℂ} {B : ℝ} (hBpos : 0 < B)
    (hK : Summable K) (hB : (∑' k, ‖K k‖) ≤ B)
    (h2 : HasStrongType (kernelConvolution K) 2 2
      Measure.count Measure.count 1)
    {p : ℝ≥0∞} (hp : p ∈ Set.Ioo 1 2) :
    HasStrongType (kernelConvolution K) p p Measure.count Measure.count
      ((C_realInterpolation 1 2 1 2 p (rawL1ConstantNN B) 1 1
        (interpolationParameterOneTwo p) : ℝ≥0) : ℝ≥0∞) := by
  refine exists_hasStrongType_real_interpolation
    (T := kernelConvolution K)
    (p₀ := 1) (p₁ := 2) (q₀ := 1) (q₁ := 2) (p := p) (q := p)
    (A := 1) (t := interpolationParameterOneTwo p)
    ⟨zero_lt_one, le_rfl⟩ ⟨by norm_num, le_rfl⟩ (by norm_num) le_rfl
    (interpolationParameterOneTwo_mem_Ioo hp) (rawL1ConstantNN_pos hBpos)
    (by norm_num) (interpolationParameterOneTwo_spec hp)
    (interpolationParameterOneTwo_spec hp)
    (fun f _ => (measurable_of_countable _).aestronglyMeasurable)
    (subadditiveOn_kernelConvolution (p₀ := 1) (p₁ := 2)
      (by norm_num) (by norm_num) hK).aeSubadditiveOn
    (hasWeakType_one_one_kernelConvolution_of_l1_bound hK hB)
    (h2.hasWeakType (by norm_num))

/-- The reversed-conjugate kernel inherits the strong `(2,2)` constant-one
estimate by the project's finite-output-support raw duality theorem. -/
theorem hasStrongType_two_rawAdjointKernel
    {K : TwoIndex → ℂ} (hK : Summable K)
    (h2 : HasStrongType (kernelConvolution K) 2 2
      Measure.count Measure.count 1) :
    HasStrongType (kernelConvolution (rawAdjointKernel K)) 2 2
      Measure.count Measure.count 1 := by
  refine hasStrongType_kernelConvolution_of_adjoint
    (K := rawAdjointKernel K) (Ka := K) (p := 2) (q := 2) (C := 1)
    (summable_rawAdjointKernel hK) ?_ (by norm_num) (by norm_num)
    ENNReal.inv_two_add_inv_two h2
  intro k
  simp [rawAdjointKernel]

/-- High exponents by interpolation of the exact reversed-conjugate kernel,
followed by duality. The adjoint uses the same coefficient `ℓ¹` constant. -/
theorem hasStrongType_kernelConvolution_of_l1_l2_two_lt
    {K : TwoIndex → ℂ} {B : ℝ} (hBpos : 0 < B)
    (hK : Summable K) (hB : (∑' k, ‖K k‖) ≤ B)
    (h2 : HasStrongType (kernelConvolution K) 2 2
      Measure.count Measure.count 1)
    {p : ℝ≥0∞} (hp : 2 < p) (hpTop : p ≠ ∞) :
    HasStrongType (kernelConvolution K) p p Measure.count Measure.count
      ((C_realInterpolation 1 2 1 2 (ENNReal.conjExponent p)
        (rawL1ConstantNN B) 1 1
        (interpolationParameterOneTwo (ENNReal.conjExponent p)) : ℝ≥0) : ℝ≥0∞) := by
  let q := ENNReal.conjExponent p
  have hq : q ∈ Set.Ioo 1 2 := conjExponent_mem_Ioo_of_two_lt hp hpTop
  have hAdj2 : HasStrongType (kernelConvolution (rawAdjointKernel K)) 2 2
      Measure.count Measure.count 1 := hasStrongType_two_rawAdjointKernel hK h2
  have hAdjB : (∑' k, ‖rawAdjointKernel K k‖) ≤ B := by
    rw [tsum_norm_rawAdjointKernel]
    exact hB
  have hAdj : HasStrongType (kernelConvolution (rawAdjointKernel K)) q q
      Measure.count Measure.count
      ((C_realInterpolation 1 2 1 2 q (rawL1ConstantNN B) 1 1
        (interpolationParameterOneTwo q) : ℝ≥0) : ℝ≥0∞) :=
    hasStrongType_kernelConvolution_of_l1_l2_lt_two hBpos
      (summable_rawAdjointKernel hK) hAdjB hAdj2 hq
  have hpq : p⁻¹ + q⁻¹ = 1 := by
    exact (ENNReal.HolderConjugate.conjExponent
      (show 1 ≤ p from (ENNReal.one_lt_two.trans hp).le)).inv_add_inv_eq_one
  exact hasStrongType_kernelConvolution_of_adjoint hK (fun _ => rfl)
    (ENNReal.one_lt_two.trans hp) hpTop hpq hAdj

/-- Full finite range for any summable raw kernel satisfying the two explicit
endpoint inputs used above. -/
theorem exists_hasStrongType_kernelConvolution_of_l1_l2_all_finite
    {K : TwoIndex → ℂ} {B : ℝ} (hBpos : 0 < B)
    (hK : Summable K) (hB : (∑' k, ‖K k‖) ≤ B)
    (h2 : HasStrongType (kernelConvolution K) 2 2
      Measure.count Measure.count 1)
    {p : ℝ≥0∞} (hp : 1 < p) (hpTop : p ≠ ∞) :
    ∃ C : ℝ≥0, HasStrongType (kernelConvolution K) p p
      Measure.count Measure.count (C : ℝ≥0∞) := by
  rcases lt_trichotomy p 2 with hp2 | rfl | hp2
  · exact ⟨C_realInterpolation 1 2 1 2 p (rawL1ConstantNN B) 1 1
      (interpolationParameterOneTwo p),
      hasStrongType_kernelConvolution_of_l1_l2_lt_two hBpos hK hB h2 ⟨hp, hp2⟩⟩
  · exact ⟨1, h2⟩
  · exact ⟨C_realInterpolation 1 2 1 2 (ENNReal.conjExponent p)
      (rawL1ConstantNN B) 1 1
      (interpolationParameterOneTwo (ENNReal.conjExponent p)),
      hasStrongType_kernelConvolution_of_l1_l2_two_lt hBpos hK hB h2 hp2 hpTop⟩

lemma tsum_norm_massiveB1A1Kernel_le {μ : ℝ} (hμ : 0 < μ) :
    (∑' k, ‖massiveB1A1Kernel μ k‖) ≤ 64 / μ := by
  calc
    (∑' k, ‖massiveB1A1Kernel μ k‖) =
        ∑' k, ‖periodicKernel2 (periodicB1A1Coefficient μ) k‖ := by
      apply tsum_congr
      intro k
      rw [massiveB1A1Kernel_eq_periodicKernel2 hμ]
    _ ≤ 64 / μ := tsum_norm_periodicKernel2_periodicB1A1Coefficient_le hμ

lemma tsum_norm_periodicB2A2Kernel_le {μ : ℝ} (hμ : 0 < μ) :
    (∑' k, ‖periodicB2A2Kernel μ k‖) ≤ 64 / μ := by
  calc
    (∑' k, ‖periodicB2A2Kernel μ k‖) =
        ∑' k, ‖periodicKernel2 (periodicB2A2Coefficient μ) k‖ := by
      apply tsum_congr
      intro k
      rw [periodicB2A2Kernel_eq_periodicKernel2 hμ]
    _ ≤ 64 / μ := tsum_norm_periodicKernel2_periodicB2A2Coefficient_le hμ

/-- Literal raw B1A1 weak endpoint, with its honest finite mass-dependent
constant. -/
theorem hasWeakType_one_one_kernelConvolution_massiveB1A1
    {μ : ℝ} (hμ : 0 < μ) :
    HasWeakType (kernelConvolution (massiveB1A1Kernel μ)) 1 1
      Measure.count Measure.count (rawL1ConstantNN (64 / μ) : ℝ≥0∞) :=
  hasWeakType_one_one_kernelConvolution_of_l1_bound
    (summable_massiveB1A1Kernel hμ) (tsum_norm_massiveB1A1Kernel_le hμ)

/-- Literal raw B2A2 weak endpoint, with no appeal to the B1A2 low model. -/
theorem hasWeakType_one_one_kernelConvolution_periodicB2A2
    {μ : ℝ} (hμ : 0 < μ) :
    HasWeakType (kernelConvolution (periodicB2A2Kernel μ)) 1 1
      Measure.count Measure.count (rawL1ConstantNN (64 / μ) : ℝ≥0∞) :=
  hasWeakType_one_one_kernelConvolution_of_l1_bound
    (summable_periodicB2A2Kernel hμ) (tsum_norm_periodicB2A2Kernel_le hμ)

/-- Explicit B1A1 bound below two, with the exact Marcinkiewicz constant. -/
theorem hasStrongType_kernelConvolution_massiveB1A1_lt_two
    {μ : ℝ} (hμ : 0 < μ) {p : ℝ≥0∞} (hp : p ∈ Set.Ioo 1 2) :
    HasStrongType (kernelConvolution (massiveB1A1Kernel μ)) p p
      Measure.count Measure.count
      ((C_realInterpolation 1 2 1 2 p (rawL1ConstantNN (64 / μ)) 1 1
        (interpolationParameterOneTwo p) : ℝ≥0) : ℝ≥0∞) :=
  hasStrongType_kernelConvolution_of_l1_l2_lt_two (by positivity)
    (summable_massiveB1A1Kernel hμ) (tsum_norm_massiveB1A1Kernel_le hμ)
    (hasStrongType_two_kernelConvolution_massiveB1A1 hμ) hp

/-- Explicit B1A1 bound above two, using the literal reversed-conjugate
adjoint and its interpolated conjugate-exponent estimate. -/
theorem hasStrongType_kernelConvolution_massiveB1A1_two_lt
    {μ : ℝ} (hμ : 0 < μ) {p : ℝ≥0∞} (hp : 2 < p) (hpTop : p ≠ ∞) :
    HasStrongType (kernelConvolution (massiveB1A1Kernel μ)) p p
      Measure.count Measure.count
      ((C_realInterpolation 1 2 1 2 (ENNReal.conjExponent p)
        (rawL1ConstantNN (64 / μ)) 1 1
        (interpolationParameterOneTwo (ENNReal.conjExponent p)) : ℝ≥0) : ℝ≥0∞) :=
  hasStrongType_kernelConvolution_of_l1_l2_two_lt (by positivity)
    (summable_massiveB1A1Kernel hμ) (tsum_norm_massiveB1A1Kernel_le hμ)
    (hasStrongType_two_kernelConvolution_massiveB1A1 hμ) hp hpTop

/-- Explicit B2A2 bound below two for the literal mixed-directional kernel. -/
theorem hasStrongType_kernelConvolution_periodicB2A2_lt_two
    {μ : ℝ} (hμ : 0 < μ) {p : ℝ≥0∞} (hp : p ∈ Set.Ioo 1 2) :
    HasStrongType (kernelConvolution (periodicB2A2Kernel μ)) p p
      Measure.count Measure.count
      ((C_realInterpolation 1 2 1 2 p (rawL1ConstantNN (64 / μ)) 1 1
        (interpolationParameterOneTwo p) : ℝ≥0) : ℝ≥0∞) :=
  hasStrongType_kernelConvolution_of_l1_l2_lt_two (by positivity)
    (summable_periodicB2A2Kernel hμ) (tsum_norm_periodicB2A2Kernel_le hμ)
    (hasStrongType_two_kernelConvolution_periodicB2A2 hμ) hp

/-- Explicit B2A2 bound above two, with the adjoint interpolation constant. -/
theorem hasStrongType_kernelConvolution_periodicB2A2_two_lt
    {μ : ℝ} (hμ : 0 < μ) {p : ℝ≥0∞} (hp : 2 < p) (hpTop : p ≠ ∞) :
    HasStrongType (kernelConvolution (periodicB2A2Kernel μ)) p p
      Measure.count Measure.count
      ((C_realInterpolation 1 2 1 2 (ENNReal.conjExponent p)
        (rawL1ConstantNN (64 / μ)) 1 1
        (interpolationParameterOneTwo (ENNReal.conjExponent p)) : ℝ≥0) : ℝ≥0∞) :=
  hasStrongType_kernelConvolution_of_l1_l2_two_lt (by positivity)
    (summable_periodicB2A2Kernel hμ) (tsum_norm_periodicB2A2Kernel_le hμ)
    (hasStrongType_two_kernelConvolution_periodicB2A2 hμ) hp hpTop

/-- Full finite-exponent raw B1A1 estimate. -/
theorem exists_hasStrongType_kernelConvolution_massiveB1A1_all_finite
    {μ : ℝ} (hμ : 0 < μ) {p : ℝ≥0∞} (hp : 1 < p) (hpTop : p ≠ ∞) :
    ∃ C : ℝ≥0, HasStrongType (kernelConvolution (massiveB1A1Kernel μ)) p p
      Measure.count Measure.count (C : ℝ≥0∞) :=
  exists_hasStrongType_kernelConvolution_of_l1_l2_all_finite (by positivity)
    (summable_massiveB1A1Kernel hμ) (tsum_norm_massiveB1A1Kernel_le hμ)
    (hasStrongType_two_kernelConvolution_massiveB1A1 hμ) hp hpTop

/-- Full finite-exponent raw B2A2 estimate for the literal mixed-directional
kernel. -/
theorem exists_hasStrongType_kernelConvolution_periodicB2A2_all_finite
    {μ : ℝ} (hμ : 0 < μ) {p : ℝ≥0∞} (hp : 1 < p) (hpTop : p ≠ ∞) :
    ∃ C : ℝ≥0, HasStrongType (kernelConvolution (periodicB2A2Kernel μ)) p p
      Measure.count Measure.count (C : ℝ≥0∞) :=
  exists_hasStrongType_kernelConvolution_of_l1_l2_all_finite (by positivity)
    (summable_periodicB2A2Kernel hμ) (tsum_norm_periodicB2A2Kernel_le hμ)
    (hasStrongType_two_kernelConvolution_periodicB2A2 hμ) hp hpTop

end
end SquareIce.MassiveMultiplier
